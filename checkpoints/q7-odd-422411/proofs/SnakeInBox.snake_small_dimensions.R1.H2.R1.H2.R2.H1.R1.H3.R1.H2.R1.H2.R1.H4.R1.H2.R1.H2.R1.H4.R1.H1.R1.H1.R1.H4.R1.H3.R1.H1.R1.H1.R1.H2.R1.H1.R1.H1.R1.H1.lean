import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 5436416071) (lf 15638257831)) (node (node (lf 25840603750411) (lf 123155772080156) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 53331750412361) (lf 134706483585203)) (node (node (lf 30238650343447) (lf 1835104) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 16443416725) (lf 1056863)) (node (lf 120409073868939) (lf 102816283967642) (lf 53332555767837) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 8560262142083443769480) (lf 132506789404841)) (node (node (lf 113811198713999) (lf 133051511095326) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 132505178595529) (lf 139104933028053)) (node (node (lf 100615985488019) (lf 138554572243056) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835947542) (lf 8120967257) (lf 3195139)) (node (lf 990895282651873420) (lf 139100906021045) (lf 123709890928797) (lf 3506497))) (node (node (node (lf 900812294115631238) (lf 95667175669776) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 7315628109) (lf 132507057627309)) (node (node (lf 936845489248256140) (lf 119858981978166) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833297) (lf 7718215763) (lf 66528305946681)) (node (lf 972878684850651272) (lf 66524279136281) (lf 136903761928345) (lf 3211543)) (node (lf 10671571086) (lf 4228243487) (lf 778271) (lf 3342675))) (node (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 12322848423588720623630) (lf 132507057660081)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (lf 11289920813158069854226) (lf 5973385299) (lf 68727329235005)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 120960977617098) (lf 3162407)) (node (lf 2214830097) (lf 1630279) (lf 15101264080) (lf 3440993)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (lf 10847144912192706764806) (lf 7047094345) (lf 1908841)) (node (node (lf 43432789794823) (lf 133051376877596) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899641358) (lf 53331750412305) (lf 68727597867123)) (node (node (lf 2080563219) (lf 138553498501216) (lf 2080563219) (lf 2080563219)) (lf 12685090997) (lf 5973368855) (lf 8658067577)) (node (lf 8043618172539944263818) (lf 4094124061) (lf 105180088500219139439820828) (lf 3211577))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 1486237360156401674) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 102266258800686) (lf 96217938911367) (lf 96217938911367)) (lf 7583703087) (lf 132505178595473) (lf 1135043461982863540)) (node (lf 819738705199775878) (lf 12416639143) (lf 66526963769429) (lf 3285391)) (node (lf 18144022454295) (lf 139100905971869) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 1812062219) (lf 119856431841296) (lf 1812062219) (lf 1812062219)) (lf 96218878664843) (lf 13758980237) (lf 138554371571884)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328720) (lf 6107586579) (lf 13872528070710125068344)) (node (lf 32437673631771) (lf 8120639529) (lf 51133398278219) (lf 3359007)) (node (lf 18144022470673) (lf 4094042145) (lf 53332555800609) (lf 3490135))) (node (node (node (lf 86321394720907) (lf 126454038577176) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 114912858300559) (lf 132506990543024)) (node (node (lf 15944596496403) (lf 131955220676686) (lf 15944596496403) (lf 15944596496403)) (lf 133603213615283) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 120407194837147) (lf 11584834534455804051482) (lf 990912328639266970) (lf 3244331)) (node (lf 53328528744465) (lf 6912860231) (lf 1884387) (lf 3162467)))) (node (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 15638012103) (lf 66527500754985)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 53331750363153) (lf 68727597867093)) (node (node (lf 3691241495) (lf 136354877866086) (lf 3691241495) (lf 3691241495)) (lf 16443220149) (lf 1540282755513466950) (lf 8658034801)) (node (lf 85837127663781805736280084) (lf 4094074909) (lf 139103322218715) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 119860593524939) (lf 1117024664621220008)) (node (node (lf 7600770206283894702214) (lf 126455514972206) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7583703081) (lf 132506252353737) (lf 2040039)) (node (lf 48932092846103) (lf 12282290327) (lf 66526963769369) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 1135011022027194524) (lf 6510338139) (lf 3342663))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (lf 95669055742090) (lf 15906611405) (lf 62129722499121)) (node (node (lf 5570453523) (lf 119859250413626) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 133605361361107) (lf 16712114361)) (node (lf 50031738724379) (lf 101717107875993) (lf 12765570287955625001034) (lf 3490079)) (node (lf 2214846489) (lf 11806492702015303843872) (lf 106390194929471084095537184) (lf 3391835))) (node (node (node (lf 918828891648401546) (lf 136349643374616) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 936862535504150670) (lf 64329148424243)) (node (node (lf 117110136283283) (lf 123159932829786) (lf 117110136283283) (lf 117110136283283)) (lf 1089971177462849682) (lf 14832804051) (lf 139104664395965)) (node (lf 120407060603019) (lf 103916399648923) (lf 53332555817037) (lf 3506479)) (node (lf 1417385) (lf 127007486189767) (lf 57731273482279) (lf 3359079)))) (node (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 14027399305) (lf 13282196222757367775272)) (node (node (lf 96216999387271) (lf 123155906297886) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 123709085573325) (lf 139104933028083)) (node (node (lf 100615582834835) (lf 2031736) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930803) (lf 1777753) (lf 1056881)) (node (lf 121508719730837) (lf 68723570810909) (lf 139103053766861) (lf 3375425))) (node (node (node (lf 110511187370119) (lf 3539327) (lf 110511187370119) (lf 110511187370119)) (lf 15637749897) (lf 6241755211) (lf 1639371844329504812)) (node (node (lf 114908697043081) (lf 136351119769646) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 8855378520966094717072) (lf 1892535)) (node (lf 972861642219094152) (lf 3825655849) (lf 136903762026649) (lf 3547567)) (node (lf 87421577519247) (lf 516127) (lf 778331) (lf 3359055))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 44535523139599) (lf 13577380161132188794928)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 133055135768722) (lf 1121530463204868280)) (node (lf 50029859659787) (lf 833265998702641304) (lf 121510733439179) (lf 3227941)) (node (lf 6509830175) (lf 1679561) (lf 123709823844560) (lf 3342685))) (node (node (node (lf 17043571204103) (lf 100066027552796) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 16443449557) (lf 139104597278908)) (node (lf 102815008776331) (lf 103366643826858) (lf 51133398294557) (lf 3277107)) (node (lf 1368103) (lf 126457663258823) (lf 1612345848116297766) (lf 3342697))))) (node (node (node (node (node (lf 141838208024582) (lf 3457393) (lf 141838208024582) (lf 141838208024582)) (lf 56628540203047) (lf 5973286983) (lf 128108608413863)) (node (node (lf 43432789794827) (lf 126454307012636) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 62127843434569) (lf 16309182643)) (node (node (lf 2080579607) (lf 131956428636256) (lf 2080579607) (lf 2080579607)) (lf 12685058227) (lf 9003002018649834406036) (lf 1056831)) (node (lf 6862900449933387776138) (lf 1548349) (lf 68725987057741) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 1663051) (lf 136904835915977)) (node (node (lf 96217938911371) (lf 136350046027806) (lf 96217938911371) (lf 96217938911371)) (lf 3288719405) (lf 114912858284177) (lf 139104933028021)) (node (node (lf 100615985488007) (lf 136355683172466) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579666835849238) (lf 6510288921) (lf 3219847)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 139103322218701) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 100065222246416) (lf 900812294652502150) (lf 900812294652502150)) (lf 1342097980676988938) (lf 14027432139) (lf 139104127393965)) (node (node (lf 936845489248256136) (lf 123157516910646) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030800529) (lf 63228026200147) (lf 66527500640313)) (node (lf 1269787) (lf 3825639449) (lf 1117015867454554312) (lf 3522841)) (node (lf 10671538318) (lf 4228358201) (lf 6375989279) (lf 3359063))) (node (node (node (lf 11476885643) (lf 113259898847256) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 12322848423588720590862) (lf 132506789224625)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (lf 11289920815357093109778) (lf 6241820755) (lf 68726792364093)) (node (lf 87421711769747) (lf 33539064422427) (lf 990912328639266970) (lf 3211559)) (node (lf 53328528777233) (lf 5302198343) (lf 123709823844560) (lf 3490145)))) (node (node (node (node (lf 9799024774) (lf 3391859) (lf 9799024774) (lf 9799024774)) (lf 100617059377319) (lf 7047159881) (lf 66528037642343)) (node (node (lf 43433863536647) (lf 136349911810076) (lf 43433863536647) (lf 43433863536647)) (lf 11142112669538808283150) (lf 62127843434513) (lf 66528306159701)) (node (node (lf 3691175955) (lf 1884262) (lf 3691175955) (lf 3691175955)) (lf 12416622741) (lf 6376071191) (lf 8658067569)) (node (lf 8043618171440365453450) (lf 8389107771) (lf 105181121517887267174711324) (lf 3326265))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 120410416455883) (lf 1117024664621465800)) (node (node (lf 113810124955783) (lf 113261375242286) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 132506252353741) (lf 1117027414004367540)) (node (lf 819742003801809030) (lf 100617327796375) (lf 53332287332377) (lf 3293443)) (node (lf 18144022454287) (lf 139100905906333) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 14832771277) (lf 1974385)) (node (node (lf 5570224147) (lf 136351656640566) (lf 5570224147) (lf 5570224147)) (lf 1080961229026295952) (lf 7718199315) (lf 13872528070709319761976)) (node (lf 50029859676187) (lf 8120639513) (lf 51133398278171) (lf 3408159)) (node (lf 2214846493) (lf 3825606689) (lf 53332555735073) (lf 3539287))) (node (node (node (lf 95117487743115) (lf 1245208) (lf 95117487743115) (lf 95117487743115)) (lf 15906218155) (lf 114912858267791) (lf 132506722107568)) (node (node (lf 46731190542357) (lf 133054732320846) (lf 46731190542357) (lf 46731190542357)) (lf 102816619585683) (lf 5973385237) (lf 14020102025498287898684)) (node (lf 102814874558611) (lf 11584834534455803985946) (lf 120410617757850) (lf 3309867)) (node (lf 6509830169) (lf 5302181895) (lf 16242229475) (lf 3260771)))) (node (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 13490512009) (lf 66528037642313)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 3691175943) (lf 138553901154406) (lf 3691175943) (lf 3691175943)) (lf 16443154581) (lf 1540282755513466902) (lf 8658034785)) (node (lf 85837127663781805736280076) (lf 8389107765) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 113263389532298) (lf 1941613)) (node (node (lf 7600842263877932630150) (lf 1425454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7583703057) (lf 123709085524113) (lf 2039991)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 103972048137830297449857048) (lf 3449251)) (node (lf 86441664369572614550798350) (lf 516155) (lf 794719) (lf 3162443))) (node (node (node (lf 5033517067) (lf 133050571571216) (lf 5033517067) (lf 5033517067)) (lf 102266125508746) (lf 15906480269) (lf 62129454063665)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 63225610018867) (lf 120410819158163) (lf 16712016089)) (node (lf 32437673615379) (lf 136901614297241) (lf 12765570287955625000986) (lf 3522847)) (node (lf 53328528793625) (lf 11806492702015035408416) (lf 106390194929471084095471648) (lf 3440987))) (node (node (node (lf 918828892453707914) (lf 138548666662936) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 114363102478478) (lf 63228563054643)) (node (node (lf 117108525703317) (lf 126458467762266) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 16443416787) (lf 139104127525053)) (node (lf 120409073885339) (lf 103916399583387) (lf 68725987057755) (lf 3522863)) (node (lf 1482921) (lf 113812943986823) (lf 57731273252903) (lf 3424615)))) (node (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (lf 1035927981128999046) (lf 15638143177) (lf 13282196226605859799080)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688270) (lf 132505178595533) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 2064508) (lf 87421443301511) (lf 87421443301511)) (lf 31339772796967) (lf 6510288981) (lf 1056865)) (node (lf 846763051944411276) (lf 68723570745373) (lf 121510733389981) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 6241787981) (lf 1639378441399271468)) (node (node (lf 792713258540826760) (lf 138550143057966) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 8855446076609772716176) (lf 136355684073654)) (node (lf 972878684850667668) (lf 3825655833) (lf 136904298930377) (lf 3383707)) (node (lf 87421510402190) (lf 4228341791) (lf 6376087631) (lf 3457359))) (node (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 44535523106831) (lf 13577380161131920359472)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 1089990970819895442) (lf 2072701)) (node (lf 50031738740763) (lf 1116994424628740264) (lf 121510733439131) (lf 3260709)) (node (lf 18143888220177) (lf 1745097) (lf 123709823844560) (lf 3318163))) (node (node (node (lf 25840603766799) (lf 102265050841116) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 53331750412365) (lf 1666395090623021106)) (node (node (lf 17044108140563) (lf 136354072559706) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 14564368533) (lf 139104060407996)) (node (lf 120407194820747) (lf 103366643826842) (lf 68725718605901) (lf 3309875)) (node (lf 30239724216359) (lf 113263121064070) (lf 1612345848116068390) (lf 3244397))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 7047028807) (lf 15503777959)) (node (node (lf 43433863536651) (lf 1277980) (lf 43433863536651) (lf 43433863536651)) (lf 11142112670088899674150) (lf 44535523123217) (lf 1099011914909499570)) (node (node (lf 3691192343) (lf 133055940280416) (lf 3691192343) (lf 3691192343)) (lf 12148170901) (lf 6376071251) (lf 778303)) (node (lf 8043492070650799079562) (lf 4094124085) (lf 53332555702301) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 50033081294923) (lf 136905372803273)) (node (node (lf 113810124955787) (lf 138549069316126) (lf 113810124955787) (lf 113810124955787)) (lf 3288719401) (lf 132506252353743) (lf 136905641074869)) (node (node (lf 711652314142883974) (lf 138554706460786) (lf 711652314142883974) (lf 711652314142883974)) (lf 11437260579116744491030) (lf 8120901705) (lf 3227907)) (node (lf 990895282651824268) (lf 139100906021037) (lf 123709890863261) (lf 3547567))) (node (node (node (lf 900812294652559497) (lf 102264245534736) (lf 900812294652559497) (lf 900812294652559497)) (lf 1342104577746755594) (lf 14832738507) (lf 138554573168844)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 63227623530515) (lf 13872528070710125199448)) (node (lf 17044376608787) (lf 8120639541) (lf 1117012018828214424) (lf 3244315)) (node (lf 87421510402190) (lf 4094107697) (lf 1843297) (lf 3408215))) (node (node (node (lf 13624369291) (lf 119856968712216) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 12322848423038629232654) (lf 132506990739664)) (node (node (lf 14161436819) (lf 126457662455886) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 7852433491) (lf 14020102025498824900700)) (node (lf 87421711769739) (lf 32439015923739) (lf 120960977617050) (lf 3309863)) (node (lf 6509830173) (lf 56630151028807) (lf 23757373539) (lf 3514795)))) (node (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 14027399367) (lf 62129454243881)) (node (node (lf 43433863667727) (lf 138548935098396) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 5973270551) (lf 8658067553)) (node (lf 8043618172539877081226) (lf 68723570860077) (lf 123709890978005) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 113813212455051) (lf 1080992019110232232)) (node (node (lf 113811198697607) (lf 119858445107246) (lf 113811198697607) (lf 113811198697607)) (lf 7583703085) (lf 123709085556881) (lf 1135043461982617780)) (node (lf 819742003734659206) (lf 12282388647) (lf 66526963769417) (lf 3326211)) (node (lf 18144022421519) (lf 851282596235411612) (lf 8265136760400524181660) (lf 3342661))) (node (node (node (lf 5033287691) (lf 126453501706256) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 15906513101) (lf 62129722695761)) (node (node (lf 3422773267) (lf 138550679928886) (lf 3422773267) (lf 3422773267)) (lf 1080961228892078224) (lf 63228026183699) (lf 16712114409)) (node (lf 50029725442067) (lf 94300641405253634983526424) (lf 51133398212635) (lf 3440927)) (node (lf 53328528793629) (lf 11806492702015303909424) (lf 53332287299617) (lf 3178841))) (node (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 113813078204559) (lf 1085497268139327664)) (node (node (lf 86321931657363) (lf 136353267253326) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 7852499029) (lf 139104664527069)) (node (lf 120407060603027) (lf 11584834533905444192282) (lf 1810525) (lf 3359023)) (node (lf 6509830161) (lf 6912794631) (lf 1982691) (lf 3309923)))) (node (node (node (node (lf 2617434119) (lf 3342709) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 14564335817) (lf 66528037642281)) (node (node (lf 113809185431691) (lf 113260301500446) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 101553310987325458780586000) (lf 13724936101522781667380)) (node (node (lf 84022336846697872777953286) (lf 1966192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9002857885867424759956) (lf 1540282755513368598) (lf 1056889)) (node (lf 103914386186389) (lf 8389107757) (lf 139103053766869) (lf 3277117))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 119860459298954) (lf 68727060930637)) (node (node (lf 1187857) (lf 131953073193006) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 1990887)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 136904298930389) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 516151) (lf 6510338127) (lf 3293515))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 1695823) (lf 13577380161132188991568)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 133605361344659) (lf 16712016057)) (node (lf 50029859659795) (lf 136901614280857) (lf 12765570287955624935450) (lf 3178789)) (node (lf 2214846481) (lf 630857) (lf 106390194929471083827036192) (lf 3490139))) (node (node (node (lf 1171471) (lf 86871887822876) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 114363102445710) (lf 1666395641519816786)) (node (node (lf 954862087250813074) (lf 1785946) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 14295916693) (lf 139104597410012)) (node (lf 102815008776339) (lf 102816351084699) (lf 53332555816989) (lf 3211569)) (node (lf 1482925) (lf 127007083520135) (lf 56631493189671) (lf 3457383)))) (node (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 14564270217) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 1294366) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 114912858316945) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 133057014022256) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 8120901717) (lf 3162371)) (node (lf 990878240020267148) (lf 95509714816837451367415836) (lf 139103053766813) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 85771570872336) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 7315529805) (lf 139104396091597)) (node (node (lf 936828446616682632) (lf 102266795671606) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849705) (lf 1728595) (lf 2039929)) (node (lf 7969822186296669536392) (lf 8120639543) (lf 123709622395033) (lf 3244303)) (node (lf 87421510402190) (lf 4228309039) (lf 6376087583) (lf 3490127))) (node (node (node (lf 10403045515) (lf 95667712540696) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 43435743043599) (lf 132507057856721)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 133055538421906) (lf 68727329366109)) (node (lf 50031738707987) (lf 1531963) (lf 121510733373595) (lf 3309861)) (node (lf 2214830105) (lf 1745101) (lf 15101296856) (lf 3375457))) (node (node (node (lf 43432789811215) (lf 113260167282716) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 62127843434573) (lf 16443662547)) (node (node (lf 1677910035) (lf 138553095848026) (lf 1677910035) (lf 1677910035)) (lf 7852204085) (lf 16443482325) (lf 1139544861982818492)) (node (lf 120409073901723) (lf 103366643761306) (lf 68725718605853) (lf 3326259)) (node (lf 56628003282983) (lf 126457260597382) (lf 1612345298024710182) (lf 3342701))))) (node (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 10847144907794660253702) (lf 5973352521) (lf 1044962122311188646)) (node (node (lf 25840603750407) (lf 131951865233436) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674126) (lf 62128917192783) (lf 2007157)) (node (node (lf 30238650327059) (lf 136354475212896) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 5973368903) (lf 210015311609918)) (node (lf 8043618172539944263826) (lf 4094124077) (lf 68725987057693) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 50033081278475) (lf 136905372803241)) (node (node (lf 113811198697611) (lf 100067235512366) (lf 113811198697611) (lf 113811198697611)) (lf 3288719377) (lf 123709085573265) (lf 139104664330421)) (node (node (lf 819742003801809042) (lf 138555109113976) (lf 819742003801809042) (lf 819742003801809042)) (lf 12416639155) (lf 8120901657) (lf 3260675)) (node (lf 1302559) (lf 139100906021021) (lf 139103322218653) (lf 3178821))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 15906480331) (lf 131957301805228)) (node (node (lf 1812127763) (lf 1490998) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328744) (lf 7718264915) (lf 13872528070710125199416)) (node (lf 17044376608779) (lf 3825541145) (lf 1794139) (lf 3490077)) (node (lf 18144022470681) (lf 4094107681) (lf 53332555800657) (lf 3424599))) (node (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 114912858300615) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 1687630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 6241853525) (lf 14020102025498824900668)) (node (lf 102815008792731) (lf 11584834534455804051498) (lf 120960977551514) (lf 3162411)) (node (lf 2214797329) (lf 6912811079) (lf 23757471843) (lf 3539297)))) (node (node (node (node (lf 1543626759) (lf 3539315) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 14564270279) (lf 66527500755017)) (node (node (lf 81605370723237347941498886) (lf 95668115193886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 62128917192777) (lf 68727329415253)) (node (node (lf 2080563207) (lf 133056342933606) (lf 2080563207) (lf 2080563207)) (lf 12685058197) (lf 6376022039) (lf 1056893)) (node (lf 1286173) (lf 68723570860061) (lf 123709890977997) (lf 3391803))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (lf 12416589993) (lf 120410416439435) (lf 1117020816129196200)) (node (node (lf 113811198828687) (lf 123156980039726) (lf 113811198828687) (lf 113811198828687)) (lf 3288670225) (lf 132505178579089) (lf 2040051)) (node (lf 1253401) (lf 12282388631) (lf 53332287234073) (lf 3350935)) (node (lf 17044242358287) (lf 1135011022429913260) (lf 9298154428528259072156) (lf 3162439))) (node (node (node (lf 2885902347) (lf 1179664) (lf 2885902347) (lf 2885902347)) (lf 102266259734699) (lf 14027432077) (lf 62129722695729)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 12470512453668838203410) (lf 16712114393)) (node (lf 50029725442059) (lf 101717107974297) (lf 50033349713947) (lf 3473695)) (node (lf 18144022437905) (lf 11806492702015303909408) (lf 106390194929471084095537232) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 133051108442136) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 114363102478534) (lf 1990771)) (node (node (lf 99516071190675) (lf 138552290541646) (lf 99516071190675) (lf 99516071190675)) (lf 133603213598867) (lf 14564368595) (lf 139104664527037)) (node (lf 102814874558603) (lf 103916399648939) (lf 53332555817045) (lf 3457327)) (node (lf 160532187676712) (lf 12027736546106405347334) (lf 1892455) (lf 3342691)))) (node (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 15638077641) (lf 13282160193960348811304)) (node (node (lf 87420906365063) (lf 119857371365406) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 13724936103172250435636)) (node (node (lf 87421443301523) (lf 1982578) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 1540282755110715414) (lf 8657969249)) (node (lf 121506572230805) (lf 8389107741) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 5436448843) (lf 68727060930605)) (node (node (lf 44533509398543) (lf 133052584837166) (lf 44533509398543) (lf 44533509398543)) (lf 97318524526737) (lf 132506252353681) (lf 1990839)) (node (lf 828746454143238280) (lf 3825655861) (lf 123709622493337) (lf 3514795)) (node (lf 86441664369572064459407374) (lf 516143) (lf 6510338079) (lf 3342667))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 44535523139655) (lf 13577380161132188991536)) (node (node (lf 12013707411) (lf 1523770) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 119860996235410) (lf 136905641238745)) (node (lf 32437673615371) (lf 136901614182553) (lf 12765570287405265141786) (lf 3195173)) (node (lf 53328528793617) (lf 178126521466952) (lf 123709890961617) (lf 3244381))) (node (node (node (lf 17043571204107) (lf 95667980976156) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 113813011087502) (lf 1666395641519816754)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 14832836821) (lf 139104597409980)) (node (lf 120407194820755) (lf 846779546229620890) (lf 68725718605909) (lf 3162419)) (node (lf 12081004712) (lf 127007486173319) (lf 1612345848116297798) (lf 3309929)))) (node (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 15638012041) (lf 132506789404873)) (node (node (lf 113810124972175) (lf 131951999451166) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 123709085573321) (lf 134706483601589)) (node (node (lf 100615582834823) (lf 136355548954736) (lf 100615582834823) (lf 100615582834823)) (lf 11437260579666835947558) (lf 6510288969) (lf 3187075)) (node (lf 990895282651873428) (lf 103916399665309) (lf 139103322218709) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 86871082516496) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 5436448781) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 113261912113206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 6107603027) (lf 66528306077753)) (node (lf 972878684850667656) (lf 66524279136297) (lf 136904298930329) (lf 3162391)) (node (lf 10671571094) (lf 4228309023) (lf 778319) (lf 3244369))) (node (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (lf 3288702989) (lf 12322848423588720623686) (lf 132507057856689)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 11289668611578937106450) (lf 1744981) (lf 68727329366077)) (node (lf 50031738707979) (lf 33539064487979) (lf 120410684874907) (lf 3326245)) (node (lf 53328528777241) (lf 14228750536) (lf 15101296848) (lf 3408225))) (node (node (node (lf 43433863553039) (lf 119857237147676) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 44535523155985) (lf 16443662515)) (node (node (lf 17044108140551) (lf 126458870415456) (lf 17044108140551) (lf 17044108140551)) (lf 7852236853) (lf 14832803989) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 846779546229620890) (lf 68725987057749) (lf 3359031)) (node (lf 56628540153895) (lf 1646665) (lf 15638257863) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a615982a91081 0x24ae24385b508bd 0x11ca496c41507bd 0x196a497c477081a) (w 0x20bc3f849319252 0x1d2641787488fe3 0x182c48349338f32 0x14c4434493591fe)) (q (w 0x24e64178798926f 0x247c481853110d9 0x1e8e39c87a29277 0x24de488893711fd) (w 0x1d441e987370f41 0x24fe40e881a927b 0xf4c36389418f3a 0x25160ad88d29287))) (q (q (w 0x229a3b6c82f0ed9 0x1f824a3c3b7076a 0x206e40d8949903a 0x2536364894b8baa) (w 0x253e0ec85b70ba9 0x23524a8c60b0d89 0x1f724a9c8f302b6 0x20b438349558e92)) (q (w 0x20bc40c49578e76 0x256e41787dc92b3 0x1f744aec82f1059 0x25862ea895f8e0e) (w 0x1e323f8c7f11031 0x124c426478d905e 0x1cd43fa4963921a 0x25764ae88188feb)))) (q (q (q (w 0x25643bf49658e0e 0x259e20b863092b3 0x11d44b4c4431259 0x20b4417880092d7) (w 0x127425183de92db 0x25c639c875292df 0x1d644b9c8170ff5 0x25cc3d449758c76)) (q (w 0xa124b9c3d70c76 0xaa41e949778406 0x23dc2ba888692f3 0x25f641b870692f7) (w 0x1d4c38387391071 0x25fe1c4888a8ea7 0x1d3e3b788050e9d 0x11d24c0c389110d))) (q (q (w 0x46c0e1498387c2 0xecc1da88bc930b 0x26260ad81b2930f 0x24c24b5c96b08ed) (w 0x75442549318c16 0xecc454498b83b2 0x1b0c32d48a9876e 0x20041e985d5131b)) (q (w 0x2a4c7c7990fba 0x129c23a499185de 0x1dde41187769327 0xb860f782e10eaa) (w 0xf324cac33d063d 0x1d6c0f749978716 0x13bc4b449998e52 0x159c2b285dd0bbe))))) (q (q (q (q (w 0x267640b87a89337 0x16262c483d70fae 0x267e38f87670485 0x2a4d0c53d0bc1) (w 0xdf417589a3849a 0x20ac3ef49a586f6 0x12942f049a79052 0x26ae1d3837a9353)) (q (w 0x2a4d6c0af0381 0x2bc45f49af8146 0x26bc45349b1914e 0x26be1a88136914f) (w 0x1f8a4d9c3b307a1 0x26de3d089b58fca 0x17823ddc8050f75 0x1f943de49b98962))) (q (q (w 0x1e0a3b8c7710f7b 0x25542e947338e66 0x20a4415879a8f07 0x5ac0b7800a9377) (w 0x1f3e41787ce937b 0x20ac3c749bf8fba 0x27060b2800a8f1f 0x267c3aa49c382c6)) (q (w 0x1cbc3d6499f83de 0xf7a4e2c75f07ae 0x168c2cf89c7893e 0x271a4e4c5dd0bc2) (w 0x20cc38349cb8b1e 0x168c24c85de9067 0x272429e853707be 0x168c2cf83de939b)))) (q (q (q (w 0x16642158566939f 0x274e39a876e93a3 0x2a4eac79f0512 0x240c349d7814a) (w 0x12641ef41878312 0x276629e85370313 0x2a4edc5dd0bbe 0x277e0bb89dd82f6)) (q (w 0x1b224f0c82f0efd 0x27843cc49e39282 0x177c4b4856093cb 0x20743e349e78b22) (w 0x14544f5c74d13d3 0x1f0e41787c293db 0x20d24f7c7330e99 0x1dbe383876f100a))) (q (q (w 0x1ce43b948058512 0x27c62cc83de8ee7 0x27ce46185211195 0x20a24fac7c30fb9) (w 0x1cdc3a849f79056 0x230c19e89068ea3 0x1e24412875693f3 0x1f8c2e9478983de)) (q (w 0x2940e047378e6e 0xa6a4fec17913f7 0x1ca43bc49ff815e 0xf5a394c75b05c6) (w 0x1cbc3af475b8f4e 0xbec3d6872f83de 0x5d400542fb87ae 0x159a500c1790ebf)))))) (q (q (q (q (q (w 0xed44484a03885e 0x281e06f8564940b 0x6fa504c0a30381 0x28360ba8a0b822e) (w 0x1c8e391875703dd 0x10ca3abc9b707a1 0x28c0e24a0f888a 0x2c509c1791423)) (q (w 0xedc1da89b0942b 0x285e50081c49363 0xd3250cc0af0389 0x25d40f747898f12) (w 0x286e173800a92eb 0x2a50ec0630015 0x5dc0054a1f85d6 0x1f7441787b89443))) (q (q (w 0x288e25889ce8f73 0x1f143e8c82b0fa1 0x3da513c553144b 0x66618784ff0332) (w 0xa7a514c9ed0369 0xe244464a2b842a 0x24e44164a2d8716 0xe5c416c70707a2)) (q (w 0x23541c488829273 0x21dc1cb88ba945f 0x22141cb891a9463 0xee41db888e9467) (w 0x28d630585fa911f 0x24f61dc893d0369 0x35427f819701ed 0x28de18280f6832f)))) (q (q (q (w 0x28e6440814b11e1 0x29c51dc24d0535 0xa243a781b4947b 0x105c317474f8782) (w 0x20da51fc6690cce 0x1d4c0da48378fca 0x105420d866a8ea7 0x290e39a88029483)) (q (w 0x23c2522c5211171 0x291e44089090afa 0xf4a524c3f708e9 0x27541e94a4b854e) (w 0x27563828701054e 0x1992526c5b31201 0x3841784a4f88ce 0x2032528c37906fa))) (q (q (w 0x110c21a480d903a 0x202252ac47714a7 0x1134324482f905e 0x8dc52bc66b0cce) (w 0x296e317866a94b3 0x28fc32483d9089a 0x7c40fa835a94bb 0x1594507856a94bf)) (q (w 0x298602f81c0941f 0xb12531c2eb06f5 0x26ec1e74a65845e 0x230410188f29377) (w 0x202c415878094cf 0x29ae40c86ca94d3 0x29b6180830906f5 0xa7c123822f03ed))))) (q (q (q (q (w 0x99c1284a6f853a 0x2804538c37b0702 0x1c72539c0a50156 0xc3aa8a759046) (w 0x27c4224a7783de 0x212253cc8cf1126 0x29ee0be8a01012e 0x202a53ec6891145)) (q (w 0x2bc4594a7f9056 0x2a0e53483209503 0x1e04364850b0641 0x202c39d87311032) (w 0x142e38287011012 0x141419089590d91 0x1c0428586790a1e 0xbac53945058e0a))) (q (q (w 0x143e20e80408a17 0x2292398c33d1231 0xb3c199473b94fa 0xa405c1f91013) (w 0xff238ec71f0e3a 0x484005471f881a 0x702539c12312b3 0xa423a4a7d82d2)) (q (w 0x5dc50381c4950b 0x2a1e3448678940f 0x1c7e23b871f08e5 0xa7c14e826504a5) (w 0xcec19e88709513 0x2a3625083de9517 0x1e4a547c0db0015 0x2ac0e147398e72)))) (q (q (q (w 0x141634485048f27 0x1b2a548c33d07a5 0x1cd43cf4a938c16 0x2a5634386f48e6b) (w 0x1be239ac7351005 0x17aa401c6870706 0x27c22f5c6b70d72 0x2a5e2b089f18b2a)) (q (w 0x1aaa54cc0df037d 0x27941904a9b89f2 0x18cc54a4a9d879e 0x2a7e0bf8564952b) (w 0x2a8613582710535 0x2a8e133826d0535 0x86a552c2270535 0xa6c14f8227004e))) (q (q (w 0x2aa6031829e954f 0xc443554aab9512 0xda2556c6fb0dea 0xa6c4594aaf85b2) (w 0x2ace27984d89563 0x191a55ac4a108e9 0x1ce41b34ab78cc2 0x2aee30f86649573)) (q (w 0x1bea55ec17d0701 0x208c3d94abf89fa 0x2b0634488ee8f67 0x17844e5c58d1395) (w 0x12942ec4ac38bba 0x2b1e054800a958b 0x2142564c0ab1309 0xaa4565c8b5054e))))))) (q (q (q (q (q (q (w 0x24a45654acd84f6 0x2b3e3808a929597 0x1fca568c55f0389 0x163c1ef47f3903a) (w 0x2b4e03181c0903b 0x11ca56ac4f707bd 0xf642194ad7815e 0x2b6e221843295b3)) (q (w 0x199433482330c5d 0x2b7e27c83de95bb 0xf7a570c53b07bd 0x17c0054ae3881e) (w 0x2b9e2c6881c95cb 0x191a574c5270d91 0x2bb637c8aeb84ea 0x7c41644aef8dea))) (q (q (w 0x127c0c442c98596 0xb2e252846e8313 0xf5c0018a750f4d 0x3a4018802f093f) (w 0x76c099813501d6 0xb4416b8a76805f 0x1bc418886ac8063 0x3ae25883de81d3)) (q (w 0x1772099c0910381 0x151409ac5e10896 0x23d2258c3d907ba 0x36c0e146ad8b72) (w 0x29d617683808f4f 0x7ba578c5bf11cd 0x10542ee49c5938a 0x13e437a4af38bbe)))) (q (q (q (w 0x2bde101886895eb 0x17523abc7570ba1 0x1f944034af98926 0x2bee2c886f8900f) (w 0x279619089e507a5 0x1742394c72903dd 0x40c0d84afd92aa 0x12b42ef4aff8b82)) (q (w 0x1c1c4ae86c89603 0x1742581c68912bb 0x1f44418495f92be 0x1094213849e960b) (w 0x2c2613a86f4960f 0x15942b080650865 0x1c3c1cb83ce9617 0x1c544f183ce961b))) (q (q (w 0x2c3e228864893c7 0x19aa588c17d06f5 0x27d42ea4b138c3a 0xeec0d84b158a2a) (w 0x26743df4b1782b6 0x125624a87bf87ae 0x267626484bf093d 0x2c6629e853707bd)) (q (w 0x2c6e15086090cd5 0x2c761a583d30d96 0x3aa570c53515c1 0x9c458740eb8956) (w 0xde258fc66b0cca 0x1752188c3070622 0x5240d8495592aa 0x252c3654b218776))))) (q (q (q (q (w 0x21624a5c60b0a62 0x1552591c83b0392 0x2a9414f4b258ae6 0x19402e8472954b) (w 0x154c4df85d0964f 0x2ca611a8040937f 0x6ea3f1c8070fc5 0xe0c1be48078122)) (q (w 0x27be4f783209657 0x1f1e3e389490ba1 0xefc08889ed0361 0x27b624085d49293) (w 0x862596c5310ba1 0x20dc3e44b2f844e 0x2cc628a88378e0e 0x257a599c8310e0d))) (q (q (w 0x15cc4af4b358b0e 0x20a44158830966f 0x20ae37288298e0e 0x1dfa3d6c7ad07ad) (w 0x1f943e4477f92b6 0x4441df8b308f93 0x256e39c88389063 0x2c321b6c70706da)) (q (w 0x1e1a598c7e70f46 0xc8441c87878f4a 0x4141a08b398e0e 0x2cf60f5895e9677) (w 0x2cfe239802508dd 0x11da5a0c38f06d1 0x2cfa5a1c1c50052 0x1e1c1924b45894a)))) (q (q (q (w 0x11bc59f83fc968f 0x2d2e08881b09693 0x2d36228844d0bb1 0x17da4b6c96d0e0d) (w 0x1ea41eb4b4f8c16 0x2d4601184748f53 0xf5a5a9c15b0aa9 0x9844b943d78f56)) (q (w 0x25ce40d86c48f57 0x15aa3eac7e50fa9 0x256c3834b558302 0x2d5e088832092b7) (w 0x17425acc5950de9 0x256c1b44b319662 0x2d6e2cf86f492b7 0x2c163838b050aa5))) (q (q (w 0x2d762ef84f70bc1 0x1bd25afc0dd037d 0xfa44954b61939e 0x2d8e03e81b29257) (w 0x28da5b2c33b07a5 0x13f407440d781ae 0x2546388895081d3 0x2c5a4a7c71b129d)) (q (w 0x16c45924a378b7a 0x265e1d98996962f 0x2be24cac3b51329 0xefc5a54af98e2e) (w 0x2c562d98b14964b 0x2cda3abc71b0ead 0x16c44df4b378b62 0x24e63878938937f)))))) (q (q (q (q (q (w 0x263a4a5c7131295 0x1cac001498f8e2a 0x1cb639680028e57 0xa390c7210005) (w 0x1c9c00147258e4a 0x1c9e3aa81ee8007 0x7ba3aac75903dd 0x20e438341ef8eba)) (q (w 0x1c1e41a87068eb3 0x1d0a3a3c7e50e8d 0x208c3f447438f4a 0x1e9641187ae8ebb) (w 0x1d8239fc8230e7d 0x208c3b347619046 0x1c8641287208ecf 0x1d52392c8170e49))) (q (q (w 0x205c3d44755902e 0x1ebe3ff87ea8f53 0x1ed2001c7ff0005 0x1f6c39547b58fb6) (w 0xf5e3ed83d68e57 0x1e2a3bec7970ef9 0x1e5c396478b8f2e 0x1e5e2268ab68e5b)) (q (w 0x2c923edc70f132d 0x1c4449847e58b82 0x1fae3868b368fd3 0x142a3ffc5c11061) (w 0x14741eb450b815e 0x12b43f448178a4a 0x7c452d47e988f2 0x2b74411c64904e2)))) (q (q (q (w 0x20c60a88b40904b 0x1b9c41ac3c50d8d 0x290c4fb88190cae 0x20e63838b3312ae) (w 0x2712498c389079d 0x18444e24997880e 0x840944a5b8c1e 0x2c960318250956f)) (q (w 0x2cde00480e314e1 0x1dea5a0c9570f31 0x10ac5a4477b8e56 0x2d9e0a587e49697) (w 0x155a5b4c63d15b9 0x18421a4b6b944a 0x19225b6c47508de 0x2dbe332866b04e2))) (q (q (w 0x1cb2576caed16b5 0x6d45adc10f0212 0x2dce1ca872e96e3 0x1fba5bac0290385) (w 0x16945804b778e5a 0x2dee02f825096f3 0x26425becb4107a5 0x1b2a5bfc37d164e)) (q (w 0x62a5c0c3d31282 0x12f42b24b83800e 0x25f43a881b0970b 0x2e262668b06970f) (w 0xf3a5c5c7a3079d 0xff423a4b8d9682 0x10d45c7c061000a 0x154a5c9cb491723))))) (q (q (q (q (w 0x20c637488310ce2 0x1be25cac4f30df1 0x8c0054b97874e 0xfac1f18b069733) (w 0x2dde5bb85e49737 0x2a5cec0970385 0x18d44e24b9f823e 0x1ec41f74ba18c6e)) (q (w 0x1a845774ba38e5a 0x2e9e35086f4974b 0x20c62be81511061 0x1cd61e987350cb5) (w 0x2ea60a5857d0aa5 0xf7a5d5c80d0fa5 0x2bd25d6c5a90b56 0xb040fb4af589ee))) (q (q (w 0x2bd45564baf8586 0x2ec60f583ce95eb 0x18e25d9c1630015 0x103433246398ff6) (w 0x105c33347fb8822 0xbf434a4bb58cd2 0x117a5dbc6c50d96 0x1cb25dcc43b0872)) (q (w 0x118c22f804d001e 0xf6430f8b6e9777 0x2efe2238432977b 0x162a5e0c0df0015) (w 0x17923d4c7a90fae 0x13421447d78fda 0x2f25e1c46308be 0x11043d54bc58892)))) (q (q (q (w 0x1eae30586550cb6 0x17425e3c72f0ff1 0x2f2637489a7934e 0x2f2e1c083a504a1) (w 0x2f3637c868106f5 0x30a5e7c17306f5 0xc0c1784bd18542 0x6c25e9c38106fa)) (q (w 0x1e641e94bd58f06 0x2f660b7837c97af 0x2f6e2b380e309b1 0x1f6a5eec0eb0bbd) (w 0x26ca5efc2b10692 0x2c1a5f0c38b1682 0xfa42884be3821e 0x2f9e36086e897cb))) (q (q (w 0xf3259bc0e5166d 0x1a445d083490562 0x1a4637586e90d26 0x11f623e86350ca9) (w 0x38c5f4c4330acd 0x2fae58584d90012 0x4fc0a080d301ed 0x257440183ce97db)) (q (w 0x166c2cb83de9007 0x166e3b482428b2f 0x1ece5e187b30eb5 0x1bd239bc73712f9) (w 0x42428b4bef8c7a 0x18941ef4bf18996 0x150429c83de97e7 0x13dc225892c8a83)))))))) (q (q (q (q (q (q (q (w 0x2f6e5ed8560925b 0x26ca5fac38b079d 0xe8437c49b38716 0x1cb43db4bf78d46) (w 0x118c5e180830112 0x19d25e1c3e917e2 0x1bea5fcc833101a 0xec09f4bfb8756)) (q (w 0x130e2618b8897fb 0x2f925c4c4790cd5 0x20de41b8be5898e 0x19b24ddc9bb0dd1) (w 0x10545de4bff8582 0x300e22583de9803 0x1bda602c2ed06f5 0xe3c4184c078c7e))) (q (q (w 0x302604f81c09063 0x302e237840f1691 0x1dd2606c42b17b5 0x2a15ac2b50e46) (w 0x2e941ef4775812a 0x303e1ee8c0c974b 0x2e9e4f88ba707bd 0x2a608c0dd06f5)) (q (w 0x51c5b84c138236 0x7c09e4c158366 0x159a60bc3fd0052 0x5c1f74c198b2e) (w 0x11ca1f7c5130a22 0x1a243744c1b80be 0x206e40d85d0983b 0x1cba60fc3db0b59)))) (q (q (q (w 0x6d2610c2ad0562 0x111456a4c238222 0x309e2238664984b 0x2dba546c49b1519) (w 0x30a61ef84a10c4a 0x150e1ec83dd0a85 0x11dc615c0650381 0x30be0888a36985b)) (q (w 0x11cc411c4471045 0x309c5b74c3195ba 0x208e4118adc9867 0xb7a61ac2ef0701) (w 0x1c942cd47798ef2 0x30de1eb88128b37 0x159261cc5210ba9 0x25cc2ea4c3b89a6))) (q (q (w 0xf7431e8aac92e7 0x30fe22683de987b 0x1be437a844d15d5 0x31061ee864695d7) (w 0x1754365865307a5 0x255c4da893f0f32 0x196a329c97d1066 0x1f8e2498af90fc6)) (q (w 0x1442621c4c70a25 0x103c5b64c45898e 0x278a624c3d9188f 0x26441bd49e38d12) (w 0x313609081be9897 0x313e2a88a250a2d 0x17842ef853b139d 0x314634e86f68a77))))) (q (q (q (q (w 0x1992629c73906d5 0x136262ac3df08a2 0x12645704c5781ca 0x316e2c88ac498b3) (w 0x18f437a86d70cc9 0x317e2c38bc898bb 0xb7a630c11d0385 0x19d433b84c50632)) (q (w 0x1c9c3f787770bca 0x1c218ccba10e5e 0x184c18c44c58892 0xe6c1cc838f0c2a) (w 0x1b9436486c512a2 0x20bc38186890dd2 0x24fc3ef89f70fba 0x99412843198fc2))) (q (q (w 0xe660a88552871f 0xe6e39387670489 0x21e233ac9c10381 0x15cc2ba88cd074e) (w 0x10fc27582fa905f 0x64c0c8822304be 0x64e11e82868323 0x1d5a12fc5871661)) (q (w 0x232a17dc3970b0e 0x18545d0443f8696 0xe7c0fb44eb8c26 0x55c39646138746) (w 0xe4c1e74b3182a6 0xa943934c63868a 0x5643954c658546 0x16841ef4c6782aa)))) (q (q (q (w 0x31ae2ec8c698b4a 0xd0e1c28343079d 0x31b615182a503dd 0xe02637c17d0ad5) (w 0xdf2638c37d0606 0x180414b4c7382e6 0x31de04c829c98eb 0xa7263cc22d0c5d)) (q (w 0xae414d4c7b8cc6 0x31ee3008c7a98fb 0x135a63fc0a708ed 0x86c14f4c8189de) (w 0xc0c37c4c83954a 0x31142638a26990b 0x207627b881c944f 0x321e2b380e30ac1))) (q (q (w 0x702514c1031451 0x13bc2b24c8982ce 0x2bc23a4c8b89ee 0x2bc0518432991b) (w 0x37c5074c8f838a 0x17a434286ba9923 0x295652a8c8c9927 0x2f9264acaf30a89)) (q (w 0x14425b5c4c716d6 0x2eda512c557144a 0x2f342b24c37986e 0x2f362ce8173074e) (w 0xdf406e802115c9 0x2b960df81c106f6 0xdea64bc4a70bbd 0x11145714c9985de)))))) (q (q (q (q (q (w 0x2c62571c47308ea 0x1c6c4be4c9b96f2 0x28414e4c9d8772 0x17fc2088b48993f) (w 0xaa43058b809943 0x328e302821a9703 0x182c36587f10bf5 0x9c437d47f18696)) (q (w 0x8b410d4ca584da 0x32a61078296994f 0x32ae1be80e106f1 0x2c3a656c26d0cd1) (w 0x9cc0384b0f8de6 0x6ca657c19d033e 0x112658c14b0b7a 0x78c43a4045846a))) (q (q (w 0x32ce4f88564846b 0x32d605380ad0015 0x32de0f882b9147d 0xa1a65cc1f9053d) (w 0xcec54e4cbb8ee6 0xec254ec7050e02 0x2a7265ec26d0606 0xcec4f24a9d8712)) (q (w 0x32fe06e800a93cb 0x15ac2b384f11805 0x294e52984749807 0x29da660c26b03ed) (w 0x9345e94cc384b2 0x1c1438089e4998b 0x331e1098a8893cb 0x212a616c0a51859)))) (q (q (q (w 0xaa415389030952 0x11cc2068c029993 0x5ec0e04ccb88ee 0x333e4a88906999b) (w 0x334610281fd14ed 0x1c9a669c2d90cf1 0x29fc33c4cd58ece 0x33663b9828499af)) (q (w 0x2d9266dc2d9063d 0x1a243634b658552 0xa9c1c583d099bb 0x338614488b299bf) (w 0x338e0b4859d0acd 0xe025e5cbcb06f5 0x1e64167876d0326 0x1c143808b6513ca))) (q (q (w 0x13c42b341938552 0x10bc3b6cb5509b2 0x14004812899cb 0x141616c850499cf) (w 0x23fa674c4f109b1 0xfcc55a4ceb8406 0x2dbc2088474956b 0x2e546594ced8942)) (q (w 0xa125cac3db0b2a 0x16840c44cb383f2 0x177a677c5dd0bc2 0x190c37d4c25984a) (w 0x33c622384348c87 0x273a679c43508ed 0x31642ef4cf587e2 0x2a7267bca4d0bba))))) (q (q (q (q (w 0x111421a4a9d85b2 0x33ee33785ec99f3 0xff267ec41107f9 0x1ad46494cff881e) (w 0x340e31286649a03 0x341603f808d107d 0x341444a807b108d 0x341e245865a9a0b)) (q (w 0x230a684c08d0ea5 0x4442894ceb99d6 0x34361cb88809a17 0x21f2687c167037d) (w 0x344646788950292 0x236444f8149110d 0x34562c385d09a27 0x2ae61c58ab90eb1))) (q (q (w 0x70a68bc72b0ed5 0x346e08d8d198152 0xa6c14b805d1731 0x26fa68ec2471733) (w 0x32ac68e4d1f898e 0x3476123837d048e 0x7da690c0a3158d 0x268c1be4d23848e)) (q (w 0xdf46558b989a4b 0x28161dc8a049a4f 0x712694c3b91139 0x1b22695c11702ea) (w 0x3942b5481b9036 0x34be18483789a5b 0x135a698c3a514a1 0x2afc3554d3389e2)))) (q (q (q (w 0x34d60df8d28957f 0x71265bc63f196d 0x2a8c1be4d378152 0xed44634aa3848e) (w 0x34ee1ab81f69a73 0x46c08b88a70381 0xedc6948d35023a 0xc0469748a7876a)) (q (w 0x1aa655f86a89a5f 0x2afe244849311d1 0x34d62b985751119 0x34f669c8213053d) (w 0x235a69fc17911ad 0x34fc0058d4182ea 0x350e50088d29a7f 0x229c1d98d3d1a7d))) (q (q (w 0x35044534d3d9a52 0x28c0058d290766 0x229e6948d3d0152 0x229c69ec3b71165) (w 0x350612388b2914f 0xd4445381f7076e 0xecc46b8d39069e 0x222c2988858914f)) (q (w 0x351e075866a9a8b 0x35260f484931295 0x210445888af116a 0x7da420c8b910ba) (w 0xdf26a5c84f056e 0x161c47e4d4d82fa 0x23aa69acd3510fe 0x296c4894d4f9582))))))) (q (q (q (q (q (q (w 0x354e34489169aa3 0x355642b868910a5 0x355e38287031035 0x16ba6acc53110d5) (w 0x7da6adc5dd026a 0x1a6437b4d5d84ca 0x357e1f488be8d33 0x26723e3c7c71885)) (q (w 0x191a6b0c427084a 0x358e37c86f708a2 0x22726b2c3a106f1 0x5e40e04d67877e) (w 0x35ae50081c09ad3 0x304a6b6c2290539 0x1ad448b4d6f9ad2 0x2454c8a0e9ae3))) (q (q (w 0xf641ed85ae9533 0x291e69a8a469ae7 0x31da6b9cd7315e5 0x26414a4c77841a) (w 0xf7a6bac2bb041a 0xa72256c4ad0966 0x7da6bbc021004e 0x35ee15e8d798572)) (q (w 0x112c4e789f10b59 0x265a2d6c4fd175a 0x97411182f90876 0x195c37386e50caa) (w 0x8bc33346e58e16 0x35f624385d2932f 0x35fe14e805f04a5 0xaa46c0c60b0cad)))) (q (q (q (w 0x31ce1d38c729b07 0x2ef61ed80eb1779 0x1bea6c2c6250cd9 0x199a2d6c6f70b5a) (w 0x1940c1461d8c3a 0x1a8c1d086f69b0f 0x362e07585d89b13 0xf7a6c6c65d0de9)) (q (w 0x5cc2b24d8f896a 0x364e20d86309b23 0xa226cac573112d 0x188c1ef47718ee2) (w 0x365e032818c8c47 0x1bfa6ccc44516d9 0x22ba6cdcbad0756 0x149c4304a45948a))) (q (q (w 0x149c42f4d9d91ba 0x84c0164d9f9196 0x219a6d0c0a90246 0x241a6d1c5210a4e) (w 0x368e6d188710a46 0x21aa6d2c53110b5 0xa5a6d3c9010a46 0x191c37f4da980be)) (q (w 0x1026d5c3dd0b3e 0x10642f04dad8832 0x36a414e4daf87be 0x15c22980709b53) (w 0x36c60cf81a50df6 0x36ce1ec8b191371 0x36d6119822d0539 0x24ba676c3d919d9))))) (q (q (q (q (w 0x295a497c3d9086a 0xa4c1c04db78c4e 0x36e609082eb038a 0x22626ddc0a31475) (w 0x262e4c5883f03da 0x1ca4b2c96512a1 0x164c4cd4dbd80b6 0x1eb4040872c9337)) (q (w 0x370635383de9b7f 0x13123cbc2710f2d 0x26c450244c580b6 0x328e0158ca29363) (w 0x26ca5acc69b16b1 0x16f45a949b38e1e 0x370e2508d0296a7 0x342a60ec7091839))) (q (q (w 0x16e46214d0b8b82 0x371608d8b9c9887 0x2d8a5d4c5bd1751 0x16f44c44b638b86) (w 0x26262dd8be48b7b 0x31225f2c5c117e1 0x1c246314bf1882a 0xd0e1d983429893)) (q (w 0x3272611c5c11845 0x1c5c6be4c638b6e 0x35f63888d82993b 0x20da5d8c71b1761) (w 0xedc66f48378b76 0x2b8e27b8ae299bf 0x2a725b2c3b516c9 0x79417d4a9d83ba)))) (q (q (q (w 0x2a660bb8a9885f7 0x25926c1c1f11b6d 0x1c2458149658e22 0x2d2e1ec8b4a9607) (w 0x2daa4ddc70f1375 0x16e45124b6b8b76 0x313e2dc8c4e944b 0x2ae25f0c3b317c1)) (q (w 0x17045144ab98766 0x1fc638a87f09453 0x25ca420ca4d1081 0x17045b849738e26) (w 0x2e061db8b8096e3 0x20e259ec71b1679 0x1c5458e48398e12 0x2f0e2e18bc2963b))) (q (q (w 0x49e09380070255 0x16f2095c70b08f9 0x16e462243bb8776 0x16f61df8c2288fb) (w 0x337a611c5b51939 0x24b45714c458e1e 0x33160048cc4993b 0x289a5b2c71916c9)) (q (w 0x2bc52a4a278b72 0x2f863878be094ab 0x2e0255cc70f1571 0x1c443d54b818e32) (w 0x337e1c4882c8f57 0x10d26dbc26b0c8d 0x60a6e3c0650aba 0x26ea0c1c005000e)))))) (q (q (q (q (q (w 0x9c0e149bb872e 0x372e2b685649b93 0x94a6e6c2631389 0x54468f4dcf80ce) (w 0x145c14dd18aea 0xac3018ca69707 0x23bc24488568c07 0x20f4244887c9ba7)) (q (w 0x36a413582529bab 0xfa42fd4dd7852e 0x1d40fc829c8bf7 0x376e3f785e69bb3) (w 0x377647783e91225 0x377e0f986b90431 0x378610a820b147d 0x31326bfcd7f052d))) (q (q (w 0x24bc1fe4de382c6 0x1c7a6f3ca551bcb 0x108c5124de980ce 0x249a512c47307c2) (w 0x70a6f5c9130c16 0x2b542f04ded9a42 0x239a56ac4b10bbe 0x4740df4def87d2)) (q (w 0x2f1e5e386189be3 0x26726f9c0ab1569 0x2740e14df587ce 0x331e663800a9bef) (w 0x37e6425848b11c5 0x331e239842f198d 0x248a6fdc0ad1509 0x24626fec90f0c16)))) (q (q (q (w 0x38064858dff8c16 0x4840e24e038cb6 0x381e62188f09c0b 0x114c0394e09920a) (w 0x382e05080be88a7 0x235a706c16b0015 0x8641994e0f8766 0x1bea708c00701b6)) (q (w 0xf0444e4e138c7e 0x18fc3548c069c2b 0x38662c886fa9c2f 0x247270dc2e503ed) (w 0x1e5270ec9210d12 0x1cec45047959332 0x387e0818c429333 0xdea710c60b0d8d))) (q (q (w 0x159a696c17f1a5a 0x1d0408a4e2382e6 0x1acc4cc47418e42 0xafc14d49998d6e) (w 0xe7c17283769c4b 0xc6618c85d09c4f 0x1eb2714c2ed06f1 0x1aa437b4e2b9842)) (q (w 0x1c143818b2c8d53 0x2cb62938c428e07 0x1aaa716c5450bb1 0x31066b186a91882) (w 0xde2713c16f1c4d 0x9c43544e2f85d6 0x12f46e54e319882 0x1c244148c1c9b97))))) (q (q (q (q (w 0x38ce0bf8b989053 0x1b1271ac3e91129 0x1c245d084eb0a4a 0x38de16c832089d7) (w 0x119271cc3a106f5 0x1be271dc97d0f7a 0x91c6554b099612 0x239410188be9c7b)) (q (w 0x39060a4887e9c7f 0x2212721c1b30776 0x56c7204e458292 0x7e411e82969c83) (w 0x392638987369c8f 0x20ea725c5751109 0x78e44281e303be 0x336a726c71312c1))) (q (q (w 0x94c14d4cdb8766 0x21d2727c0050046 0x217a728c15102b6 0x2274729c1110206) (w 0x1ec101874e9cab 0x211446a88930202 0x33643ac4e5790c2 0x232c101891099b3)) (q (w 0x396e254866a9cb3 0x330a72ec1110645 0x397e14482850096 0x6fa4adc3b312b5) (w 0xaa41e84e618042 0xb5e16b83249cc7 0xbf611082fd03dd 0x334a732c7c91c11)))) (q (q (q (w 0xfa44854cd3898e 0x242a734c4631ccf 0xa244638e6b8406 0x39be3ed891a9cdb) (w 0x226a738c5a51631 0x2df2739c86903a2 0xd5469d4b7d867a 0x39de04e8e249ceb)) (q (w 0x22ca73cc3e908c5 0x83414e4e7b954a 0x39fe13086e69cfb 0x2ec2740c57f07ad) (w 0xe4c5b94bb18696 0x349e13a8d2696e7 0x7da741c04b0489 0x15fc3d64e858576))) (q (q (w 0x3a0c1444e878b06 0x14b44f64e83850a 0x3a062c18e8093db 0x822744c225178d) (w 0x3a2e14282870022 0x81a746c2e706f5 0x1afc3734e8f802a 0x1b7c32b4e918cae)) (q (w 0x58c50546df8d8e 0x1c9c3b08e8a9d27 0x3a561d081f69d17 0x70274bc4d5153d) (w 0x24c51d4e99813a 0x14a42968ba09477 0x32ce11e8cb29d37 0x2a2274ecdc50015))))))))) (q (q (q (q (q (q (q (q (w 0x84c14e4e9f815a 0x209c5f3895e9d43 0x27b43978e8712ae 0x255c3ee8c49079e) (w 0x3a960b281329d47 0x1e647514ea78016 0x2cc40d94ea392ae 0x3aae21784729d53)) (q (w 0x18e2756c1570e39 0x314c3ac46398eaa 0x16dc0ec8b8c8eab 0x314e25385e0971b) (w 0x16842564c9b9936 0x2c64757c5e10bba 0xacc6834eb196f2 0x45c0b181ba9d67))) (q (q (w 0x3ad603a829c8377 0x303275bc4991695 0x1c72606c3dd0b1e 0x54c53b4eb9821a) (w 0x1bec5da8bac9d77 0x10643354ebd8c7e 0x3b40964ebf883e 0x3b0e5da89f09d83)) (q (w 0x2c62762c023194d 0x6242ec4ec7889a 0x3b2e2ba83989d93 0x1a5a766c76b0485) (w 0x1d8439344e589ca 0x3b3e12b899e8d2f 0x14d65ee85350bb9 0x2bc0dd8d1b0ce9)))) (q (q (q (w 0x69627d81a48377 0x12b233ac3b3155d 0x2abe2ee85df0a6e 0x1e363cc878d0ce9) (w 0x3b462ef87970dfd 0x1cda769c7111c41 0x186a76ac3b30aea 0x10162fc85fd080a)) (q (w 0x19a4520845107bd 0x3ab60a98eac8c37 0x41c75c4ed78e4e 0x3b662c78ae09d73) (w 0x173a76dc5e70bf1 0x2b844dc4edd8a5a 0x3b8657085e09dbf 0x3b8e2d085a50312))) (q (q (w 0x177c2f085a515c1 0x3b963508a8c8b4b 0x179433b84e50cf5 0x1c9c397875d102a) (w 0x19da773c1fb09cb 0x1fb40f785e50d1a 0x21c040872a9dd3 0x3bb611f82849dd7)) (q (w 0x177a777c69b0df1 0x13dc30d4ef1896e 0x17747638af49de7 0x19aa763c5910bbe) (w 0x273c2ee4ef5894a 0x19ac3208bf29def 0x12bc6c746418cd2 0x117a320c64117e7))))) (q (q (q (q (w 0x1eb421483e50902 0xc2437b43e58f6e 0x2ed42d647b7861a 0x4640054d8f8cd2) (w 0x1b2c27486949df3 0x12d433546958d8e 0xaa45f04efb8c3e 0x3bfe2c985de9dfb)) (q (w 0x186e5ae861b0bc1 0xeea780cb190bb1 0x3bac6364f03811a 0x3c1e31483de9e0b) (w 0x1c5430588351b01 0x3c2657085dc906b 0x3c2e2ef8ed90bc1 0x2232786c4b3139d))) (q (q (w 0x21e2787c8890d12 0x148448c4f11867a 0x1dee3bd82e29e27 0x3c56493857311f5) (w 0x295a78bc07d0b79 0xa9c5484f19848e 0x2f661268bd89e37 0x174c290848911d9)) (q (w 0x5fc0054f1d8ba2 0x3c8619e88c69e3f 0xec2791c3831059 0xec61bd838104ce) (w 0x586392874502c1 0xa72176c2ed122d 0xa744594745815a 0x1dee066877a9e4b)))) (q (q (q (w 0x11c2793c111118d 0x2e644594f2987c2 0x3cae14b88b29733 0x4444f7c9ef0fc9) (w 0xe763ca839c9e5b 0x2a923caca3d1165 0x15cc3744f2f814e 0x3cce1cb887c9e63)) (q (w 0x1c9a79ac9a31165 0x2a8c4594f37866e 0x3cee04688e69e73 0x586041808902c1) (w 0x3cf613a826d0c39 0xa7a320c2c10c81 0x1dac1224f3f815a 0x148442a476b8e56))) (q (q (w 0x30e278ecf1d0ba2 0x30e27a0c88b1baa 0x3d042c389271ba6 0x2d9c4424c399e3a) (w 0x2afe55f884e9e3b 0x3d0644285871235 0x231a7a1c4891099 0x3d1e3a88f458b7a)) (q (w 0x19aa7a4c48911c1 0x3d2e25486270586 0x3d3612382b70535 0x10fe545843f10bd) (w 0x216a7a7c10510d5 0x2122729ce53020a 0xedc42e4f518912 0x40c04681b490bb)))))) (q (q (q (q (q (w 0xaec105829c9ea7 0x3d5e154882c9eab 0x2bf65b3857515f9 0x2d9e3ea85090aa5) (w 0x1bea4b6c96d0cb5 0x3d665d683df0c7a 0x36fa402c2031009 0x13342708437010e)) (q (w 0x25c42a985551962 0x1d644af87d1080e 0x52c2ba8b330e6e 0x25f45b38b86899b) (w 0x152c2894b6792be 0x25f44af8b870f92 0x36fe1d28e128a97 0x384e42a833d1085))) (q (q (w 0x3d6e1e883cf054e 0x2e227aec6290cd5 0x19c5df4b898c12 0x22dc4c488b0977f) (w 0x22927afc8ad1156 0xe5c4904d959b2a 0x6cc44e4f61910e 0x3d961eb8c6c9ec7)) (q (w 0x16062c285810f59 0x1c722c2c5290eb5 0x11642aa8551019e 0x2d9a7b3c08b010a) (w 0x56c5c34b6782b6 0x3dae38d89009ed3 0x39e27b6c3891109 0x1eb23b8c2030ee2)))) (q (q (q (w 0x12042c04f6f96e2 0x26d460a894f0ba2 0x1abc48b4c158ea2 0x3dce153884e9ee3) (w 0x31927bac3a903ed 0xe1c0f74f779d5a 0x3de61eb83450692 0x23027bdc6b91215)) (q (w 0x1d446584f7d8222 0x3e0671c81f69eff 0x1f4421bc4370aa9 0x3e0e2b88b330e6e) (w 0x6827c0ce1b1f01 0x25e47b04f8580da 0x60478f4f87879e 0x125e3df84969f13))) (q (q (w 0x3e123dfc15b1179 0x1040a04f858756 0x3b6e3ae8eda9f17 0x3af25fec35117f9) (w 0xaa45be4ebd8756 0x4245c34f8d8e2a 0x319e0438eeb18ce 0x2f27c7c2f318d9)) (q (w 0x8fc0184f9180d2 0x3d5e38c8f569f27 0x20f27cac2d912b5 0x3b727cbc1e503da) (w 0x130c2a94edd8902 0xaa448a4f998aaa 0x17ee10185fa9f37 0x1c6c19e85210d95))))) (q (q (q (q (w 0x13dc27f81389f3b 0x3c46788888a9f3f 0x3e8645f833d11d9 0x14e629c80f30275) (w 0x25827d1c59d0df5 0x21f27d2c51f0902 0x131c33d4fa783ca 0x31453b4fa985b2)) (q (w 0x79466f4fab8482 0x15bc3d64cdf8e36 0x199c13a8a569f5b 0x246c2b988f49f5f) (w 0xebc139819c9f63 0xebe23e891684e7 0x3ece0ae815f0e55 0x127a2b4c4bd0ad1))) (q (q (w 0x37d428a44c18982 0x183c5db4df58a26 0x1cb42b788130f5a 0x4243f5895f18ce) (w 0x21c0408df5035a 0x27a44ab88190a42 0x6ac21b48139066 0x204c2b8895f0b9e)) (q (w 0x255c59987dd0fa2 0x6a42a944378a42 0x242a409c4c71886 0x32c2633c8e71312) (w 0x20f23c1c5750f06 0x20fa6fac1cd03ae 0x224a11acdf5046a 0x22026fac8cf011a)))) (q (q (q (w 0x73457e4fb58392 0x3ede249896095fb 0x3ee60ec81eb10b5 0x40e29181030a95) (w 0x152e7a9848712a9 0x28a44aac3e91219 0x23b22a5c08d0a96 0x2372514c8630a62)) (q (w 0x20ea7a9c8fb02b6 0x28a424488550a62 0x249a7ddc5d10ba6 0x2bfa7dec8730a62) (w 0x222a7dfc8631a22 0x161c4774fc18b0e 0x15cc6e94fc390fa 0x221a7e2c5d50ba2))) (q (q (w 0x21ca7e3c9210b0e 0x3f044934fc98a46 0x21b40ef88869f83 0x68427f80f483bf) (w 0x193436240f58336 0x686419893f1056 0x152e29181d30a95 0x10ec49f84ed186d)) (q (w 0x20cc3058965091e 0x28da326ce4d12be 0x315a61bcc4313d6 0x16746c8837b172a) (w 0x121c4b04c5782e6 0x237c0ad88fc9f97 0x21240ad88449f9b 0x3f3e0da81b100f6))))))) (q (q (q (q (q (q (w 0x3f464908b031239 0x17442ea84871f85 0x3c3c4a888829f87 0x3f4e7e8891e9e1f) (w 0x258c4288d5512a1 0x255c535496390aa 0x37d40ad88e094d7 0x38540da81b1011a)) (q (w 0x3f5e3058a6a9fab 0x235446c8d491089 0x188452b4d4991ba 0x26d40d085ce9fb3) (w 0x1f2462141a192fa 0x21ec0a588d09fb7 0x1a242b981a09fbb 0x21c4436886f10ca))) (q (q (w 0x3d044af41a190e6 0x3f7e01582189e83 0x24624b6c60b12d9 0x3f1c4af4fe18d66) (w 0x3f0e4ab87dd1f86 0x37527e3c6b30d51 0x21b26e9cdd30b0e 0x124c4434fe38a46)) (q (w 0x5944fd4fe5907a 0x258459a8fe49fcf 0x215c7db89209fcb 0x21627f2cfe51f6f) (w 0x2446664fe98a46 0x30ae0488c2a9fd7 0x3a9c5cec1231739 0x25927f7cde31fdb)))) (q (q (q (w 0x378c0054ff18d12 0x35266a488609fe7 0x2c7fac1771899 0x2e747f5cfeb1fef) (w 0x30420c80429ff3 0x1fc47640438176 0x2940e240bb90aa 0x371e2228dc69ff7)) (q (w 0x394a13bc27708a5 0xecc1b44453862e 0xdae1d9836a86d3 0x39e21b3c3b306cd) (w 0x1c6475945bf8b7e 0x39e62d88eca9ca7 0x25e2759c3b312ad 0x16d44f649798e32))) (q (q (w 0x36063888d8093db 0x3b72525c3b71495 0x167c5764ecb8e26 0x385e0fa8e1695db) (w 0x38426dcc1751b71 0xecc7214e1181c2 0x3b761df8f2c9c87 0x2bf24a4c5c11291)) (q (w 0xedc78d4afd8b62 0x20161de88049e37 0xdb2796c3bd1f19 0x1c4c4a6436d8766) (w 0x16de2db8bd4929b 0x1f8a5eac3b31cd9 0x16e473447e38e2e 0x2df61da8b7c9cd3))))) (q (q (q (q (w 0x97a5c6c71b1719 0x170c684425f8e1a 0x1d561d987548b87 0x1e0a3e3c5b10f8d) (w 0xe9c62b47838b62 0x20c61d9883098af 0x38ea684c3b31a7d 0x16cc61c4d3f8b76)) (q (w 0x16e62dc88128b67 0x3d9a409ccb5198d 0x1c643484c398b76 0x13362d884cc8d23) (w 0x38da2d8c3bf1cb9 0xedc4bc4cb58766 0x27b638989ec92f3 0x2d5a663c5b51d95))) (q (q (w 0x1c3479843bf877e 0x2bb634d8aec96af 0x2df271bc7151e35 0xee45c64b7d8e2a) (w 0x97e0f2825e971b 0x1e0a1e0c3c10b85 0xef43b845c3839a 0x16ee2dd8f988ee3)) (q (w 0x13321f2c5b507c9 0x122423044cd839a 0x1e0e030876c8b6b 0x23a44728d4f12a1) (w 0x258e24989629c77 0x136427883dd17d1 0x38745744be9941e 0x2a72ec86d123e)))) (q (q (q (w 0x6fc62680210f06 0x23da736c17d0382 0x15d441e4ecb9b02 0x383c4af4f1b9092) (w 0x22142ba88f49e63 0x1f8a798cf311ecf 0x30f46e047e38c16 0xcca7c6c9f10df2)) (q (w 0x5444424f9983f2 0x3ffe00487829ffb 0x226a800c52710d5 0x149c41d4e359c6a) (w 0x16442ec500390aa 0x12c425c8ad4a00b 0x40260918792a00f 0x21ea805c1330015))) (q (q (w 0xcca806c8d10afa 0x25f2181c3031bbe 0x13bc2b14ddf9fb6 0x29ac5818dea9fb7) (w 0x16840d285dca01f 0x73e0e7883c834b 0x24144848a471051 0x7246585011920e)) (q (w 0x214c47c888900f6 0x216a0e4ce151142 0x25a45ed4b239646 0x2c642f049698bbe) (w 0x16342c784ad1c2b 0x71c0e75013955e 0x14dc5ee41c79646 0x23ca80ac5dd039f)))))) (q (q (q (q (q (w 0x405e28a8c4307d2 0x311e2f08c4715a9 0x23b480cc48b0b7d 0x2ee42a89110176) (w 0x177a623c4b1188d 0x1a246fe501b8b22 0x253449f86cb1bd6 0x1f8657c84930fc2)) (q (w 0x235442287e311a5 0x23da3f1c3b311b2 0x258440c857312c6 0x2be64ab895f1f6e) (w 0x1f8c7dbc52111a5 0xc3bc501d8766 0x29ac8078dfc8007 0x37f629388688ef3))) (q (q (w 0x403e51f827514b9 0x407e0fb820b1afd 0x226275fcebf0081 0x8d611a884b1f6a) (w 0x36b62f08dad0281 0x24023bcc7791fa5 0x14844844fb58a42 0x35166a288809fa7)) (q (w 0x25ca810c28f08e5 0x1a2430585310926 0x235443088d3108a 0x2e84372502391b6) (w 0x40960a483688dcb 0x409e6f189c1037d 0xf7a814c1430acd 0x40ae2c6858f177a)))) (q (q (q (w 0x3b2e4798ecb11f5 0x2c8c43a81db107d 0x3efc44a41c7838e 0x247c290890283b7) (w 0x3efe7db88dc9647 0x296a816c57511f5 0x7e4544502f8d1a 0x39447208896a063)) (q (w 0xc662c38318a067 0x20cc49f896312c1 0x237c81188d892c7 0x3fc446d502391ba) (w 0x40d646f88d911aa 0x337281bc20b1b51 0x24ec40c886f0c16 0x255c29889371f7a))) (q (q (w 0xd2c5c045318ef2 0x1c7c7e58e3a926f 0x255c40c8067122a 0xedc1a588409277) (w 0x3392420c85d0b8a 0x2be40058abf137a 0x17146d18e4d1fca 0x3f0c6728d34937b)) (q (w 0x2be60bc8ea512be 0x368c0d0854b1b29 0x25471d87830b8a 0x152e2e28da300ba) (w 0x24543c1c3831ead 0x2c9c7e14cdd86fa 0x24ec66e8ce582de 0x257c40c84790a96))))) (q (q (q (q (w 0x2c57c89571c9a 0x368c69e88b3137a 0xd2c3bc454b8b8a 0x152c7dc8e6d0342) (w 0x152e2e28da31a7a 0x223c49dc1751899 0x368c1a581a0937b 0x2cdc54f41a18b8a)) (q (w 0x1de44af856d0342 0x152c2e28da3137a 0x68449d8fb88343 0x3fc443741a18a96) (w 0xd2c436887310d2 0x368c0d088a90ef2 0x28c6b441a18b8a 0x6844dec00b0a97))) (q (q (w 0x36e41994a9f9a52 0x387257cc2eb0242 0x2afc4a68d550fc2 0xcd40e28a19013a) (w 0x2a7c57c812102ea 0x17146d183b9113a 0x26f47dc47e18342 0x21aa4a6cfb91276)) (q (w 0x171429889bd8696 0x6844a687e10a63 0x1f867528ff28343 0x408c44e831910f6) (w 0xee446f88d911b6 0x6842e28da30766 0x7ac43043198a62 0x25341d98530929b)))) (q (q (q (w 0x68635b81a10632 0xc664478179037d 0x47418c8a0d0015 0x2be450a4319911e) (w 0x34a4453811d0a63 0x37b250ac1a10632 0xedc5224a9f823a 0x3fc44524cdd8b8a)) (q (w 0x11ca6b4c89b1142 0x33941be809500ce 0x206423c83831c76 0x39347ab89631f96) (w 0x32cc7174ce592ae 0x1dcc19a83830666 0xaa43ac87791eae 0x2c08c82eb1166))) (q (q (w 0x285445981a119ca 0x33966f8889c9967 0x255c40c8f0f02de 0x226c4cc89649b2b) (w 0x7646ca800b141a 0x28540d08cb303ca 0x2dcc636882c9333 0x32ce4af8e871d02)) (q (w 0x221c44f81671be1 0x183c65981e503b2 0xd241a288190d8a 0x243470e8fd112ae) (w 0x68445989991242 0xe0c1bb4999942a 0x3d341508e1b105a 0x38ec51e8b271e5e)))))))) (q (q (q (q (q (q (q (w 0x3f2c40c84790126 0x9344ab8e4d12c6 0x7dc077813c8127 0x11d41fe840f0826) (w 0xccc050820b1e9a 0x206419a84791c76 0x1de472689631f96 0x2c08c82eb12ae)) (q (w 0x68450a89990126 0x35a45068a9e8127 0x28540d0809303b2 0x1adc29089151332) (w 0x259434583d68127 0x1234247838703de 0x39347ab8913124a 0x47481340ef9dfa))) (q (q (w 0x3bc0ec8d6906ef 0x3be1548cdf1e1e 0xdac44f81431be1 0x32cc11f896383b2) (w 0x160c2bf860f14b6 0x38741c586e90d8a 0xd140778921121a 0x68481a87790692)) (q (w 0x255c41388191166 0x24c45487590e72 0xacc80e40ef8a42 0x4746fb884503da) (w 0xecc46c83b9113a 0x3e428a460f8b8a 0x1a2432886e69333 0x244c487838b17c2)))) (q (q (q (w 0x30841c3882c942b 0x13b41eb87ad03de 0x12342478a1512ca 0x257c4138349068a) (w 0x28564ab87791c9a 0x3c3c6b48de3153d 0x285440c81e503b2 0x3bc307903512ae)) (q (w 0x20b250ac1a10126 0x296c130825b12c6 0x160c2bf86c50dce 0x20644138739068a) (w 0x255c3ac87791052 0xe2c48e8e1d121a 0x269c5ab457f9242 0x28542bf47798ae6))) (q (q (w 0x24c077860f206a 0x1f8a049c5210342 0x24a077c8450566 0x5c460c40938d6e) (w 0x5e45c288ac8343 0x3e45398b2d0a26 0x1c0c04f856d142e 0x121c3e189b51156)) (q (w 0x1b2c4a58819103e 0x21740f5834b1082 0x22c430588b7111e 0x1adc66e8319076e) (w 0xdf41d28f808633 0x183e49d800a8aff 0xee42a5c89d0a96 0xadc6e743198632))))) (q (q (q (q (w 0x1fc40fc829d053e 0x233c6468ad707c2 0x252c04e8479090e 0x2354430834b1a92) (w 0x1c0e1dc889d0766 0x1c0c08e8df701dd 0xee444e88a90b8a 0x3efa077c3b30632)) (q (w 0x21ea381c3b30b8a 0x7946f88a9f02c6 0x227438180ef129a 0xecc18c88a90772) (w 0xee42a588b481df 0xecc07788d9076e 0xc661758bca81df 0x152e2bf824b1f01))) (q (q (w 0x15fe6be86330df9 0x22cc48589bd1701 0x23cc266890e8dfb 0x1bf2266c89b1106) (w 0x59c57246fd9ab2 0x21643f1c3a70e07 0x1bf40f281eb1f72 0x377c44b46fd8126)) (q (w 0xb9462047f19142 0x1e0c1be837b0496 0x24c07786b71166 0x210650f837a903f) (w 0x290c4a88a951af9 0x1e743cf856d127e 0x1e7e1c183d10eae 0x2c1758f2306f5)))) (q (q (q (w 0x3bc40f88b30552 0x1a1c2b6857e903f 0x255c4b2895f1002 0x1e0c455c8b30aff) (w 0x5bc0c086b7099a 0x24c07788b302f2 0x5ac2664783903e 0x1e7c45544cd8016)) (q (w 0xaa435b8a01099a 0xe0c2bf44cd9166 0x1e0c78f84cc8aff 0x14840778093103e) (w 0x76467286fc899b 0x5bc43a46fd899a 0x383443a478382f2 0x76437e87830ebe))) (q (q (w 0x133648a84cd03ca 0x3eb22bfc57f1ead 0xd146e646fd891e 0x35f424687838692) (w 0x1e64400898f12f2 0x14b415489571eae 0x242c2bfc57f0a52 0x1e7e04980ef1166)) (q (w 0x1d5a2bfc57f1165 0x1d5e2b6859d145e 0x22746f881331075 0x1e7c0f681d903d6) (w 0x2d9c37e85d4903f 0x21c040872d0a42 0x3e0c3ee87510776 0x1bf60ad895712fa)))))) (q (q (q (q (q (w 0x2eb47c28f75033d 0x4da01dc03b007a 0x1bf444d48ab81da 0x23cc06288d5189a) (w 0xe0c0cf8a2e8dfb 0x1d5c2b280d91eae 0x2c37e85210552 0x207c26680930afe)) (q (w 0xea2bfc0ef1166 0x21d408c88ab01da 0x2c6268fb91316 0x182c2e28a6b066a) (w 0x1d5e626800a8dfb 0x226c4b685cd0df9 0x7940ec800b189a 0x24c40f82a90afe))) (q (q (w 0x21622bfc0ef1166 0x266237ec165023a 0x121c3e488951e52 0x226c4b6897d08f2) (w 0x207e02e80650dfa 0xaa440f81c31139 0x7ac0ec81e51166 0x15fc02e80ef0f3e)) (q (w 0x202c1b4481f8a42 0x1dcc39c8a790512 0x1d6419a83c7090e 0x7b41548fd712da) (w 0x220a405c07503b2 0x70c405800b02c6 0x227454781e50286 0x7644598521103e)))) (q (q (q (w 0x3bc266857f0f3e 0xaec6a544cd922a 0x1e7e1508da88aff 0x1cbc41682631b01) (w 0xd1427687ad1842 0x20047eb89650692 0x257c246848f12ae 0x3bc48585211c9a)) (q (w 0x7940ec88749017 0x14840ec87f0903f 0x24ee0ec889c9163 0x15924a5c1d91129) (w 0x282449d49638b3a 0x26660ec889a931f 0x21024c7c98f0015 0xec45549a7874e))) (q (q (w 0x3b42908fd7066a 0x46440f85c51316 0x31344cc8c4d1f72 0x13340778093131e) (w 0x7ac42c403b9016 0x2454f816503ca 0x143c09b40939276 0x2740f1850f8276)) (q (w 0x378c19981c30416 0x2c07080db01aa 0x24c2908fd7066a 0x3bc266880b0076) (w 0x7946f1888281df 0xec04980ef0016 0x207a01dc4cd1016 0xec49d40939c1a))))) (q (q (q (q (w 0x20b201dc9151016 0x152c1c1820b0f3e 0x23a077c24d06fa 0x1eb439e8fa50922) (w 0x3c084872d0e4a 0x20b47bc83d2811f 0x255c3cc80b70922 0xee01d8918816f)) (q (w 0x123c27082f51c55 0xf3c4af8f8312b6 0x337c0a88ed51cf2 0x255c3cc83890aea) (w 0x12461d9897d0faa 0x3d7a266c60d0f11 0x171452285d113ea 0xedc290895e8e7b))) (q (q (w 0x1adc7b389fb0e7a 0x14040d1473d9412 0xdec18386ab00b2 0x15b41d386f906fa) (w 0x255c3ee895f1f8a 0x1e7e7f3873c80b3 0x35e202ccd3d00b1 0x28c6dd8e27154a)) (q (w 0x1e7c02c880b849a 0x1cf46f88da31d4a 0x1662e2803b0d6e 0x292a3cfc3e911d5) (w 0x22b4455c3b71682 0x2194424834b1016 0x1cf47528df100b2 0x127a02cc89d0076)))) (q (q (q (w 0x11f4087810907ce 0x1f2448b873d9886 0x26d42e885710ade 0x100424f480b92fa) (w 0x310c23e810f0212 0x39343e4880b121e 0x26d42e885710ade 0x11c447852112fa)) (q (w 0x3bc492480b834e 0x3bc48948ad8772 0x15c4456873d0772 0x11c4af87eb0ade) (w 0x14841dc897d0f92 0x23d402c86b71016 0x3be0338c1a80b3 0x2272405cfb112bd))) (q (q (w 0x1d5e02c83b90eae 0x202a456c28d14b9 0x2ec43a0498f8a42 0x53400b88410706) (w 0x26fc23e814f0296 0x1f1c26387a30f86 0x245c44287e70fba 0x1d5c72583170ba2)) (q (w 0x1d5c4c789a700b2 0x16635b852100b2 0x23d208cc1190665 0x1e7c487405980b2) (w 0x218a0a6cc430a2a 0x262439e88951be2 0x3c0c6f8889a829f 0x53c46a88e510d2))))))) (q (q (q (q (q (q (w 0x11f41f08c3d16da 0x10dc1dd414f808e 0x236c4378df11142 0x1d4458e814f121e) (w 0x15b43e489570f32 0x393423c85710ade 0x20cc49f8fb112fa 0x383c459852112be)) (q (w 0x26720a7c03b00b2 0x145428983ed0802 0xeea1f6cc43121e 0x1cf446d8437811e) (w 0x15bc4be87c90ea2 0x22743a0c95f0ae2 0x23523abc27b008e 0x28443ab889b086e))) (q (q (w 0x15bc2b883ed01f2 0x257c72687510f92 0x148413d804712fa 0x1adc0a780591c1e) (w 0x10de5b483de829f 0x40da3abc2bd03ed 0x2c7408a479f857a 0x5c200875b0e7e)) (q (w 0x45623c8c4308fa 0x1cfe58e8df110dd 0x23aa3e3cf690fe1 0x1fc663388a11e06) (w 0x1cfc08a80c50015 0x45623c8317034e 0x1d423e83bb1141 0x1cfe5b6871f07c2)))) (q (q (q (w 0x10d408a89898fe2 0x235c3a88799187a 0xec4058819029e 0x17442b8856f0ada) (w 0x255c3ee85d508f2 0x22a4459897d0f92 0x45635b852100b2 0x15cc3bc83c31aad)) (q (w 0xecc46d88df0d12 0x1de629083c39016 0x11bc1ec844715b9 0xf84633880b96da) (w 0x214a4d3c47908fa 0xeec03a80b71c4a 0x2c744378df11142 0x15c423c88d7134e))) (q (q (w 0x20643a887c90ade 0x25f44af89610f32 0x1de465b825312ae 0x4542908e0f0076) (w 0x10d202cc059029e 0x126c21b40b7984e 0xd2c574411587ba 0x16635b8058829f)) (q (w 0x1de615e820b052d 0x200a02cc05911e9 0x1db2401c9570f32 0x353442080670012) (w 0xee4736889c934f 0x3a8c6a749bd80b2 0x1b142048cb2937f 0xa8c40c8961137e))))) (q (q (q (q (w 0xf3c1a2882d054a 0x14424dfc9570f32 0xdf41c189bf1bba 0x25f43e4842f00ce) (w 0x159c25e8b370016 0x22cc4af856d0aca 0x2a8c70d8380937f 0x1db403080670f3e)) (q (w 0x82c45649fb8012 0xe0419a82470666 0x245c17580df13c6 0xe0c01d85650016) (w 0x2f22456c059134a 0xe0c456856d1aa6 0x26fc4fd891b134a 0x22b602c803b137a))) (q (q (w 0x246c4dec6891791 0x148445649bf922e 0x27ee736888e915b 0x71450ac0f90a25) (w 0x1cbc1f288e6947b 0x220c0468c1487cb 0x28f41f288e51136 0x151c0238061085e)) (q (w 0x136426f87c90f7a 0xa8c0338c73097a 0x19c1be8383105a 0x2cdc1a283490016) (w 0x10ec2b285671006 0x257c4b0897d0ada 0x16445689fb1166 0x1bcc76143e58a42)))) (q (q (q (w 0xf7c5468f5c93f7 0x159c61e84d30866 0x1e7c00589fb0aca 0x26941d081f7057a) (w 0x16445683e5196e 0x39fc41643e58076 0x10247438b730e5e 0x209c1a283490d8a)) (q (w 0x257c4b08b031032 0x245c707868912ae 0x22b629083e51236 0xc0c3d4818f0759) (w 0x1bd437c84df0c7e 0x15b436d8ab309b2 0x8645978f5c8607 0x3942698333086e))) (q (q (w 0x151c28884010606 0xc0e25e843b08f2 0xc0a51ec3071909 0x200c25e8335142a) (w 0x257c4b0856d0aca 0x22b44be87c900b2 0x14841f288a90076 0x28561f28e0e8607)) (q (w 0x7dc72283a90345 0x1de406c81b3098a 0x94c00580750142 0x2274473842f08ea) (w 0x159c2b283e911ae 0x137c3ad4a4587c2 0x2402384d90e3a 0x1d475487b094f3)))))) (q (q (q (q (q (w 0x10cc22a847507de 0x235444d810914f2 0x144c288801707c2 0x10046478a45097a) (w 0x12f4289851101f2 0x10ec2b28567187a 0x1d443e4856d08f2 0x28544be895f12c2)) (q (w 0xc0c4568521196e 0x1661f280590076 0xc0e20784130279 0xa445208ebf0279) (w 0x21ac18184750142 0xa4619a834b0666 0x19aa02cc6b700b1 0x2a342374303857a))) (q (q (w 0x34d451989be87cb 0x34a23d8c05902de 0x1ec44c7800b02ea 0x23d41e1852100b2) (w 0x34a47a043c38a42 0x34a23d8c17b02e2 0x28b462f48ad9442 0x246c46b88850d12)) (q (w 0x1ec4005816d122e 0x1641e185211f12 0x220c39e88748787 0x23d42b785751112) (w 0x258421d897d0f92 0x5e40b78d2912be 0x1cf602c800b008e 0x245c44285751a3d)))) (q (q (q (w 0x50c39e816b11ea 0x1647c4852100b2 0x1644e08f310e7b 0x236c3f887408f63) (w 0x1c7c633890f1142 0x11c6cb88f507da 0x1d4402c818d00ba 0x258421d897d0f92)) (q (w 0x1cf43d88d2912be 0x3d24424418d8a42 0x235c6e8888487db 0x14840b188f5122e) (w 0x1d0639e8059031a 0x10d43d4898911ad 0x14441ec83ff09c6 0x1f243a883e107fa))) (q (q (w 0x10ec23c8d2912fa 0x1d443f888d68f63 0x1ec4405897d0f92 0x61c0c7895f1166) (w 0x11e41e186db0012 0x1640c6852112c2 0xec39e87411a52 0x10d439f418791ea)) (q (w 0x1cfe40583fd07b2 0x23ac1dd8083011d 0x1f1c39f8c671142 0x1f243a8856f11ae) (w 0x258421d847912fa 0x61c13d88f512be 0x1d0469485210012 0x23e39e803b031a))))) (q (q (q (q (w 0xeb41eb8f8f1059 0x1be4200863f0706 0x2acc26f85110dea 0x5c42b08bdb097a) (w 0x1f242b6800b00ca 0x257c4b0843b12fa 0x19ac63c8dd6830f 0x1be41c1882d0542)) (q (w 0x2c2c1ed84f315ba 0x61c459881317d6 0x25842b68479187a 0x1644ee8d2912be) (w 0x1cf41e1808f0076 0x8b4597866a830f 0x36c0708e110666 0xff20c6c803066a))) (q (q (w 0xa463bc84750522 0x200c14880751ec5 0x2c2c0c68cb704a6 0x15b43a88479187a) (w 0x22b44af897d12c2 0x36c06a80e302ee 0x50c0c3800901c2 0xf0c047803b00b2)) (q (w 0x17438f40598e7a 0x148402c408f80ca 0x7ac42e40598d6e 0x38644781bf023a) (w 0x38e0f681eb1075 0x22c40c3c11d0266 0x6fc49d418d81f2 0x16400580e1031a)))) (q (q (q (w 0x384626893a81c3 0x61c00540e180b2 0x1bf20c3cc4d037e 0x1740e181e503d6) (w 0x21f2148c00b031b 0x220c41e8837013e 0x7940f6887f1112 0x148406d81630386)) (q (w 0x280445480590522 0x5bc04940e181c2 0x38449d4093903e 0x61c49d40e180b2) (w 0x1adc07043c380b2 0x3fd4148818681c3 0x38602c80e11276 0x58c0e1809d1f2d))) (q (q (w 0x24ec0c6800b01b6 0x16607080590786 0xcd47cc40e19232 0x63626584c0830f) (w 0x11d405e8413171d 0xa4625480950e3e 0xb321e1c5c11139 0x402457844c1845e)) (q (w 0x13bc26c44cb8786 0x1bf61098e9e8b83 0x227439ec1d5109d 0x1d060e888628e7f) (w 0x278a3d8c39713c5 0x1f1e45b88bb1462 0x1cd23f8c43d0929 0x1c14380860b0696)))))))))) (q (q (q (q (q (q (q (w 0xeb61d68d629027 0x1db2444cab315dd 0x13623b6c0090302 0x29342b585670b1a) (w 0x9d454d8afa911f 0x191c2c88af503ea 0x2934606859115ea 0x22a60bb8c3a9143)) (q (w 0x2f6a456c17b1405 0xf0a458c3dd088e 0x10bc44748b79fea 0x132c45b800b02f6) (w 0x1ab457886b70786 0x208c20d8c328997 0xcbc1c0488f9816 0x10bc5938566916f))) (q (q (w 0x236e1a589789177 0x223a080c10110d5 0x1ec4489488f9802 0x2b923d8c90f1106) (w 0x78441d490f82fa 0x263e2ef8a4c9313 0x2c2a4dfd0051499 0x218a4e0c3dd09a2)) (q (w 0x79c41e49dd8a4e 0x262442c49e383ba 0x21440f3886c9313 0x215c4dd883c9407) (w 0x10d24ddc7051aaa 0x339c0e24a15800a 0x10d42368b271443 0x2b9c2ef4a3196da)))) (q (q (q (w 0x1ba2522ca4d0d5a 0x1ba64908f611c3a 0x1ca409c2b31025 0x29e605e80c304de) (w 0x26fa3d8cacf0f61 0x164444748a19142 0xf6c5268bdd1352 0x223e57886ad148a)) (q (w 0x32fc36486871925 0xf4c3ce81bf127e 0x2ac04f8acb13c6 0x323421785590aba) (w 0x14642078c0b12d6 0xf0c26587050e02 0x223c5788a4507b6 0x1ab452685930d6a))) (q (q (w 0x1ab4526886b1586 0x263c265843f15e2 0x24645228a4d1342 0x263e564800a8abb) (w 0x24fc30387b10dd1 0x1e6c3ce81f913ee 0x26ec3e383d313aa 0x27c2f689e31596)) (q (w 0x103c4b58c8d00ea 0x1c1438085190836 0x2bc452283db0786 0x15b42f0855d111e) (w 0x1ba63568a4d0b26 0x1d405781931171 0x77446e817d0382 0x247c4458105153a))))) (q (q (q (q (w 0x10fc37488cb1246 0x223c57883c30996 0x1ab452685930aba 0x64e52685df10d6) (w 0x223c57888a10d59 0x26840c9455d8aba 0x64e5268a450aba 0x64a2aece53109d)) (q (w 0x64e3568a4d1e16 0x242c0c984791025 0x2452374c1e71232 0x9346414701894a) (w 0x1ec63578a508e0b 0x1ab42c689c715e1 0x112e0c9844b149a 0x64c526870115e1))) (q (q (w 0x245c28288d68e03 0x1ad43744505867a 0x2934253884f10d6 0x1f1e57887010326) (w 0x158423489850015 0x64c0c488a909a2 0x1f1c52683c3115a 0x1f1e578844b0d5a)) (q (w 0x1f1c2658505118d 0x1ad449245059232 0x1ba40f389e505b2 0x129c42b87010566) (w 0x2bc40c98a4d11be 0x132c28288cd020a 0x2c564850510e6 0x29340c981891152)))) (q (q (q (w 0x1ab41e18af1115a 0x11a40e044cb8896 0xf0c265817d0ace 0x64c578844b0d5a) (w 0x62427c85dc8787 0x126425283c315de 0x64c526844b15e2 0x1ab44e58cf68787)) (q (w 0x2bc40c98a4d0786 0xf0e1208f928327 0x21ea225c9e31311 0x248224cc86103ba) (w 0x10c2265c7110e12 0x3ff447a4431888a 0x1c24385891e8a0b 0x7540e5883c8d5b))) (q (q (w 0x1c064a588e28dd3 0x2274385c1d91201 0x204e0e888668f8f 0x223e47181ed108d) (w 0x2fd2450c1ed109d 0x76444b48ad8766 0x21ac0ee88849173 0x21940ee887e924b)) (q (w 0x225c0e5887e9297 0x26160e5888492d7 0x74442c4989913a 0x26fe0f5886a9377) (w 0x24024e3c19317c1 0x79c42548a19142 0x2f9a071c0e310ce 0x2ccc4af8b8d13ee)))))) (q (q (q (q (q (w 0x1dbc14549d58326 0x23c23b7c1930406 0x7fc19149e39172 0x132c493433f867e) (w 0x26ee0e589ba8997 0x2796470848711ed 0x29164788f031131 0x1782526c60b1ca5)) (q (w 0x7544234a8f8966 0x1c5448c4a95912a 0x26fe4df8900953b 0xa7240fc81f1201) (w 0xafc77d4a9f857e 0x2bc61ec8c1e959f 0x21fa596c1e11091 0xaa41e64b2f83ca))) (q (q (w 0x2d5e72883689683 0x20b25b3c43f07a5 0x3ccc477482d8326 0x2f260e5888c970b) (w 0x132a5edc3b71cc5 0x1c3c48d44cb8d5a 0x213410188428d5b 0x2f9e1748d2297c3)) (q (w 0x312a5fac1f11fb1 0x2f9c1bd4c0197b2 0x26445384be786fa 0x306615e8e7c982b) (w 0x2f665ec8e0d1801 0x2322600c1d516c5 0x20fa60dc90d0406 0x238a60fc87503c2)))) (q (q (q (w 0x7644514c279f4e 0x64c5824c3b920e 0x64c2e98900960b 0x30140318e289897) (w 0x1ede3db81f6980b 0x23b2374c6e9183d 0x64c40d4c1f9a9e 0x6c60c981b09037)) (q (w 0x14420dac1930369 0x64c2ea45118326 0x17460c985d08bab 0x6da0d9c1930365) (w 0x64c2aa41b78326 0x154e0c985528aab 0x174a2a8c1930aa1 0x64c2e745d38326))) (q (q (w 0x14560c985148b9f 0x144a28bc1930a2d 0x64c2ab45138326 0x11860c984608aaf) (w 0x117a231c19308c5 0x64c232445f8326 0x1d4e0c9875288cb 0x24f23a7c1930e9d)) (q (w 0x64c49c493d8326 0x257e0c9895e9273 0x2c82581c1931605 0x64c59c4b218326) (w 0x2cee0c98b3a9673 0x25724abc19312ad 0x64c41c495d8326 0x1d660c987589073))))) (q (q (q (q (w 0x2cca419c1931065 0x64c4be4b338326 0x1c1e0c9870692fb 0xdb25ddc1931775) (w 0x64c5c3436d8326 0x20c60c98830970f 0x1eca5dcc1931771 0x64c75947b38326)) (q (w 0xfbe0c983ee98bf 0x2ae24b0c19312c1 0x64c17d4ab98326 0xe660c9839885f7) (w 0x25ca5fcc19317f1 0x64c59e49738326 0x1cde0c98736967b 0x20aa4b2c19312c9))) (q (q (w 0x64c721482b8326 0x31e60c98e5698cf 0x256a414c1931051 0x64c5be495b8326) (w 0x32160c98e4c96fb 0x3bf2647c1931c91 0x64c66c4c938326 0x20160c988049967)) (q (w 0x97a3b8c1930ee1 0x64c7c1425f8326 0x1d560c9875499b3 0x337a66ec1931f75) (w 0x64c0814cdf8326 0x33960c98f2c8207 0x3e5267bc1931ead 0x64c3264d1f8326)))) (q (q (q (w 0x348e0c98fd68c9b 0x405a6a4c1932021 0x64c2da4d4b8326 0x35360c98fce8b6b) (w 0x29aa68ac1931a29 0x64c7ea4a6b8326 0x2cd60c98b349a9f 0x1624dec1931379)) (q (w 0x64c45540598326 0x5360c9814c9157 0x3f2a01dc1930075 0x64c3294d558326) (w 0x25b60c9896c8ca7 0x12426abc1931ed1 0x64c40144918326 0x3860c980e09007))) (q (q (w 0x2e420c9cf7f12f9 0x12943348b49088e 0x35663e485149723 0x22f26b4cdef1215) (w 0x399c28b4c7998f2 0x36560fc8f249af3 0x145a6cbc9eb0a2d 0x642104db987d2)) (q (w 0x8c10d4421804a 0x36a4058829c9b77 0x1d42df40b18436 0x1d2c3e885529b53) (w 0xa5c762829a8e97 0x39a42df88f29b9b 0x374621185509b9f 0x2f1a6ebc07d0369))))))) (q (q (q (q (w 0x2f1e32d865904c6 0x22ca6efc07b0369 0x14bc3d64ded9bee 0x26dc2ea452b8a56) (w 0x110432c452f87a6 0x12343ee88010ba6 0x11ec2b885d29bdf 0x36606c81a29c1b)) (q (w 0x492708c1490365 0x127a70ec0050012 0x330a271c4e3019e 0x31c02780150442) (w 0x6d40d98289050e 0x330e17c89710ee6 0x18ea656c63f1959 0x330c1e8463b9366))) (q (q (w 0xf324d9c7a307a6 0x1cac0f78337070a 0x7ec100823f0482 0x1e8c3b98289050e) (w 0x290409c4e25876a 0x25f44da85ce9c4f 0x1d62714c7130a42 0x38be0db8e2b92e2)) (q (w 0x4e263ec0a318f9 0x1a420cbc5dd032e 0x1d644ab87a3104e 0x1a4638783b30716) (w 0x94271dc0951f21 0x25c40da4e4384d2 0xedc67b4e498f96 0x17543dc846299ef)))) (q (q (w 0xe5c5ed47b9890e 0x7dc70d8d649c9b 0x294e52984769acb 0xe02648c17f1921) (w 0x32f414a4e53864e 0x2a8c55281f6997b 0x84c50b4aa3849a 0x2a963448ae8942f)) (q (w 0x3b72574c4c71609 0x1f2423e4e5785b2 0x399e23c845e9cc7 0x2452736c4c70aad) (w 0xe798e32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(23,5679292589441038684265956960772106),(24,17833685210871661313736710),(29,74962256289190918019350625),(33,53198934853679317580349574),(34,900821640501395593),(44,74961887142613322904313953),(71,1035941724151701638),(73,6899793937529641377825),(88,4665464295148688608783003817214086),(91,8892375598502281568394),(93,827018908129880225243970019375),(107,116560246309013),(108,66498705451566761984024716),(112,9150620989088540393569),(113,123155504037921),(116,136355885326525),(117,132506252378321),(119,114363102224523),(122,56826155056903920744022156),(128,83566574952471),(129,38689205305880086342524953),(138,76473708761179823164465352),(140,6789226075724599992467),(147,100066162573463),(149,13577366650333038239821),(153,87421510361227),(154,15101264077),(166,103372086837123639960862742),(167,1693423836756607001),(176,222853085496267777941774155791),(193,837756402579759239),(195,824256598410469415),(196,123709286916303),(198,4243124977508542398470),(200,386576056749472643801173466243810168381466),(201,38688983814330319892619278),(203,68010047157495888950247560),(204,121508719665298),(208,986399382491603083),(210,1013427026764472460),(216,10551816850933027127318),(217,10551816850933027127310),(218,10551816850933027094542),(219,10551816850382935736334),(221,932341340804718745),(227,711654513233231905),(228,708174850526816272957429399599),(231,1085491220020142233),(237,5801279234161443803774831137636384),(239,8855139800492855271457),(241,702645114417979425),(247,222104838832168),(282,1008893188419747873),(303,4612122915973915672605),(313,623988277693617491513252724884),(315,130302598029450),(328,72846267066380161024876678),(346,33851841631294956146851856),(356,131953275027600),(357,1085491219147604166),(363,93694038682141518159069203),(368,34456378341592113233592338),(374,102816619585650),(381,4612122915973915607069),(382,1819518574713471015),(385,1085495067505189033),(392,134702725243050),(396,76471457997163262328856714),(415,93696215596104448922165270),(417,11806492700365566509081),(435,1414163272303001642),(436,1414163272303001626),(437,1414163272302936090),(438,576493191252230170),(443,824246153520554118),(455,97318457401482),(460,12765561280206010277917),(461,2140056523923073073162),(462,37478951172067865624117276),(470,76473561182699442792661148),(471,1540364119575298118),(472,9298001285247925452954),(477,10551947470165694996494),(479,1396146674501828639),(480,4722722293080878473238),(481,17833685210873310782750726),(491,222656742391880),(498,1085484072322023622),(502,8043708236831950323793),(503,103375185313602399072010312),(514,891425031574052344718489354278),(528,8560262142083443318919),(536,121510666289355),(539,76473708761179823500034248),(543,136351656902713),(549,85772108693537),(553,86871619592215),(559,1504246261309063238),(560,1504246261309063182),(561,1504246261309030414),(562,1504245711217672206),(574,1540294300586934342),(584,38689795628727987542949917),(586,29017319088589939268976656),(587,33853022367048455967801360),(588,837755302798901281),(591,3099395317538511470598),(598,123709286916241),(600,136354543018136),(608,1080965627274166416),(609,34759974995184208725999622),(610,111611974123661),(613,138555110064257),(614,2434168958625181997713866424156184),(625,28110587807869520008265734),(626,7504798598752878630140239046606888),(629,7626495532557135621407211329585192),(642,119857236893723),(645,7637794320262058107023),(647,55616786497414924738887814),(648,188022394601542),(649,188022394601494),(650,188022394503190),(651,188021991850006),(661,1837521980254421017),(663,316941969755170284163352100896),(664,56524071293057988780277894),(666,136905372737756),(668,9187437916593593720982),(669,139104932864208),(672,136903761952921),(673,136354476007629),(677,9334894775043940892811),(680,1558296054712647754),(681,1558296054712647706),(682,1558296054712582170),(683,1558295504352788506),(686,1657403835293696079),(692,990912328102002771),(703,810745251450986512),(704,1837521980522823709),(706,14315218390085811142728),(708,29017651170518961222123548),(715,121510733349021),(717,1697298636805591089158),(722,136904298856605),(726,1139540462124204220),(728,1396146674501730335),(729,7140032177226189398194074076061728),(730,12322861933837510909966),(731,2596388617443280787467614304813078),(732,856757874586225719177231212575),(733,856689267197407851383156326406),(734,1288059732145463310),(735,1504258905759932430),(736,133055471313042),(737,316941969865850748603931533326),(743,12987084341976316444752),(744,12987084341976316444704),(745,12987084341976316379168),(746,12987084341976047943712),(757,1859767),(765,13208337187767436369967),(769,128106460790951),(775,842273746303664262),(777,103916399558813),(781,1085491220087177392),(782,1121528814205984944),(785,1121524415823773900),(796,4132561606655254822952),(797,901317066687058524539715944480),(800,1121528812594897041),(801,1139531665762648237),(806,21270163250965454835942610632910028832),(809,316949224232501751111597096992),(826,11585073225236054728730),(840,4612231016110881308731),(842,7627107077052457967525339045756980),(843,162181455118376),(844,1139547611231781052),(852,9335169527061367193780),(854,2064513),(879,62481180045575623294736281731837919280),(882,4237642504136466491769222900821201007961079848),(884,86871888756769),(894,7637789816663504404615),(896,1008919576832491553),(897,103366643671197),(898,69520134529876093897367686),(899,28455206974),(901,15032655903),(910,213856219643910),(911,1035941727305842822),(912,216055242899462),(913,216057524879400),(914,218254266155014),(915,213308745809960),(916,34456525915544702910005266),(917,222652312666118),(918,224851335921670),(919,224853617901608),(920,16643465271),(921,3449143),(922,316946806048744553038756577312),(923,4722803382616404246560),(924,3547451),(925,9298275992726473170974),(926,9663946783),(927,10604380193),(928,927825091356794911),(929,3547417),(930,932341891634348167),(931,3514653),(932,3383583),(933,1292583676697788442),(935,14508844000472858901004302),(936,3514655),(937,4722645723640808783886),(938,576493741612023834),(939,1085466478122492076),(940,28992077886),(941,213310893555784),(942,3187043),(943,842260551895695494),(944,3186983),(947,3186987),(949,2140020494574620327942),(950,1089991519904424075),(951,38689426536200734379425806),(952,31132791689943105130586126),(953,3547439),(954,932325396946477190),(955,3186995),(956,1085468127255675049),(957,34456525915544701768908806),(958,3350835),(959,2892087),(961,36574027811894756190429241),(963,3547447),(964,36269877760486248263516184),(965,3350841),(966,11843327642267988451354),(967,3416379),(969,113810125013127),(970,932347939015188526),(971,15906513073),(975,1085468127255666827),(977,3547457),(978,3187015),(979,87421577486478),(980,37480131907821365445066780),(981,7464233779847732961745848897241160),(982,224306009833544),(983,3285347),(984,9187325328253854843050),(985,826971150172988688578250342470),(986,3318091),(987,1139540460513362088),(988,316946805790526174150630047758),(989,3481935),(990,3514703),(991,6863008500583537827867),(993,3383639),(995,15033679905),(996,3514711),(999,3383643),(1000,3416411),(1002,3514715),(1003,27112816739),(1005,1441220604195176496),(1008,824246153520488582),(1009,139100771573917),(1010,1288059732145463322),(1012,911191878703055561616668893287),(1013,4612122917624927993888),(1016,32946770737707701399781392),(1017,3449191),(1018,3481959),(1021,132506990485703),(1023,576509135513116703),(1025,626464155521392690510795571232),(1026,4722830383871055749134),(1027,716157013214765195),(1028,828762947891413043),(1029,74962293182698311858643142),(1030,3449203),(1033,1008889885857423391),(1035,222659225526348),(1037,316949224343182217754622492704),(1038,1013431426891849928),(1039,123155906789409),(1041,76171477306276165937881288),(1042,76171477306276165937889480),(1044,4612231017210392854588),(1045,4722929496601989447742),(1046,576494841190809632),(1047,57128644878783260614418486),(1048,7708172398800220013494626989596701),(1049,28186771518),(1050,931042135182645058132356423741),(1051,38689869442725882091921470),(1052,37783396497502685851615294),(1056,6936818045460759527558),(1070,95667712679960),(1092,76473487395741841732763794),(1095,1008919575892967457),(1104,15033565217),(1107,12416393279),(1108,990912328840241299),(1109,576491541783379985),(1110,11806492736649853075488),(1112,1090001416717295821),(1115,842273747041992855),(1116,981871586695659553),(1117,990912328505090187),(1133,11806461204854586212377),(1159,120409141239967),(1170,10470228001),(1172,95667176218673),(1173,12322934004627232383050),(1174,14832836817),(1175,981898531710288010),(1176,96718788214908819870056477),(1177,2629919),(1178,9150621011627119288416),(1179,36574175471422334178689049),(1180,562984041503260701),(1181,10603995169),(1182,38687692479194765440761870),(1183,3449209),(1184,3088705),(1185,316949224343213726457192120352),(1186,8264979067335235330075),(1187,12215238719),(1188,3246942239185514520602),(1189,981870490875019297),(1190,837753100084658209),(1191,1585320401054597151),(1192,13872496542763753201752),(1193,8486484160886587252763),(1194,1080990361922953287),(1195,27717009470),(1196,824246153117778054),(1197,576493741612089370),(1198,4722911482202137542712),(1199,4722803382616941117472),(1200,4722803380417380991008),(1201,1139531116342124698),(1202,4464634545523806371902),(1203,1117024664621293736),(1204,8929237562552559018196),(1205,981871590655082529),(1206,38690090848697359413002288),(1207,116562259992721),(1208,3547423),(1209,36574286156395326617550880),(1210,4575283464424284061736),(1211,91277699689437103546294314),(1212,1441214006924009504),(1213,8855419025868775497821),(1214,28723642430),(1215,1116978477548412987),(1216,1080949679992578107),(1217,114363101986887),(1218,10469253151),(1219,12483739711),(1220,10604478497),(1221,123155906691105),(1222,911162559004888571988586995760),(1223,932332544308953226),(1224,1094477525801844870),(1225,1013423728900579470),(1226,1396182408629731366),(1227,1085497268139139241),(1228,1035914782559707169),(1229,123709756252314),(1230,3357681261970483920902),(1231,1918668573440794230794),(1232,123709018415257),(1233,842269349062525062),(1234,6936818045462168944774),(1235,599229174639565999459586490502),(1236,132506252411087),(1237,1139513522008596634),(1238,113811198828698),(1239,6752269523437428572296),(1240,100065155334207),(1241,1072094761934979449959001350158),(1242,3514721),(1243,2892097),(1244,132506252411081),(1245,85772107784223),(1246,2596457950851484390713205973286944),(1247,15033630753),(1248,1094495670428672206),(1249,87421711769734),(1250,3099395317540793450536),(1251,68723436552224),(1252,139103322177743),(1253,1013431426891784399),(1254,139103322103961),(1255,139103322218696),(1256,1139531116141191322),(1257,3481903),(1258,2596457950850820285392059738882079),(1259,932332543839166598),(1260,1013429227197423769),(1261,123709823770777),(1262,927825094242934862),(1263,120407194820742),(1264,3383607),(1265,1008926173902356513),(1266,8855419053355559501905),(1267,9335065931624279081170),(1268,3449175),(1269,2810143),(1270,12987052816778052313120),(1271,153521491862228804579623125014),(1272,139103053766856),(1273,1117015865104736310),(1274,2892119),(1275,3416445),(1276,1117015865104793657),(1277,9335137990317962666160),(1278,113812004135051),(1279,932341891634380959),(1280,102815008776326),(1281,1080947483117223969),(1282,12215107647),(1283,990912325216264334),(1284,96217939001483),(1285,87421510426771),(1286,102815008759955),(1287,986403780940742794),(1288,788217356300238987),(1289,842269348257251467),(1290,119860459298951),(1291,56524034363536646295699598),(1292,932341340804694166),(1293,842272648134213766),(1294,94018647244934),(1295,842273747645841542),(1296,6715330999843625746571),(1297,1139543211977187537),(1298,515045625596326953935000191002),(1299,4243165518152600174618),(1300,9150512885652569923662),(1301,1040432130981970062),(1302,138548934582331),(1303,1035930179346415677),(1304,539804728908916653025486168216),(1305,16912711741),(1306,13208413754460270542886),(1307,10551947470165694996502),(1308,8265123215508995563547),(1309,842269899086766219),(1310,139102986346675),(1311,9150670557827942449320),(1312,132505715417264),(1313,3481969),(1314,5801323809674264364125649811922976),(1315,1135030266030686301),(1316,1040445877024571527),(1317,11806492698715896414225),(1318,13577348635934461648913),(1319,8892393620597305336007),(1320,8929070911221921120426),(1321,981898531508961418),(1322,8043712770123626700938),(1323,1135039612819210412),(1324,9298244482376448442537),(1325,36573880323514957748928556),(1326,76171477306276163790143656),(1327,136351858475181),(1328,94018915745931),(1329,846779546565034131),(1330,833263249520951440),(1331,8486484158686758821927),(1332,3039543),(1333,4722911475605067776056),(1334,102816753819802),(1335,6899915548466227757198),(1336,842270998531358858),(1337,100615985488010),(1338,1094477526070542490),(1339,1918659564040838266886),(1340,62871669594184056575180936),(1341,6899798441129872670736),(1342,120407194837134),(1343,3416435),(1344,113810124955694),(1345,13687763356659401244694),(1346,936862532081139847),(1347,13651153631026661179442),(1348,837765749099577482),(1349,136349642858551),(1350,132505379938511),(1351,123709555286161),(1352,96718788480622847085379616),(1353,113643749955255696299327544),(1354,927828394321231905),(1355,1139531116342493384),(1356,120410348970131),(1357,1117027414004408500),(1358,2031745),(1359,1085463728604979342),(1360,130303873360014),(1361,6899893027717902352523),(1362,113643749973274493660364825),(1363,8486322025257252348046),(1364,788221204657979531),(1365,837765749099683982),(1366,9335169527061367455956),(1367,123709823328401),(1368,96768432914478),(1369,134706416476306),(1370,1085481323139809415),(1371,819738705199775887),(1372,68723436568618),(1373,1085497268072218825),(1374,986391134678106271),(1375,1080977169931051089),(1376,9298086821201158496334),(1377,123709756735695),(1378,1085491220020134095),(1379,788217355763310730),(1380,113810125037703),(1381,131953073455153),(1382,131951059410991),(1383,1085494517279613073),(1384,8080624275417260540046),(1385,94018915647627),(1386,1117016416606290072),(1387,936862535503962271),(1388,113263322407050),(1389,114912791191690),(1390,9150670557827942711496),(1391,134704738697416),(1392,136904298930380),(1393,995414828620832910),(1394,103366643671194),(1395,123709890977992),(1396,4722884447410435112986),(1397,1139544862251253969),(1398,9335147007962980720844),(1399,1139544862251253964),(1400,1008927827197239452),(1401,15101296841),(1402,9335169527061367455961),(1403,8486186851289478258712),(1404,6899911046515867771027),(1405,1139544861244612796),(1406,38689205305894381537189917),(1407,10551816850933027127321),(1408,123709823754385),(1409,4612231017210124419128),(1410,4722780864068645797914),(1411,27506161805062804009533446),(1412,139104597278893),(1413,990912328639299788),(1414,11806479191216153165853),(1415,130306960498860),(1416,986391685037965471),(1417,1121528813870252208),(1418,38689205292379185615208470),(1419,12765709902292852490266),(1420,123709622419609),(1421,132505110650929),(1422,7626978365443625745080110457028633),(1423,1135039612819579088),(1424,10551803340134145040406),(1425,1117024664016519257),(1426,95669055742107),(1427,114363102093451),(1428,900821639964467334),(1429,102815746965565),(1430,981863889644036125),(1431,981870487184031777),(1432,1842004685268148230),(1433,27918336062),(1434,38690238350584107506073629),(1435,116011027513491),(1436,4722645736836559159318),(1437,4722911452513108901913),(1438,436899747295903769),(1439,114363102478471),(1440,96718788444594050402025519),(1441,7637861861061993545863),(1442,1085491219147604103),(1443,15975159621249294188566),(1444,1035942277397692616),(1445,1035948324778795213),(1446,130307229155533),(1447,13208413754460270772294),(1448,936862535235461255),(1449,12765561280205473407007),(1450,986403780672577675),(1451,94906506713487256108621874),(1452,1139544312226996437),(1453,224852208443402),(1454,15101239504),(1455,98416962257043),(1456,1139544861982859464),(1457,86441110967250403264249873),(1458,11806425144171730042905),(1459,792356585258758943290813710368),(1460,76473708761179823231574216),(1461,34760417753075722844979226),(1462,981899081869263046),(1463,1135039612819472588),(1464,123623216872446766140735498),(1465,224858516987944),(1466,109412078436487),(1467,459421589025406982),(1468,123708816728209),(1469,95669055742095),(1470,66524144861216),(1471,601701730873113600380110192774),(1472,36574175471422334782791712),(1473,981886983818403975),(1474,1135020366264647741),(1475,4722645723640808816662),(1476,132502963167313),(1477,15975456862673662574624),(1478,53330340937759),(1479,8486439136441965019275),(1480,72846267147485090988753072),(1481,8486484172988263006408),(1482,1139531116543705242),(1483,1139544860908806301),(1484,792727003308638254),(1485,3357685767219580559378),(1486,100615985438855),(1487,824242854582960266),(1488,37783101318056363772248104),(1489,30830486416546749686562822),(1490,9335174029560409325768),(1491,9335174027361318961352),(1492,12765709898993713274909),(1493,3039579),(1494,139103053611165),(1495,132503232192657),(1496,11806461196059500052505),(1497,716158662817693830),(1498,132506990485680),(1499,7627107077052457967525339046019156),(1500,1504253408134668358),(1501,123624987840968476690931730),(1502,1135039612752502985),(1503,130305953980587),(1504,116008611299462),(1505,6937411063155531667581317725913119),(1506,7674768884196946591880),(1507,500916914189722934589693033385873897816104),(1508,1134992876326101023),(1509,9334894772295564476554),(1510,1139544311085883549),(1511,986391685037965469),(1512,936828446616649777),(1513,8929066404872709161106),(1514,91282385702865980080119822),(1515,15200693611577592905760),(1516,8965964399368870273158),(1517,11806492730052850343968),(1518,132506252443860),(1519,11806479223655571611689),(1520,8486322008206566809616),(1521,225330477507074490446970544146),(1522,1540294299177181203),(1523,8965964399368870363290),(1524,8929210533253850742922),(1525,8929215044004196499660),(1526,65289816507438526236926088),(1527,1139544862318362829),(1528,119861331747017),(1529,132505379938449),(1530,1135039612752101545),(1531,1139547609687875765),(1532,4722888963654916128830),(1533,1139540462862180509),(1534,7969817691493336531089),(1535,8892393620597372199057),(1536,10551893428619366842385),(1537,986403230916870298),(1538,1094478076094898315),(1539,1139544862318100653),(1540,113810125045905),(1541,1035947225267167434),(1542,1089994819580321997),(1543,1089992070801252557),(1544,846779544618852499),(1545,716156463526068362),(1546,8965959888621007880326),(1547,69521204522110359302250644),(1548,1085463728806281351),(1549,8855473083357954695207),(1550,14020088512500852293692),(1551,9298276038911934242894),(1552,224857711607857),(1553,12987016787981905813536),(1554,1013429227130282184),(1555,1008919576698273825),(1556,9298280541962209190092),(1557,111611101716619),(1558,113812742332555),(1559,10551947470167238508575),(1560,623996742093014351363391946894),(1561,1135039612819472587),(1562,1094477525197996179),(1563,34759975017691208860557334),(1564,963221926042033300959301853199),(1565,1117015863494377505),(1566,9335169527061703000269),(1567,130306356682952),(1568,76473708765688919074701484),(1569,1540294300586934294),(1570,11806479189566281744401),(1571,9150598490336823730328),(1572,11806479223652149010464),(1573,12987516704582974177312),(1574,100615985512595),(1575,3394610782213591580694),(1576,1139544312226742453),(1577,123709555335313),(1578,8892375600151817486536),(1579,1139543761330069661),(1580,1121520016837714127),(1581,9335137992516986142927),(1582,76473745654662473696542925),(1583,27717009467),(1584,100615985504398),(1585,28723388447),(1586,213308745850927),(1587,86446239585456102966550542),(1588,123709890822301),(1589,1013428677374443677),(1590,222104838873135),(1591,986403780672577695),(1592,102816485294234),(1593,1139531114798727325),(1594,1049465718582927530),(1595,792729753027223687),(1596,38219077857660543034895253730585075744),(1597,8892380109248801398926),(1598,8892118868581959327883),(1599,932356186829086859),(1600,119861331779730),(1601,8486322025257252274310),(1602,4464548963385447268384),(1603,120960977551507),(1604,102815008792718),(1605,120411087610010),(1606,936862535235526815),(1607,4464548965584470523936),(1608,8080601748622493769866),(1609,563012079788089376),(1610,9150598491436939378840),(1611,123709823770769),(1612,1094478076094660755),(1613,1013423726149181585),(1614,121510599188622),(1615,932341891634348177),(1616,1049453076279804103),(1617,109413622153383),(1618,139102986313901),(1619,1049465169229701254),(1620,1040428282691272873),(1621,103366643761299),(1622,1139543210836074669),(1623,66498447057536491931697290),(1624,86441553689108172293513230),(1625,4722645732437975711782),(1626,11437499272096421175318),(1627,9335169526511208620205),(1628,96218677100583),(1629,15975159617400802197518),(1630,623978908149531051570102501518),(1631,98416425255046),(1632,130304208887976),(1633,8782436881384266574869367886176270),(1634,8929066404873044705419),(1635,12987052816778924777545),(1636,8265082711149895884847),(1637,986402131404865678),(1638,120407194714251),(1639,931005871208085898440947269720),(1640,31131758528153741401669642),(1641,13651113095329869160503),(1642,164380478373928),(1643,1878064824006098994),(1644,38689205305888334693007386),(1645,11437499272096421175334),(1646,7140022261010161706786314215194656),(1647,436883252675215389),(1648,11142617080943813640206),(1649,1139531115805270173),(1650,544997681010171936),(1651,100065759912075),(1652,133055739748498),(1653,8486511180284925698087),(1654,1135039611141693582),(1655,123709555335325),(1656,130306759286922),(1657,8043712773423704948874),(1658,9335092956520846581959),(1659,62126433886240),(1660,121510666264714),(1661,1859699),(1662,128108541304966),(1663,126458401448070),(1664,9150684072473773129906),(1665,1121528814205796553),(1666,927828394320977935),(1667,111225898279992691517685777),(1668,87421577379903),(1669,1540279456575709215),(1670,1008892086827352125),(1671,102815008792726),(1672,7600896314770914394139),(1673,8855274911783164182555),(1674,106390195055573522660458525),(1675,164378196393990),(1676,96217938968711),(1677,96217938993287),(1678,846779546095444141),(1679,4722884429816101527578),(1680,96217938935951),(1681,38690090848697359949873208),(1682,6936818041062713081990),(1683,8744598960837414461610),(1684,1294399),(1685,842260551761551502),(1686,986399381686542483),(1687,102816753819818),(1688,76473487157030168680571050),(1689,121510666330258),(1690,1135026963334570077),(1691,788217356300238983),(1692,1491007),(1693,1121498024121827481),(1694,1425471),(1695,38688983890914605919617038),(1696,102815948431406),(1697,8264857502583775559738),(1698,9150593952648576835612),(1699,1085495068646342832),(1700,5111781311527983705351631355232316),(1701,103371644061172647422713878),(1702,5801308944721869720671272428625942),(1703,5801308950768048777592174132060182),(1704,5111736710019457214804648511569964),(1705,133049296560245),(1706,38689795628726339617931296),(1707,38688983814345163366719510),(1708,235851150311446),(1709,9298172442927037055132),(1710,98967926169768),(1711,927841585709244470),(1712,3357681263619953197062),(1713,1139544862250991788),(1714,9334894775044209459368),(1715,10603716663),(1716,15436726343),(1717,102815008669830),(1718,833262699832221838),(1719,6899798440030898372750),(1720,1892466),(1721,1135030815786868892),(1722,788223404620783751),(1723,96768768532615),(1724,1540357521901477910),(1725,132503232192687),(1726,13577348635934797389871),(1727,837766299459616934),(1728,13577348635934797389872),(1729,1135044011469701289),(1730,9187564045973885362352),(1731,7490215850328657715346),(1732,1139547610761617589),(1733,1085491220020134100),(1734,9335151512112900833489),(1735,1139543212715114672),(1736,990912328639144093),(1737,1117024664621359272),(1738,96766553079847),(1739,157785422086166),(1740,8154442779661491069126),(1741,9335151509361906786461),(1742,1116994972370542650),(1743,1116992773347287094),(1744,7305734908138730094727),(1745,136354475475033),(1746,5829855740962542395422),(1747,15033630809),(1748,1504280897536000079),(1749,76473561182720885484126380),(1750,557138306461838821665126088838),(1751,1013428677642911881),(1752,76472675504789025985822864),(1753,132506252288153),(1754,128104850071694),(1755,131957301805227),(1756,1540287702913114134),(1757,1035927981128999055),(1758,918845935957803149),(1759,1139543211641364653),(1760,1139545409590984885),(1761,1121528814205788361),(1762,87421443252359),(1763,14832722075),(1764,91819892392071),(1765,120406858768467),(1766,8597218666330316988586),(1767,12323460989004412477454),(1768,1558357077675171922),(1769,76169927396920719559073873),(1770,7600761199081552486428),(1771,86441110967250403264217105),(1772,96768767614991),(1773,27381350499),(1774,1135033563760001095),(1775,86440483710397902728904721),(1776,74962293209700666021634215),(1777,100615985537171),(1778,69521278340611848713355398),(1779,569518312166184187614867832966),(1780,8486434613047034208390),(1781,9298276032309361516649),(1782,87421241925678),(1783,124524082295749764014538784),(1784,100615985512601),(1785,1085481323139948679),(1786,7600896314764337471503),(1787,96217938968721),(1788,8265069165717538734161),(1789,936862533691826311),(1790,1035911485299933273),(1791,136347026006119),(1792,136354877808745),(1793,111230326025504734633918512),(1794,824246153319178382),(1795,103371422700243763445039126),(1796,103372086810108639601950742),(1797,62871780364736984255660168),(1798,106390194929469433955590176),(1799,1523775),(1800,86440483764441098257408014),(1801,1116992772810154000),(1802,123709018439833),(1803,9335169527061702738093),(1804,1139540463198101692),(1805,842273747646120104),(1806,86871620378763),(1807,12618090910408165810201),(1808,113643749955257346237980728),(1809,990912328102273181),(1810,1072094761824330511264897974286),(1811,72845197015616696140071048),(1812,544988887400448062),(1813,19261292606),(1814,74961702841848658344345752),(1815,4722645723090717425678),(1816,76473708765688919074701489),(1817,8080516174183870578843),(1818,1035941174596657182),(1819,11806461172968749006865),(1820,1139513522210095258),(1821,7674777866107433869448),(1822,846779546028318867),(1823,8486430115490425069607),(1824,981870484633411611),(1825,95668988387466),(1826,85765866643483),(1827,96768767647783),(1828,12654745675335915978766),(1829,85768417288283),(1830,96718788498665282604367901),(1831,6862981525173181931655),(1832,711654509138894875),(1833,842274847426166938),(1834,100066162573335),(1835,34758794281953104350142490),(1836,9150620988537844391975),(1837,1085495067438088337),(1838,7626810007715158032248881940398136),(1839,50179614501320403205255507223513284614),(1840,87421510344839),(1841,1932107468168167494),(1842,129666223386726824151810070),(1843,1504317179809054790),(1844,12323460919185424113678),(1845,126447528566823),(1846,1558308699096301594),(1847,1441290423183540272),(1848,1013431426757140633),(1849,1035914785915191329),(1850,136901614207129),(1851,1085463728873529489),(1852,1966209),(1853,93469830922286),(1854,792729753027199111),(1857,747805850989588476222392074278),(1858,810745251451207825),(1859,1837537373954220104),(1860,36271648864101102483046444),(1861,50180425800181033961131493015947657256),(1862,846779546430816403),(1863,10847144907794660253719),(1864,63145794043468081231188187460934246448),(1865,87421711753363),(1866,1139514622124327080),(1867,1094495670428459155),(1868,96217939001489),(1869,309521583996843517607345029160),(1870,716156463190515850),(1872,824255500577259655),(1874,87421711687819),(1875,716158662213771398),(1877,986402681496125579),(1878,1751932692720738310),(1879,123709554925713),(1880,123705595469969),(1882,96768768655375),(1883,1035951624051876045),(1884,1751930493697449994),(1885,146092642294823502133145452550),(1886,1139543208688459933),(1888,55011954670742183938793606),(1891,9335169527060629250201),(1892,1013430876934668495),(1893,911198831170329092483483123760),(1894,1819479541178261514),(1895,1918682085339187970058),(1896,9335151503315935133873),(1897,13872496542763753201720),(1899,17833574498879822037737478),(1900,1121520017106231513),(1901,14353179240691772743718),(1902,2066283061724913590298),(1903,1121528813467566281),(1904,136904298856652),(1905,1121520017106133149),(1906,9335174032310597722319),(1907,503638508511097501598698292581171825311783),(1908,1000367381845531651190460612648),(1909,1823983689688825871),(1910,91276187042908412123127846),(1911,1139544311153205436),(1912,132506252443793),(1913,1085489020795486384),(1914,1085495068646301872),(1915,139103322177736),(1916,824242854582894726),(1917,1085494517279621265),(1919,123709756670109),(1920,1013430876397731993),(1921,86441553765684210439553055),(1922,1918682085888138297359),(1923,1085495617529675945),(1924,136904298954956),(1926,1139534415615631505),(1928,1116992773615460380),(1929,16643792985),(1930,9298276025712023183453),(1931,10551893424771143294993),(1932,76171219011303095710113963),(1933,8043483056850581823504),(1934,10552240221735203635231),(1936,12214804537),(1938,96768164479022),(1939,12214067223),(1941,96768433111086),(1946,842267148361449518),(1947,1747427995192492072),(1948,842268248410013742),(1949,113252852031503),(1950,1121528813870096557),(1951,932341341542989959),(1953,8486150848334338334799),(1954,1288129551133827086),(1955,1932144297847808014),(1957,1121528812259319953),(1958,842269349196734606),(1959,10200997911),(1960,8043428987816060264527),(1961,9150566947541339070491),(1962,824254950418817166),(1964,9335137985368885264541),(1965,6490985146439458115533167367938080),(1970,3099395317540793491503),(1973,1835137),(1974,10469482555),(1975,5800977143543224868200436579024906),(1976,2039922),(1977,9664077871),(1979,17833574521401668465287174),(1981,1499238),(1982,981884780364947479),(1987,6490995067489639504845258354974752),(1989,534850550051423518200243028102),(1990,626472622208528145703354466485),(1995,85771571437601),(1997,16106528815),(1998,1693419987324903479),(1999,995412625906122888),(2000,1117005969499996217),(2001,1139540462795194525),(2004,13651108582384392953911),(2005,363972205124414193641091039238),(2007,1135039612819316912),(2008,138553095626845),(2009,1824007880823758854),(2010,15033376857),(2011,1008908579233275962),(2012,86871619936289),(2014,9298275989428407902297),(2015,1117015865373171770),(2016,9298275991627162722397),(2019,9335142502161846821044),(2020,1134990677303369817),(2022,9298140900131283918875),(2025,1135030259722166361),(2029,8117553800061904306330),(2030,8043618171433854951451),(2031,1035937327380496551),(2032,1499256),(2033,1080947480969617497),(2036,702645111263797276),(2037,986388934379577478),(2038,824246153520496785),(2039,100615985537169),(2041,824246153520431238),(2043,986388934379520134),(2044,120408805466257),(2045,932332544376094859),(2047,8929210522808490254475),(2048,10201538649),(2049,1116976280135999504),(2051,74962256266685568695599248),(2052,113811735699591),(2053,716157012946329734),(2054,8043618171438351753274),(2055,76171477306276164662591656),(2057,123709756219537),(2058,132506252443801),(2060,12322934004626023915534),(2061,139103322202320),(2063,6863013053119621095596),(2064,7674777890848593273003),(2066,11584825526706189361181),(2068,120960977551387),(2069,9298244507668504617179),(2070,9150566911255912357917),(2071,299616854830509825973505589292),(2072,837765747488931879),(2073,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e273fc2bd1165 0x3a065a48b8f971e 0x3bc21a902104a1 0x8bc3db4e9f84ca) (w 0x198454686a10db2 0x37a23dbc2650cc6 0x93c1298005014e 0x2dec0028de89d47)) (q (w 0x33d45b64de984a2 0x34be6978a5099eb 0x3aa636c865d0b59 0x8be313822f0cd5) (w 0x19ac31e86251725 0x2b2a589c6691626 0x1b625c9c2a113fe 0x145a759c627045e))) (q (q (w 0xd5436c4ebf9caa 0x10862108ab49d87 0x3660b680d90ac9 0x302a0b6c9eb0a25) (w 0x27ae5b68cff142a 0x1db612880670ed9 0x28567b58ae11539 0x3402762cf6b0956)) (q (w 0x232a2f5c6850bd6 0xdaa680c871020a 0x2faa1b5c26304b6 0x168c61e4ed58b22) (w 0x28542d18c5c9dfb 0x3dac54e8ec50d5a 0x2a7625685de942b 0x177250aca151cf1)))) (q (q (q (w 0x2a3c77b4c5d8b4e 0xf6c1ee8ba49d8b 0x3de07b81389e17 0x39e477bc9b91ded) (w 0x23d2356c6ad142a 0x18f45854a158b22 0x1ab63568f6a9cf3 0x22ca553caa71165)) (q (w 0x12438e4d7b9af6 0x19e45d585529e1f 0x213a5d5c2cf0286 0x35b40fb4f1f80fa) (w 0x3c8e312866a9adb 0x2fea127c76d049d 0x11e4230476d8c7e 0x36366c686d897f7))) (q (q (w 0x152a5ebc95717ad 0x201445e454b82f2 0x154a5eacbd511aa 0x27c437c4f29898e) (w 0x2d245c786f49e5b 0x2c4c31286cd0cbe 0xa7c14882c48d9b 0x10d4236800500b6)) (q (w 0xa46356893c80b7 0x204e7dc89c91025 0xa4403a805b08e5 0xa8444e8e551026) (w 0x2db40f98ca30c7e 0x3a7c3598355066a 0x1b6458986650c7a 0x10d202dc6a30d9a))))) (q (q (q (q (w 0x24f62398dc71442 0x24f4057809f0589 0xc241aa86f900b6 0x1acc0f986a30db2) (w 0x199431e863f1626 0x274c5ea405b8d9a 0x2c38386ef1956 0x27c4598a650db2)) (q (w 0x26c405780a50156 0xb1615086ad00ea 0x3a7c1628a3108e5 0x22cc7158d4c927b) (w 0x320c1788f4b0702 0x1400481f7164e 0x1abc3598473086a 0x288626385169363))) (q (q (w 0x1d3448b88f513d2 0x204c4d88075036a 0x24f4502889d1caa 0x18fc35786b30d5a) (w 0x2db41f08b131d3e 0x16c36686650c7a 0x29445ea474d8d62 0x3acc15e86ef1166)) (q (w 0x1d438389d303ee 0x18fc35782a10d66 0x24f631e8b131d3e 0x4b41178231027d) (w 0x10d4002800903ee 0x1ab4502893d08e6 0x2c4c31e863f0d66 0x10d459381c0845f)))) (q (q (q (w 0x1d3411782c508e6 0x18fc31e8e9f00b6 0x1acc58986cd0cca 0x1bb4759405b8d62) (w 0x3aca117c1f7140e 0x2ad40fb83df0d42 0x11cc217822f0016 0xb14335422f9696)) (q (w 0x2bc6f481f70c4e 0x16c35886b3045e 0xf7c4f888a8845f 0x94c16281c08d9b) (w 0x189433586d914da 0x1acc00581770d9a 0x1a8c358805b1696 0x29475542c5845e))) (q (q (w 0xa456885028d9b 0x27c47968475061e 0x37cc59f80ab07be 0x2d2c11786a3058a) (w 0x8be358805b0d9a 0x3afa162cdc3174d 0x210a366c3e1182e 0x11d403a809b0b7a)) (q (w 0x1d4441682a70d9a 0x22cc419897d13d2 0x140c32f84bd1b9a 0xc3c12986d9103e) (w 0x7dc5fb83090752 0x22745028c5b0d5a 0x1a8475986f90706 0x134c281465f8c7e)))))) (q (q (q (q (q (w 0x197c0fb830f0016 0x10bc35086f91d66 0x1acc5a483df13e2 0x140e5a582c50c7e) (w 0x1bbc32fceb303ed 0x39145c346cd8c7e 0x29445f68e5518f2 0x262c6f488b301b2)) (q (w 0x3d2c15e823100e2 0x1be4368800b03ee 0x1abc35688bb0d9a 0x1acc5028b4b18b6) (w 0x19ac150863f113a 0x364376865e81b3 0x371c07340d98c7e 0x1d4148465f8ab2))) (q (q (w 0x15aa148c65f08e6 0x2c26c8b27085e 0x395409388130522 0xc2c18483550df2) (w 0x1a8c36c83350602 0x108433582a101b2 0x227428183db0c4a 0x2d2c162863f045e)) (q (w 0x1ac435786b300b6 0x1e844da8c4a80b7 0x1cda117c3cf01b3 0x12a44c58d2908f2) (w 0x129448086ad094a 0x24c4440429180b6 0x8ba162c6ad11a6 0x1cdc664422f8d5a)))) (q (q (q (w 0x3a8c1e88dcd1166 0x198c252847901b2 0x148c69d886a81b3 0xf3c3d089b5129e) (w 0x227448083350d5a 0x12944c584791612 0xc241c18d290952 0x15b477286f91b1a)) (q (w 0x1b62148c05b0522 0x362180c627132e 0xd561c189870d5a 0xd540f18ac91f15) (w 0x3620f1c4a10952 0x78c425888103c2 0xc3c1d086d9130e 0x1ab40fb83090752))) (q (q (w 0xe0c25484a50d66 0x36637986f10602 0x24040f1cf970e6d 0x3641d583a5130e) (w 0x12a425286b30d5a 0x78c66440d988f2 0x2ac0058cab17aa 0x1dcc23c8075014a)) (q (w 0x2d0a0f1c6ad0eb2 0xc0621a800b0316 0xd56002808f0381 0x10d418080070e3d) (w 0x3aa40f18d2f06aa 0x22cc77289f1175a 0x129424d84a1128e 0x36435786b30952))))) (q (q (q (q (w 0x27fc33085ac83c7 0x78e06c81e30942 0xd541148ca314a5 0x27c43db8ea9053a) (w 0x128435980af1dca 0x3b946038de88453 0x36606c81e30452 0x38a0f1cee50df1)) (q (w 0x251c11781f706ae 0x11e4252833504f6 0x78c6c683090706 0x1acc77286f50c7e) (w 0xd52114c0d90952 0x19846b6422f814a 0xc2436886f50c7e 0xc060578ee51b1a))) (q (q (w 0x78c18082291165 0x38c1e740d981b2 0x7dc1ab89570f32 0x1bd419a83090c7e) (w 0xc044a38ee51b1a 0x3642b681e30706 0x129425486ad0d66 0x78e0028cf281b3)) (q (w 0x1ac402d80d90521 0xb3c1df405b91ce 0x8a6521870681b3 0x1c1c5eb8a431319) (w 0xd561598b7c8603 0x145a210c1d115fd 0x72c43e44a18f92 0x1d4426381c88a07)))) (q (q (q (w 0x34a4356897d160a 0x1b3666b8b328393 0x155c0db845d0a2d 0x1b46254866888bb) (w 0x29ca377cb8b0eb1 0x31a480a46f382f2 0x47c4d7474d9b66 0x15cc2e84037806e)) (q (w 0x204e73e88b28f6f 0x672454c6210cd5 0x3da45dc00b01da 0xb1a07bc3db082a) (w 0xfea20ac1f303ea 0x1a1c6b143fb804a 0xa6c6dd8296927b 0x261e2ca8f0a928f))) (q (q (w 0x174a4c6c0e505e1 0x14f454749978926 0x26c655789cf135f 0x1ca24ffc0c90e51) (w 0x121c2ea4a0585ee 0x7d43518d62940f 0x1a1c31988348d47 0x19ac2358606906b)) (q (w 0x187c6a3446b853a 0xfea518c9cf0b3e 0x22a414e8607081a 0x295a1fdc621041e) (w 0x25f2532c6671a4e 0x18244a14ad18f7a 0x250e33486650542 0xde257fc09f08e9))))))) (q (q (q (q (q (q (w 0x2992589c37b164a 0x2dfc1bc4a659e32 0x2d0e2778b0a964b 0x32c270804d093d) (w 0x1f5466c839916a6 0x25f43a881b3001e 0x257c2038149170e 0x147c3d643998e6e)) (q (w 0x2a4c4624b538a36 0x2c72549c8cb0e22 0x181a58ec7991032 0x1cda2f6c6b50bda) (w 0x20b235ac70d0b0e 0x7841c48b7f8d5a 0x2e3e6ac897c9717 0xacc4e34c1787d2))) (q (q (w 0x177c227819c9897 0x8142fe4c79995e 0x361c2b245fd8bce 0x72c4984cd78ac2) (w 0xe02693c1a71a52 0x34a45994d3b865a 0x72c49c4d4d8d5a 0x2845718c529adb)) (q (w 0x361e25385df094e 0x246c2bec57d1109 0x36ee19e88dc9b1b 0x37ce253853d1849) (w 0x129c6f98cf90bb5 0x3aa658c8c529be7 0x3aa2216cdf3085a 0x2072216c42d0856)))) (q (q (q (w 0x20766298aaf135e 0x22924d7ccc310e9 0x26bc1cb88fd1962 0x1d644b8882d17ae) (w 0x330e0e5888a935f 0x261469486ad135d 0xa844e688b3113a 0x27c03a8c9b103a)) (q (w 0x10b425384731b0e 0x23dc0ad88d8885b 0x26be5e68c56903b 0x19f41bd80e90ac9) (w 0x2c3a357c6af0cfe 0x2d1c3ac4b0f84ea 0x7c431f8a3e968f 0x2f3616c836c947f))) (q (q (w 0x181a142c2a90509 0xaf465443f587ea 0x2154359884298af 0x133a64dc34b0676) (w 0x133e28a851709c2 0x6ca270cd970361 0xcdc19c83871dae 0x2f5c4168971021a)) (q (w 0x32a635687590ea6 0x3ae41b483850e4d 0x3ab479b4d87835e 0xc46c38b871672) (w 0xc635687590e72 0xe1c19c80830112 0x1e641e883d31952 0x2f12654c6ad12ae))))) (q (q (q (q (w 0x2cdc5074bc58886 0x304259bc00902fe 0xe409e4c1181b6 0x361e14f88b28073) (w 0x3e8a14cc20d0531 0x169c2ef4df3874e 0x3aae08f8ef89d53 0x1d3a759c08d08c9)) (q (w 0x7546ef474f80f6 0x4446cb85bc9bbf 0x3b964968ef29d7f 0x341e44f8d07107d) (w 0x3ee443381d11131 0x257c6e585129de7 0x3c226e5c83313d2 0x23d277ccc6916f2))) (q (q (w 0xfa45104f09898e 0x11262248dbc9443 0x10d26dece43017d 0x190a721c5910b46) (w 0x25f2321c5a3074a 0x240a785c6ad076e 0x35647854f199fc6 0x3cbe78486789ab3)) (q (w 0x240a798c5750e6d 0x226255fcabf1bf2 0xe5c41e4df9970e 0x206e389881a9e67) (w 0x355a79bce2b0775 0x6c444f4d578766 0x3d063d1897112f2 0x118a15bc2b71165)))) (q (q (q (w 0x359c7174f498916 0x31bc4704d67834e 0x41428a4c6f919e 0x26b27abc5231c5f) (w 0x294a3d3c0af0f4e 0x103c2ec4f5d8056 0x3d7e05781c2881f 0x383c0bc824d116d)) (q (w 0x227469c8f5f14e6 0x140474f5f9a7a 0x18c515808e9ec3 0x28ae7af88e6811f) (w 0x28ae51581a71a51 0x11d27afc7970b59 0x196a7b1c4770886 0x3f7c5a842298452))) (q (q (w 0x1ec80142198432 0x177c5f889ce96a3 0x3d9e25289c92036 0x1e4a7b4c4bd0a21) (w 0x3dae002898b14e6 0x303a3a0c7411129 0xdcc7194c0f8b32 0x34c60fa8d309eeb)) (q (w 0x362a6a3cf071a8d 0x2542520c3df1482 0x34c43234f078a42 0x1a847964f799b6e) (w 0x14842e84f2d87b6 0x3e0629085d49eff 0x4627c1c0ab0389 0x3e40df411985d6)))))) (q (q (q (q (q (w 0x3da61f48f689f0b 0x19aa7c4c53f0bb9 0xfc5f64f8b8c4e 0x2a409181c49f1f) (w 0xcca7c9c17d1f23 0xd4608f821106a2 0x25a27cac2131165 0x2ad24b4c5dd09f2)) (q (w 0x30440e24f998136 0x3e964bc88b29f47 0x2bb25e7c3a7179d 0x1c3468a4aed87ba) (w 0x3e9e2cc8c3c9a2b 0x2f6a387c70f1159 0x92463e48ad8e32 0x25de1de897697b7))) (q (q (w 0x10824cbc717132d 0x1c343db44218772 0x31f61dc8dde8f6f 0x281a6efc3b31c21) (w 0x1c4c02c4a078e2e 0x22c622888b080b3 0x2a92708c7191c99 0x1c5c6f74aa58e12)) (q (w 0x32460048c909bdf 0x24c218cc0090631 0xedc14249318766 0x1ec635987b0850b) (w 0x353a66fc3b319bd 0xecc5c54d4f834e 0x35b61dc8d6c9717 0x23a07bc41901ed)))) (q (q (q (w 0x3de4322408f80ba 0x379e0578de68c8b 0x3972081c1d30205 0x1c3459a41d38996) (w 0x1c2638489bc8997 0x25b2386c7190e69 0x5e44d347198e22 0x25b60bc8aa28e6b)) (q (w 0xfea4d3c3b71eb5 0xedc7c343fb857a 0x2a8e1db8f40937b 0x18ea329c71b0ca5) (w 0x1c4436f463b84b6 0x275638d89d48dbf 0x250a4d9c3b91365 0x79424849438e2a))) (q (q (w 0x1c5638a88028923 0x11ca1ccc3b30731 0xf42401c4a7013e 0x1af402c43d18d5a) (w 0x1c463888d2280b3 0x1ee23b7c3bd0edd 0x1404747b98e2e 0x2cd60c08ffe811f)) (q (w 0x25b238bc7171aa9 0x28ac0ed496d8146 0xee61dc89d483b7 0xf7a248c71b0921) (w 0x9d432449d587e6 0x1abe35786849a47 0x35561f4807d1d7d 0x34da726c0ad1cf9))))) (q (q (q (q (w 0x2dec0e04d378236 0xa6605482989cbb 0x240440dc5211035 0xcf44484e7d9232) (w 0xf3c4db8f7e9123 0x4446dc4f419132 0x3d6e1f984749b73 0xe4402480110ef5)) (q (w 0x16f43f285b1077e 0x1e8c4b88787079e 0x3ad61508eb49ef3 0x399a7c3c4470df5) (w 0x12ac5a14e678846 0x245a5a1d01b17ba 0x131c5434fad8d6e 0x3eee28c85149f73))) (q (q (w 0x2142105c20b1165 0x1ad47f44fc380fe 0x40627e2c9611f92 0x2b446e74fcb95a2) (w 0x3f3e6e788e695a3 0x374e4b08dd312bd 0x21927e8ca7f1e5d 0x174c2918fc90ae6)) (q (w 0x25344694fc98baa 0x3f5651e81f6929b 0x23720cfc273033d 0x2572139c8610696) (w 0xe9c5ec4fd78682 0x23840ad88ce9fb3 0x56c46b4fdf912a 0x235a7f2c8f51fc7)))) (q (q (q (w 0x3f740d94a2d945a 0x38ac0d94c6798ce 0x75c24487369c57 0xbd617a877a83af) (w 0x1dee7d88c2311cd 0x228a7eeccf71229 0x36ec45e4fe79122 0x232419e891e9b77)) (q (w 0x226c71088a29fd3 0xe662ba83989c43 0x247a7f8ce510ea9 0xcf43874ff58e2e) (w 0x227c159883e9ffb 0x23b451489369fff 0x28a647288e910c6 0x2122801c3e90a21))) (q (q (w 0x33a42b55005854e 0x30946294ce98ace 0x30966b984a71006 0x23a20d0c42f0341) (w 0x44444d495592aa 0x24b462a5011918a 0x7844254c5589ee 0x3e2a7cbcf971102)) (q (w 0x10e43d94f8b857a 0x357c80847b388be 0x38d428985111a16 0x2b2c4164d5f8a22) (w 0x17542408e86a023 0x13c7674e878ba2 0x64280bc36906ce 0xe9c4c44191880e)))))))) (q (q (q (q (q (q (q (w 0x40660b9899a880f 0x3be22c4c4410b11 0x2b7a259c5a50966 0x2b7e2d38c5d15e6) (w 0x131c23e81310a2d 0x3be61be88d68263 0x2a4a80ec5a70dd1 0xaac3b84a939b3e)) (q (w 0x198c3164d9f80fe 0x145295021882e 0x231c5488918a047 0x37fe6ff865a9523) (w 0x32942d1859f0c45 0x50c0a88ef88c47 0x188c81085e09df3 0x1a6448b462383e2))) (q (q (w 0x408613682710d33 0x41416c8a8319a5 0xecc42c887f10f2 0x2a0e42c88790676) (w 0x7742f084ad1075 0x2a0c1c48b8b105a 0x169c1ac86d90d0e 0x1ab41d985910b3e)) (q (w 0x2a0e6d78bec86b3 0xcd41e689570f31 0x169c0fa82a11506 0xecc65285a30b3e) (w 0x188c1ac86ad0712 0xa840fa81f1194a 0x131c16c86cc86b3 0x169c1ac887f10f2)))) (q (q (q (w 0x1bdc3438ca50b22 0x1ab41d9826d04e2 0x32921acd0210d66 0xde446b4623942a) (w 0x154a50ac679059e 0x203450a4a839df2 0x188c2638a830fa6 0x1bdc343856d04ca)) (q (w 0x188e1368271194a 0xdf41bc84c71755 0x994311887b10fe 0x1a1c2c885a70ada) (w 0x9b41388ca50dee 0x250a132d02106b2 0xc2c09c4359867a 0x394443d430b827e))) (q (q (w 0x188e72088d10296 0x21f23a5c74b0361 0x149c58e47d38712 0x285619d88649287) (w 0x2302541c1d51091 0x36d445947bf8f7e 0x2340e581929757 0x1ab444f88f7110e)) (q (w 0x53c4324ca59a52 0x133a0a7c6ad11f6 0x72c44344cf87d6 0x4444654daf913e) (w 0x3946245884e9c83 0x245477cc2a90cb1 0x22cc1db87071486 0x9c431986ad1a3a))))) (q (q (q (q (w 0x11e41d286fb0c7e 0x2c243598a9b0bb2 0x302c2f04d1d83ea 0x200c5c9865908f2) (w 0x3d845218185122a 0x115451586ad0e0e 0xe94655837d1b8e 0x164435c863304d6)) (q (w 0x7d47e38d1d0b4e 0x7d47e34b93874a 0x326c41d4dc7874a 0x23ae57488ea9937) (w 0x130a637ca2b18de 0xa2448b890b040a 0x29ec1548b050aaa 0x1f543b9848b0906))) (q (q (w 0x25f43ac88b315a2 0x34f403a81430d5a 0xedc57444c38386 0x130c48e88f7116a) (w 0xcbc196829718de 0x15b41ae86ad030a 0x50c1bc8cab0862 0x32c4442432f86fa)) (q (w 0x22744d8808d1376 0x34a44be87510392 0x32941548ecb0d5a 0x2a8438388b31486) (w 0x50c2b686ad0d66 0x152c694837d00ba 0x167c65584db065e 0x371c319827104d6)))) (q (q (q (w 0x34742d385911726 0x23820e4c1f1074a 0x152c69481c911d6 0xdf426d8143065e) (w 0x371c138826b1956 0x15b41d286ad03e2 0x34742c8859f0b4e 0x36120e4c6b91726)) (q (w 0x9942cf89cf01d6 0x72470b863f15c2 0x1adc1d286431a3a 0x9bc05e82c88393) (w 0x364c4b385e084df 0x23b47fa89068593 0x253c28f8580865f 0x26c448344318ba6))) (q (q (w 0x7840f2887110aa 0x7b442a44c383ba 0x15d41f644db920e 0xfb64af89611baa) (w 0x1c9a2a5c34b10b1 0xcdc19c8c651dda 0xb5e08582d68b03 0x3c8a321c5df1315)) (q (w 0x3bba45ac3df151a 0x77444045a98b52 0x253e290896091d7 0x259e4618edd1131) (w 0xa7c641802b2045 0x2c9c7fd4a7b815e 0x346c08b8a1c9543 0x28766fb8e991cee)))))) (q (q (q (q (q (w 0x2b32593c7bd08c9 0x262a637c4a7094a 0x35b2652cf9714fa 0x75444f4cb18542) (w 0x1d3441d4d1d90a2 0x364e0e881d51b0b 0x7a624481e912c1 0x371e0b48e6114f9)) (q (w 0x5642b881af1edd 0x154428b85c90a3e 0x3756263847d0aae 0x3e0a730d0091de5) (w 0x10844354e778246 0xf4c44e87990e92 0xd3c0a181730dd2 0x1ab419a8a6f14da))) (q (q (w 0x14ba765c29d0542 0x246443589010696 0x11e4252898b1b46 0xb34199811f1bf6) (w 0x1ab451581f305ca 0xa741508f3f048e 0x84c3598455015a 0xdd401483328a5f)) (q (w 0x2b435b8ce908ee 0x13aa776c2131e7e 0x36040ea8d531892 0x242c427889d1236) (w 0x38c41ef84df1232 0xccc016836f07e6 0x1acc15084551456 0x11e470144df8d72)))) (q (q (q (w 0x200440c84df1bf6 0x24543ac89570f46 0x7dc10e82bd0462 0x91c3568a2b0a5e) (w 0x2b414e82a11e7e 0x1acc22a86b70d72 0x3b2c776842b0426 0x2b41098f931456)) (q (w 0x1ec4d9423188aa 0x39da6fdc2a709bf 0x7546fd4e0382fa 0x1ab43ac884f113a) (w 0x28ac11888b31c06 0x222454b423188aa 0x3212444c9f10d6e 0x2a5e48f89031646))) (q (q (w 0x2bbe254849d15dd 0x20644b08ccf11fd 0x84c7d24ccf92ae 0xcc09e802d066a) (w 0x2a5c6678da3023e 0x13e42808d91103e 0x380c57786871566 0x1e8c25384790136)) (q (w 0x1ab435b86b90eb2 0x2e944b784551456 0x128c254849d13e2 0x13e4233888889f3) (w 0x127624e84a30952 0x148409e83531f81 0x13d47e2811f0066 0x146439b85611c46))))) (q (q (q (q (w 0x1ab44be89b50baa 0x22cc1548dfe86a7 0x47c019802d0426 0x20043598a971b46) (w 0x25f44da85d512ae 0xd4c233890b0d5a 0x12a4253896f0136 0x115451586b908f2)) (q (w 0x3cc277813886a7 0x207c08f80331b22 0x380c4b783531cc2 0x1cda09cc4a71202) (w 0x4e42b68597103e 0x128c253849d1202 0x380c3568a2b08f2 0x17042b2413988aa))) (q (q (w 0x24041a9c5930bb6 0x24ec4c486b702e6 0x119e11881391c06 0x127604d801f08e9) (w 0x29e227cc38f1b79 0xcca24ec09b093a 0x17065eb83351c36 0x303424e817306a5)) (q (w 0xd4e11881390d6e 0xdf41728e85071d 0x20b419a83830666 0x2f4150806d17ae) (w 0xac00f80290186 0x28ac04d84750d5a 0xa845eb438f88aa 0x13e45958cf6893b)))) (q (q (q (w 0x15fc14e44f99166 0x2d4172891509f2 0x5cc1c744f98136 0xe3e23382310272) (w 0x26c7cc86b31861 0xe5c441457f8d72 0x354c78345db9226 0x206448089191236)) (q (w 0x245467b85db12ae 0x13e41ba8f3f1166 0x119c1a9838f104a 0x115435b86ad1456) (w 0x7c1f9842b1492 0x8c404d8139167e 0xccc3598005000e 0xd4e01483350056))) (q (q (w 0x7c1a989af14f1 0x26c09c8b3f0856 0x11d400280070462 0x1c118809b0272) (w 0x26f475088b286a7 0x1d645eb87a30542 0x28ac233838f0afe 0x4e41a9809b0d5a)) (q (w 0xe3e003800508aa 0x4240d983911e09 0x25e4551889f110e 0x3cfc1be88b30286) (w 0xe0c060807304d2 0x207c5eb86ef0542 0x4e41a9809b1c06 0x1d441c78c0f000a))))))) (q (q (q (q (q (q (w 0x1ab43ac87a312fa 0x115435b80071456 0x31cc6db8df284d3 0x1adc1c78c0f04d2) (w 0x207c24e80c084d3 0x1acc56e89af04ee 0x1ab451582691f32 0x4e41a9809b1c06)) (q (w 0x1c00284550d72 0x1c09c901b071e 0x84410c4269871e 0x1ae409c82690426) (w 0x4e60038231000e 0xf641f9841716d9 0x213a10cc6b30c56 0x262c44e86ad1bf6))) (q (q (w 0x4024118c6ad0eb2 0x8cc6da8b911166 0x1154515892f0c5e 0x1435c82190d66) (w 0x129411842338272 0x2b401288b31016 0x115451582330156 0x4e435c82190d66)) (q (w 0x21547dc8856804b 0x8c642982199092 0x3882119ca83112d 0x182c36f42698e76) (w 0x75442a884d10ae 0x31642ee426984d2 0x62213bc5a51dc6 0x190c2ee8db109f6)))) (q (q (q (w 0x9dc134901d0392 0x40241c18d1d0dd2 0x206448b8f6b079a 0x255c5eb87a31002) (w 0x1ab45158acd0eb2 0xcd435c84550d6e 0xa7412384c086a7 0x22cc05682131e7e)) (q (w 0x9a448b435386a6 0x1d643d18bd7079a 0x9a64ab88191002 0x1e221c7cfd11665) (w 0x1a241ca88fb0262 0x1b0423e439185f2 0xe3c1c8892711fa 0xc5c11881d5105a))) (q (q (w 0x2ccc53f897d0f92 0x9a444e89170d5a 0xdd41b78e771c62 0x7cc10e8333059e) (w 0xa8416683e10052 0xa74359824714a6 0x2b41098f3f122a 0x1adc00286ad1456)) (q (w 0xd4c35c813908aa 0x227426f884e8463 0x22cc80486ad0e7e 0x28ac11887591596) (w 0x32ca118c4550d5a 0xccc0fc8379047a 0xa452942698d5a 0xd4e0028021059b))))) (q (q (q (q (w 0xe464be89611cc9 0x23fa1a9c13906a5 0x33ca233c9111f02 0x11f444c83e10156) (w 0x212c47889051bf6 0x126c23c800512c2 0x3dac4be87c90eb2 0x1ab45158231094a)) (q (w 0x130609c84550d6e 0x1b341c182cf04d1 0x131c360882d066a 0x24144838cc91156) (w 0x1154515884b11e2 0x59c73b42698d5a 0x37ec2ba88a31116 0x1cdc290885511f6))) (q (q (w 0x11e41a984c104d2 0x8c42528f6b0eb2 0x115435b86ad1456 0x2cfa134c6b30272) (w 0x144598269016e 0x2de11880250272 0x2d142528f671865 0x208c59f42699ed6)) (q (w 0x130635685c086a7 0xf4c19a852f03ed 0x9a435687e70f46 0xa7415082bd004a) (w 0x3cfc1238231015a 0x2dc22a8a2b0426 0x24047d88f7e89bf 0x129435684df1232)))) (q (q (q (w 0x9a435c8ab506a6 0x2dc11880ad004a 0x16b2012d0090272 0x3a7a134c7971d2a) (w 0x1ae40128269022a 0xaf479f8247156a 0x2b409c8213053a 0x963598231016e)) (q (w 0x240a05bcacb17ad 0x219a118c9071702 0x2a5c47f8907126e 0x129c7308da312c2) (w 0x9435684790952 0x9a622a8a2b1166 0x241c433834b0461 0x974276902e8463))) (q (q (w 0x2ec45eb86c9123a 0x1e8c1a586cb126e 0x10ec4ab88190eb2 0x228a1a9c96112be) (w 0x23ec081c103173a 0x4e4356802506a6 0x1e0a1a9c4551456 0x33dc6be8653091e)) (q (w 0x2194438886d0ade 0x25844af843b06a6 0x28ac4ab88010462 0x398409c86ad08aa) (w 0xd2c32942319b46 0x244448688ff10d2 0x28ac7308da30462 0x236c434423188aa)))))) (q (q (q (q (q (w 0x24f21a9c911121a 0x74c36483831726 0x20641a589370dde 0x1e8c1a9823112ae) (w 0x115451586ad0eb2 0x21c470f88a283a7 0x125226fc92311f6 0x25441f3843d0d16)) (q (w 0x11f415487191afa 0x2194437886d09f3 0x1f2405a84df03a6 0x255c40c88011e16) (w 0x9411890090b8a 0x4e43ac87a306a6 0x74e22a8a2b0d5a 0xaa438c87f11af9))) (q (q (w 0x28ac43685250a3a 0x19ea297c52709bf 0x55472f80030bea 0xbe41a381310092) (w 0x33dc4bc84211366 0x247c45184c70552 0x14bc49188fb10e2 0x3418b835303a6)) (q (w 0x1f243a880b506ba 0x1d643b987a31e16 0x2ccc53f89571002 0x4e435684551456) (w 0x9411890090b8a 0x21c40e888a28007 0xd2c388889e8263 0x13e20e9c1d10a4e)))) (q (q (q (w 0x74c432886d09be 0xc48b8e730262 0x206411885c52012 0x3c2c4ab87c91002) (w 0x22cc01280b50d5a 0x4e435b84551456 0x26a457185de8007 0x2ad456a41d39cc2)) (q (w 0x125a118c0250136 0x257c1f3843b0ade 0x368c433847d12c2 0x3c2c3e481d30462) (w 0x28ac432886910de 0x26c05a86ad08aa 0x74e3258139004a 0x115451589571639))) (q (q (w 0xa9434689c48463 0x13b4204843b04ba 0x1bbc5eb895d14d6 0x23e4478895f190a) (w 0x39846d18230868f 0x2b72118c1d30d5a 0x145a28ab519e2 0xd4e012809b0272)) (q (w 0x8c447d8103120d 0x9a400181d306a6 0x28ac45980250d5a 0xe35b813908aa) (w 0x1f5423e851b1ba9 0x228c63187510f92 0x40e49188fb120e 0x6bc0d48bd11365))))) (q (q (q (q (w 0x22642638e6d0a2e 0x14841d741d3920a 0x1d643e487d503a6 0x108c08186ad1e16) (w 0x28ac254847507c2 0x12a459f803308aa 0x4e40128dc50136 0xb945d780c283a7)) (q (w 0x14841a383350666 0x1ab40e988f11172 0x40c0158033023e 0x11d41f08b3f0846) (w 0x946e2809b0952 0x22cc22a8a2b0272 0x29e2015c0030d6e 0xac5a2874d178a))) (q (q (w 0xcc04d80050952 0x30a015c0250006 0x74e2538103885a 0xb42a184fb13a9) (w 0xb1c113803717fa 0x74c08f80c304de 0x94015809b0066 0xbe4266402d8006)) (q (w 0x33dc4bc87190452 0xc5c2338a970552 0x1d643d18f0b136a 0x266449a42278d5a) (w 0x1ab415482290e32 0x76448142319876 0x3be2118c231113e 0x2a5c1138cf704c6)))) (q (q (q (w 0x371401684790462 0xac4ab880103a6 0x1ab4001812f0066 0x28ac45980250136) (w 0x1302001c6b908aa 0x3d3422a8a2b1cc2 0xa47aa829d0542 0x84c09c800514a6)) (q (w 0xae012809b0006 0x3a7c74083dd1c59 0x14497802b094e 0x84c35c829d1e7e) (w 0x4e4012809b0006 0x386c1a783328057 0xac08f802d9aba 0x3cfc7aa829d1e9a))) (q (q (w 0x9404d80030426 0x37ec3ac40038d66 0xae3e48512804b 0x2a1209cc0050df9) (w 0x22ac42542278042 0x9a6546880a8463 0x9be00280a70e09 0x40a163cd9908dd)) (q (w 0xce253809b0066 0x22ca081c3e91469 0x28c45943478132 0xebe6bb88b286a7) (w 0x3212233c2a917ad 0xc0615483b70602 0x8e620f82390c61 0x107e1e6864f0dcd))))))))) (q (q (q (q (q (q (q (q (w 0xd141a486c30dc9 0x152c5528858892f 0x13360b288068983 0x2fe226fc2b3109d) (w 0x2c1c3f6868f0bca 0x322227cc4270e56 0x378c56344fb8146 0x383c69c84fb1912)) (q (w 0xcac65e44fb9a52 0x9340bc89a50702 0x29cc69481230146 0x14be27d86db1a52) (w 0x29b419982930389 0x34a450f83810762 0x1b6c69484fb0ebe 0x346469444fb8a5e))) (q (q (w 0x14bc509852f09f6 0x34f47078d391a52 0x14be1338c7489f7 0x6d40d880791d59) (w 0x3a6c4b940798766 0x36aa1d9c64f0ca2 0x12b456f81a500da 0x1b62d385df16f2)) (q (w 0x34520d2c3431dad 0x2c04570454b8a42 0x2b9c80a457f8bba 0x3b7c57345c19b66) (w 0x1eb22edc5350b1e 0x257c4b0856f0902 0x25f44da8e0d0a56 0x186e30d85de8a57)))) (q (q (q (w 0x2abc629842d1dc9 0x190e2118b168c57 0x1bbc0c8c7470321 0x161c4be84cb0d6a) (w 0x19ee21e89748997 0x11aa347c1651411 0xaf6310820f057a 0x1ad2235c3410645)) (q (w 0x149c7174621890e 0x1b0657185e08d6f 0x34c2361c2610c71 0x117a372c2470392) (w 0x42422e46fd8a92 0x2ee45a9445d8992 0x1c660f28f308e0b 0x1d1e23b806714a5))) (q (q (w 0xff438f8067125d 0x84c10a80588f07 0xa7430184748427 0x26e463442158cd6) (w 0xd8459c46039dca 0xd863568b870dde 0x1c523f8c5a715e5 0x2da2403c34b0a4e)) (q (w 0x149c6ac482587b2 0x21be2a6846090a7 0x222636383cb0cb5 0x1bba44bc2b31075) (w 0xd9a45cc6ad087e 0x1e1c39c8cdb1c8e 0x358422f48db85b2 0x305c28b851f0b9a))))) (q (q (q (q (w 0x25f43e487bd07d2 0x1724284855291f3 0x22c1f584628aa7 0x146c2e48551160e) (w 0x1d6a2e4c51f0b9a 0x154a2b7c56f0ae2 0x400c2e48517018e 0x22c47c40c787d2)) (q (w 0x31c2e685090b7e 0x25f43de87c90faa 0x154e37e85ce818f 0x30e423285fd1ac1) (w 0x11ec2e5875b0eba 0x26d43fa85530902 0xedc78587070faa 0x154e1f484bf098e))) (q (q (w 0x57c71283c90ea9 0x173a0afc0850482 0x1c742b7855108ae 0x144c288801707c6) (w 0x1ef43e487d50b92 0x255c4be815f0fba 0x2c120afc71b0eb2 0x57638d815f02ba)) (q (w 0xb6466d827d06cd 0x215403e88ec82bf 0xf8e08d80f68483 0x212c4818d9f11c5) (w 0x2afc45788ff1186 0x21b408288c888af 0x172638985d48ae3 0x23ea2e5c59119e9)))) (q (q (q (w 0x145c26388650a4e 0x41470445cd8a2a 0x3ac2d245cf90ce 0x16445a145a18b42) (w 0x73a2d2cf671dee 0x73e6d98ef7139e 0x11ca2fec5910ac9 0x104413446fd894a)) (q (w 0x15fa134c62f07b6 0x310a208c53b1e1a 0x111c165462f8a32 0x1c4e0bd8a088597) (w 0x245a38dc48b1b3d 0x168c2e5475d986a 0x26046d7882c8b97 0x502416c6ad11b2))) (q (q (w 0x8de11c8631046e 0xd141a48ba11d21 0x1eb461086ad079a 0x600084ce8473) (w 0x133e356808d1c55 0x2132318cf8b1165 0x1ab45a048af83aa 0x2416356897c91f3)) (q (w 0x22ca114c6ad0451 0x1f9446340b18162 0x20fc0e8883a923b 0x79c0ea885a9247) (w 0x380448a49239246 0x131c3448bf8926b 0xe2c1b449378d5a 0x18d4415493d82b6)))))) (q (q (q (q (q (w 0x155a415c6ad0af6 0x11724b9c159084e 0x2e6c230445d82aa 0xb6419b901692eb) (w 0x3e459c49798446 0xa0c5a3497d8d5a 0x1ab41de8bcd05b2 0x2f8403f8e3e9373)) (q (w 0x27567e188e8938b 0x245a541cda51145 0x1a7c48b42e985d2 0x1a7634e89168d3f) (w 0x1aaa342c685122d 0x264448b46ab8cde 0xf4e35683d29323 0xbc21e6c6ad0799))) (q (q (w 0x1ab42ea42f18cde 0x174635685d08bab 0x1b2234dc69b122d 0x1ab436546c98d5a) (w 0x1b1635686c48d97 0x245a363c6ad0d8d 0x19bc26c44d189a2 0x137633784dc89b3)) (q (w 0x245a26ac4d5122d 0x1a0448b46838d06 0x196635686588d03 0x1baa32ac6ad0ca9) (w 0x1ab432b46eb8d5a 0x1b9e35686e68caf 0x1aea2e9c6ad0ba5 0x19f448b46bb8cde)))) (q (q (q (w 0x19fe33f89168cfb 0xf3a177c2ef122d 0x1ab432d43cf8d5a 0x1d4e35687528cb7) (w 0x2a6a542c66f1565 0x1ab458a4a978cde 0x257e356895e9537 0x2cea551c6ad1671)) (q (w 0x1ab43ff4aa58d5a 0x2abe57689168fff 0x255a556c66f1559 0x1ab44ae49578d5a) (w 0x1d66356875892bb 0x2cca419c6ad1065 0x1ab43834ab38d5a 0x2b2e3568bb68e0f))) (q (q (w 0x245a1b6c6ad06d9 0x1ab45c34adf96b2 0x20c6356883095db 0x20da577c66f17d5) (w 0x19bc57a48378d5a 0x2c063568c5e95eb 0xd0a58ac66f1879 0x1ab44b043438d5a)) (q (w 0x2c5e3378cc492c3 0x1cda58ecc99122d 0x1ab42db47378d5a 0x2cae3378e168b6f) (w 0x3102354c66f0d51 0x19bc7184b338cde 0x256e356895a9673 0x3b1a59dc6ad1a7d))))) (q (q (q (q (w 0x1ab434a4b418cde 0x2d0e3378c0c8d2b 0x32ca5a2ce97122d 0x1ab457e4b478d5a) (w 0x292e3568a4a95fb 0xf02402c6ad1009 0x1ab466c43c18d5a 0x1d56356875496b3)) (q (w 0x33722d9c6ad0b65 0x1ab42e14b698d5a 0x2e063568d1e8b87 0x3522326c6ad0c99) (w 0x19bc7c64b878cde 0x29ae3568a6a9727 0x22aa59ac66f1669 0x19bc0a648ab8d5a))) (q (q (w 0xee356803a829b 0x22c25cdc6ad1aad 0x19bc7d348b18cde 0x38635680e09743) (w 0x245a39ac66f0e69 0x1ab43b74baf97b2 0x2d9e3568b668edf 0x245a4e0c9c1122d)) (q (w 0x2f9c48b4bb1980a 0x2c163568b04976f 0x307a5e2cc15122d 0x19bc77e4bd18cde) (w 0x2f9e3568e0c97b3 0x2ba24d9c6ad1365 0x1ab45e34ae98d5a 0x29d653a8916978f)))) (q (q (q (w 0x2fa2127c66f049d 0x19bc76a4be98cde 0x2fe63378d2e97d7 0x2f5a528c66f14a1) (w 0x1ab47124bd78d5a 0x2f563568bd497fb 0x349a2f5c5eb122d 0x1ab45e64c058d5a)) (q (w 0x24c63568930979b 0x305a4d3c6ad134d 0x1ab40c94c0d8d5a 0x2c9659289168327) (w 0x3dfa1ccc6ad0731 0x1ab46e54c158d5a 0x19163378644982f 0x37e260fc6ad1acd))) (q (q (w 0x1ab45c74c318d5a 0x30d63568fc8971f 0x3de261cc6ad1e81 0x1ab46834c3d8d5a) (w 0x303e3378c0e9883 0x25a25e9c66f17a5 0x1ab46e949698cde 0x1b3635686cc98b3)) (q (w 0x3f2a357c6af122d 0x1ab44de4c5f8d5a 0x32663378d30937b 0x2b42659c66f19d1) (w 0x1ab41f64ad18d5a 0x32f67ec891687db 0x1bba662c6ad2021 0x1ab47eb46ef8d5a))))))) (q (q (q (q (q (q (w 0x333e3568f369993 0x10c266cc6ad1d0d 0x1ab47f844318d5a 0x2a463568a9099bb) (w 0x245a24ec6ad0939 0x1ab401245a98b52 0x8c63568230804b 0x2da233c6ad08cd)) (q (w 0x1ab40eb40b78d5a 0xc06356830083af 0x14aa1c7c6ad071d 0x1ab420f452b8d5a) (w 0x33a63568dfa883f 0x692678c6ad1df1 0x1ab427c41a58d5a 0x2636337898c89f3))) (q (q (w 0x132a0f4c6ad03d1 0x19bc1c844cb8d5a 0x19bc37243918d5a 0x1c6635687188dcb) (w 0x22224a7c6ad129d 0x1ab406348898d5a 0x154e3568552818f 0x245a2e7c66f0b9d)) (q (w 0x24a4670466f98a2 0x186412d89768d5b 0x102c1eb87f703de 0x274c678865b0882) (w 0x3c9212dc2a91486 0x260446c461980ea 0x2a4051860e922f 0x27c0b18f968c1f)))) (q (q (q (w 0x24020b1c1c3037e 0x13ec48449298e6e 0x314681689069303 0x2e1a670cb7d1231) (w 0x7c452c49819302 0x2c7658e8d2494b3 0x1b1a27dc4fb1199 0xcec3774b878d12)) (q (w 0x28460b28a1099eb 0x3702683c43f17ad 0x345637d86f90c7a 0x347e478852111f5) (w 0x16ea692c2d91545 0x24143ea89b5198e 0x6e60dc8ae28b77 0x22ca2a1c5a30a85))) (q (q (w 0x16243734ae38152 0x20ca2c4c689183a 0x39b2663cc4313d2 0x5640d9804d809a) (w 0x257c200856f0e3a 0x331c084810f190a 0x321648287d50ea2 0xd6a45dc9c31175)) (q (w 0x2e478043098612 0x1be01e8c6900de 0x30205cc44d0df5 0x10b40e984a700de) (w 0x3061ac891880df 0x206a0e9c26d13f5 0x24644808359867a 0x9b47cb86f70d0e))))) (q (q (q (q (w 0x16742b6863f0582 0x27c431f8bb50b22 0x206e6b88a3e885b 0x10b437d8c6984da) (w 0x301a216cf710c7e 0x11e468141d383a6 0x18fc6814c078e6e 0x22cc03f88049a07)) (q (w 0x363c693c2a10572 0x23fc6818bf31096 0x1bc42ca805b180e 0x15b42c881d313e2) (w 0x12720e9c3b50c7e 0x174433688670676 0x74c28c892d0a82 0x16444f886250b32))) (q (q (w 0x255c3ee863f0ada 0x12d45ff41d3876a 0x12d47cb81d2896b 0x164431f89f10c4a) (w 0x15a20e9c6b10b3a 0xb645c086790286 0x1a1c656844311ae 0x2e9c1da8833101a)) (q (w 0x18fc37d83830c4a 0x74c584842d1b7e 0x74c37d826d0cce 0x9b451f41d38c7e) (w 0x15a621681d31656 0x246419e815f0799 0x1e1c3d183b51166 0x14bc33345958e72)))) (q (q (q (w 0x2cac2b4826d0c7e 0x1b1a297c42d03a6 0x15a619e8b090d0e 0x1654410891913f6) (w 0x199c30483830a5e 0x74c595826d0c7e 0x2cac1d288d7085a 0x25720e9c42d03a6)) (q (w 0x2a8c16c88dd1f6e 0x334c5348cb4885b 0x4ec07c88f511ae 0x7c418b81f506b6) (w 0x2064621814e86b7 0x32d43c289e10f92 0xd6c4a68da31e9e 0xd6e1d58af0829f))) (q (q (w 0x53e77b81d3029d 0x18fc595835b1559 0x14be0e9835b87b6 0x3e5c25782c10cd1) (w 0x7d435583df1b36 0x130c44544af8c7e 0x142416c86cc8987 0x130c4ae842d1f6e)) (q (w 0x14bc25785011b36 0x3bdc1da863f029e 0x15b47148900829f 0xb0433484791612) (w 0x18fc6cd8f970986 0x53c3438ef7076a 0x53e0e98ef706b6 0x106c336826d1655)))))) (q (q (q (q (q (w 0x24b427b854307be 0x53c54b8b090c7e 0xe94354414f83ea 0x18fc0a7835b83ea) (w 0x349c6b888fe829f 0x24fc36485211096 0x2572216c3b51066 0x1d440244af8a42)) (q (w 0x2aec3fd847511fe 0x223c25783df151a 0x1bdc34d8687085a 0xed4150814f0c7e) (w 0x16ac26d82b91166 0x18fc6c7863f0df6 0xb0440d442d9f2e 0xf7a216c14f085a))) (q (q (w 0x36cc49244af8b46 0x1a6c21685a7095e 0x53c31f86fb0dee 0x9e20a7c14f18d2) (w 0xb04048806b15a6 0x7b4709406b8c7e 0x73c4fc8d8f0582 0x53c31f83171516)) (q (w 0xeac19e84c284f3 0x234a0a7c279029e 0x154a13cc87b03ca 0x794441815d018e) (w 0x2e02063cb2f076a 0x74c13c8f710a0a 0x53c1d283ab0706 0x14d4511853a82bb)))) (q (q (q (w 0x5760a7815d085b 0x240227bca0d1d39 0x1bec613856d018e 0x1ac45984f704f2) (w 0x1c1c3dd881f143a 0x1b4430e89bf076a 0x53c0ae8f970582 0x12d2035c63f03a6)) (q (w 0x2eb43b640c78c4a 0x1ac450863f018e 0x1ae0a7842d029e 0xeac31f85a70df5) (w 0x1db46818bac818f 0x11e42b68928829f 0x31c1da806b029e 0x174c48040c78eda))) (q (q (w 0x1274304866d08f2 0x24fc3ee833d0d8e 0x15b4035883312ae 0x1bdc34386fb0b4e) (w 0x24641da863f0756 0xae445940c7818e 0x16c466d8892829f 0x253c628888a82bb)) (q (w 0xe2437743ab8e6e 0x1e3224ec87d119e 0x235c0a889310712 0x251a25ac8f5110a) (w 0x3152123c1f1048e 0x16c47386d71b86 0x349c42744f78c7e 0x13dc31f8d8f0c82))))) (q (q (q (q (w 0xe9437d86f70d42 0x1bba27bc63f11ae 0x2cac1ad8dbb0706 0x13dc48545018c7e) (w 0xed403583170a02 0x19d40a888f489ef 0xed43ac87390712 0x31c44281d309ee)) (q (w 0x13de3588b2a83a7 0xb12280c9f90589 0xb163ac87a3139e 0x1cdc16289cf13f1) (w 0x15a41da83170ada 0x2ed423c86091232 0x3cf41368cad0cce 0x1ac31f835d09ee))) (q (q (w 0x20cc49f81d3018e 0x174c46940c7876a 0x1a1c37a856d1462 0x1e8449f89b50d8e) (w 0x23746dd83cf0f3a 0x23ea162c6670c12 0x25041e7415182a2 0x31d445944f78d8e)) (q (w 0x11e406382c48a0b 0xd6c1c1826d195a 0xc5c0e986b11656 0x31e1da806b0c7e) (w 0x222a0e9c33d09ed 0xcf4377415182a2 0x2464035826d876a 0x302162c0c71ee2)))) (q (q (q (w 0x3ac34383b500d6 0x1a6437d86f709fa 0x31c31f82c50706 0xe0c34c87308183) (w 0xd6e063863f058a 0x3041ad856d1cf9 0x1bec37b86990d0e 0x1ac06382c50706)) (q (w 0x2ca47cf406b8c7e 0x133a060c4ff0276 0xc7a063c1cb0296 0x307a162c3211d1e) (w 0x169c4df435b9372 0x13f61e4815e89ef 0x14be43581eb11d5 0x1a2c2a88b0710c5))) (q (q (w 0x1f540858113020a 0x131c4828cc712ba 0x339c02b81bc8a87 0x150a2a9ca79017a) (w 0xed418b8553013e 0x146435e8ad507fe 0x10fc261841d0bc2 0x14bc4c485e11dc2)) (q (w 0x2ba22a1c3170896 0x6fc1db85538286 0x24404e8a7310ee 0x2f402b81c08ad3) (w 0x154c626405794f2 0x15a40ee800b10ba 0x2e7402b8091013a 0x10742568543118e)))))))) (q (q (q (q (q (q (q (w 0x112c29789891d8a 0x16442d189cf1296 0x13dc2b6852f0b3e 0x2c5c72e8bd280af) (w 0xf8c005409182f2 0x2f62cf84af1342 0x2f40bc8df10121 0x2467cb8057141a)) (q (w 0x2f608b8197037d 0x2441ab86ab0759 0x14f46d9803f17da 0x167c02b81f7095e) (w 0xc246b1403f9f2e 0xc3c6b1409183e6 0x2460f980911b5a 0x7cc18683131b59))) (q (q (w 0x4746d98090832f 0x1064185811b032e 0x167c257853d1342 0x3b0c02b8f97007e) (w 0x1064185811b032e 0x12bc29e89a1082e 0x15c7cb803f0b3e 0x3dc1258c12807f)) (q (w 0x7d40e48a0d1932 0x2f400540919342 0x1c1f140bd83ea 0x7ec5e388f8832f) (w 0xb6c1918cd111b2 0x1e1c40082d305b2 0x1d644ab8aa30f46 0x92414d41fb959a)))) (q (q (q (w 0x9940fd88b30146 0x4744638a5f0d7a 0x2402380f701f2 0x229c0488197017a) (w 0x11e420c8bed066a 0xffc29e89a11b66 0xfc0fa8255095e 0x1ba47cb859f00ae)) (q (w 0x21540f0888a807f 0x16bc01f8f708123 0x177409a813b09fe 0x2f67cb80910a7e) (w 0xcf405e8dc51401 0x6fc0be8167066a 0x3de0b681b4817b 0x4d620483e70bed))) (q (q (w 0x15bc3d284c707dd 0x8f465c831e82db 0x1ccc33a8bcd078e 0xb64559878f1066) (w 0x7ee1de84fa832f 0x23f447d83411605 0x1b32124c105198e 0x331c3448b03063a)) (q (w 0x21944398871098e 0x924463425590be 0x41465a424984aa 0x9960bc8b1684ab) (w 0x3ea4089810b16ed 0xc2e1c384e48537 0xa7a186c9f50b91 0x2e2a189c0a9042e))))) (q (q (q (q (w 0xd2c45543ad854e 0xf8e7a78aa2877b 0x3e8a1f7cf15120d 0x3a540ba8cab0526) (w 0x83c10b82650016 0x32fc0df420f8d72 0xa3c56381750702 0xdea204c0a904ca)) (q (w 0x358c59983070ebe 0xdea183c6ef0706 0x268a20ec3a11436 0x283442c44af8152) (w 0x2ccc0f081e7074e 0x213c0fb83fb060e 0x2a467d86b904ca 0x107425780af013a))) (q (q (w 0x24642048297067a 0x9941da80a91402 0xcf41e742978d72 0x10263ab8b38860f) (w 0xa5c14e82a116f9 0x1ae410786b1118e 0x181c15f82c8883b 0xa40f9844b0a5e)) (q (w 0xdcc50084090236 0x33ec0e081c302ce 0x2462164c29d053e 0x231c14b82c9083a) (w 0x22cc35c820f0d62 0xa7410b8d6a841f 0x2a45008ae4852f 0xe045af8bd2853b)))) (q (q (q (w 0xb2605486b91402 0x10261e689570f31 0x180c63c441d867a 0x34c2258a0301c6) (w 0x137c37781bf141a 0xed4690833d083a 0x1ae435888c71232 0xe0c164828f06e6)) (q (w 0x28e04e80a3053a 0x231c05e8d2b1add 0x2f62048b7f087e 0x34e405e82a1052d) (w 0x2f46448a32817b 0x1ac4051c20f0146 0x305205ec8b30d72 0x1952069c307136e))) (q (q (w 0x164c6c8420f88f2 0xcf42908652852f 0x124c1598658853b 0xed63ba898a8593) (w 0x144c5a884a71b45 0x22cc3a9883313d2 0x1acc00182270272 0x3e422a8a2b024a)) (q (w 0x3aac44e80df097a 0x129c77f8c80824b 0x3bcc4c489231d5e 0x37c0928b9f01be) (w 0x10762c989da824b 0x262420e83b508ed 0x11da257c005085e 0x262c034819d00ca)))))) (q (q (q (q (q (w 0x17744c48005076a 0x320469984d709ea 0x13747d64065895e 0x40a457643b581be) (w 0x136427884551456 0x387403280f91f5a 0x4941da842f113a 0x1284482406581be)) (q (w 0x145c03a8e48824b 0x12f422a8a2b1996 0xed62ad842f07c2 0x10342098e3b1315) (w 0xed44c481a10b26 0x5c44c484e08343 0x28ac0d085670286 0x10bc1f084bd08aa))) (q (q (w 0xf6c35c83fc8343 0x227407c81a0876b 0xed426b41a180ca 0x19406f80290342) (w 0x37c03280290016 0x62435d84d080cb 0x19406f812d044e 0x15642158f008343)) (q (w 0x27642ee43b588e2 0x49c0d08a491396 0x19406f812d0042 0x10364e585dc8343) (w 0x49c0d0853f076a 0x37c09680210052 0x31f444e41a180ca 0x24143a880f9109e)))) (q (q (q (w 0x3b0c5378a88876b 0x198c3a244718db2 0x49c1da88b308e2 0x4b40108027000a) (w 0x49c2a084551456 0x13641ed84bb150a 0x847b181a1044e 0x19406f812d0052)) (q (w 0x11c46da862c876b 0x7d41784471800a 0x12865e98a7104a2 0xcd40cf881f1379) (w 0x5020cfc6d91d86 0x12840cf862d06ae 0x1d643d184711166 0x13d41da84a9174a))) (q (q (w 0x28ac26c8a8507b6 0x6c013800508aa 0x15642af82270342 0x3d8c093854108ee) (w 0x37c09680290042 0x249a00dcf7100ca 0xc34289419f9fa6 0xc3648c89010a42)) (q (w 0x144c1868fb51875 0x28ac00d89050f92 0x68425e80f908aa 0x37c096822708f2) (w 0x11e4186401b80ca 0x32bc11a430d8d62 0x13d418682370952 0x35c420b84d909de))))) (q (q (q (q (w 0x156400d85ed0d62 0x89c23b8f630abe 0x1409384bd01f2 0x4b40108029004e) (w 0x6e0d0806501be 0x242c10182ab0e9d 0x49e48a88c7109e 0x4b4010802903c5)) (q (w 0x6c26b83dd00ca 0x10bc665401b81be 0x4b64d688b280cb 0x174a0d0cc831165) (w 0x157c0e041e38efe 0x15d44cb4227886a 0x232442188c110f2 0x27e411842359186))) (q (q (w 0x11dc7b182268463 0x6c5e080ab0052 0x30b46b883fc844f 0x37c26e84d707b6) (w 0x8de00d8227000a 0x8dc00d80a51999 0x271465d401b844e 0x922113cb470eb2)) (q (w 0x41423541fb83f6 0x92652c8a5c846f 0xe0c1e380d906f5 0xaae4ba846281b3) (w 0xe6a186c38b060d 0x172c2ec435784b2 0xed61c490248737 0x25c41e98eb50369)))) (q (q (q (w 0x1bb42ec44178f46 0x20c0ac81b288d7 0x12861cf8e8c88e3 0xf3a257cbf30cd1) (w 0x21aa25dc1b11266 0x108443144d783a2 0x2394600884c8843 0xacc0ea8bd689b3)) (q (w 0x13862c985e289bb 0xbc227bc0970389 0x2a0c59e44fb947a 0x144a27fc56d10b6) (w 0x12417a453d89c6 0x1f942de83250b62 0x22ca2a1c9710f0e 0x3ffc5eb45539afe))) (q (q (w 0x119c1f188c88ab3 0xf843ff43e3876e 0x157e0ee89308ab7 0x27922b4c1e71495) (w 0x16564af89610aea 0x232448f830d11b1 0x3fa4377430d9242 0xedc4ab8799115a)) (q (w 0x23a47d084668b33 0x1d6404689b28b47 0x39645be88c68b57 0xaa438389d30512) (w 0x23746448f108b97 0x26c44938c931c22 0x139c12d45ed887e 0x27e419784871846))))))) (q (q (q (q (q (q (w 0x231c67283390bda 0x172c03a807f1c26 0xaa417c85ab1fce 0x24144da870708ce) (w 0x168c2cc89570f32 0x22c042871c84b7 0x23641c18378810b 0x214145823d06be)) (q (w 0xb3c06482f718ca 0x3fa4191831f16fa 0x96c4648c1b123e 0x274c41987330b46) (w 0x150a042c5990e0e 0x1d645eb80870502 0x22e08883b70ea6 0x1240aa80131745))) (q (q (w 0x1d4c57681250a3e 0x383a12dc4c7198e 0x34f469480a90a62 0xa7c1ba83328153) (w 0x2a40e28d3d1c1e 0x34a40548a171a52 0x22da054cd3d1c1e 0x383c69e8af91346)) (q (w 0x28040548d290246 0x383c69480a90246 0x34a43798e0e8153 0xbde6848d28853f) (w 0x2a445390011fc1 0xfe40228da08a63 0x15e458383ff1bee 0x14c407e8a2716d6)))) (q (q (q (w 0x59c0a1886b110a 0xbdc006829f07d2 0x11547078d290bde 0x11605488a71456) (w 0x14c40178df7109d 0x1094213886b110a 0x1f143a187d10aae 0x131c0228a210f96)) (q (w 0xa7c0b38143066a 0x229c5158e0f1a52 0x383c0be88f50152 0xedc4598fad1a52) (w 0x3e44694402f9ef6 0x183c6944045805e 0x25640e240fd9c1e 0x93407e802f1a52))) (q (q (w 0x394c69e8e0f008a 0x34e401780a91c1e 0x1245dc849e805f 0x2c1c59d85510aae) (w 0xbc26385250a3a 0x155c78787cc808b 0x2a6583853308ca 0x23b207ec5210b91)) (q (w 0x241214fc02f129e 0xbc3ac42f7805e 0xfe629185d4876f 0x11c4232ceb90add) (w 0x25844af87510902 0x16d2298c02f120a 0x24143de81d70a9a 0xbc4f741d7805e))))) (q (q (q (q (w 0xbc48b86ee8a67 0x1d4413f8dde8af3 0x227c482882d0eaa 0x36bc48b888711b2) (w 0x1fe430b45ab805e 0x2e3c22d89608b6b 0xbc67a445b805e 0xfa45dc87368b97)) (q (w 0x1d945a9820708f6 0x22422d872b0e5a 0xf04576875302ae 0x17b601789050f7a) (w 0x400a27ec3cb09f9 0x1f2422f85f78a92 0x24344aa89050f7a 0xaaa301c02f11d2))) (q (q (w 0xaae01789050f7a 0x77e4bd81df0ba1 0x157a2b4c33b0ad1 0x3c640ef460f8676) (w 0x11e415541df9206 0xbc10182368557 0xc1c49985bc8c3b 0x39c44ed462d805e)) (q (w 0xbc144464199de 0xa1e01782868513 0xf4a145c02f0515 0xbc1e843d3805e) (w 0xf3601783cc87a3 0x6d20d8c02f0361 0xbc0d941b5805e 0x6de01781b68367)))) (q (q (q (w 0xc8a190c02f0641 0xbc1e74323805e 0xc7e017831e879f 0x1d4a192c02f0649) (w 0xbc49c466d805e 0x1a6e017895e8d33 0x2c0a350c02f1619 0xbc3f546ab805e)) (q (w 0x1b5e0178aa28da3 0x255a378c02f1549 0xbc4ae46f3805e 0x1d0e01788388def) (w 0x2aca3a7c02f1065 0xbc3834753805e 0x1d5e0178b708e0f 0x2d8a3acc02f15d9))) (q (q (w 0xbc41b475f805e 0x1dd60178c488ecb 0xbea3bfc02f12c1 0xbc39b42fb805e) (w 0x16de01785b68e6f 0x3a0a3cec02f12c9 0xbc72f47a5805e 0x1f3601788288f8b)) (q (w 0x2dfa3f5c02f191d 0xbc5a347fb805e 0x97e017825e9037 0x170a410c02f16b1) (w 0xbc32645c3805e 0x1c4601787108c9b 0x29aa414c02f1d15 0xbc386482d805e)))))) (q (q (q (w 0x1c5e01787168e1b 0x1c52329c02f0ca5 0xbc5b34715805e 0x20de0178b049067) (w 0x2ba219fc02f067d 0xbc6eb4839805e 0x21de0178bd690bb 0x3032018c02f0061)) (q (w 0xbc65448a7805e 0x64e017819291d7 0x305a35ac02f0d69 0xbc6184905805e) (w 0x24ce0178b8e9253 0x30f249cc02f1871 0xbc62c4941805e 0x1b3601786cc928f))) (q (q (w 0x2b424aac02f18bd 0xbc1f64957805e 0xcbe017832e87db 0x1bba4acc02f1989) (w 0xbc66446ef805e 0x1d2e017874a92bb 0x333a16bc02f05ad 0xbc633495f805e)) (q (w 0x25960178a9092c3 0x922c0c02f0b01 0xbc2334025805e 0x2de01780b688cf) (w 0x14aa1c7c02f071d 0xbc114452b805e 0x107e017841e8453 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,103375628089504462939537415),(1,113812004331655),(13,14161666199),(18,25840670990353),(21,235851150409750),(22,3793263735438554786575352534868118),(23,63),(24,1196798353319429846262175928238086),(25,1013423725880680583),(27,824251650810216583),(28,65289410679054060817121415),(29,9150666050926625734753),(31,9335047882586253582369),(33,53198934853679317580349574),(34,57495885442121480643095486070796730374),(38,12765664862993681342475),(43,1139532211961094177),(44,1035928528602734689),(45,1139547611097399374),(50,986402128183541899),(53,139104395567159),(54,9335133488915277914257),(55,8301967164614095544462),(60,117578587760862821385158673),(66,614090803521155609589799313440),(69,34456525933561300644003871),(71,932345739924955275),(72,1116978479159509025),(73,6899793937529641377825),(81,5030609566527761580877169369702446),(84,258938448241298791826545500775206501218662569782427654),(88,4665464295148688577252307927875630),(91,1080959577744670752),(92,1139531666031222972),(93,827018908129880225243970019375),(94,8523238029752802369582),(96,547234787217611050929297162374),(99,3357663239873715494941),(105,36573585126058086793404448),(107,116560246309013),(108,93698650796005209822994463),(112,1117019163707097185),(113,123155504037921),(116,136355885326525),(117,132506252378321),(119,114363102224523),(122,56826155056903920744022156),(123,26599393576790701373571086),(126,1585333595798110240),(128,83566574952471),(129,13208413754460270616614),(138,76473708761179823164465352),(140,6899911046515263742099),(146,45084674867222),(147,594280738806873760146414362646),(149,13577366650333038239821),(150,113810125045806),(152,1116979579208007713),(153,87421510361227),(154,1612345298024800329),(156,932347389729431687),(166,103371644007129452095668246),(167,132503030833198),(168,9150566931048664883227),(174,93698613920561147794612262),(175,6369444173129812637842476311650351),(176,222853085496267777941774155791),(177,8265073677565986758689),(182,6936868841489094409861329377149000),(193,837756402579759239),(195,824256598410469415),(196,123709286916303),(198,4243124977508542398470),(200,71281717476027459592656562891572617242),(201,409845160357371918),(203,433321934859509808119773667354),(204,121508719665298),(207,1135043460572610649),(208,8486322022506594091054),(210,6490517163392830109954608512311302),(216,1288047087694594070),(217,1288047087694594062),(218,1288047087694561294),(219,1288046537603203086),(220,66801158357498784466034839),(221,932341340804718745),(227,711654513233231905),(228,1139534413333717165),(231,139104395993241),(233,36574286156376083284811808),(235,29319808788877587429597198),(237,708163969013848120577982316576),(239,106394327572168921727565936),(241,1400672816600842272),(244,3579064710501731868689),(247,222104838832168),(253,623996741244247920398138277935),(261,100616656707630),(263,1657439569421631592),(265,824254950284402785),(266,72845455409661261185933454),(268,916151800548384049514617913360),(275,569514684466248475120794722346),(276,62129386946608),(279,126457730031755),(280,74961665777186334172373024),(281,981871589849776161),(282,7140002459412134470337658932871200),(283,11437526295343385591833),(284,4237642536536581450522740695042061407806259252),(288,9150512881256066441231),(291,8486344547104082747565),(292,76171477306276164394156204),(295,986383987449880691),(298,11437499272096421175321),(301,2332729673507765100721043887349782),(303,563003285641297949),(306,6899902034917492613235),(308,74962293196215708481609896),(310,66524480462880),(311,8486434621845811880075),(313,1116994972370288697),(315,136904298848413),(316,1008908581581832225),(322,1360149213027319846),(323,1360113478899417102),(324,1360113478899384334),(325,1360112928808026126),(328,76473745654660274001789006),(331,1013430326775996573),(332,6494042137350383067271),(333,916110389452040975056248168458),(334,4464621025926079504416),(335,9150512855414859218976),(341,7711148896561473404942),(346,33851841631294956146851856),(347,97318390079534),(350,8892371099300633370793),(354,6288274916705013683695291581448232),(355,995415378376646854),(356,1657386792527863825),(357,8892398120348642025670),(358,8043712744282888683655),(363,1396148323769171987),(368,34456378341592113233592338),(372,102816485367922),(374,102816619585650),(375,102816350888050),(376,819754100241612915),(378,34456525938062699905761286),(379,428),(381,563003285641232413),(382,1819518574713471015),(384,4464621025927287398432),(385,1085495067505189033),(387,11806461176817912307744),(388,1116996623853338792),(389,61479310120983581738149375614789238824),(390,6490995069910590458353652752433184),(392,134702725243050),(393,1040427732599824519),(396,9334894775044343546003),(399,1396146674501828646),(400,1396146674501828630),(401,1396146674501730326),(402,1396146124410372118),(407,74962256262181963698995232),(415,11437526317883373985814),(417,1441184319908610073),(419,79724190687278),(424,824256599686324359),(425,87420772114478),(426,544997681010049041),(427,2250764014361141116938),(428,4464634536726974881824),(429,34758794277445106609111062),(432,18740527172059267785285654),(435,1414163272303001642),(436,1414163272303001626),(437,1414190210337841178),(438,32438948806682),(443,824246153520554118),(455,119854552997938),(456,554663028300166858149860737046),(460,3579078210303484485661),(461,9335092956520511045839),(462,37478951172067865624117276),(469,614085967374930066594666627104),(470,32438747373585),(471,96767157788718),(472,9298001285247925452954),(473,20771641892937597656682705808196436000),(474,1414162721943052317),(475,432),(476,37783396411922744837668895),(477,10551947470165694996494),(478,544961395582771217),(479,1396146674501828639),(480,355810211233259542),(481,17833685210873310782750726),(486,175925887434800),(487,175925887434784),(488,175925887369248),(489,175925618933792),(491,222656742391880),(497,72542264476298513800880160),(498,1085484072322023622),(502,65894057930196371574030368),(503,9298276029017134923869),(506,8560329705973458714759),(508,1585320400517333017),(509,8892371099300566261929),(514,891425031574052344718489354278),(515,1139514622124212257),(516,34088887451696),(518,1013430327178830031),(519,1013430876397707463),(520,139104932864145),(522,131953543487662),(523,1072108970650345744525976395798),(526,1013430326574424217),(527,940931148534666677370927677496),(528,10552465435253220302874),(534,139104932995297),(536,123323420545413213812154397),(539,76473708761179823500034248),(543,136351656902713),(548,111611974221965),(549,85772108693537),(553,86871619592215),(555,594280740356679559741478928480),(557,3579064710499718578191),(558,856757880895007682187455881235),(559,1504246261309063238),(560,1504246261309063182),(561,1504246261309030414),(562,240188478504301524285701414922),(563,62126165450784),(565,9335156013512968044752),(568,86441553765685858700353547),(574,1540294300586934342),(584,508960090314203165),(586,29017319088589939268976656),(587,63145794036039231885188840001519550521),(588,837755302798901281),(590,62266542601553249435058208),(591,3099395317538511470598),(592,842272646657949843),(598,123709286916241),(599,1085497266796888209),(600,136354543018136),(601,136904298438801),(602,65893320060417477521629216),(605,18740564065534770753519638),(608,113644783112542010760650780),(609,1139547055636545569),(610,111611974123661),(613,309514328560137231540076912666),(614,716158662482206859),(615,2914864812663677116442),(616,120410819158130),(618,120410684416114),(619,10200817695),(620,708171223306572491213775298586),(621,1117015862554853409),(622,508940846511677457),(623,9664602161),(624,1013430327178821789),(625,28110587807869520008265734),(626,7504798598752878630140239046606888),(629,7626495532557135621407211329585192),(635,716157013214765191),(636,170160293181939749342874843868129730379782),(637,9335043393282626437235),(638,777520040665255825968759955489),(639,74961554988639898971914270),(640,6490985159134728991235024645242912),(641,927827290380050463),(642,1049465718582886446),(645,7637794320262058107023),(647,55616786497414924738887814),(648,188022394601542),(649,188022394601494),(650,188022394503190),(651,188021991850006),(661,15052980063343929983001),(663,123155772538913),(664,240187873930742777726315520023),(665,16926990841650492131721238),(666,136905372737756),(668,9187437916593593720982),(669,139104932864208),(670,6936814367895350626616154926432262),(672,136903761952921),(673,71946777620075484236431455823002255366),(677,12987070844371908952093),(680,1558296054712647754),(681,837766299258241070),(682,1558296054712582170),(683,1558295504352788506),(684,72541378996557477660852254),(685,109407312994335),(686,1657403835293696079),(687,1441184320109912089),(692,1441182120482643985),(695,1747449987975569480),(696,1080963976328511511),(700,8855274910680699306016),(702,85770296336475),(703,136904298954897),(704,117276946601783268303298598),(706,14315218390085811142728),(708,63140865400600210088290008187105935388),(714,594277112914646985156463951901),(715,121510733349021),(716,9150666024530091565088),(717,1697298636805591089158),(720,1121528813467705501),(721,614090802635603750486079299616),(722,139104395993307),(724,1139527816330846322),(725,72542412077327680983654426),(726,1139540462124204220),(728,1396146674501730335),(729,871585959134056323021737304096),(730,15053047625036465766440),(731,29319845686869884500394006),(732,856757874586225719177231212575),(733,2454456317570733495196165209276422),(734,1288059732145463310),(735,1504258905759932430),(736,132506252435609),(737,3579078221848289452046),(740,12987052816778656350240),(741,32989040082969),(742,103372308143979643743551510),(743,846818694760563553773871104055),(744,1585320401323098144),(745,1585320401323032608),(746,1585320401054597152),(749,136905372737755),(757,1117026862100791410),(758,1967589343913550875705974261465106),(763,103366958025214777635758155),(765,13208337187767436369967),(766,1139534415481421978),(769,594280739692173385789124313168),(775,1441184320042803225),(777,103916399558813),(780,96768163692559),(781,132506252345520),(782,11437526317883374034969),(784,37783101264010418793480221),(785,8043618172539943247899),(789,1085491219147202705),(790,4464382312054071222286),(791,1540350377290588182),(792,1121528812326428718),(796,4132561606655254822952),(797,901317066687058524539715936288),(800,123708950945945),(801,12766061198457352970266),(802,8855504620655008465011),(806,307045703955184262902547415072),(809,4464621025927824343072),(810,1657386792527921232),(811,1657386792527921200),(812,1657386792527724592),(813,1657386792259289136),(815,66801232121941137644748947),(822,17594266599438),(823,1139540460714762354),(826,11585073225236054728730),(829,4575283467173063131176),(830,16443400306),(831,16443138162),(832,134704335839346),(833,14161436786),(834,1099002567986659442),(839,96217939026059),(840,4612231016110881308731),(842,931043344219167655751412285492),(843,162181455118376),(844,68722698223645),(845,53332488683552),(846,139104664068210),(847,134704470073458),(848,1441220603993653277),(849,1139547611030061237),(852,9335169523759611019379),(853,563016481593032760),(854,91280319496422626523660302),(855,68312389427989571186147442),(858,563003285104230429),(859,1540297597712261145),(861,136354878374003),(864,1013431426153570446),(865,4132561606655254863912),(866,1693419988130267224),(867,1693419988130267192),(868,1693419988130136120),(869,1693419987324829752),(870,63779392602162),(872,563003285842886688),(875,30790016974870),(879,7627097172625338603273428251639856),(882,9335065914029274144883),(883,1711436585663037500),(884,86871888756769),(885,1711436585126035516),(887,4026990624),(888,66524144877593),(889,413),(891,66528238829624),(894,1085491219147604110),(896,1008919576832491553),(897,103366643671197),(898,123322756462633710919475270),(899,424),(900,309521584070576447957808676896),(901,15032655903),(902,4169432579003828797472),(903,1441220604195176480),(904,544997684231733304),(905,120408268595339),(906,9335043359741414146080),(907,508960090113040416),(908,436899197003218973),(909,4169428074854378496017),(910,213856219643910),(911,1035941727305842822),(912,216055242899462),(913,216057524879400),(914,218254266155014),(915,213308745809960),(916,34456525915544702910005266),(917,222652312666118),(918,224851335921670),(919,224853617901608),(920,16643465271),(921,3449143),(922,542274563620424977696712343667),(923,53332488618016),(924,3547451),(925,9298275992726473170974),(926,9663946783),(927,10604380193),(928,927828394858102817),(929,4612231017761558331496),(930,932341891634348167),(931,981898531509198990),(932,3383583),(933,27808651527870649867649046),(934,132506251927705),(935,420),(936,3514655),(937,416),(938,32989308600346),(939,15090724699382107717642),(940,17594266632214),(941,213310893555784),(942,842266599142613106),(943,10551893412126692425745),(944,3186983),(946,517970588104065103),(947,3186987),(949,2140020494574620327942),(950,1139543211641249949),(951,463901001343385614),(952,31132791689943105130586126),(953,3547439),(954,1441220608355901472),(955,3186995),(956,1085468127255675049),(957,106394770266998493036683296),(958,3350835),(959,53332220182560),(961,69521278340611850659545222),(963,3547447),(964,36269877760486248263516184),(965,3350841),(966,11843327642267988451354),(967,3416379),(969,113810125013127),(970,932347939015188526),(971,15906513073),(974,544999334170386520),(975,1085468127255666827),(977,3547457),(978,91284893901607603404111910),(979,113811198828691),(980,37480131907821365445066780),(981,7464233779847732961745848897241160),(982,224306009833544),(983,3285347),(984,1121499673859096746),(985,826972057088732343383112613958),(986,3318091),(987,12987070831177367224352),(988,34155733468823776454246414),(989,3481935),(990,3514703),(991,8043618185727237677083),(993,3383639),(994,6125438744705404038538038238920710),(995,15033679905),(996,3514711),(998,563016481593065532),(999,3383643),(1000,3416411),(1001,927827290380279867),(1002,3514715),(1003,27112816739),(1005,1441220604195176496),(1008,824246153520488582),(1009,139100771573917),(1010,1288059732145463322),(1012,911191878703055561616668893287),(1013,544988887400448032),(1016,139103322054813),(1017,3449191),(1018,3481959),(1021,4026925088),(1023,48383209693215),(1025,1013423729169129617),(1026,463901001410535438),(1027,9335043359739669119001),(1028,828762947891413043),(1029,74962293182698311858643142),(1030,3449203),(1033,792726452680319022),(1035,222659225526348),(1037,26391433527334),(1038,8855419042361449373723),(1039,123155906789409),(1040,436899196801646618),(1041,76171477306276165937881288),(1042,9335169526511208890573),(1044,6125540256393235927987932551790632),(1045,4612208498112677388350),(1046,66527433523256),(1047,57128644878783260614418486),(1048,940939013525403965817992208413),(1049,11807033199947459985440),(1050,931042139757982528365619109949),(1051,50583642456090),(1052,63228093358106),(1056,6936818045460759527558),(1065,544974040973123606),(1070,10551893412126692392977),(1079,100948737442090797922213902),(1083,3758489632),(1092,931042135182645058132087799841),(1095,1008919575892967457),(1096,819742001720664094),(1099,684626315781218328),(1104,15033565217),(1107,56630755057686),(1108,1085494517749383337),(1109,30789479956497),(1110,1441214007192444960),(1111,1035907085977788447),(1112,130306826412147),(1114,9187564032779678744752),(1115,842273747041992855),(1116,9150404799259163983904),(1117,66496786850569307779317894),(1133,1072109273214080734491128037431),(1141,2914851306263915266079),(1148,11806425148020893351983),(1154,8080367511959618453526),(1159,120409141239967),(1163,1080966175620202557),(1166,1288129551133827098),(1169,86871620321313),(1170,10470228001),(1172,8264852966541709492246),(1173,12322934004627232383050),(1174,14832836817),(1175,981898531710288010),(1176,1441184320109936669),(1177,5906153494),(1178,136355549855849),(1179,4612231017210795745342),(1180,554644894634251570999745314846),(1181,10603995169),(1182,11585118278274758623263),(1183,3449209),(1184,1072090530547072879362278940701),(1185,124528251687765580106170393),(1186,8264979067335235330075),(1187,76169927396920719559032864),(1188,3246942239185514520602),(1189,981870490875019297),(1190,1008908581313396769),(1191,544988886594994208),(1192,13872496542763753201752),(1193,8486484160886587252763),(1194,508963388043436046),(1195,1035947766431997966),(1196,1080959577744703520),(1197,32989308665882),(1198,544999332492271641),(1199,409860003831472142),(1200,86446239720617418101612558),(1201,1139531116342124698),(1202,1441288232414609440),(1203,554652149554246332428383944730),(1204,1103505618529640563),(1205,981871590655082529),(1206,842272098110136459),(1207,116562259992721),(1208,3547423),(1209,12765556771658379026443),(1211,11142297321521979711530),(1212,777461103502407765788356649006),(1213,8855419025868775497821),(1214,680077632351952946),(1215,1116978477548412987),(1216,623996741465770981068261556284),(1217,114363101986887),(1218,10469253151),(1219,1139547611030315221),(1220,10604478497),(1221,123155906691105),(1222,950359589014364275),(1223,932332544308953226),(1224,842271545871089778),(1225,1013423728900579470),(1226,1396182408629731366),(1227,12987016787981905428497),(1228,1035914782559707169),(1229,123709756252314),(1230,3357681261970483920902),(1231,1918668573440794230794),(1234,6936818045462168944774),(1235,96723215973965194959642656),(1236,132506252411087),(1237,1139513522008596634),(1238,113811198828698),(1239,139102919286941),(1240,139103321661585),(1241,15975096566455256473614),(1242,3514721),(1244,34758794277445106273533967),(1245,85772107784223),(1247,15033630753),(1248,990912328840626290),(1249,87421711769734),(1251,68723436552224),(1252,139103322177743),(1253,1013431426891784399),(1254,139103322103961),(1255,139103322218696),(1256,1139531116141191322),(1257,3481903),(1258,8855364976076176875535),(1259,932332543839166598),(1261,123709823770777),(1262,927825094242934862),(1263,120407194820742),(1264,3383607),(1265,1008926173902356513),(1267,9335065931624279081170),(1268,3449175),(1269,8486484177936132464844),(1270,12987052816778052313120),(1272,139103053766856),(1273,1117015865104736310),(1275,3416445),(1276,1117015865104793657),(1277,9335137990317962666160),(1278,113812004135051),(1279,34456525915544702910005271),(1280,102815008776326),(1282,34456636623030742931537938),(1283,12987016787981637378080),(1284,96217939001483),(1285,87421510426771),(1286,102815008759955),(1287,986403780940742794),(1288,788217356501565579),(1289,842269348257251467),(1290,981868287690743863),(1292,932341340804694166),(1294,1085463728135282833),(1295,842273747645841542),(1296,12618090917005437296662),(1298,515045625596326953935000191002),(1300,5030631862445306618670890688569376),(1302,138550948626493),(1303,1035930179346415677),(1304,9335137995815923720368),(1305,16912711741),(1306,13208413754460270542886),(1307,10551947470165694996502),(1308,8265123215508995563547),(1309,842269899086766219),(1312,8892344074404670046384),(1313,3481969),(1314,5801323809674264364125649811922976),(1315,1135030266030686301),(1316,1040445877024571527),(1317,1441182670238515217),(1318,13577348635934461648913),(1319,8892393620597305336007),(1320,6936818044912748806259),(1321,981898531508961418),(1322,8043712770123626700938),(1323,1135039612819210412),(1325,36573880323514957748928556),(1326,76171477306276163790143656),(1328,94018915745931),(1329,846779546565034131),(1330,9298244508215709925551),(1331,8486484158686758821927),(1332,3039543),(1334,102816753819802),(1336,842270998531358858),(1337,100615985488010),(1338,842273747041992818),(1339,1918659564040838266886),(1341,69521278340602505079373983),(1342,120407194837134),(1343,3416435),(1344,113810124955694),(1347,13651153631026661179442),(1348,837765749099577482),(1349,136349642858551),(1350,132505379938511),(1351,123709555286161),(1353,931005871429744086342015844406),(1354,927828394321231905),(1355,1117027412326383731),(1356,120410348970131),(1357,3579064711052024610838),(1358,123709823811729),(1359,1085463728604979342),(1360,936862532618076299),(1363,8486322022507198136366),(1364,788221204657979531),(1365,837765749099683982),(1366,9335169523761758765171),(1367,1139542662221308018),(1368,96768432914478),(1370,1085481323139809415),(1371,819738705199775887),(1372,68723436568618),(1374,986391134678106271),(1375,1080987069696835665),(1376,9298086821201158496334),(1377,123709756735695),(1378,1085491220020134095),(1380,113810125037703),(1381,931043344219167655751412547668),(1382,131951059410991),(1383,1085494517279613073),(1386,1117016416606290072),(1387,936862535503962271),(1388,113263322407050),(1389,114912791191690),(1390,9150670557827942711496),(1391,1139540462795399282),(1392,136904298930380),(1393,87420772081710),(1394,103366643671194),(1395,123709890977992),(1397,1139544862251253969),(1399,8117553797312655491187),(1401,15101296841),(1402,9335169523761758806131),(1403,8486186851289478258712),(1404,6899911046515867771027),(1405,1139544861244612796),(1406,3579078226247946592285),(1407,936862535235395729),(1408,3383355),(1411,27506161805062804009533446),(1413,990912328639299788),(1415,15906611389),(1416,986391685037965471),(1417,846779546229653676),(1418,9335169526510537777267),(1419,6899902034917157068915),(1420,123709622419609),(1421,132505110650929),(1422,6936818041062712983666),(1423,1135039612819579088),(1424,10551803340134145040406),(1425,1117024664016519257),(1426,62871780418786778531545202),(1427,1932087675817869326),(1430,981863889644036125),(1432,1842004685268148230),(1433,76473708756653131980701811),(1434,986391132329042035),(1435,986401580642582675),(1439,114363102478471),(1440,9335169517714377220211),(1441,1013430326574817395),(1442,990912327095312498),(1444,1035942277397692616),(1445,1035948324778795213),(1446,130307229155533),(1447,13208413754460270772294),(1449,224306882355276),(1450,986403780672577675),(1451,94906506713487256108621874),(1453,224852208443402),(1454,15101239504),(1456,1139544861982859464),(1458,11806425144171730042905),(1460,871584748658467005220858331168),(1462,981899081869263046),(1463,1135039612819472588),(1465,224858516987944),(1466,109412078436487),(1468,123708816728209),(1469,95669055742095),(1470,66524144861216),(1472,517946946456313882),(1473,981886983818403975),(1474,1135020366264647741),(1475,13872514559911175979064),(1476,132502963167313),(1478,53330340937759),(1480,72846267147485090988753072),(1481,626472622171535567917967384691),(1482,1139531116543705242),(1483,1139544860908806301),(1484,792727003308638254),(1485,409860003831472150),(1486,100615985438855),(1488,9335169526510470668403),(1490,9335174029560409325768),(1492,12765709898993713274909),(1493,128104447197230),(1494,139103053611165),(1495,6936818041062914310258),(1496,846779546564911218),(1497,716158662817693830),(1499,6936818041063652671602),(1500,1504253408134668358),(1501,123624987840968476690931730),(1502,1135039612752502985),(1503,130305953980587),(1505,6937411063155531667581317725913119),(1506,6899865994574192230514),(1508,1134992876326101023),(1509,9334894772295564476554),(1510,517946396431958042),(1511,1139531114798792861),(1512,9298276019114752237646),(1513,6899902032168378056819),(1514,91282385720947998554710030),(1516,9335169526510873321587),(1517,1085463729074856075),(1518,132506252443860),(1519,11806479223655571611689),(1520,8486322008206566809616),(1521,225330477507074490446970544146),(1522,1540294299177181203),(1523,12986944727088460570656),(1524,8080601730480216293491),(1525,76472860111863345051172979),(1526,65289816507438526236926088),(1527,1139544862318362829),(1528,119861331747017),(1530,1135039612752101545),(1531,1139547609687875765),(1532,6936818046562150465651),(1533,1504317179809054734),(1534,130868396936808676827742222),(1537,986403230916870298),(1538,1441184320109928477),(1540,113810125045905),(1541,1035947225267167434),(1543,1139531116141191283),(1544,103366643605651),(1546,1585333595798208544),(1548,1085463728806281351),(1549,8855473083357954695207),(1550,14020088512500852293692),(1551,247715023680618510),(1552,224857711607857),(1553,12987016787981905813536),(1554,76170628652453336196546705),(1556,9298280541962209190092),(1557,111611101716619),(1559,10551947470167238508575),(1561,1135039612819472587),(1562,106394770266968805148852256),(1563,34759975017691208860557334),(1567,130306356682952),(1568,911196410293036462894704099358),(1569,1540294300586934294),(1570,11806479189566281744401),(1571,9150598490336823730328),(1573,563012079787966481),(1574,100615985512595),(1575,3394610782213591580694),(1576,9150593986731289845789),(1577,123709555335313),(1578,1085495068377948360),(1579,1085494515534741673),(1581,9335137992516986142927),(1582,139103322177693),(1584,100615985504398),(1585,28723388447),(1586,213308745850927),(1589,1013428677374443677),(1590,222104838873135),(1591,1013424829015400495),(1592,102816485294234),(1593,1139531114798727325),(1595,792729753027223687),(1597,8892380109248801398926),(1599,932356186829086859),(1602,2454456317570696588192820861599775),(1603,120960977551507),(1604,102815008792718),(1605,120411087610010),(1606,936862535235526815),(1608,986401580642394259),(1609,563012079788089376),(1610,9150598491436939378840),(1611,123709823770769),(1612,9334894774494520754291),(1613,83572547854352),(1614,121510599188622),(1615,932341891634348177),(1616,1049453076279804103),(1617,109413622153383),(1618,1008926722719072289),(1619,1049465169229701254),(1621,103366643761299),(1624,97315167920157),(1625,986399379404505203),(1626,11437499272096421175318),(1627,9335169526511208620205),(1630,9334894770645156020338),(1631,98416425255046),(1632,130304208887976),(1633,1116978477548183583),(1635,517963990832758806),(1637,986402131404865678),(1640,31131758528153741401669642),(1641,13651113095329869160503),(1642,164380478373928),(1643,66499000698567076326113426),(1644,123323420671523352985853984),(1645,11437499272096421175334),(1646,5829873738865894187050),(1647,53330273763357),(1648,136343133224992),(1649,1139531115805270173),(1650,544997681010171936),(1651,100065759912075),(1652,1950084479322415121),(1653,8486511180284925698087),(1654,1135039611141693582),(1655,123709555335325),(1656,1657386792527724591),(1657,8043712773423704948874),(1659,62126433886240),(1660,121510666264714),(1661,1859699),(1662,128108541304966),(1663,126458401448070),(1664,1116992773347541015),(1666,927828394320977935),(1667,9150404799259163885600),(1669,1540279456575709215),(1670,1008892086827352125),(1671,102815008792726),(1672,7600896314770914394139),(1673,8855274911783164182555),(1674,9335137989766931775669),(1675,164378196393990),(1676,96217938968711),(1677,96217938993287),(1678,1080950781652107297),(1679,1117015867520663641),(1680,96217938935951),(1681,138554371571901),(1682,4243030392569445408790),(1686,986399381686542483),(1690,1135026963334570077),(1691,788217356300263559),(1693,842273747042099354),(1696,102815948431406),(1697,8264857502583775559738),(1698,9150593952648576835612),(1699,8892344070006086434985),(1701,103371644061172647422713878),(1702,3408030),(1703,708167596529302768272017711126),(1704,5111736710019457214804648511569964),(1706,31132865476919398894919697),(1709,9298172442927037055132),(1710,98967926169768),(1711,103371644007166290231492690),(1712,3357681263619953197062),(1713,1139544862250991788),(1714,9334894775044209459368),(1716,15436726343),(1718,68722698215453),(1720,1892466),(1721,1135030815786868892),(1722,788223404620783751),(1724,1540357521901477910),(1725,132503232192558),(1726,13577348635934797389871),(1727,837766299459616934),(1728,13577348635934797389872),(1729,1135044011469701289),(1730,8892344039765488893968),(1731,93469629595694),(1732,1139547610761617589),(1733,1085491220020134100),(1734,138548934844507),(1735,1139543212715114672),(1736,990912328639144093),(1737,8892344039765488967711),(1738,96766553079847),(1739,157785422086166),(1742,1116994972370542650),(1745,136354475475033),(1747,15033630809),(1748,1504280897536000079),(1751,1080950782457413665),(1753,132506252288153),(1755,131957301805227),(1756,12618036862264231256095),(1757,1116994974383554617),(1759,1139543211641364653),(1761,1121528814205788361),(1762,87421443252359),(1763,120407194837127),(1764,91819892392071),(1766,8597218666330316988586),(1767,12323460989004412477454),(1768,1558357077675171922),(1772,96768767614991),(1773,27381350499),(1774,1135033563760001095),(1775,10551803340134145040398),(1776,74962293209700666021634215),(1777,100615985537171),(1778,69521278340611848713355398),(1779,69521278340598655714672774),(1780,1035941725427040427),(1781,9298276032309361516649),(1782,87421241925678),(1783,15200626076826045120544),(1784,100615985512601),(1786,7600896314764337471503),(1790,1035911485299933273),(1794,824246153319178382),(1795,103371422700243763445039126),(1797,62871780364736984255660168),(1800,11806479219253095694365),(1801,1116992772810154000),(1802,123709018439833),(1804,1139540463198101692),(1805,842273747646120104),(1811,72845197015616696140071048),(1817,8080516174183870578843),(1818,1035941174596657182),(1819,11806461172968749006865),(1820,1139513522210095258),(1822,846779546028318867),(1823,8486430115490425069607),(1824,1116992771199328279),(1825,1139534415615582346),(1826,85765866643483),(1829,85768417288283),(1830,932341891634372743),(1831,6862981525173181931655),(1832,79172421165135),(1834,100066162573335),(1835,34758794281953104350142490),(1836,9150620988537844391975),(1837,1085495067438088337),(1841,1932107468168167494),(1843,1504317188130594886),(1844,12323460919185424113678),(1845,126447528566823),(1846,1558308699096301594),(1847,1441290423183540272),(1849,1035914785915191329),(1850,136901614207129),(1851,932345738851205255),(1852,76473450488742895968469198),(1853,93469830922286),(1855,132503030800430),(1856,8486497689284770390216),(1860,36271648864101102483046444),(1865,87421711753363),(1868,96217939001489),(1870,716156463190515850),(1873,1035941726232346795),(1874,87421711687819),(1875,716158662213771398),(1876,139103322112157),(1877,100615582834826),(1878,1751932692720738310),(1879,123709554925713),(1880,123705595469969),(1881,12322780866295170981919),(1883,1035951624051876045),(1884,1751930493697449994),(1885,146092642294823502133145452550),(1886,1139543208688459933),(1887,3025581310300999901198),(1888,55011954670742183938793606),(1890,139103322177681),(1892,1013430876934668495),(1894,1819479541178261514),(1895,1918682085339187970058),(1896,9335151503315935133873),(1897,13872496542763753201720),(1899,17833574498879822037737478),(1900,1121520017106231513),(1901,14353179240691772743718),(1902,2066283061724913590298),(1904,136904298856652),(1905,1121520017106133149),(1907,503638508511097501598698292581171825311783),(1908,1000367381845531651190460612648),(1909,1823983689688825871),(1912,132506252443793),(1914,1085495068646301872),(1915,139104395993304),(1917,1085494517279621265),(1921,86441553765684210439553055),(1922,1918682085888138297359),(1924,14630674515),(1925,3506223),(1928,1116992773615460380),(1929,16643792985),(1931,10551893424771143294993),(1933,8043483056850581823504),(1934,10552240221735203635231),(1935,79170139054095),(1936,12214804537),(1938,96768164479022),(1939,12214067223),(1940,1558308699163549722),(1941,96768433111086),(1942,1139547609620979900),(1943,1666451716680081458),(1945,702640715096104976),(1946,842267148361449518),(1948,842268248410013742),(1949,113252852031503),(1953,8486150848334338334799),(1954,1288129551133827086),(1955,1932144297847808014),(1956,12322933991431280402446),(1957,1121528812259319953),(1960,8043428987816060264527),(1961,9150566947541339070491),(1963,1540284403572727833),(1964,9335137985368885264541),(1965,936862535436583047),(1966,8043712753078981705863),(1967,1139525618113151153),(1968,126457729998987),(1970,3099395317540793491503),(1972,1540347077950373967),(1974,10469482555),(1976,2039922),(1977,9664077871),(1978,8080525187430506422427),(1979,17833574521401668465287174),(1982,981884780364947479),(1985,932332544376094855),(1986,10671570967),(1987,1139531665762771132),(1988,136904298954905),(1991,534854177456143733032746188953),(1994,100616522227758),(1995,123155772473377),(1996,1085481323139833991),(1997,16106528815),(1998,1693419987324903479),(1999,995412625906122888),(2000,1117005969499996217),(2001,6936818032266620067982),(2004,13651108582384392953911),(2005,363972205124414193641091039238),(2006,1499250),(2007,1135039612819316912),(2009,1824007880823758854),(2013,188031051546646),(2014,9298275989428407902297),(2015,1117015865373171770),(2022,9298140900131283918875),(2023,12323460989012868202510),(2026,1139531664017686696),(2029,8117553800061904306330),(2030,131945422250016),(2031,8043708259925788049435),(2033,102260688543771),(2034,119859249930267),(2035,1116992773749678110),(2036,1117024661197946937),(2037,986388934379577478),(2038,824246153520496785),(2039,100615985537169),(2041,824246153520431238),(2043,986388934379520134),(2044,120408805466257),(2045,932332544376094859),(2046,11806479223651947700256),(2048,10201538649),(2049,1540287703315791951),(2050,981863889644167215),(2051,74962256266685568695599248),(2052,113811735699591),(2053,716157012946329734),(2054,8043618171438351753274),(2055,76171477306276164662591656),(2057,123709756219537),(2060,123709756498077),(2061,139103322202320),(2063,6863013053119621095596),(2069,9298244507668504617179),(2072,837765747488931879),(2073,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a227cc02f09f1 0xbc26541e9805e 0xe4601783908997 0x201a310c02f0c41) (w 0xbc38c4807805e 0x20ae017882a8e33 0x8e2267c02f099d 0xbc45c4239805e)) (q (w 0xd8601783609173 0x24da4bac02f12f9 0xbc3564937805e 0x253e017894e8d5b) (w 0x23e222ec02f08b9 0xbc4a148f9805e 0xeae01783aa9287 0x89a4bec02f1a0d))) (q (q (w 0xbc24e4227805e 0x34e01780d2893b 0x74a14ec02f0539 0xbc18341d3805e) (w 0x4960178124860f 0x331a4d0c02f1a49 0xbc0cb49a3805e 0x16ee01785ba832f)) (q (w 0xb12204c02f0811 0xbc64242c5805e 0x31e01780c6936f 0x8da07bc02f01ed) (w 0xbc20b4237805e 0x11c60178470882f 0x136225dc02f0975 0xbc26e44d9805e)))) (q (q (q (w 0x13fe01784fe89bb 0x150a280c02f0a01 0xbc2ac4543805e 0x165601785948ab3) (w 0x168a186c02f0619 0xbc04245a3805e 0xbe017825a810b 0x306c1db87870645)) (q (w 0x188a12dc8c91166 0x28040494623834e 0x1cd639a8bb08127 0x35fa29ac5a10a69) (w 0x7341cc45a19c9e 0xf441b182868733 0x1e8c3b981b306c7 0x26f678583b70ea2))) (q (q (w 0x10bc0048f611965 0x364c37449c59f5a 0x1ae44e249d99316 0x27960a48754938b) (w 0x1fec1e782b31c25 0x332a4f7c3b70f46 0x1c7c63f86051552 0x29e2178005014e)) (q (w 0x18160888d970fc9 0x24e67f389391145 0x2462496c92d1fb5 0x246c46388d71ffa) (w 0x2462501c7a313eb 0x2544c54a178f9a 0x325250dc065014a 0x6742ee827709ea))))) (q (q (q (q (w 0x10bc20e85930ac6 0x15650d806500aa 0x276c4e5858f1c29 0x25450d8055038e) (w 0x49a02ac065014a 0x3d1444e41279e4e 0x71e7a382f6833b 0xf941f08ebf118d)) (q (w 0x19404a8075024e 0x159c27884bd00aa 0x22cc4e2842f0ad6 0x246598d71014e) (w 0x194052889d085e 0x10bc002871e80ab 0x1d62032c05500ba 0xb6c19241279e4e))) (q (q (w 0x73425388d287cb 0x26e403d887b108a 0x11cc0c08143183e 0x44405388b302e2) (w 0x15402e842f118e 0x35c403240a7938a 0x194053889c80cb 0x2272032c05502f6)) (q (w 0x49a053c05502f6 0x15405380650286 0x1fc1434055938a 0x1fd43834065854e) (w 0x5c61c186ee814f 0x1b5c17b86710055 0x5ee1a0810512ba 0x736200843b09c5)))) (q (q (q (w 0xcf436486710641 0xe2c36f88dc883b 0x1bcc20488011032 0x138e54488b2885f) (w 0x21dc1ca83490e4d 0x1bcc3cc87750ff6 0x13d67288dce89e3 0x215a04cc099153d)) (q (w 0xcd440445638e1e 0x5822c7c3cf06d2 0x19c651083e917ca 0x1b7e439834b124d) (w 0xda22d5cd130b55 0x21b2404c367009e 0x7640e889031d62 0x257644f8daf1a3a))) (q (q (w 0xc764ad831d0eb1 0x267a3c6c78d07a1 0x2f344af83870096 0xcdc19c82d912b6) (w 0x26e603b8eb8933f 0xdae1c6836b0dd5 0x2a1c6cdc90015 0x76444949c59d26)) (q (w 0x3b471383de9397 0x15b441c40ed822e 0x288e28d8b069437 0x132e1cb84cb0ff5) (w 0x289e1f48b2705ed 0x281c17c840b1d11 0x1e643ee83d107a6 0x28f63cc89649457)))))) (q (q (q (q (q (w 0x26d423889ed08c9 0x6443fd44658ea2 0x318c34d8737171a 0xea45d68d148323) (w 0x29662b68714947f 0x11ec23084390e6d 0x22a252fc2f70f7a 0x98c5154a6b8586)) (q (w 0x1faa32cc65b0cb2 0x1c742b747eb90de 0x117c23080130806 0x100e23881550a9a) (w 0x11c475c85850a61 0xad222fc2f70ea2 0x26541c28387043e 0xc92230c30716fa))) (q (q (w 0xf0c3aa45318f0e 0xda61db873906d2 0xeda1e1c57d0f99 0x153667585318a62) (w 0x23fa2b7cd211165 0x213a2bec84d03da 0x234a2c2c86b03ce 0x28b45c0486f9396)) (q (w 0x28ae0f388449397 0x224a537cbc91149 0x22ca53cc87b0396 0xafc4594a838142) (w 0x107e20f86c6950b 0x2a2670981d51fcd 0x10e0f984150085 0x7ce15489b3076d)))) (q (q (q (w 0x270c0df81171d4d 0x22840f288851b8a 0x7962e287c7137e 0x1f745cd8be708bd) (w 0x40c419244158de6 0xedc336878700ea 0x26fe49a882c9143 0x2a463bf8b891059)) (q (w 0x259436584791635 0x26d43cc88190b92 0xc5c65a878513c2 0x79432989150d7a) (w 0x1b2e0aa87588b93 0x2eea3c2c2d90649 0x17b2551c1090a1a 0x32d419281530442))) (q (q (w 0xcd437742218fca 0x2a9662188fa8bdb 0x22fc46087651189 0x296652c869a9553) (w 0x39ca22dc45b0cd9 0x4d2559c741114e 0x4d66b0872d1bb6 0x1ccc4f4841d0a25)) (q (w 0x26dc731441d927e 0x10fc36b49b798c6 0x12421d853c9577 0x1a6c3e484010026) (w 0xbdc49987590cda 0xe464d1839111e2 0x4c34d81cd0efd 0x144c3ac866d0092))))) (q (q (q (q (w 0x238c28a82f70f92 0x4e17b88a70f92 0x4c472845b11fd 0x7360fc83228027) (w 0x1f2423e840102d9 0x5b617b869b0efe 0x10060098e351265 0x144e4d18d4b11c1)) (q (w 0x2aa43a7810513d2 0x6cc0288a268a7b 0x1204801818d0106 0x25c44f487bb1772) (w 0x1c1c34d877f021e 0xfa445383b70e9e 0x24ce4a288f080a3 0x1f5a4a2c3c512f1))) (q (q (w 0x107455247d79f66 0x5ac250497993d2 0x1e1608887848943 0x27a64628f171099) (w 0x308c24384391785 0x194c44f44399256 0x30da495c8a31fce 0x2d6c5a94aa58222)) (q (w 0x20860b6802f1042 0x28f2554c7651ea1 0x14445f4a3d8de6 0xae41234ac78222) (w 0x4945dc818c848f 0x23b461183e90112 0x1ef437987dd1646 0x12428f852105ee)))) (q (q (q (w 0x243215cc66d0eb2 0x308a568c8e50e2e 0x121c2868aa30e0a 0x1f7459182b911da) (w 0x148417b87bd0de6 0x1c164db88f48573 0x6324dbcac70801 0x123c3bf4aa39bde)) (q (w 0x10045638ad095a7 0x271c4a2870e8803 0x1d4c3c786f30f32 0x233461788de8ea7) (w 0x4445104ac791fa 0x2bb6649875295d3 0x14640d48a1b0bc5 0xbdc3e4847d024a))) (q (q (w 0x1344af45e3898e 0x230c45e87bf1042 0x24ca026c2f70faa 0x13408887e5005e) (w 0x232a017c2f70ea2 0x23d2026c8c50c9a 0x20864428f1315fa 0x1fea15fc2bf095d)) (q (w 0x280c1db44af8542 0x23b442e88549407 0xbdc4a787511146 0x2bc6290824090bb) (w 0x228c476824108c5 0x1dfc4a787bd0a1a 0x23b2231c2f710ba 0xb12286cc23182a))))))) (q (q (q (q (q (q (w 0x3e6c14442c58d2e 0x21e41cc88c08d2f 0x11642aa4399917a 0xd2c2af44598e6e) (w 0xe661cc88c28abf 0x6cc2808e4b08b1 0xedc3e887510f46 0x69c40f8d4d05ee)) (q (w 0xe24183485d8c46 0x234447d887f0f46 0x207c1cc885d076e 0x9021ccc6b9034e) (w 0x127a42ec075153e 0x2a4433685290112 0x21dc4f682a108be 0x1efc5f38dbb11ba))) (q (q (w 0x26d4499815b02aa 0x127e17b875108e2 0x237445e89ed08bd 0x1efe17b89b517ce) (w 0x24644f6845f118d 0x1d6417b89b517ce 0x2a7e16c846088bf 0x117c46989071186)) (q (w 0x1d44325849f0ebe 0xedc3c387a305ee 0x233222fc6b904f6 0x11641f7857308ca) (w 0xbdc3a881b30eb2 0xcf47be89a087df 0x117c46888fb1182 0x11660d387c70d72)))) (q (q (q (w 0xbdc3a883bb11ad 0x1f1c22c88b3011a 0x74c104445f834e 0x1d8c30b868b070a) (w 0x1c843fc87ad18ca 0xa9400a872d0e3a 0x10a400b8eb2802b 0xd9477487b50e56)) (q (w 0xa9415180150516 0x353c1b1815702a6 0x23ec4f68a5f099e 0x117c47889e311a2) (w 0x1dcc22c88b3011a 0x1d443de89b50f46 0x353417b83b714fe 0x115432585ef034e))) (q (q (w 0x5e3df88d2802b 0x24644f68415118d 0x3d620a9c2f7136a 0xc1c56783830b52) (w 0x54c48388c31096 0x127c3ac875f002e 0xbdc3a883990d72 0x5600a83b70f46)) (q (w 0x3bec4548a3f03ed 0x1fac15084791d7a 0x75c46e88451366 0x2342678f031266) (w 0x1d443de80151166 0x561cc82f7076e 0x5c4fc870f1211 0x3f8c3ac86b907de))))) (q (q (q (q (w 0x1e8c0d38d4d0fa2 0x69c3e38015076e 0x26c4080401591ea 0x231a00bc8cb0482) (w 0x1ae403e864b153e 0x1e643c386b9002e 0x2e6c4af83b7099e 0x56c00a84551602)) (q (w 0xe2c33a401791ae 0x3b3a0abc8cb124e 0x337437782d50446 0x1e3c5168b570ff6) (w 0x1d3408041d79a9a 0x133c5cd81d7118e 0x69c4af808302b6 0x5446b80170d72))) (q (q (w 0x15b428c85b8802f 0x177c2f087d10f92 0x276425b8d4d05ee 0x35c400a81a7002e) (w 0x7443a68864802b 0x23d200bc1a712d6 0x87c1624015802a 0x8264d8884483af)) (q (w 0x2db210fc5ef005d 0x1464463855b17b2 0x239c10f84a50736 0x23ba10fc0150d72) (w 0x233c47688bf1ffa 0x21ec3208d9c8483 0x231c5d48d0b185e 0x90401784c7158e)))) (q (q (q (w 0x1f443a887c90f46 0x1ae46a682f7076e 0x542f781a7043e 0xb6419e8966805f) (w 0x11d210fc9f30a42 0x1d446174241944a 0x56c46581570f22 0xbe0178d7082af)) (q (w 0x23d2162c74d10e5 0x1d34281402f805e 0xe660d387410e02 0xe6e437874d10c1) (w 0x1f1c254862b188d 0x69c4ec80150732 0xbe48a8015805e 0x23dc478829d1181))) (q (q (w 0x194c46943ef91f6 0x10567df88dd1b76 0x25c41dd89b9146d 0xb6439384e5101e) (w 0x10a419c8edc8853 0xacc3c68387070a 0x10a616c815b0bde 0x87c55286531185)) (q (w 0x10540ad89191e42 0xfbc35c81a7005e 0x237200ac6b9002a 0x14ca10fc8cb0852) (w 0x21544d8843f0202 0x56c16c86db043e 0x3c8446e88cb02ae 0x55c72b88c682af)))))) (q (q (q (q (q (w 0x1ae401788d702b6 0x1c2c00ac8f5002a 0x1cac1f5847c82af 0x25cc2f287ed102e) (w 0x1a2449b882b08ba 0x237c4b887c90faa 0x21844d883b705ee 0x131c46788dd108a)) (q (w 0x8cc7588864843f 0x1b5a1f7c96b07d7 0x105616c8b81078e 0x7440ea821f02b6) (w 0xcf44d0421f8222 0x44410f88d111f6 0xbc0ab86b9118e 0x2182017c0150bde))) (q (q (w 0x86210fc8451d62 0x2a244e68cb514d2 0x10a646382d91246 0x11d428c83f118d5) (w 0x10a425380a10482 0x87c0ad835b1166 0x1ae44638111110a 0x72c0ea81a7098e)) (q (w 0x55c017801503a2 0x540e8815707de 0x257200acd71034e 0x147424a402f834e) (w 0x28403741578a4a 0x174a120c84510c2 0x2d4c1adc47b0b06 0x1d6404487dd1662)))) (q (q (q (w 0xfbe336845b0de6 0x148438480d31199 0xfc6088841c81a7 0x276220ec33510ed) (w 0x13aa214c1a71de2 0x143448f42d585aa 0x14a466c4459982a 0x116e1ad89ed0f5a)) (q (w 0x117e48c86b91e41 0x231c29081110b91 0x1ae446b845f1202 0xc74602445f9232) (w 0x1bcc3cc81490712 0xc7622f8d708293 0x231a22fc10d0369 0x23e4103429d853a))) (q (q (w 0x1c9c3e087610002 0x102415682b11842 0xbdc3e486f30f32 0x1d640a189048003) (w 0x11f604681f288cb 0x69c46c8df503e5 0x6cc7bb8362893f 0x25a4575901a86c7)) (q (w 0x10a2281c5910b4a 0xdc0fb450da056 0xc7428180148a67 0x1ae4379879913ea) (w 0x1ae4463455b9ae2 0x1e6440c841e8b73 0x2784344838b13ee 0x235c65a891b0f02))))) (q (q (q (q (w 0x44439889151232 0x140c28686b9118e 0x143600a831d0ab6 0xbdc25e87c91a15) (w 0x3174557851913ce 0x215c1c580008b93 0xb4454e8a951a3a 0x1b5c39985b111ae)) (q (w 0x151c2f789c10e9e 0x172439881d50222 0x69c4c485930852 0xc742ad88c70a1a) (w 0x248a000c6b9002a 0x4168c641192e 0x156c0d389890b26 0x2462000c015063a))) (q (q (w 0x564808f130e0a 0x133a18ec38913c9 0x142214c8e71c8a 0x143648c890b0a42) (w 0x164109811f0b1d 0x23b43e98d1103b6 0x1d4437987990a1a 0x69c1db873905ee)) (q (w 0x10a445989010002 0x1407041db91ae 0x133c0a185670866 0xe0c257442991ce) (w 0x13cc51f86f9203e 0x2c2c3b68aef07b6 0x10a448044f38b3a 0x76c2ce84f31166)))) (q (q (q (w 0x231c00080151742 0xc5c0a988f483b7 0x29143af846082a7 0x239c0a98933120e) (w 0x1bcc3cc88d705b2 0x1d3c39982f70ea2 0x5244424153834e 0x118639886ee8853)) (q (w 0x19e434386f90706 0x1d3c4068b0b097a 0x13cc2ce842889e7 0x54c5d088d705b2) (w 0x253a0a9c64b03b6 0x45421a847308f2 0x26f208ac005156a 0x1d404d83bb200a))) (q (q (w 0x22cc7858751022a 0x448c80590272 0x240446388d702a6 0x22cc11e8294822b) (w 0xa562908a9083b7 0x246419e8b7d0542 0x14ca08ac901022a 0x12f466b8a3f01e6)) (q (w 0x250c31f851110d6 0x27c456e83e10a42 0x26c7cc8475086e 0x22cc012884f0952) (w 0x231c02c80070272 0xbdc3e486f3034e 0x3ce2908a588137 0x2464000809b067a)))))))) (q (q (q (q (q (q (q (w 0x26e4808153022a 0x1eaa08ac0830365 0x1c5c61189ed0a52 0xae41974153890e) (w 0x2c8c02842b99222 0x1ea2028c8e9121a 0x2b444a8818f0d16 0x14840c1843b091e)) (q (w 0x1445f48459129e 0xec00280070572 0x20643ee86db034e 0x151c04d80010de6) (w 0xa7448a4015802a 0x26c00a80519232 0x18ec16e836c802b 0x1c9c3fe8ead0e3a))) (q (q (w 0x2044858d7d0e5e 0xe1c4de8def0692 0x33dc1548467070a 0x22cc46b8919122a) (w 0x1e6401d800d0272 0x14400086f31002 0x56480809b002a 0x246a028c6c30dcd)) (q (w 0xd24028409b802a 0x1bbc4138583068a 0xe2c37989c70772 0x26c48c86890c96) (w 0xecc48a405191ae 0x246434487750dce 0xe2c4e3870f0446 0x1bcc3cc88271236)))) (q (q (q (w 0x240400a88d700a2 0x220c3a68868802b 0x1cac03b81b280a3 0x1e407f80fb034a) (w 0x1de0f78727056a 0x362a03cc1011969 0x2e842c88b951632 0x1f43af89610286)) (q (w 0x188c41c409b8e9a 0x2b1462d856d10fe 0x21f425288251632 0x1d344d8883d0136) (w 0xbdc3a8886b0137 0x26c441e40fb8002 0x541a580fa81ff 0x34520c1c3890706))) (q (q (w 0x18f42d38a4107b6 0x231c80f8d7f1bc2 0x1d3c3998079110a 0x26c65b88770542) (w 0x213a03cc2f70ea2 0xa9c44285a71de2 0x60c43b80791166 0x246400a83830712)) (q (w 0x29da03cc8d70002 0x95c025800f05ba 0xc745908ddf076a 0x1ce417b8751110a) (w 0xd241a287fb076e 0xea407d409b8dde 0xd2c0008cb7203e 0x54463818f0542))))) (q (q (q (q (w 0x22cc1538d8481f7 0x26c2d38ef101f6 0x1bbc3fd83070696 0x1bcc3cc88d700f2) (w 0x1e648d8919002a 0x360432d82630cf5 0x182c1a28349078a 0x9cc15982088137)) (q (w 0x245a07dc6ef0ff6 0x137407f41838136 0x18cc10741a5922e 0x221c15980fe8413) (w 0x3c16e859a81ff 0xed413f82570096 0x1d4418e8b211bbe 0x83e1db873905ee))) (q (q (w 0x26c4320815b09b1 0x196c48a426391e6 0x180c41c42b5926a 0xae640e88f70c82) (w 0x98c15c860b0cb5 0x140c2ee84790a32 0x21ac44285a71d52 0x1bcc400834b078a)) (q (w 0xb761c482f70ea2 0x2b3442882af00ed 0x213203bc86d00da 0x82437f42af80da) (w 0x3b4c28c86870bb2 0x1374157860b0e22 0x1e6444285a700ee 0x1d4437988191002)))) (q (q (q (w 0xe141c4838305ee 0x1de16e8877070e 0x98c28c87110571 0x3aa428185dd08f2) (w 0xb7403b81a50b4e 0x1de17b87510712 0x3fe3fd820f01fd 0x177429b8c3f15e9)) (q (w 0x3fc2d387f11d52 0x1dc377834b10d6 0x1e448c801511ae 0x1b0a00ac91b0002) (w 0x88c1a286e70882 0x271c37787cd104e 0xe2c344864b0de6 0x1de00a891911ae))) (q (q (w 0x18d431b881703dd 0x1b1c3a187750692 0x1bcc30587991032 0x1a2446a88d90f3a) (w 0x7bc40b86c480f3 0x3fe130890d0c9e 0x18e44a884e709d5 0xd14111881901fe)) (q (w 0x9843e684410dde 0xe2c37988270dce 0x1e44e389190d12 0x5400080771232) (w 0x1de15081da802b 0x3fe24384031845 0x69637d88350df1 0x76e67b809b08cd)))))) (q (q (q (q (q (w 0x26c42568af315a9 0x3efc52c42098b4e 0x542e28fad1b76 0x1694469420f91ba) (w 0x3efc326420f841e 0x2bea131c8dd0b8a 0x3ec1c186fb106a 0x236413188d30b22)) (q (w 0x1bcc4008819041e 0x446e88df11aa 0x2a3423a40fb802a 0x14602888fe841f) (w 0x3eb2131c11106c1 0xcf41314015802a 0x3ec48c8015118e 0x6bc54d40fb9fca))) (q (q (w 0xabe29084870f72 0x1a520d2c3830349 0xc215cc72f102a 0x23ac04182b1055a) (w 0x21a44d8884c8063 0x146438a42dd91fe 0x3ec00a8126863b 0x148402688c881f7)) (q (w 0x4e609c88b2865f 0x1bf215fc2bf1165 0xdb62528ced1046 0x3ec36d80151405) (w 0x1c7463684f0802b 0x1e643ba80811dd6 0x3340b040818de6 0x281207dc6d70cda)))) (q (q (q (w 0x1ccc1ca80cd067e 0x5863a786ef0dae 0x1174510810f0089 0x1ef43a8876507d2) (w 0x11617b87d50f92 0x23ea19fc70b0029 0x16221d4c9111442 0x254c51088d10716)) (q (w 0x3f341d485250a3a 0x3f7c6a5851918ba 0x72c0d381a90c46 0x1f24379882703b2) (w 0x6b415543b385ee 0x11743b285e309ce 0x23b41f488391442 0x1f243a8891111f6))) (q (q (w 0x242a155c2f70faa 0x147424b43b58002 0x1a243ce8ed30a4a 0x219447b89b111fa) (w 0xed402280170466 0x209c40c880103a2 0xcfc1d982ab0de6 0xee60008015034e)) (q (w 0x182c3a18bdf05a9 0x2b044778a870aee 0x26c4263883911d2 0x233c47088e50732) (w 0xaac1dc8741152a 0x20643cc833f0766 0x69c3a7880d0de6 0x24da16ac001002a))))) (q (q (q (q (w 0x3f342f182890bea 0x22cc4d884a70552 0x211443088d111b2 0x7440ea839b0482) (w 0xece31181ab034e 0x1e74444863502ad 0x55e1c586890dce 0x23dc4d8860b1f9a)) (q (w 0x56c00b823310ca 0x7544a98f530766 0x200419f81d903a2 0x1dcc37988271032) (w 0x5400081a7076e 0x4c21d9c2d508aa 0x4c60d38cc30c82 0x22bc4418eb11ce5))) (q (q (w 0x26ea1dcc1cb034e 0x15b44ed81a705a2 0x55c47e43bb9072 0x219447b89b10c16) (w 0xeec46880170466 0x11541d981310772 0x200440c882705aa 0x7440ea80010de6)) (q (w 0xcfc00a81a703b2 0x229c292899c802f 0x289c0d680890106 0x14945f141318aae) (w 0x4c42a49003024a 0x1f2422e857b0aee 0xfa417b87d50ea2 0x109440b8aca82af)))) (q (q (q (w 0x206441b8555097e 0x1fb417b87d50de6 0x17da119c7af1022 0x8cc5dc8131102e) (w 0x1f543e487bd0fda 0x1eaa098c3e905ee 0x28d2119c3d50876 0x141c0db899d0022)) (q (w 0x36020dbc5090a4a 0x254438886dd0796 0xd14349841e85ab 0x289c2a785168767) (w 0xd1466843b987d2 0x35f4144842f0c6e 0x3f7c12088b30552 0x26c43058fcd0772))) (q (q (w 0xe6c422886111b2 0x6ac0ad815902aa 0x26240e881d50352 0x20041da833f034e) (w 0x1dcc17b87c90de6 0x6ae48c8015076e 0x6b408781350b7d 0xbdc3de88a7084e)) (q (w 0x4d6264874f0fe6 0x108c09a8c0b0731 0x15b428c88370aaa 0x276425b8ef10bc2) (w 0x90617b87d5034e 0x211443089b111bd 0x1c441e5865a8737 0x31742ef851908f2))))))) (q (q (q (q (q (q (w 0x179a1dcc60b0b4e 0x23bc6ee8b4f0262 0x26244ae860b0772 0x1fcc3798801034e) (w 0x90401741318e9e 0x5c19f83b50356 0x4d2017c001002a 0x20040958427036e)) (q (w 0x1fcc30587510de6 0x1f542aa88370e9e 0x3ac4210412b85ee 0x69c4c4812b152a) (w 0x90409882f70ea2 0xcfc1da89190356 0xbc0008015002e 0xe2c1d982388257))) (q (q (w 0x55c16a88cf0a4a 0x1e64095857b0aee 0x1bcc41388191002 0xcfc0d582410262) (w 0xed448c802f002e 0x246a017c001002a 0x69c4c4895d0772 0x6ac12086f31002)) (q (w 0x5c19f83b51232 0xb82095c001002a 0xecc1f385250ffe 0x2f7c49e869106d6) (w 0x20dc264821f0716 0x1bcc41388190f32 0x2222098c3b70e72 0x149424a86550dba)))) (q (q (q (w 0x4c42bd857705aa 0x20040ec81d103aa 0x182c22a86f31032 0x904017812b122a) (w 0x5c4c489190356 0x541da833f034e 0x26240e883eb0002 0x5e19f8015034e)) (q (w 0x12f42708e670ac1 0x164c28a85170a32 0x158428c8f68805f 0x289c23c842309c2) (w 0xfa401781ad0b7e 0x164c17b87c90f7a 0x72c44283b511ce 0xb4400b8015067e))) (q (q (w 0x69c19f88850b26 0x5600b80150396 0x297c2c540178d62 0xac41e9402f8fb2) (w 0x22422f412b8672 0x4d635980148263 0x41c39583871d99 0x3c0c2388bcd0cea)) (q (w 0x257c00788e7118e 0xbdc3a8815b1736 0x23d446b83b70e72 0x55e00a8f71026a) (w 0xe0c5178f2d1eb1 0x3ee07d87588357 0x1cb40c6847b0861 0x2f9409280830ce2))))) (q (q (q (q (w 0x16f43f281310a3e 0x22f44db83e90222 0x1f740d388d5119e 0xbdc3e487510de6) (w 0xb6408882208107 0x1d3c39982f70ea2 0x26da0dbc8c7031b 0x69c472805b0a32)) (q (w 0x4d400b8083036e 0x1d4c48d41b7802a 0x2cc408a872c843f 0xfbc5a98be5021e) (w 0x23344db83e906b6 0x1f740d3818d118a 0xbdc3e487510de6 0x7e471f8076822b))) (q (q (w 0x1e144e38ab900ea 0x22fc47782d90b7a 0x1ccc0db8083022a 0x5c17b874f0ea2) (w 0x19643fd4017826a 0x6ca03bc6f31002 0x1d4409880311662 0x139c017408385ee)) (q (w 0x1c5c61180310106 0x4c40a486f30fba 0x151c48a82f70ea2 0x231c46b88e70db6) (w 0xbe09a8157002e 0x3aea018c135118d 0x202419c833704ae 0xe2c3878ab91702)))) (q (q (q (w 0x1bcc3cc892111d6 0x1d4409883b70e72 0x87a041c2d905ee 0xc446b808308fa) (w 0x23a2041c017005e 0x20c46788ef15da 0x5e01780170062 0xbe2ee8a8f15cd)) (q (w 0x166a018c4b31089 0x2e040d982590096 0x20e0868107179a 0x16da08ac52108c9) (w 0x277447641358b0e 0x55e0f289008293 0x15fa0c6c17b10c1 0x12e2017c02f1db2))) (q (q (w 0x16b20d3c5df15e6 0x8cc39b41b78c66 0x14b456941e5891a 0x12a405082148443) (w 0x19b46ec83248143 0xc8a10ac74f0e66 0x80c043832505ea 0x95c3b542338092)) (q (w 0x6bc3b78805009e 0x79211cc107021a 0x6d20f2c6f31002 0x25c43c381b10466) (w 0x218411b88dc8363 0x106c58f42338406 0x176c2d285df15aa 0x90625285c11586)))))) (q (q (q (q (q (w 0x302a12bc1110eb1 0x177c16386c108da 0x1baa163c4a51352 0xe3455542d58ca2) (w 0x2be4d680af0f4e 0x2ba170c7d71f51 0x18e4d68a7b00c6 0x121c61183e90f65)) (q (w 0x1d6a17ac51f0a36 0x884326852903ca 0x21941a0825483cb 0x2b5c459422191f6) (w 0xcfe260888a84ab 0x20f46a281e910f9 0x161c5b441e990b2 0x7a64a381e91f7a))) (q (q (w 0x21aa0bdc52702f5 0x23ea1a0c9190d6e 0xd6e46e89271062 0x702120c241058d) (w 0x63446e42c780ea 0x2b4459418d9b3a 0x85e10b88b2815b 0x2ca106c20d1165)) (q (w 0x9ec12840b384f6 0x93612688b284a3 0x22ca04ec09d1165 0xa3c45942938526) (w 0xaee15d88b2851f 0x22ca146c28d1165 0x9ec3f4436b9556 0xed663d88b2871b)))) (q (q (q (w 0x22ca1dcca551165 0x2c5c45943bb993e 0xf9e13d8bca87ab 0x22ca1f5cd1b1165) (w 0x35d445943ef996e 0x106e50c88b28807 0x22ca20fcc8d1165 0x379c45944219c16)) (q (w 0x109e2d088b2884b 0x22ca214ce3d1165 0x9ec5bd442f9c66 0x10de3bc88b28863) (w 0x22ca220ca091165 0x1e7c4594459934a 0x11b650988b288bf 0x22ca23dcaf91165))) (q (q (w 0x2edc459448d975e 0x125613d8a70891f 0x22ca24bc27b1789 0x3a6445944b99b9a) (w 0x130613d8de8897f 0x22ca127c27b049d 0x2f6c45944c992da 0xc6613d831889b3)) (q (w 0x22ca26ec27b1625 0x299445943fb87f6 0x139e13d8b3689c3 0x22ca275cc191165) (w 0xa6445944f198ae 0x23e04788b28533 0x22ca279cf751165 0x393445945079a6e))))) (q (q (q (q (w 0x144651d88b28a1b 0x22ca28ac27b12b1 0xaf4459452998ee 0x2de13d80b6857b) (w 0x22ca296ca7b1165 0x9bc4594533943a 0x152634788b284df 0x22ca2a7c7451165)) (q (w 0x9ec22b45558dca 0x156e46d88b288af 0x1ab22b0ccbd1165 0x84c459457784f6) (w 0x65e0cb88b28427 0x22ca123c2471165 0xc4c459457b963a 0x28e05188b28627))) (q (q (w 0x22ca132c2651165 0x105c459457f9422 0xc0e18188b2882f 0x22ca12dc27b04b5) (w 0x26445945839142 0x162668c88b28133 0x22ca021c27b0085 0x28445941bb8376)) (q (w 0x85610a88b28143 0x22ca13dc85d1165 0x18c45940af815e 0x162e38988b280c7) (w 0x30e061801f19f9 0x18e0318055015d 0x2be0df8ab70381 0x3b6a2c7c3130015)))) (q (q (q (w 0x182c3a781e50fe6 0xab41c282b883cb 0x2df437788190562 0x70a158c33d0de6) (w 0xe0c3fd42b981f2 0x6f403a876e8b37 0x10220dec14306ca 0x32439483950546)) (q (w 0x184434989950646 0x20b435586f70f0e 0xcf446a8203076e 0x44c0de836886cb) (w 0x80c4ca832301f2 0x102415283b70f0e 0x3a4c7cb41bd867a 0x1686245870c86d3))) (q (q (w 0x248a2d6cc5d1311 0x186c4c484b70e9a 0x17261c584090542 0xc7662e85a70639) (w 0x129454086c10bbd 0x182c15985a08bc7 0x235446c88cf108a 0x2c1c80685508b43)) (q (w 0x1d3428e85250a12 0x21841b288cf11a2 0x213228ec11311be 0xa84153861b096e) (w 0x16a425688548a4b 0x222c1c182b31d52 0x1e6449886ef10ee 0x44c3e245e78de6))))))))) (q (q (q (q (q (q (q (q (w 0x17d6101832505ae 0x12c1ab45f786be 0xd5e46a880512ee 0xb641c385f509c9) (w 0x4ac23382f906ae 0x1bcc3cc82a919ee 0x20341db87870ee6 0x32468b43578e9e)) (q (w 0x12c0078259048a 0x25dc66d831f0646 0x3b9a2fac203100a 0xb641c38cdb070a) (w 0xaa447c85f511aa 0xaa42fa88f88c07 0x15644d884528beb 0xedc3c38263196a))) (q (q (w 0x1f940088ed684c7 0x3e22008c5bd0f0a 0x4443a885b0b4e 0x25143fd83870712) (w 0x25c4131833b066e 0xce41db87390f0e 0x2de44c4426384c6 0x16b429f8ae11246)) (q (w 0xc94007871c88a7 0x1c9c101880505ae 0x20241b3823f09ca 0x180c1e38339066e) (w 0x20a007c2d90552 0xe1408687271d5a 0x2e3443b836104ba 0x2292041c3b712e2)))) (q (q (q (w 0x12fa086c89f1926 0x7b41f588451386 0x7b6469894d04f2 0x2a040968143032d) (w 0x9e62e5886a832f 0x224c53c81d50061 0xd8677182d08063 0xb5c08988090e39)) (q (w 0x2622272c581064a 0x314c422436186c2 0x126443d853f03c2 0x2b842068ee08933) (w 0xce42fb440d9d6e 0x1fec43b897705f2 0x15661db87870ee6 0x1d41f0842308ed))) (q (q (w 0x1f3c0da85170aa2 0x1f9c3ee89710f86 0x28654280a088ef 0x336c1c381ff0e5d) (w 0x14ac19d85cb0686 0xedc3c386f30f32 0x14ae1f589c48687 0x24aa2b1c8ab0ac5)) (q (w 0x17de45188990a42 0x5b2301c92b1131 0x1524295416d8a42 0xe1c1c281d68a57) (w 0x1e1c377887719b6 0x21c20ebc2d9076e 0xe1c4044611820a 0x81c3b187210e46))))) (q (q (q (q (w 0x42c30a868d02ba 0x1bdc3c787870226 0x35341db86d7105a 0x16b4452415d85b2) (w 0x29fc28c8509150e 0x22446a686d702ba 0x57644982d9062e 0x12fc67380db0315)) (q (w 0x2a06dc44b1bda 0x14cc29742079416 0x16245d946159f2e 0x185e2a480f9037e) (w 0x188e44681e110ad 0xf32315cb2d10fd 0x156e3d1855b0542 0x2f341e4828317f9))) (q (q (w 0x336c0df814312b6 0x1b5c3c380f90216 0x1f6a1e4c2d9076e 0x1e8c3c3873902be) (w 0x804192415f8716 0x57c45246358226 0x195a31bc3b70792 0x5c44946398552)) (q (w 0x5dc20d401791a6 0x5e437801682ef 0xc2a0f6c1ed10dd 0x119c67b812b066e) (w 0x126613b84988617 0x160a31fc0151139 0xb6444e85838222 0x361a326c05511ae)))) (q (q (q (w 0x7e40048cb300ce 0x1e142c180750286 0x2274088866d0fca 0x25c4326801705b2) (w 0x267a00bc3b70f0e 0x4ac04188f502b6 0x245448086f30f32 0x1f1c46b8017113a)) (q (w 0x5a47b68b80802f 0xc9407c841b0286 0x1e1c02a84e303f2 0x56e54082d9076e) (w 0x50c20d80290f05 0x14b411e8747179a 0x56e18b8a8102b6 0x246447381531215))) (q (q (w 0x20043ee8901122a 0x281a0a9c6db0de6 0x2454473890b05ea 0x1ef437987dd1202) (w 0x235c0ad854705ee 0x14ac44242f5802e 0x23d41a1849110d6 0x240448a88e71216)) (q (w 0x235c00b815b05ea 0x50c0b489ca85eb 0x29f474e852e8687 0x162c54c856f194a) (w 0x3e40a184148923 0x373a2c1c1c30382 0x160c03a809d157e 0x124417b87bd11ce)))))) (q (q (q (q (q (w 0x5c17a81ed00c6 0x98c00a4017862e 0x56e0ad8017113a 0x7b6435860f1109) (w 0x235c10f8503002d 0x244c625884c84c7 0x124615987fa85eb 0x235c10f815b11ad)) (q (w 0x137c1c1806c82b7 0x1cc44b286ef096a 0x1b63798799062e 0x2a42ee83ff139d) (w 0x42c089851909d2 0x131c6698765020a 0x1b435e83e91442 0x1ef4473890b11ea))) (q (q (w 0x171417b87d50f92 0x2462036c74f101a 0x56c03640a9860e 0x245400b826311ae) (w 0x632036c8d7043e 0x520adc499139a 0x56c0cb889d08a6 0x2747288e6882b7)) (q (w 0x23d444e858300ea 0x65e17b87bd002a 0x160c03a809d09e9 0x239c0cb845304c7) (w 0x140c48a815b11ae 0x1b400b82f70f7a 0x18c1b0863e87ff 0xd0c7c24499862e)))) (q (q (q (w 0x1cc444e84b5996a 0x235c1db8787002a 0x12cc42744e987fe 0x171644e898503aa) (w 0x239c4858955109d 0x12fc03a89150c1f 0x13a42e283430b06 0xffc46b80170932)) (q (w 0x17140cb434380da 0x235c00b849911ce 0x98c0368343122a 0x12641a1891511ce) (w 0x1ef400b806d11ae 0xd5c48a401785ee 0x5c48a8ce5002e 0xcf42fa406d8db6))) (q (q (w 0x1e6448a890b001e 0x1ce43c387730de6 0x5c3a7880d076e 0x3e03688d70db6) (w 0x57c1c5820309c9 0x235c16c891b1216 0x1ce400b800f00db 0x3e1db87730f0e)) (q (w 0x222a00bcc0f1749 0x2a2c7f383890a56 0xcf418b800108c2 0x235c35885ef03ae) (w 0x98e0ab8197801e 0x2574000815d1145 0x17bc13184530003 0x38a0aec197001e))))) (q (q (q (q (w 0xd0e04e856f06d2 0x88611089c50c55 0x105473680530535 0x203417b87d5179a) (w 0x81c55d40538e9e 0x88402981431f0a 0xb641db8787062e 0xd0c28186b1040f)) (q (w 0x160c5718353013a 0x3c2f788d702ba 0x1ac4398415d832e 0x224c01880148537) (w 0x3c2f780008063 0x215a000c263032e 0x229453781d50966 0x98c2e2800086af))) (q (q (w 0x12d41034001832e 0x1e1c00785ef0e62 0x2b8c1a9809d076e 0x235c0cb80010b06) (w 0x600786b102ba 0x57648a82a912c9 0x65e3798799062e 0x1bcc3cc830b1229)) (q (w 0x1af43a7880d05b2 0x3c36d85ef032e 0x246a131c8d70002 0x235c131891515da) (w 0x23d4170805284c7 0x55c281874f101a 0xedc3c382d90c6a 0x400785ef11ae)))) (q (q (q (w 0xa6c737405384c6 0x14c3798799001e 0x98c46b84fd11ae 0x41db87870e72) (w 0xdaa007cf710003 0xac2029c0f9039a 0xac448c41cd8c16 0x7344264263926a)) (q (w 0x98a14dcb7d0566 0x98e00088d70db6 0x1bdc21d84ed14b5 0x2c8c60a80fd1f3a) (w 0x2df4183825d070a 0x2434481891f1fd2 0x1e6446b831704c6 0x55c37988190fba))) (q (q (w 0x572131c0011ae2 0x98a0aec6f30f32 0x37ac1584263801e 0x439889190e1e) (w 0xc5c3798799061a 0xc5c50142b191ae 0x702131c26305c3 0x14e1a181c300a6)) (q (w 0x47b8815704c5 0x2c6422788ba84c7 0x152462e8ea90b4e 0x98c00a889d07d6) (w 0xa6c4bf89ee8617 0x3fa42bc429b862e 0x1b6c18589b10536 0x98c18b88d71ae2))))))) (q (q (q (q (q (q (w 0x179c48f429b8002 0x15e40e68a2e8617 0x10fc377830b063a 0x1b6c46b8d710536) (w 0x73613183170002 0x732015c02b05ed 0x35c415841cd801e 0x73600781cd0002)) (q (w 0x73214dc00f0c7d 0x2d820cbc00f032e 0x177c0d38687089a 0x82437b82d115e6) (w 0x3f9c45185190b4e 0x2abc0cb85ad1312 0x5413183170002 0x406c06d41cd801e))) (q (q (w 0xac64d88209095a 0xc2e42781e11109 0x1fc4803430d8a56 0x2abc158830d0896) (w 0x98c6b88063001e 0xc5c0e681970002 0x1d54023824280c7 0x1d9c08b81430016)) (q (w 0xecc3938ded097e 0xe2c5ef82ad09be 0x20643cc891b1cde 0xa6c1f586f3104e) (w 0x18c48c88d70e62 0x35c480089be808f 0x215c0f3887280c7 0x40238062839b)))) (q (q (q (w 0x11e48a89190e62 0x11a121c52b0c45 0x7b2023c0011ee2 0x1bcc3cc89b10412) (w 0x2e458c4209955e 0x169c7548c5d0706 0x246418588f900c6 0x82437987990e62)) (q (w 0x65c131800111ae 0x648a800f008e 0x1e6446b82a91cdd 0x245402380010de6) (w 0x2bfa000c00f0e62 0x3e72d84a90186 0x3bdc30d84ab1631 0x7e41508552808f))) (q (q (w 0x24644ca8b7d00c7 0xb641db878700d6 0x160a05cc00111ae 0x18fc46b80b90686) (w 0xc2c23c8ea88187 0x81c2f788e71cd2 0x2b8c1a9809d0442 0x160c3c387bd00ea)) (q (w 0x16942f183b705ee 0x235c061863f0172 0x1e5c56f40b98002 0x14b4651841f041e) (w 0x3a8c5588e7b1b0e 0x35c403583171502 0x3b443340c38002 0x11e42bf80fd0016))))) (q (q (q (q (w 0x199c33580f90c7a 0x329c11b83230456 0x154c21381f90436 0x1e1c1c182a10b52) (w 0xedc3778b7d0fba 0x18fc6b8806b0de6 0xcf418b80010172 0x3d5c295887081db)) (q (w 0x241c48888ed07d2 0x35c417b80ed0f92 0x3b605c863f0186 0x1e6415082950a01) (w 0x418b86f316fa 0x55c0768919067a 0x1adc023886081db 0x233c5be83e90542))) (q (q (w 0xbdc3e488dd11aa 0x2e431f8d710186 0x216207ec00101da 0x28bc02383e90d6e) (w 0xc1c498849d0542 0x1e6419e831d16fa 0x30c17b87c90de6 0x3b405c863f1ae2)) (q (w 0x3eea023c0fd0002 0x246207ecc5d0c2e 0x185c1914047808e 0x1bd4330855303f2) (w 0x317428c86f70d0e 0x1e1c03585a71d52 0xc2a0cbc001076e 0x169418b80db1362)))) (q (q (q (w 0xcf40cb40db8002 0x11c00a889d01b6 0xfa407e419781da 0x36c0cb891111da) (w 0x35c406182f70f92 0x2e40768047113a 0x169c7784047802a 0x3e04f800e8173)) (q (w 0x246419e80f31201 0x18741cd40c382ae 0x30c02386db11aa 0x24c418e888481db) (w 0x1e6419e88ab01da 0x30c1db87870de6 0x28c477840ed808e 0x20f20cbc84501fb))) (q (q (w 0x65c498831d01fa 0x22ac3cc82a101da 0x30c02386f316fa 0x3b648c833d0002) (w 0xe0c20481bd0a49 0x146437b86870df2 0x3f619e85a718ba 0x3f418589b103d9)) (q (w 0x3b431f804711ae 0x406186f30f32 0x3bc4515886081fb 0xe6a0cbc5a70e9a) (w 0x65c43d81dd03c2 0xf246b841978db6 0x3b40cb804701fa 0xcf4000863f0186)))))) (q (q (q (q (q (w 0x20c48040479232 0x1e1c66d81d703fe 0xe1c0084083876e 0x1e1c4b889450ff6) (w 0xce419b83b70e72 0x4646b889d0106 0x1ac66d806310ed 0x18e00083b70f0e)) (q (w 0x94c2448da90341 0x6ec2a488e707d6 0x337c2998885109e 0x2404485894510d6) (w 0xedc39c806b062e 0xcec00082f70f7a 0x3dc446b801100c6 0x4602386b1008e))) (q (q (w 0x6ac671800f15b1 0x3ecc44e88f3099a 0xa046368bcd06c6 0x220c1c282a104fa) (w 0x80c10080f9109a 0x22ac49886ef10ee 0x1bcc3cc8cdb196a 0xedc3c389710ee6)) (q (w 0x11c46b80010022 0x1c741e28808801f 0x160408982d70ab2 0x1e1c3b98203064a) (w 0x20e16c83b70e72 0x235c00780c39216 0x1ac40238f710022 0x18c46b400f808e)))) (q (q (q (w 0x213405c8a2e8023 0x4452582030dde 0x1e64007800119b6 0x235c1db87870de6) (w 0x1fec3a68f6c8023 0xedc39c894510d6 0x4400780010676 0x235c00880c311ae)) (q (w 0x11c35880471ee2 0x3b42008c157001f 0x156c2a985a70706 0x336c1e481f901b6) (w 0x1a1c1db878700d6 0x114c0cb82d9071e 0x400885a5008e 0x11e46e74063801e))) (q (q (w 0x36c47380751d52 0xbdc3de815b1b0e 0x3e1419281f9047a 0x2e040a1873906ce) (w 0x65c16c8063078e 0x400884530b4a 0x11c00783b70f0e 0x30c1418bd48187)) (q (w 0xd9c0a18f85064a 0x18c1e583c71702 0x1e1c39c819705b2 0x114c18b83b70ee6) (w 0x3c0008011008e 0x11c35880471ee2 0xf6462a8bee801f 0x11e00782e08023))))) (q (q (q (q (w 0x18e007821f11ad 0x246c485808302bd 0x3c1db806311ae 0x176c4b5408382ae) (w 0x22744ec893d0966 0x20c000863f06ae 0x18c00783b70e72 0x1aea061c8d705b2)) (q (w 0x90c0e640db862e 0x36c29a830a81db 0x235c0618583013a 0x1b4041800100c6) (w 0xedc3b987870e72 0xa944ff4063801e 0x21dc18f83230726 0x1e1c3798799079e))) (q (q (w 0x18c7b8406d876e 0x18c7b880468107 0x2a345a58c2880c7 0x2a2c29984da8187) (w 0x18a029c053067a 0x172445240db82ae 0x3c18b80151fce 0x36c03180310002)) (q (w 0x36c03189890a6a 0x14cc18540318002 0x239c1f483410e9a 0x186a07ec5e31216) (w 0x3b40adc4b7150a 0xbdc3e480fc81db 0x18c06d803101fb 0x56c185415f8002)))) (q (q (q (w 0x36c0af80630a6a 0x26a428e40638002 0xd9419185190216 0x36ec101812f0b82) (w 0x235446f823311ba 0xedc3c38001062e 0x36c00782f70faa 0xe2c0de40db80c6)) (q (w 0x36c485891b1232 0x20c0188063001e 0x18e3a686e88063 0x21ea029c0530001) (w 0x211443081e10e9a 0x35c2041c15b1456 0x3b41c5833d0ab6 0x11c3c380530106))) (q (q (w 0xc40078001076e 0x1d3443840838c7e 0x56c42a809103ce 0x1e1c31f80530106) (w 0x14e0238001076e 0x11a041cb730b69 0x40343e640db82ae 0x6343a685c1145a)) (q (w 0x3c46f80db0002 0x35c2000c0311ae2 0x5419e80010c6e 0x3c0188053008e) (w 0x1ac401840019232 0x3e46380018002 0x16e2018c03b1201 0x1acc00740478002)))))))) (q (q (q (q (q (q (w 0x246c26f89c680a7 0x29cc0bb800a81b7 0x27c400b40ed80aa 0x3c359863e802f) (w 0x106c1988d868217 0x1c7c2128f6100ce 0x42c540813901da 0x37945294067801e)) (q (w 0x19e023806681db 0x1d243ee85d51201 0x4e60708900825f 0x24544858c9303b5) (w 0x57e379880111ae 0x5de23381870509 0x57e033815f1231 0x16140058c2b1005))) (q (q (w 0x61e0e18c610242 0x27c0528ff30615 0x22020c3c901030e 0x636071800b1d4a) (w 0x57c44e803b030d 0x22748048015001e 0x2a820afc015001e 0x316c72185cd01f2)) (q (w 0x27341f08cff158a 0xdb437e84751f5a 0x1f240af8901094a 0x18fc00780e105ee) (w 0x157c455883c830f 0x65e37987990696 0x17044d48cff1015 0x24647f9819710d6)))) (q (q (q (w 0x27c0528901094a 0x57c46b80e1030e 0x19e033800f0c7e 0x19c00790090c7d) (w 0x29654b846a80cf 0x4024005812102c5 0x231c31f822f0482 0x19e000815f00ce)) (q (w 0x18e4114843d0c75 0x1ff42f286770d7e 0x20a4397835f0fde 0x1e644008773101a) (w 0x1d3c1c283870692 0x33dc23386f3076e 0x1ae403341218552 0x3eb40074067801e))) (q (q (w 0x19e029806682bf 0x138a0b1cc3308e5 0xec0028f9515c6 0x14c085800f0d72) (w 0x65e03388e6830f 0x2afa0c3c1871201 0x61c14f8a291b8a 0x3c01d810b00ce)) (q (w 0x148c1c387888343 0x8a411282f91f7e 0x119c67b87170602 0xaa400081a1090e) (w 0x48447641a1830e 0x4860338001119e 0x121c154830100ed 0x6842f781210357))))) (q (q (q (q (w 0x1e2c1a64121830e 0xfe403b8b530c1a 0x37bc24387170452 0x1bcc2338cf705f2) (w 0x3c2c4da81970552 0x61c00081210d7a 0x4860af8901122a 0x168446f8b4104e5)) (q (w 0x19c09088dd00f2 0x57c28180da82bf 0x48c4ef40db8242 0x3c06d8ded097e) (w 0x293442240db8c7e 0x19c46e88cf11aa 0x182c2ae819682bf 0x70a0c3c7071486))) (q (q (w 0x23b442a895500ea 0x61e6f68067030e 0xd2c517852b10d1 0x213415988770ff6) (w 0x61e6f681871222 0x52647081490299 0xfa41d48dfd1a95 0x4740a6c5cd0292)) (q (w 0xbdc3e4818701f2 0x18fc007806701b6 0x21aa06dc053122a 0x36c7d641878abe) (w 0x48c0e140db801e 0x15240cbc56f0016 0x48c2c441a19bc6 0x290c49f81a48377)))) (q (q (q (w 0x1c1c3a7859119ee 0x226c449889f021a 0x36c09080151146 0x19c24f8892802b) (w 0x4344de889c821b 0x4842598acd1a0a 0x56033801501b6 0x1f4c1c4847d10e9)) (q (w 0x542d5810d19ee 0x26f200ac0db00ce 0x4340338acd1a0a 0x1f4c67b41a581b6) (w 0x12cc81985ab099e 0x19c0868121034a 0x5606d80150c7e 0x31042bb85f31e91))) (q (q (w 0x21d42598d05107e 0x227c1548cf70712 0x43400a889b112a 0x1c1c52189d30f76) (w 0x36c03381210c7e 0x4365ce800a802b 0x371c2b380610165 0x6962c9816914fa)) (q (w 0x237403c834b0735 0x60c51740798242 0xe247f7888b0307 0x33dc23380791926) (w 0x5405a80db001e 0x3eb448a87071486 0x26c17a4015801e 0x242a03cc7071486)))))) (q (q (q (q (q (w 0x169c75481a7071a 0x1c1c521846700f2 0x36c67b8c9300ce 0x324c05d81830242) (w 0x119c52187bb02be 0x36c033870719ee 0x1ae40298015122a 0x1e60ab8015801e)) (q (w 0x12fc04e833106d5 0x4463863f1bda 0x177c23c82b48137 0x1c1c52189b100ae) (w 0x8fc7d5409d802a 0x2c0fe8205068a 0x24647378697050e 0x318403a805d1216))) (q (q (w 0x2d600088c71be2 0x2464435834b1cdd 0x1e6404e88d7016a 0x2e7438386f313a6) (w 0x1e41548001118e 0x231c7d6809b0c7e 0x1d430740798002 0x4463858518c2)) (q (w 0x18fc03c801500ce 0x245400088c70d72 0x5600088c70d66 0x26203cc1eb0319) (w 0x253a04cc0590426 0x239c427809b8912 0x162c7fb409d9232 0x61c44240b58376)))) (q (q (q (w 0x2e7402c40bb91ae 0xeb444240db9232 0x36c0074121909e 0x218c1de884681b7) (w 0x60e5548f4282bf 0x19c48080db0139 0x42a06dc0470216 0x3fbc08541879ff2)) (q (w 0x1e644d880ba831b 0xa8433441bd8de6 0x16bc51684510ff6 0x61c0c68b5d037a) (w 0x5425b88c71de2 0x3ca20dec0db0002 0x6f446e88fb02a2 0x15b417b87d5031a))) (q (q (w 0x3bc400088c7030e 0x24b20a8c0db002a 0x17746e3800b00c2 0x378c53e85df17ba) (w 0x42c00a859302d2 0x170400780bb030f 0x1bcc3cc80db002a 0x684085418d9232)) (q (w 0x14dc06085dc837b 0x4746d9861b01d6 0x21dc19a850e8183 0x62c1508e7f01aa) (w 0x31841f583530182 0x54085811d1be2 0x7343cc80ba839b 0x3c0de86f302a2))))) (q (q (q (w 0x2ee48c818d01b6 0x6f642282731495 0x73637987990ac5 0xd2c1628c451075) (w 0x7363798799039a 0x255c6a580750571 0x3aa462e84790a32 0x1d340af81bd039a)) (q (w 0x1e640a8801500ce 0x36c17b87c90de6 0x36e0c680bb0216 0x54406d812111ad) (w 0x246400786b90176 0x40d088c68177 0x185400a40db8216 0x4da090c0db0216))) (q (w 0x7dc02080d5069e 0xd4c0a78e7f0316 0x37c46d98c610182 0x4840ad844b023a) (w 0x540dd80db016a 0x405d88c70216 0x83 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,113812004331655),(7,1523894),(8,9335151512112833700045),(9,69521499696976103322411030),(10,1966266),(11,76473745650158323642204275),(13,14161666199),(18,25840670990353),(21,5906251798),(22,3793263735438554786575352534868118),(23,136904298946705),(24,9150666050929377599622),(25,1013423725880680583),(27,824251650810216583),(28,65289410679054060817121415),(29,9150666050926625734753),(31,9335047882586253582369),(32,136351925035054),(33,594265928358783392350129405999),(34,4464630036425815482399),(35,1892538),(38,41210733274188887150868609200074178592),(40,8892366527523834789912),(41,2039994),(42,14698537099),(43,1139532211961094177),(44,1035928528602734689),(45,1139547611097399374),(49,8892344040315849670689),(50,1360130521329647633),(51,1695930),(53,139104395567159),(54,2535583468316906537168282895826976),(55,8301967164614095544462),(59,297139765346468063436345835552),(60,554645198009647842287295889433),(64,309521581561526486417727938566),(65,37783064406563713448386600),(66,74962256289203565623631904),(69,34456525933561300644003871),(71,932345738582646830),(72,1116978479159509025),(73,842258351462817825),(76,72846266958293768692572206),(77,544988886527639569),(78,1117005966950015008),(80,1085481321864765486),(81,614088081851533394453029871662),(82,626472622319190599046173982835),(83,359),(84,1441288224227385376),(86,113809051148334),(87,819742553691848850),(88,4665464295148688577252307927875630),(89,7600707155339020124207),(91,1080943079164600352),(92,1139543211976663185),(93,136351925035040),(94,8523238029752802369582),(97,76171514199764314095255759),(99,409870999954382877),(105,623976790389254157303955292192),(107,116560246309013),(108,93698650796005209822994463),(112,1117019163707097185),(113,123155504037921),(116,136355885326525),(117,132506252378321),(118,8486484172434144575622),(119,114363102224523),(121,1139477232688234528),(122,56826155056903920744022156),(123,3246996269736592064526),(125,1825612476386348095702638952415254),(126,614091105752696068995159539745),(127,479173073694554327207190252339709734019099),(128,83566574952471),(129,13208413754460270616614),(133,1523870),(134,824246152782291082),(138,8080218893168157122582),(140,6899911046515263742099),(146,5503500310),(147,100057705865242),(149,1441214006856851488),(150,113810125045806),(151,1292656244263878688),(152,10551893424771143294983),(153,87421510361227),(154,309514329224093907508248395798),(156,1117019166458962054),(164,6937198172229635169688718655733782),(166,846825948758500386924892413974),(167,132503030833198),(169,76473708756676224677953568),(171,1835041),(173,132506251829294),(174,1117024661197414432),(176,20771641887982813303239606680693202966),(177,9298244508217119465614),(182,36574249253899980145016864),(184,12684034080),(187,747771098652333547634081218592),(189,66528171450393),(193,569518309841624184261337292879),(195,1013430325165351069),(196,123709286916303),(200,29319845596797891953008666),(201,409845160357371918),(203,824246152782233646),(204,121508719665298),(206,1288129559589552142),(207,1135043460572610649),(208,100615985537070),(210,68010157955056120810831919),(211,8855450586256848289936),(213,4169423581151966388256),(216,8782565639842110285384908540207126),(217,1288047087694594062),(218,1288047087694561294),(219,1139525618113151085),(220,66801158357498784466034839),(227,100057705865230),(228,1139534413333717165),(231,139104395993241),(233,4464634540573118095392),(237,111225750742073848273166368),(239,106394327572168921727565936),(241,1400672816600842272),(242,307045703955184262902547005472),(244,58491143595842385560922584426161643552),(247,222104838832168),(249,508932598563856398),(253,623996741244247920398138277935),(261,100616656707630),(262,92919940833326),(265,824250549150687278),(266,53194765430097064021450774),(267,127004801294382),(268,916151800548384049514617913360),(275,69520835506133846121111594),(280,74961665777186334172373024),(282,7140002459412134470337658932871200),(284,31131979925113071665897495),(291,8892366574258851520558),(292,76171477306276164394156204),(294,102815813951534),(295,986382887870685231),(296,94569476735023),(298,936862535503831086),(299,30238717501466),(301,72544035498868365467181078),(303,563003285641297949),(306,6899902026120057217070),(308,74962293196215708481609896),(310,66524480462880),(311,8486434621845811585070),(315,136904298848413),(316,83566910693408),(317,614091104866986619638005358607),(322,1360149213027319846),(323,1360113478899417102),(324,1360113478899384334),(325,1360112928808026126),(326,97318256042030),(327,97318255845422),(328,76473745654660274001789006),(329,94019452526638),(331,1013430326775996573),(332,6494019618801819115566),(334,819721660219007008),(341,41210733380680143680404701278867021850),(343,299615645240490312955043504155),(347,97318390079534),(349,97318121644078),(350,8892371099300633321518),(351,1085497266796634158),(355,10671570959),(356,1657386792527863825),(357,8892398120348642025670),(358,8043712744282888683655),(360,8302025738897377697825),(362,114852565058365539849044017),(366,9335088385292863995920),(372,102816485367922),(374,102816619585650),(375,102816350888050),(376,819754100241612915),(379,428),(381,563003285641232413),(382,1819518574713471015),(384,4464621025927287398432),(385,1085495067505139758),(387,1441218405239021600),(388,1116996623853338792),(389,10470162465),(392,134702725243050),(393,1040424983082360878),(396,9334894775043001311279),(399,1396146674501828646),(400,1396146674501828630),(401,1396146674501730326),(402,1396146124410372118),(407,41210936217144697232324686803599015968),(415,113648177331480815503040540),(419,79724190687278),(424,824256599686324359),(425,87420772114478),(426,544997681010049041),(428,4464634536726974881824),(429,63145348291008883589319002928257589277),(432,1121520016166207521),(438,76171477306276167078764686),(443,824246153520554118),(455,119854552997938),(456,67707889196797708955017238),(460,1085480765128712223),(462,37478951172067865624117276),(469,74961665939322517894856736),(471,96767157788718),(472,9298001285247925452954),(474,8892380109248801128494),(475,432),(476,8043712770122552786990),(477,932341891030196270),(479,1396146674501828639),(480,355810211233259542),(481,5755947167478973161532),(486,175925887434800),(487,175925887434784),(488,175925887369248),(489,175925618933792),(490,6899902023371278147630),(491,222656742391880),(497,72542264476298513800880160),(498,11437499269896189689875),(499,9334894772294222168111),(501,87421443170350),(502,65894057930196371574030368),(503,9335169526511208603694),(504,15532703508846178918431),(506,8560329705973458714759),(509,8892371099300566212654),(512,326709292092749578782299840785132304990239),(513,765704855117422638),(514,891425031574052344718489354278),(515,1139514622124212257),(516,4026990640),(518,1121522766153736399),(519,1013430876397707463),(520,139104932864145),(523,130872344544542949781004310),(525,932332544376094766),(526,12415533088),(528,62871780364720491245666350),(532,846779545893888046),(534,139104932995297),(535,8080516174183534911534),(536,94569476775983),(539,1085468126920122414),(540,479174403896110729694646514368470887694367),(543,136351656902713),(544,87421510311982),(548,111611974221965),(549,85772108693537),(555,594280740356679559739465269295),(556,6936818045460759494702),(557,123323420671536547729367072),(558,104584702257691367454269459),(559,1085468126852767790),(560,136343468826656),(561,74961001586313289639002144),(562,8080110801829297905686),(563,62126165450784),(566,842260551560159278),(568,10551947481160811274251),(571,874048233041254313349345435670),(573,6899911046514793930798),(574,508950191756541983),(582,6936818031165765992494),(583,6936818037214422122542),(584,62126433763345),(586,842270997189050415),(587,6899775913785283199023),(592,102816485187731),(599,11878760480),(600,136354543018136),(601,136904298438801),(604,8597218666330316947502),(605,2213861508018545573910),(607,87421510361134),(608,1035941725292814383),(609,1139547055636545569),(610,111611974123661),(612,842272097036230702),(613,563003281882980378),(615,355810211233259546),(616,120410819158130),(618,120410684416114),(619,10200817695),(620,1085462628623540270),(621,1117015862554853409),(622,846779546229637167),(623,9664602161),(624,9298244508215709925422),(627,986401580642361391),(629,1085460428459401262),(632,1085494515199189038),(633,8080525187430506258478),(634,100953792421959333669625870),(635,716157013214765191),(636,20771520163811004558456401839370944518),(637,9335043393282626437235),(639,9150580442949206417438),(642,1049465718582886446),(643,716157013416009774),(645,7637794320262058107023),(646,932341891231440942),(647,55616786497414924738887814),(648,842269897073451054),(649,103371644061222677013790742),(650,1080943079433035808),(651,188021991850006),(660,792726452881645614),(662,69521278340602504743739438),(663,123155772538913),(664,30239925518358),(668,9187437916593593720982),(669,139104932864208),(670,69521278336098901424799769),(672,136903761952921),(673,8782565626241584057686447997763590),(677,12987070844371908952093),(678,569520124632220564321810636822),(679,932341891030114350),(680,1558296054712647754),(682,9335065914029139451950),(683,1558295504352788506),(688,9334894760748007702574),(692,1441182120482643985),(695,87420973473838),(696,1080963976328511511),(701,6936818029516498550830),(702,1035951069262037025),(706,10201727009),(708,87421241843758),(711,8523161461411439263790),(714,72543592885088743304986653),(715,121510733349021),(716,9150666024530091565088),(717,12683968544),(721,74962256181103973447884832),(724,1139527816330846322),(728,1396146674501730335),(729,871585959134056323021737304096),(731,29319845686869884500394006),(733,299616249703458678612812840966),(734,1288059732145463310),(735,1504258905759932430),(736,132506252435609),(737,3579078221848289452046),(738,136904298446881),(741,32989040082969),(742,103372308143979643743551510),(743,846818694760563553773871104055),(744,1585320401323098144),(745,1585320401323032608),(749,136905372737755),(757,1117026862100791410),(758,12415631392),(762,6491138687271034112438400255975471),(763,74962256262168772109139998),(765,13208337187767436369967),(766,1139534415481421978),(769,614090803299686581121832976414),(770,3025581310300999901210),(776,1116976278525108247),(777,103916399558813),(780,96768163692559),(781,132506252345520),(784,4612194978516896579613),(789,981870490338148385),(790,4464382312054071222286),(791,1540350377290588182),(792,1121528812326428718),(800,123708950945945),(801,12766061198457352970266),(802,8855504620655008465011),(815,66801232121941137644748947),(822,17594266599438),(823,1139540460714762354),(830,16443400306),(831,16443138162),(832,134704335839346),(833,14161436786),(834,1099002567986659442),(844,68722698223645),(845,53332488683552),(846,139104664068210),(847,134704470073458),(848,1441220603993653277),(849,1139547611030061237),(852,9335169523759611019379),(855,68312389427989571186147442),(858,563003285104230429),(861,136354878374003),(866,1693419988130267224),(867,1693419988130267192),(868,1693419988130136120),(869,409845160357314579),(870,63779392602162),(872,563003285842886688),(875,30790016974870),(879,1135043455740772409),(884,86871888756769),(885,1711436585126035516),(887,4026990624),(888,66524144877593),(889,413),(891,66528238829624),(897,103366643671197),(899,424),(900,309521584070576447957808676896),(901,15032655903),(907,508960090113040416),(908,53332421509149),(909,4169428074854378496017),(914,218254266155014),(917,222652312666118),(918,224851335921670),(920,16643465271),(921,3449143),(922,66195625441946408410243206),(923,53332488618016),(924,3547451),(925,9298275992726473170974),(926,9663946783),(927,10604380193),(931,981898531509198990),(932,3383583),(933,27808651527870649867649046),(934,132506251927705),(935,420),(936,3514655),(939,15090724699382107717642),(940,17594266632214),(942,842266599142613106),(946,517970588104065103),(947,3186987),(951,463901001343385614),(952,31132791689943105130586126),(953,3547439),(954,1441220608355901472),(955,3186995),(957,106394770266998493036683296),(958,3350835),(959,53332220182560),(963,3547447),(969,113810125013127),(970,932347939015188526),(974,544999334170386520),(977,3547457),(978,91284893901607603404111910),(984,1121499673859096746),(987,12987070831177367224352),(989,3481935),(990,3514703),(995,15033679905),(996,3514711),(998,563016481593065532),(999,3383643),(1002,3514715),(1008,824246153520488582),(1009,139100771573917),(1010,1288059732145463322),(1017,3449191),(1018,3481959),(1021,4026925088),(1023,48383209693215),(1026,463901001410535438),(1027,1139531660124225561),(1029,74962293182698311858643142),(1030,3449203),(1033,792726452680319022),(1037,26391433527334),(1039,123155906789409),(1040,9150566931047121346591),(1046,66527433523256),(1047,57128644878783260614418486),(1049,11807033199947459985440),(1052,63228093358106),(1056,6936818045460759527558),(1065,544974040973123606),(1083,3758489632),(1095,1008919575892967457),(1096,819742001720664094),(1099,684626315781218328),(1109,30789479956497),(1110,1441214007192444960),(1112,130306826412147),(1114,9187564032779678744752),(1115,842273747041992855),(1116,1116992773347049504),(1148,1441214007192518703),(1159,120409141239967),(1166,1288129551133827098),(1169,86871620321313),(1170,10470228001),(1172,8264852966541709492246),(1175,981898531710288010),(1178,136355549855849),(1180,614085966046773497736712159262),(1181,10603995169),(1184,1072090530547072879362278940701),(1188,3246942239185514520602),(1189,981870490875019297),(1191,66526963695648),(1195,1035947766431997966),(1201,1139531116342124698),(1202,1441288232414609440),(1207,116562259992721),(1208,3547423),(1210,83016886444082),(1211,11142297321521979711530),(1212,127248593081348227166822422),(1213,8855419025868775497821),(1214,1116992773346951200),(1216,623996741465770981068261556284),(1217,114363101986887),(1218,10469253151),(1219,1139547611030315221),(1220,10604478497),(1221,123155906691105),(1222,950359589014364275),(1223,932332544308953226),(1224,842271545871089778),(1225,1013423728900579470),(1226,1396182408629731366),(1227,12987016787981905428497),(1228,1035914782559707169),(1229,123709756252314),(1233,63228026224662),(1235,96723215973965194959642656),(1237,1139513522008596634),(1239,139102919286941),(1240,139103321661585),(1241,15975096566455256473614),(1242,3514721),(1250,716158662683476102),(1252,139103322177743),(1254,139103322103961),(1255,139103322218696),(1256,1139531116141191322),(1257,3481903),(1258,8855364976076176875535),(1259,932332543839166598),(1264,3383607),(1268,708171222421128775676857679903),(1269,8486484177936132464844),(1270,12987052816778052313120),(1273,1117015865104736310),(1275,3416445),(1276,1117015865104793657),(1277,9335137990317962666160),(1278,113812004135051),(1280,102815008776326),(1282,34456636623030742931537938),(1286,102815008759955),(1287,986403780940742794),(1290,981868287690743863),(1291,1116961434782892092),(1293,121503753134106),(1295,842273747645841542),(1296,12618090917005437296662),(1297,240187873967636276871535149062),(1302,138550948626493),(1305,16912711741),(1308,8265123215508995563547),(1310,136351656050720),(1311,1139543210299138205),(1312,8892344074404670046384),(1315,1135030266030686301),(1316,1040445877024571527),(1319,8892393620597305336007),(1320,6936818044912748806259),(1321,981898531508961418),(1323,1135039612819210412),(1326,76171477306276163790143656),(1327,436892599731879950),(1328,94018915745931),(1329,846779546565034131),(1331,8486484158686758821927),(1333,1085494517749325969),(1334,102816753819802),(1337,100615985488010),(1338,842273747041992818),(1339,1918659564040838266886),(1344,113810124955694),(1345,113809185431598),(1346,132503030603822),(1347,13651153631026661179442),(1348,9150404802563201769505),(1350,132505379938511),(1353,931005871429744086342015844406),(1356,120410348970131),(1361,68457574539831355788750216222407213062),(1363,8486322022507198136366),(1366,9335169523761758765171),(1368,96768432914478),(1369,69520835398051855794970646),(1370,1085481323139809415),(1374,986391134678106271),(1375,1080987069696835665),(1378,1085491220020134095),(1380,113810125037703),(1382,131951059410991),(1386,1117016416606290072),(1389,114912791191690),(1392,136904298930380),(1393,87420772081710),(1394,103366643671194),(1395,123709890977992),(1396,103367400792108542334525471),(1399,8117553797312655491187),(1400,74961001523237055795290127),(1401,15101296841),(1402,9335169523761758806131),(1403,8486186851289478258712),(1408,3383355),(1415,15906611389),(1416,986391685037965471),(1418,9335169526510537777267),(1420,123709622419609),(1426,62871780418786778531545202),(1433,76473708756653131980701811),(1434,986391132329042035),(1439,114363102478471),(1441,1013430326574817395),(1442,990912327095312498),(1444,1035942277397692616),(1445,1035948324778795213),(1446,130307229155533),(1449,224306882355276),(1450,986403780672577675),(1458,11806425144171730042905),(1463,1135039612819472588),(1465,224858516987944),(1466,109412078436487),(1470,66524144861216),(1473,981886983818403975),(1474,1135020366264647741),(1475,13872514559911175979064),(1480,72846267147485090988753072),(1481,626472622171535567917967384691),(1483,1139544860908806301),(1484,792727003308638254),(1486,100615985438855),(1488,9335169526510470668403),(1493,128104447197230),(1502,1135039612752502985),(1503,130305953980587),(1511,1139531114798792861),(1512,9298276019114752237646),(1513,6899902032168378056819),(1516,9335169526510873321587),(1520,8486322008206566809616),(1523,12986944727088460570656),(1524,8080601730480216293491),(1525,76472860111863345051172979),(1526,65289816507438526236926088),(1528,119861331747017),(1530,1135039612752101545),(1531,1139547609687875765),(1532,6936818046562150465651),(1533,1504317179809054734),(1537,986403230916870298),(1540,113810125045905),(1543,1139531116141191283),(1544,103366643605651),(1546,1585333595798208544),(1549,8855473083357954695207),(1550,14020088512500852293692),(1551,247715023680618510),(1553,12987016787981905813536),(1554,76170628652453336196546705),(1561,1135039612819472587),(1562,106394770266968805148852256),(1571,9150598490336823730328),(1574,100615985512595),(1575,3394610782213591580694),(1576,9150593986731289845789),(1578,1085495068377948360),(1584,100615985504398),(1586,213308745850927),(1590,222104838873135),(1591,1013424829015400495),(1592,102816485294234),(1593,1139531114798727325),(1603,120960977551507),(1604,102815008792718),(1605,120411087610010),(1608,986401580642394259),(1611,123709823770769),(1612,9334894774494520754291),(1613,83572547854352),(1614,121510599188622),(1616,1049453076279804103),(1621,103366643761299),(1624,97315167920157),(1625,986399379404505203),(1631,98416425255046),(1632,130304208887976),(1637,986402131404865678),(1640,31131758528153741401669642),(1642,164380478373928),(1648,136343133224992),(1652,1950084479322415121),(1653,8486511180284925698087),(1655,123709555335325),(1656,1657386792527724591),(1657,8043712773423704948874),(1659,62126433886240),(1660,121510666264714),(1661,1859699),(1662,128108541304966),(1663,126458401448070),(1664,1116992773347541015),(1669,1540279456575709215),(1670,1008892086827352125),(1671,102815008792726),(1679,1117015867520663641),(1681,138554371571901),(1686,986399381686542483),(1690,1135026963334570077),(1693,842273747042099354),(1696,102815948431406),(1697,8264857502583775559738),(1699,8892344070006086434985),(1701,103371644061172647422713878),(1704,5111736710019457214804648511569964),(1706,31132865476919398894919697),(1709,9298172442927037055132),(1710,98967926169768),(1711,103371644007166290231492690),(1713,1139544862250991788),(1714,9334894775044209459368),(1716,15436726343),(1718,68722698215453),(1720,1892466),(1721,1135030815786868892),(1724,1540357521901477910),(1725,132503232192558),(1729,1135044011469701289),(1731,93469629595694),(1732,1139547610761617589),(1733,1085491220020134100),(1734,138548934844507),(1735,1139543212715114672),(1736,990912328639144093),(1738,96766553079847),(1745,136354475475033),(1747,15033630809),(1755,131957301805227),(1756,12618036862264231256095),(1759,1139543211641364653),(1761,1121528814205788361),(1762,87421443252359),(1763,120407194837127),(1767,12323460989004412477454),(1768,1558357077675171922),(1774,1135033563760001095),(1777,100615985537171),(1782,87421241925678),(1784,100615985512601),(1790,1035911485299933273),(1794,824246153319178382),(1795,103371422700243763445039126),(1800,11806479219253095694365),(1801,1116992772810154000),(1804,1139540463198101692),(1805,842273747646120104),(1819,11806461172968749006865),(1820,1139513522210095258),(1824,1116992771199328279),(1834,100066162573335),(1836,9150620988537844391975),(1845,126447528566823),(1846,1558308699096301594),(1850,136901614207129),(1851,932345738851205255),(1852,76473450488742895968469198),(1853,93469830922286),(1855,132503030800430),(1856,8486497689284770390216),(1877,100615582834826),(1879,123709554925713),(1880,123705595469969),(1883,1035951624051876045),(1887,3025581310300999901198),(1888,55011954670742183938793606),(1890,139103322177681),(1892,1013430876934668495),(1902,2066283061724913590298),(1909,1823983689688825871),(1912,132506252443793),(1914,1085495068646301872),(1915,139104395993304),(1922,1918682085888138297359),(1924,14630674515),(1925,3506223),(1928,1116992773615460380),(1933,8043483056850581823504),(1934,10552240221735203635231),(1935,79170139054095),(1938,96768164479022),(1939,12214067223),(1941,96768433111086),(1942,1139547609620979900),(1943,1666451716680081458),(1945,702640715096104976),(1946,842267148361449518),(1948,842268248410013742),(1949,113252852031503),(1957,1121528812259319953),(1964,9335137985368885264541),(1965,936862535436583047),(1966,8043712753078981705863),(1967,1139525618113151153),(1968,126457729998987),(1970,3099395317540793491503),(1976,2039922),(1977,9664077871),(1985,932332544376094855),(1987,1139531665762771132),(1991,534854177456143733032746188953),(1994,100616522227758),(1995,123155772473377),(1999,995412625906122888),(2000,1117005969499996217),(2001,6936818032266620067982),(2006,1499250),(2007,1135039612819316912),(2023,12323460989012868202510),(2026,1139531664017686696),(2030,131945422250016),(2036,1117024661197946937),(2037,986388934379577478),(2038,824246153520496785),(2045,932332544376094859),(2051,74962256266685568695599248),(2053,716157012946329734),(2055,76171477306276164662591656),(2057,123709756219537),(2060,123709756498077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a46f8807910d5 0x60a03cc18f1b8e 0x15f42df89010a42 0x1d40058097111e) (w 0x1e46f88c6102ca 0x446380671bc6 0x38a03ccf0b0f7a 0x25c26d40b59fda)) (q (w 0x11c03c8c6106ee 0x1040858de3016a 0x11e00080bb118e 0x446387e10215) (w 0x352c1f48dfc80f3 0x2ca05ac1490b9a 0x6fc0e1805d00f2 0x3c2c3e480b501f2))) (q (q (w 0x11c3a68041030e 0x44638067002a 0x25c2c240798216 0x2d407c81c300f2) (w 0x42c0338f0b0f92 0x11c0c380150e9a 0x10400080bb118e 0x1e600088c70d72)) (q (w 0x21c40f38fed10a9 0x378c023874d00f2 0x405d88c7002a 0x55c05d40478216) (w 0x20e43e688fc80f3 0x3bc44d8856d145a 0x31840a1805d0166 0x5403385c11be2)))) (q (q (q (w 0x10400088c70216 0x35ca02ec079008e 0x12dc02b8ad51fd6 0x5400088c71de2) (w 0x2ec085805d0896 0x112a02bc079008e 0x2e740df8b830b82 0x446380150246)) (q (w 0x17041ad40018216 0x209c3ea873910e2 0x2c0478583b703ba 0x15c46e84c31116) (w 0x10402380790002 0x21a2000c0150176 0x5643188651442 0x10617b87c90a25))) (q (q (w 0x3c7d680530001 0x136422f81f68003 0x11e1ae8000801f 0x246c49a8731170d) (w 0x1bcc40c88c71232 0xf544c68a0e80a7 0x15e0008c710702 0x14646d38e751f1d)) (q (w 0x231c44e811108ca 0x46a081f7103e 0x36244d78017130e 0x435d8c0f0c8a) (w 0xfcc76040179202 0xf423a8141027e 0xb2201ec3db12de 0x213c3fd89970dc6))))) (q (q (q (q (w 0x1bcc40087dd09be 0x364400d853880bb 0x10ac01e859707be 0x14646d38ccb1cea) (w 0x4442de846500ea 0x35041db897102e6 0xf6000889d118e 0x1fec35a858705a9)) (q (w 0x17401e8a33110a 0x1bcc41389151236 0x24040ab80170d76 0xf61728000802f) (w 0x202ec2e70001 0xe84000406785d2 0x2ee1cf800080f3 0x2060c9910001))) (q (q (w 0x5fc00040db8302 0x4860b980008217 0x20a0c17d0001 0xdd4000414982f2) (w 0x57e1b8800082a3 0x20b2c16f0001 0x5d4000416782ce 0x5ae0b5800082d3)) (q (w 0x20b7c3790001 0xdfc000417386fa 0x5e61bd800082eb 0x20bec3a70001) (w 0x11c122417f8702 0x60e02382e28303 0x20c3c04705bd 0x3504000418b85da)))) (q (q (q (w 0x63e1268000831b 0x20ddc2ef0001 0xdbc00041bd85d6 0x75e1258000839b) (w 0x20eec3a50001 0xdcc00041e78746 0x7b6506800083d7 0x20feca010001)) (q (w 0x142c00042018f2a 0x81e5368000840b 0x2104c3110001 0x3224000420f97ee) (w 0x8864178000843f 0x2114c75d0001 0x2d54000422b9956 0x8ce1ea8000845f))) (q (q (w 0x211bc3e70001 0x2b94000423f94c6 0x90e0238d428483 0x2122cf390001) (w 0x386c000424b98e6 0x94e6968000849b 0x2131c0470f49 0x10a400042739c72)) (q (w 0xa0e217800084fb 0xe7214acb450001 0x184c000429b808e 0xac659a8000853f) (w 0x215ac4590001 0x210400042b988da 0xb2623d8000858b 0x216ac48d0001)))))) (q (q (q (q (q (w 0x123c00042d78e06 0xb7e1d8800085b3 0x2170c4950001 0x29d400042e3892e) (w 0xb9e5fc800085cb 0x2174ca510001 0x324400042eb8992 0xbbe45b800085db)) (q (w 0x217ac3190001 0x1374000430d921e 0xc6627080008623 0x218ecb250001) (w 0x3044000433989ce 0xd0e69d80008683 0x21a2c7b10001 0x2f3c00043498c8a))) (q (q (w 0xd3e2798000869b 0x21abc0471281 0x2f4c000435b9f46 0xd7e588800086bb) (w 0x21b1c6af0001 0x326400041198232 0xd9e288800086cb 0x20e4c1c90001)) (q (w 0x101c0004369a032 0xdbe5cb800086d7 0x2137c26f0001 0x36fc000402d805a) (w 0xe001800086e3 0x21b9c5550001 0x1f8c000437598e2 0xde655e800086ef)))) (q (q (q (w 0x21bdc7350001 0x158400040938126 0xdfe79a800086fb 0x2123c2470001) (w 0xa5c00043818af6 0x28e0518000852f 0x2132c2650001 0x2f4000438593fa)) (q (w 0xe1e6878000817b 0x206cc0d90001 0x12840004389943e 0xe3602385428717) (w 0x2045c0470115 0x26ac00043939aca 0x58602381608003 0x8e207dc04701f5))) (q (q (w 0x11c5024239808e 0x6c602381b08737 0x242a023c04700d9 0x245444e88e70872) (w 0x1bcc3ee85471202 0xbdc3e487070f76 0x7da00bc157002e 0x1244421406d9cf6)) (q (w 0x41c463439d9192 0xe86122806c873f 0x50c03a83a386ea 0x231c1d2c7e50b7a) (w 0x227400b83b712e2 0x221431088e6802f 0x132c44343a79236 0x5a1d4c9031242))))) (q (q (q (q (w 0x1a0437f401782ae 0x16744e889631b6e 0xd36090817d069a 0xa8426f81f90775) (w 0x259448c890b03ca 0x79637987990db6 0x230c4fc83571101 0xd5c0f2891486af)) (q (w 0x5c44e83b7069a 0x30426a836283cb 0x152c43c434d86fe 0x4521d6c8cb119a) (w 0x58208ac9191e4e 0x3fa40b0c7e50222 0x2324486891f1242 0x24221d8c3b712e2))) (q (q (w 0x230c47f89f902c2 0xedc4b88919022a 0x3dc40f280170bee 0xaec2944115802e) (w 0x1484157894882c3 0x239c44e89191ad2 0x79646389151202 0x45600b8f71022a)) (q (w 0x17dc1ab83a5065d 0x3dc41db89711232 0x45400b86db0496 0x48405683a28497) (w 0xabe02a83ad0016 0xa5415783a50c05 0x24642908c150ada 0x230c1d28898852b)))) (q (q (q (w 0xedc3ee8971052a 0x92c08a80170de6 0x79208ac0171ee2 0x55c00b81151ee2) (w 0xc60018030802f 0x1c08ac18f17d1 0x4841d341e58076 0x3eb448a815303ca)) (q (w 0xc600b80311202 0xe24005810b02fd 0xf4a0f2c0550006 0x2afc231424b8542) (w 0xec7ca8d87068e 0x5c01881e51202 0x2a00bc0170d66 0x55c00b40318216))) (q (q (w 0x79673f850c802f 0x228c4888db911d9 0xa566af89f30a42 0x10cc73f89fb0acd) (w 0x63c03c8ba103ee 0xbdc3e48294855f 0x1d40d9889c865f 0x2ad45a583de868f)) (q (w 0xcbc1abc0ad151a 0x135426889010016 0x63c00b8363097a 0x1a12197c5e90d76) (w 0xd5c0fb84d10d3e 0x1bb473c436383ca 0x1a740fb8e7f1b1e 0x2a140b08a5c874b))))))) (q (q (q (q (q (q (w 0x12f434283a50b66 0x1f7409081eb052a 0xd8c17b87c90de6 0x63c197810b0016) (w 0x5c12385e90d76 0x230c3f2889886c7 0x50c1db897106c6 0x25c40ce432f865e)) (q (w 0x3554425419d8f96 0x230c44c88ff11c6 0x1d425e819d052a 0x5840f28813141e) (w 0x30403382d91af6 0xcbc0a881cd0d76 0xc0a060c017031e 0x1b42b584b908d2))) (q (q (w 0x5fc0728d7b03ee 0x91c1ae805706ea 0xe0c257834e80db 0x8ba0cec16f02fe) (w 0x83400580610d06 0x35ec0fb8f2b1562 0x1aec0ce80670376 0x55c00b82470182)) (q (w 0xa3c67f84748183 0x322c45a8357151a 0x67622a89d10522 0x1bac111826114ed) (w 0x1e8c4fb83d1079e 0x5140a387e70fbe 0x246c2c385b70ba6 0x395444e8901110a)))) (q (q (q (w 0xe0c05d830f0276 0x161c0f1413b85e6 0x231c442891b064a 0x240409e8e550336) (w 0x4ec0bc82cf060a 0x86c013800d003a 0x1b542348f2503f2 0x199c0fb84791806)) (q (w 0x9e1238d830cd2 0x221448d8da705f5 0xc3c09e89010277 0x66c09d41458176) (w 0x5e41828901027a 0x33f4014801f028a 0x1a9436c866308ea 0x39fc1478d5d040e))) (q (q (w 0x192403880270542 0x30c1ed83dd1916 0x3dc4123806d033a 0x5c06080a100aa) (w 0x221409a891a803f 0x4fc72a889d1202 0x11e436986d5003a 0x19a433383af0a9e)) (q (w 0x9e6868908803b 0xe5c3a4879907a1 0x231c442891b0fca 0x74150806d913a) (w 0xd5c1ee8f2d0c92 0x5c12381eb0016 0x4840a180550182 0x11d200ec01f0216))))) (q (q (q (q (w 0x4bc23c800b015a 0x231c4a487e507c2 0x115444e82910a32 0x7414182a100da) (w 0x7c0a181210216 0x262c02a80c1002e 0x2bba00ec0170142 0x27ec3338c87088e)) (q (w 0x9cc0fb8e7f0c4e 0xf7a00fc1791ee2 0x2c431282bf1162 0x7c0038d830632) (w 0x2fa450780e509a6 0x7e1238f710466 0x3940bc8383095e 0x3dc41198a0f17d2))) (q (q (w 0x1b600e80c1002e 0x1c60a181271139 0x2a1400f406d80da 0x1b440f898b0242) (w 0x7600b80c1003a 0x7e00186b30271 0x72036c0030271 0x94c5f4401f803e)) (q (w 0x2e840c782af0866 0x2c41a18f2a8163 0xcca060c6b307de 0x30e52e82490416) (w 0x63c5f481bd05da 0x30606086b3031a 0x246479582131201 0x5e2060c6b30182)))) (q (q (q (w 0x53c73f824d0b36 0x55c7d680c10542 0x7e00e8017003e 0x2262060c0030015) (w 0xcd40d9824901e6 0x3c9419980751232 0x5441bf8f95075e 0x207c0a18b99031a)) (q (w 0x42c1db89710242 0x5c00e86b3003e 0x1d6427f892881cb 0xcd419980f9023e) (w 0x2e4c1ed8aef10ee 0x7ac1468d5d06fe 0x304090881f0286 0xa8400f80db0216))) (q (q (w 0x39473f814f049a 0x7400b86b31742 0x39473f814f0726 0xb208fc017003a) (w 0x1bcc3ee81e91d56 0x22646b68880805b 0x4d61c1816e824f 0x246c09384af005a)) (q (w 0x2a1473f824d023e 0x207c07282a1029e 0x2c7ca80c10242 0x1acc00f80db0216) (w 0x747d6801d002e 0x2b47ae854e802f 0x7e0a58190803b 0x227446088790442)))))) (q (q (q (q (q (w 0x1e8c1c1817d060e 0x1ffc026402d876e 0x294c44e83e10a42 0x1b6c0168381015a) (w 0x7a016c91504de 0xe0c0be888b0aea 0xb60168918803f 0xdf40be816105b1)) (q (w 0x2402026c81f1316 0x1aec0268017005a 0x2462016c15702a6 0x1aec2fb83b1053a) (w 0xe82016c157005a 0x8a41ba800b015a 0xb60168900809b 0x17dc3ac829d1c81))) (q (q (w 0x55c0168143122a 0x4441ce402d9202 0x2a8c47b40c18cda 0xf841508125098e) (w 0x3b4529800d003a 0xe4403a80490a3e 0x25c437981110b7a 0x247413788c7076e)) (q (w 0x3dc444e83b712e2 0x23dc21c88f28093 0x2ba446440db91c2 0x36c47380ff121a) (w 0x1ef43e48401123a 0x1bcc17b89710fba 0x21f2024c049076e 0x3dc206dc5950e2e)))) (q (q (q (w 0x5c016889d0092 0x3d62016c9011276 0xdf42d480ad156a 0x231c44e882102fa) (w 0x12601680170d76 0x11e40978f1d11e9 0x3154008836f13d6 0x231c5f886cf0da6)) (q (w 0x115444e805b0a32 0x394024890081cb 0xa6a024c02d002e 0x1d434482ff0326) (w 0x18245d5821d0d8e 0xd62072ca5714ba 0x23d448d86890ae6 0x231c00b80491232))) (q (q (w 0xa8400e82d481ff 0x1e8c18383d30706 0x1edc12f87e7110a 0x246c290833d11ea) (w 0x12413780171232 0x11ba07fc8c701fe 0x19a432484471942 0x221208fc24714ae)) (q (w 0x3c9403a85c30716 0x47c005821b08f2 0x9bc6c1801d03ee 0x1542093c8f5048e) (w 0xa3c2398423098e 0x2d22097c8f50ae6 0x18cc6e184c71ba2 0x11e42b98f710dd6))))) (q (q (q (q (w 0x50c16781748277 0x4ec1c187e5077e 0x26d42e98479025e 0x1d244f087cf13ee) (w 0xf4c3cc879b0f42 0x231c7b881270542 0x49e47a891b0ae6 0xc542e1829f1109)) (q (w 0x3c9435280f100ea 0x86c02e8479151a 0x740fb811f0016 0x23d413782471b06) (w 0x1b64104834481e3 0x4442638476823f 0x23d42b988c71ee2 0x4442638c4e825f))) (q (q (w 0x294c23983e10846 0x15cc463826f051e 0x27dc09d413d91ea 0xf443cc879b0f9e) (w 0x68c1828d7a8277 0x1d2c222814302ea 0x4442638435098a 0x47c44286251692)) (q (w 0x4f409d8383072e 0xa8409785d308f2 0x1464093833501e2 0x231c7b880a104de) (w 0x23d448d8573048e 0x3c409787b681e3 0x3fc44e88f51236 0x12600b8049005a)))) (q (q (q (w 0x2402078c2cf02f1 0xb4050898b0092 0x1cc407989188093 0x7c0bc40a1918e) (w 0x4c0a182cf0a42 0x25c408887e5042a 0x2a14578401f876e 0x4442de801f0026)) (q (w 0xedc4b888f5118e 0x1240168017113a 0xa8412e80e48027 0x91c19e8b7d060e) (w 0x1bcc40c83b70f46 0x227446388f51232 0x7e00b8013005a 0x41c0ff81831329))) (q (q (w 0x1a8407d8b730efa 0xcf4183845b0eea 0x238447d88f311fa 0x1f741db87870f46) (w 0x1484368402d8de6 0x231c01689191236 0x5c009801f113a 0x1d5a009c9010092)) (q (w 0x357c5a9872d0112 0x5540ac88e717ce 0x1bcc3ee88f5098e 0xedc4b8891d0f92) (w 0x3dc444e890105ee 0x55c02480170026 0x1dea00fc06d0027 0x245437987dd02a6)))))))) (q (q (q (q (q (q (q (w 0x26c424402d82ae 0x26404e404991c2 0xb448c80991316 0x240400f8013002e) (w 0x7dc0ee827c802f 0x4c3598016803f 0x5e2ba88388027 0x3b2016c83911e9)) (q (w 0x2a0413783b916ea 0x70454c856e8133 0x4c0a0812d0137 0x3a047c3843481cb) (w 0x3d7c540892f04aa 0x2a04076801d125e 0x67c321825481f7 0x1a6c23c87d51a3e))) (q (q (w 0x50c52383ab05ee 0x106c0f580fb02ce 0xee454080ed0052 0x4c072826f0a5a) (w 0x5c40bc40ff9202 0x71421f8975059e 0x7f2093cae30a0e 0x284480412f87d6)) (q (w 0x45e08b837e8143 0x49c1c083830151 0x4c37987990d76 0x37146d1869a8153) (w 0x59c0fe85b3148e 0x1bcc3ee88c70152 0x4c07f80e50142 0x24c12140a19202)))) (q (q (q (w 0x2860ab80a08127 0x2a60918ae30389 0x5c43e40e181c2 0x5a40cb401791c2) (w 0x240407080e58292 0x4b2050c0a10026 0xdfa070c0130282 0x4c0a080571532)) (q (w 0x15e0508f7101c2 0x140038be91ee1 0x50405080e100ae 0xa407640578026) (w 0x2a04137841b0772 0x3860df80128053 0x5fa07fc5230a79 0x3e465f8015022e))) (q (q (w 0xbdc3e4826501c2 0x4c02b802901fe 0x52070c0a11ee2 0x3e47b8811781fe) (w 0x1f245718507038a 0x28401482f701c2 0x3ea014c0570026 0x3dc2070c0130292)) (q (w 0x7ac0708a47005a 0x50c02b80a10a5a 0x386009802902ce 0x45a016c56d0059) (w 0xba2093c0f90236 0x25ec10782b30b36 0x2afc39b856d1e36 0x1f2409385888277))))) (q (q (q (q (w 0xa407082f703fa 0x2122009c01300ae 0xa624488651b8a 0x240405080131ee1) (w 0xf7a009c0a10d66 0x159202bc1891eb6 0x15a050c58d09a2 0x17a41a68eb7015a)) (q (w 0x4c0508055009a 0x15e0c7834c809b 0x15c050c68302fd 0x2272070c6bb0bd2) (w 0x1841d140c18182 0x8a400580e10ad6 0x18635d85e900ae 0xbdc28c87c91abd))) (q (q (w 0x159c21984430bb2 0x38650784bd0b22 0x49e2b38adb0bb1 0x14641d780391171) (w 0xe617b87c91abe 0xe409ec2a112c9 0xb7c10386f30f32 0x49c2c98ae70332)) (q (w 0xbdc3e48d5f0a32 0x12f400381790706 0x13400280e1141e 0xe635d80610026) (w 0x35a44638f1f1d7d 0x7dc0b0889d11ce 0x283c25e803900ce 0x1340308005031a)))) (q (q (q (w 0x1450780a10d76 0xe635d804d00c2 0x64a030c1cd1665 0x8b479240a180ea) (w 0x7da070ca5714ba 0x19c139414586ea 0x1d454180c080cf 0x1aec1c0838301da)) (q (w 0x28f2060c039031e 0x63c060801d0542 0x4c47d0401d8072 0x4443c385b1071a) (w 0x30403a8d948183 0x74060c8c70b7a 0x1aec1db82f70ea2 0x1bcc3cc889d027a))) (q (q (w 0x3bd43148b90803b 0xedc3a880c08263 0x4c444e8e7f05ee 0xe403381f71cfe) (w 0x1aec009801d031a 0x1d40e3889c8073 0x166c16c406781c2 0xe403382a11cfe)) (q (w 0x7635d818d003a 0x5cc1c1826d118d 0x1c400e80399232 0x19e809884e803b) (w 0x30617482091ac5 0x38628b83e114a5 0x33bc32085d7188d 0x4f64c4813185a2)))))) (q (q (q (q (q (w 0x1aec009801d009a 0x26240908130809b 0x13600e8013009a 0x18e0ad80631245) (w 0x2aca090c1211311 0x1cf47578eb10a32 0x4c64c488c70222 0x6341bf816103ed)) (q (w 0x134098889c828f 0x3b2200ec013003a 0x35b2026c9870b22 0x2454442891b09be) (w 0x190475b8ae1009a 0x7444e80132026 0x2214658891a8263 0x112457384130842))) (q (q (w 0x129c25989930bb2 0x4c75b8ae1009a 0xf4a026c2451996 0x245426f886b0676) (w 0x6d403a88c7009a 0xedc3d182f70ea2 0x227400e81311caa 0x239c6dc89e8809b)) (q (w 0x1f243a89013118e 0x8cc50784bd05ee 0x4046bc41318026 0x12f447388c70262) (w 0x8cc17b87c9141e 0x742ed889d009a 0x3c2026c0710026 0x1d407040f18706)))) (q (q (q (w 0x231c26381c70222 0xbdc3e488f5113a 0x242a070c04d04de 0x4c647a88e71442) (w 0xbdc3e488c70222 0x13644e804d01c2 0x2b8436986cf0021 0x740268f7081c3)) (q (w 0x76009801d0b8a 0x26a026c1ed0015 0xd5441d409b8282 0x2a4c2b8810510e2) (w 0x54e37988190ae2 0x6fc0e08ae30251 0x7b42b781c082ab 0x2bcc07485ea82b3))) (q (q (w 0x55480381bb01be 0x3a625f8241037e 0xf3a0aaca931191 0xc8416781790706) (w 0x56421f815302aa 0x1bcc3d187871032 0x54e00e84bf076e 0xe0416c8ae309d5)) (q (w 0xe0c0ac88b882ab 0x7435d815302aa 0x556097801c82a7 0x16241d782a11065) (w 0x55400583b70f46 0x740a981690292 0x5f60ac801c82a7 0xbb405a80fd01d1))))) (q (q (q (q (w 0xbdc3e4817d015e 0x4b40df80f91232 0x54c463801d0026 0x1022074c155016b) (w 0x36dc150866f1466 0x12c41d781eb028e 0x4c21f844b154e 0x3e40a68ae302ce)) (q (w 0xbdc3e4800b0b12 0x54c04c814902d2 0x7407480b50282 0x3f40ad844a81fb) (w 0x54c05a81670026 0x7205ac0e9003a 0x26c00e40e9825a 0x74074809a81fb))) (q (q (w 0x172c07889748137 0x71407c80150676 0xd741bf88c715c6 0x3a404d82f70f92) (w 0x172c1ce40f1803a 0xd6c07c8383002a 0x4b617b87c9038a 0x4b403a84f511cd)) (q (w 0x1ef425f80f1122a 0x3a404d815905ee 0x4b605a8f71003a 0x3e41c185cb0029) (w 0xbdc3e481c506b6 0x7c02e8272802b 0x16c6e784790c62 0xbdc3de801301c2)))) (q (q (q (w 0xe0c13c40e1816a 0x360a0a9c179028f 0x54c02e81f71af6 0x231c00a807501c2) (w 0x3dc404d80e901e2 0x2d4096824702b2 0x363441c4015803a 0x7ac07d88f50137)) (q (w 0x59c0a1852d1ee2 0x2d400e81410292 0xb42ee40e1802a 0x70c07c80410a32) (w 0x5407081410286 0xa62016c013003a 0xf440fb800b0542 0x1e8c060838300f2))) (q (q (w 0x2b8c01640c1876e 0x5241b980c106fe 0x4c00e801502d2 0x21fc50a86a0805b) (w 0xedc3d1809b11fa 0x304216802c8183 0x50c00988c7025e 0x2d400a814102ce)) (q (w 0x5605a8f71003a 0x74009840d0131 0x26607e802d816a 0x14642f084791f9d) (w 0x3e417b87bd0082 0x6fc0e080751ee2 0x2640168013003a 0x18bc2ee402d816a))))))) (q (q (q (q (q (q (w 0x20e46f6856d01f2 0x50c097894b0896 0x4c0168f7102ce 0x26417b87c9002a) (w 0xcca00ac01d016a 0xa5c105801b0bda 0xad41c18013053e 0x5400180550712)) (q (w 0x17f42698aac8037 0x197c207401d8b22 0x6241ef8ccb08ea 0x39c19984d30526) (w 0xe240bf837f1d6e 0xc3c103801300aa 0xb600a8003056a 0xcc4020c6190369))) (q (q (w 0xa8400a802d01f2 0x7444e82df0ff6 0x3adc6db82b50706 0xdfc17b87510026) (w 0xc02a838902fe 0x6e00d80151f5a 0x6c44e899b1309 0x6e00a80130d66)) (q (w 0x2c08c83bb1935 0xacc0fb82010416 0x1bbc3fd83350542 0xc1c180bb03ce) (w 0x5400182b5122a 0x227405080ec803b 0x1fec150820111ea 0xc15a8383110a)))) (q (q (q (w 0x7600e80150036 0x6c00e83610279 0x39fc6a3401b8026 0x17f403c801f09a6) (w 0x348c1478668803b 0x3adc1bf801d06da 0x15415a838902fe 0x4c25280150006)) (q (w 0x33f4147866a803b 0x54001818f01da 0x7e00984a51016 0x53c016c24d02fd) (w 0x7c21b82690cd6 0x4c2528015003a 0x7e3598014803b 0x19f200dc01b003a))) (q (q (w 0x49c5df86f515ea 0x283c00985910ace 0x1514093401d831e 0x285c48d409995ce) (w 0x2641ec8aef0ada 0x4c3fd82b300ce 0x283c1bf84d3122a 0x5415a8383031e)) (q (w 0x762f48057003a 0x15e0e583691109 0x6c44e8013003a 0x1c5f48fac803b) (w 0x6c00a818f003a 0xacc033886a803b 0x19e37787fb0696 0xe0c03380571139))))) (q (q (q (q (w 0x4c00e891902e6 0x1840c5401d922a 0x3e40204057807a 0x1fec19a82a10666) (w 0x10617b87510dde 0x7dc105889d06d6 0x5e4139838300c3 0x15e0c6801500ae)) (q (w 0x7bc0c980890e55 0x7dc14f82f3110a 0x1fec1058223055a 0x245423880410dde) (w 0x239c17b8751031a 0x13e2033c38311ea 0xaac241891b008a 0x6a408789570aae))) (q (q (w 0x1f2409884c7035a 0x23d447382f70faa 0x3eb448a80670113 0x23d4009817908ba) (w 0x1f543e4875111ce 0x255a033c01505ee 0x22203ec07d0916 0x1d4447388f508ba)) (q (w 0x22617b87d50f92 0x227204ccf950015 0x6c00e805700ce 0xe240b0821880cf) (w 0x1f403382cf049a 0x2274473874f101a 0x6340c780571f5a 0x7400a89150036)))) (q (q (q (w 0x1fec1508f2a80af 0xe0c126820b06d6 0x4c0e4817302fe 0x932033c01500ae) (w 0xe22050c2bb056e 0x2841b38f2b1f2a 0xb3c473807d0432 0x2034033889d02fe)) (q (w 0x7402b82e50e9e 0x7600a89150036 0x5ca016c1c90059 0x1acc00e40578706) (w 0x82c020401d802a 0x9cc0bc81f70706 0x19740524041831a 0x642cf823b0df2))) (q (q (w 0xcb46c78d4709d6 0x7341268389064e 0x2274020803d1af6 0x747d6806317b2) (w 0x63c0c680150026 0x7dc10383328083 0x6f4061828d1cfe 0x3eb45078be901be)) (q (w 0x19e0c7818d002a 0x634105828d14b9 0x11602288f480fb 0x227448c88e71216) (w 0x747d6804100ce 0x403a00dc01b002a 0x1061c187fb0542 0x6c21b802d02e6)))))) (q (q (q (q (q (w 0x54009801d00c6 0x3eb200dc0150d66 0x5470c86471162 0x4c00d81eb031a) (w 0x242c28c879c803b 0x19e3238b4d1232 0x23d40338a1b0df5 0x358c34389150286)) (q (w 0x4c00d81eb031a 0x7600a8fad003a 0xccc19a824b1e49 0x1d6403a80f900cf) (w 0x3e5409080a18366 0x5440a1810b06fe 0xbdc3a8889d0036 0x29600a83b70f46))) (q (q (w 0x2a0c0b586e90365 0xc076837f00ea 0x63c00d8143002a 0x22141cb83c2816b) (w 0xdfc7ca80668187 0x3e448d80c302d6 0x2240d9875900ea 0x29447a8919016a)) (q (w 0xbdc1db87510f46 0x5440a18013113a 0x7400a89150036 0x290200ec0151f5a) (w 0x35418a86a70dda 0xca40fb837f1b1e 0x19c1058f95051a 0x6cc3ac807501f2)))) (q (q (q (w 0xedc3a887a3113a 0x6340a18bd905ee 0x3eb403181eb02a2 0x5400d8013003a) (w 0xbdc3a880a080cf 0x50c44e83b70f46 0x1f400d806302a2 0x5400e801300ce)) (q (w 0xf40af8b32803b 0xe0c03c806080cf 0x7400d806702de 0x3eb400980150392) (w 0xd1c5584061802a 0xbdc3a887fb0542 0x7400d8143026a 0x100c01b892280cf))) (q (q (w 0x2ec0f381f70016 0x5940b58015032a 0x72c442816f0036 0xde00e8067113a) (w 0x6c001808f0711 0x361a033c015006e 0xbdc3a881b300ea 0x6c00e8143065a)) (q (w 0x1f600a8037113a 0x3c241558a871235 0x19c44e807d0242 0x1d3c4068037059e) (w 0x18400d81430026 0x2e62030c0151f5a 0xdc01e81bd1af6 0x6c00a801d00c2))))) (q (q (q (q (w 0x5c411f401b803e 0xe1c164844b066a 0x37c40c78a7306fe 0x6c00a80a9097e) (w 0xf441a58896803b 0xe0c0d0844b0dde 0x12fc6f8891502ea 0x5400d83b70f46)) (q (w 0x361a00fc01d1232 0xe2415c83530656 0x54054801d003e 0x16241bf401f8036) (w 0x7c0a4816914e6 0x361a01bc0150036 0x26401b81fd15c6 0x5400f814902d2))) (q (q (w 0x112c020401f8036 0x12fc6f881750342 0x10dc009802d0036 0x4e00a801f003a) (w 0x4c01e800f0711 0x7c00d80150152 0x1acc00d801501ca 0x1184463400f802a)) (q (w 0x2622009c1790706 0x3abc26f40018002 0xfc444284090a32 0x227448c81cb067a) (w 0x24540bc874f0706 0x35c400988c702ae 0xcf41df4013801e 0x1e1c48c889d118e)))) (q (q (q (w 0x4e00982cf076e 0x11d200ac3650289 0xfdc0568607076a 0x1cec0e9401b842e) (w 0x3c9403a89190c5a 0xe0c7d786090c02 0x230c2c38708803b 0x232c466887913e6)) (q (w 0xb65278606803f 0xb433185ff08e9 0xa34665842b1a46 0x7a016c00f051e) (w 0xaf40fb838b003a 0xde1c1818d19f6 0x12945a18d230cd1 0x6c1bf802d006e))) (q (q (w 0xb6007801319f6 0x34c19e8a390975 0x1812020c111148e 0x23ec44584c70296) (w 0xa3c3a383e10082 0x291c00f80371272 0x63415e81f70716 0x348a01bccfb0706)) (q (w 0x3bd433485ff0596 0x17fc0b14041894a 0x1294020828f0e8e 0xdfc0bc802d006e) (w 0xaf40fb82730036 0x6340098cfb001e 0x7dc00d837f00ba 0x634009800f057a))))))))) (q (q (q (q (q (q (q (q (w 0x39fc5fa401b99f6 0x342c20b87ca805b 0x2a14287843f1b46 0x7c088801d051a) (w 0x2ec1848383113a 0x63401681f7061e 0x1e8c183827a803b 0x44430087cb01ee)) (q (w 0x14644638c331a16 0x3ac5738d8b0ace 0xbb4269801d177a 0xabc25e8115000e) (w 0x634009800f141e 0x6c1c1889d031e 0x9cc1fd81f6803b 0x363460e401f831a))) (q (q (w 0x1e6c4fb88f51236 0x231c48c8037860e 0x5e41c1801d0176 0x6c00f802d03ee) (w 0x634007801319f6 0x7e5198036803b 0x28e201bc61f07e9 0x105c76e87e7182a)) (q (w 0x246444e8111067a 0xdc4e78a3f118e 0x1742b6837f042e 0xfec05881f71faa) (w 0x33ec0c68013001e 0xde00e82cf0036 0xcf420b880f1e5d 0x1a2444e88c70222)))) (q (q (q (w 0x246410b82cf1236 0x7dc02e811506fe 0x6340078013005a 0x6e00d8037003a) (w 0x4c00d806302ad 0x35ec2828fae8037 0x13c400a817306ea 0x35c4009800f0036)) (q (w 0x560388013801e 0x24044428eaf109d 0x7640ea81cb0a32 0x48444e811112f2) (w 0x4c00a88c70e9e 0x3c35c800f1ae2 0x7642e289008027 0x1ac40094015913a))) (q (q (w 0x28c6b84013801e 0x4c007818d0037 0x7c414f8172803b 0x24246868980805b) (w 0xe600e8038806f 0x110400581ed0895 0x2f40168039097e 0x4c007801d0626)) (q (w 0x8a4175800a805b 0x3c00e8313005a 0x7d400d401d8026 0x76009800f003a) (w 0x524007818d0b1d 0x7400d801302d2 0x3c3588013001e 0x1662007c00f0d72))))) (q (q (q (q (w 0x3c1c181cd0002 0x306c7f485b08003 0x9ac5994013913e 0x602980010d52) (w 0x6e33682390365 0x400780570b31 0x2a244d889f88003 0x74416e85f5087e)) (q (w 0x231c00781d503b2 0x228c44885f4803b 0x274c399801d1136 0x1bcc383874f0f32) (w 0x4e00988c7001e 0x4463874f0e66 0x98a000c053001e 0x242a00ec25919aa))) (q (q (w 0x1c1c4e9823d12ee 0xe0c0b9800f0552 0x2454463800f19ee 0xb4c19b831e805b) (w 0x400a802c8073 0xb6735800e8003 0x31b44ca82db1dd5 0x274c3b789771232)) (q (w 0x1d3c39980390e0e 0xbdc3a8801a8073 0x6c13f8ce08037 0x3c016890b0072) (w 0x239a016c89d118e 0x1ec42781f71e96 0xf0201cc01b011a 0x21347a588e50222)))) (q (q (q (w 0x1ac01c81f719d2 0xb444e88c7076e 0x20a016c001001e 0xc1c36386c90816) (w 0xe619e87991032 0x6c043839f0101 0x15e25489828083 0x246c19e80410645)) (q (w 0x2464101874f0e66 0x2df415280388083 0x10448889130d12 0x227400786f30c96) (w 0xb60168001118e 0x1ccc10181110649 0x16c201cc00f0e9e 0x80c2fc8405044a))) (q (q (w 0x23947a5884c8083 0x49202ec08d00f6 0x104339884f00ae 0xe416d8eeb0fee) (w 0x1fd435e864b0222 0x1d43a787330e0e 0x239c01cc00f00f6 0x106007801b011a)) (q (w 0x15e17b87510b79 0x19a413a8cc10689 0x21340fb84a90582 0x23403d805d11ca) (w 0x2274007804100ae 0xb64638001005a 0x142020c3cb1009 0x1464cc81cb03a2)))))) (q (q (q (q (q (w 0x2341cc80390e61 0x44410183230082 0x3c3a78733118e 0x2274016800100a2) (w 0xb6101881a8003 0xe638389d3050d 0xf42020c10707c9 0x1c943b4818104b2)) (q (w 0x12c1018041010e 0x1e640168805113a 0x242c3a787330de6 0x3c1400d404b801e) (w 0x1d3c39982f30082 0x4025889d0406 0x6e463800f1216 0x144016823d06e9))) (q (q (w 0x6c463889d001e 0xf2c2d8402d8002 0x1d3c39980510406 0x231c016889d001e) (w 0x54029402d8036 0x4a00ac02d0036 0x1ccc00a80790d46 0x6c463802d0e9e)) (q (w 0x2152000c00f0002 0x22b2009c07b0102 0xaa40958285003a 0x40a18256802b) (w 0xc8a000c8c7113a 0x6bc4b287310502 0x1e643c386b104ae 0x400786f3076e)))) (q (q (q (w 0x6463889d00ae 0x2454007847d11cd 0x7603c86a28037 0x200dc01b1139) (w 0x604145402d8d66 0x12e35c80008083 0x20406780cd150d 0x20343ac866d010e)) (q (w 0x32c36640518e9e 0x21c04040538192 0x1a343458f6480af 0x1640028be880bb) (w 0x2404267814305ea 0x1741c740619232 0x1411b82cf1366 0x26d402c8a5f13da))) (q (q (w 0x50c1db808d05ee 0x24640308901099e 0x108c5fd85d880b3 0x16445f58cb309de) (w 0x220a02ecbd90bfa 0x94063884d0172 0x16402e804511e6 0x23417b87bd05ea)) (q (w 0x3c48c84cf0286 0x6c00088e71236 0x10200dc02d0096 0xa8c6328cd10ece) (w 0x1b12020c7731366 0x2a1c33b85090be2 0x13c3bb828b030e 0x6cc4d9804118ca))))) (q (q (q (q (w 0x20643b982f70ea2 0x1dd43a7880d0de6 0x14402983b70f46 0x246448580418d12) (w 0x14c02b4045811a 0x23b45e8804100a2 0x6c36d804511ca 0xc5c007802d0096)) (q (w 0x1b2a00dc89d0002 0xe2417040418212 0xc4022c00f00aa 0x76c483403180aa) (w 0x1bcc40088ff1206 0x2c1a08176809f 0x33dc1c1816f047a 0x2cca028c389001e))) (q (q (w 0xf60e48311007a 0x14e01e83831fb9 0x1a4037804301e9 0x10e0b28009001e) (w 0x21c00980411091 0x4c02180508027 0xe0c48d8e11110a 0x1e8c0f98cf700ea)) (q (w 0xec4808053004a 0x3c1db87730062 0x6c016804b122a 0x400d80030002) (w 0x23ec3db89268027 0x3d840c24025920e 0x169c260822b02e6 0x2b141388b6f161e)))) (q (q (q (w 0x33fc77a866507b2 0x12944058cfd07fa 0x12c001803100da 0x6c000800f0026) (w 0x2614000c89d005a 0x21ac758884e8027 0x1c2c00981d103aa 0x2ca000c89d0002)) (q (w 0x4e0e081bf0042 0x219a00dc1fd2015 0xedc3d180db16ca 0x1c1788236805b) (w 0x8f41744031800a 0xaa467b80390706 0x8dc65f81c500ea 0x3c8058009122a))) (q (q (w 0xc600780310002 0x37140ef8da70059 0xc40a088c703fa 0x26d4000800f06ee) (w 0xe0c28a402d85ee 0x712018c2f102f2 0x10600780b3197e 0xc40048237000e)) (q (w 0x5a018c001001e 0xe448089d500ee 0x14541c182e9047a 0xc40a1814102ce) (w 0x40168acd157e 0x1d401c4043801e 0x7435c80428097 0x12a021c6bd0bde))))))) (q (q (q (q (q (q (w 0x12e0b9835b047a 0x7401640538706 0xb400e8030805b 0x89c11e813a8063) (w 0x115c018814102ce 0x4007802d159a 0x942016c6b30086 0xb841ae82f103ea)) (q (w 0x3c02082e08063 0xaa40298cf68087 0x4805891500a7 0x25c0e04057801e) (w 0x15e000805700b3 0xd740bf80090081 0x1ac40008227047a 0x1060078057159a))) (q (q (w 0x2b341ae823d044d 0x1ac402b8041000e 0x308c0134041801e 0xea44da8cf7170a) (w 0x59c013ca4705ee 0x3c02081430282 0xb6359802d0002 0x1302020ca151181)) (q (w 0x3c005835d03ae 0x3a02bc6b1005a 0x402b891500a6 0x14c05581c080a7) (w 0x33c2029c02d0002 0x3c23c84a3036e 0x108c736804080af 0x119c1c18057167e)))) (q (q (q (w 0x3c6e281df19ee 0xbdc4da87d50002 0x220a020c6f31002 0x299c10184930e32) (w 0x1e8c00a8ceb17c2 0x145417c83b70ee6 0x26d411a86b1016e 0x20e447b401585ee)) (q (w 0x5202bc90312f6 0x15c0fe802d0082 0x50c000814102ce 0x21fa00ac00f00a6) (w 0x291c41c88fd1c22 0xedc3d18057002a 0x14c0a1814102ce 0x55c3598001001e))) (q (q (w 0xb66e281fc802b 0x168c23381ab13f1 0x3c48a80850bde 0xaa40254041802a) (w 0xe0c1c2800b122a 0x54000800f0b32 0xb3c1af40538082 0x119c1f1838311ee)) (q (w 0x368c21f89a30b32 0x14c7c180f90236 0x54000800f0082 0x174c1808c508083) (w 0x26d423389f91e22 0x25ec2e9405385ee 0xbdc4da80531206 0x37142498e1280a7))))) (q (q (q (q (w 0xaa4233897d13f2 0x59c0fe805300ae 0x3c02081430282 0x142020c0150002) (w 0x33dc3b9838306f6 0x104000800f076e 0x5b44704051922a 0xec2f781ab11da)) (q (w 0x10400a800f1202 0xb12028c91500a2 0x14e0078cf70706 0x1dfc23c80ef02e5) (w 0x3e408e8da31c0e 0x1f241c180531ff6 0x5400782f719ee 0x40208051008a))) (q (q (w 0xec2f7816c80a7 0x14c481891f11ee 0x540288455008a 0x8f40b9403b8082) (w 0x1d428a80390706 0x48c0e284f7159a 0x104000800f0076 0x371455f83aa8073)) (q (w 0x1ae402780db1b46 0x50c00780270db6 0x1040a481690016 0x401c814102ce) (w 0x25ec2dd4027802a 0x23a4481891f11ee 0x59c0a08143004e 0x5240b4800b001a)))) (q (q (q (w 0xc00080150072 0xe40a481690016 0x360ab80010082 0xd7200acf73044d) (w 0x4cc3588015047a 0x9e000800f0016 0x154201cc00f0672 0x1d9426385731446)) (q (w 0x219443981130902 0x30d442f886310d2 0x1f543e480ff022e 0x153201dc2f7136a) (w 0x21ac07f88c3020a 0x8dc01d89008083 0xe43588041059e 0x9c00480c503da))) (q (q (w 0x2a013c001001e 0xe6000835d14c2 0x15b41b88a6b1fa9 0x7ec170804308f2) (w 0x2419c877f0d36 0x7b4013800d1b46 0xee00780010072 0xec19c80ff10d5)) (q (w 0x3c000803903da 0x230c0bd88668077 0xe40f6803b120e 0x3a013c001004e) (w 0xe600380050062 0x2744804027804e 0xee09184f70d66 0x4e2020c6b3004d)))))) (q (q (q (q (q (w 0xec01380410d72 0x12a013c001004e 0x275c0e0403b8b36 0x10e06e82e08083) (w 0x9c00780410012 0xe1400540418002 0x3c7b9803a808b 0x3fec0e2809f0016)) (q (w 0xee00080270082 0xec00280070061 0x39dc01d4041801e 0x9e00080270082) (w 0x23f401dc4cb10fd 0x106523883911e2 0x25e42e780f30c21 0x1f243a78da3087e))) (q (q (w 0x12447d404b85ee 0x13ec2b688391202 0x37144d383830622 0xedc3d1806b0096) (w 0x37142d94049918e 0x231c02480c1006e 0x3c35882f7136a 0x5040b481670286)) (q (w 0x4006802703fa 0x9fc52f83d6806f 0x1bbc1e8833718da 0x23ca025c3b70f46) (w 0x18242b685fb1072 0xc44173811f09f6 0x147c28d804b0706 0x371400a83ed0a32)))) (q (q (q (w 0x1fcc00b80ff10d6 0x231c024806b0e9e 0x21ac6e28015047a 0xea00ac90101fe) (w 0x240400a891b0136 0x3400781fd006e 0x5040b481670286 0x1bba00ac001004e)) (q (w 0x148c01440379466 0x174c2e88839002e 0x5e17b89b51202 0x25c01a82c3017d) (w 0xeac23c85c707da 0x9441c98b1500e6 0x240469a83710d66 0x540fe80170ada))) (q (q (w 0x5240a1800d001e 0x4013814102ce 0xfdc24d8cf2802b 0x15040a340179492) (w 0x1b3c64e80110df2 0x1aec02d86d3118e 0x50422a8149002e 0x7f402080010156)) (q (w 0x5040b38143001a 0x3600a8001004e 0x54006800303f9 0x2fa2001c001004e) (w 0xd72006c3390562 0x55c001401180be 0x3e5c4e280e28007 0x6fc0e08021013e))))) (q (q (q (q (w 0x440184015870a 0x5e5f083228023 0x215a013d00b0001 0xa645586ef1e66) (w 0x409480110389 0x10c0df4031801e 0xd600780010012 0xbbc0e240318062)) (q (w 0xee0e4800d049e 0x5cc1c18f730ff5 0x53407c81c500be 0xbdc3e486b90076) (w 0xc099800f0d66 0xd2c42a403b8002 0xa434c82a71076 0x1063798819067e))) (q (q (w 0x21cc4938ddd10a5 0x6940e2804101f2 0x10436f400d801a 0x3e41c380418052) (w 0x1f2435c800d029a 0x4cc01d86b305ee 0x400180310016 0x40188c4d001e)) (q (w 0x3600080450017 0xc400682051c09 0xe4005c0010016 0x1640028012801b) (w 0x2c00681231f06 0x9a005c001001e 0x40f681bf0236 0x7040f68010801b)))) (q (q (q (w 0x2c00780011be2 0x21940bd88fa8017 0xd405740279182 0x4cc539800d0002) (w 0x1614006c001037e 0x37c4008400b8016 0x3c05980090016 0x40df81c10042)) (q (w 0x1340054009801a 0x7040108009070a 0x7f4004c001037e 0x26c4a5400b8002) (w 0x3406088c6801b 0x4340b381410286 0x5a40a480030822 0x5a008c0010012))) (q (q (w 0x21ac2b4833b020a 0x1e8c00886b1118e 0x1acc00783b70f0e 0x3bc41a48af48023) (w 0x12c401388390ada 0x5c5ce81fc802f 0x240a081431d8a 0x5e00080030022)) (q (w 0x50c21f800d006d 0x5c086814102ce 0x400481690292 0x22ac427400d8022) (w 0x112c008800f087e 0x40048167001a 0x212450d8806802f 0x5040a1883b10aa)))))))) (q (q (q (q (q (w 0x23ea010c0010012 0x11fc50d83d70d16 0x96437c82fd090a 0x19434382891b9e) (w 0xb3c473838f00fe 0xf4419a83830666 0x1dcc01082a71156 0x3c2c1db87bd0f46)) (q (w 0x48c1c982110d72 0x5c0e482510016 0x5040a481430006 0x342258011001e) (w 0x5e000800902ce 0x5c0b3844b0081 0x240078011001a 0x647cf400d8002))) (q (q (w 0x35a008c11b0386 0x4fc09b83330a6e 0x106420e8bec802f 0x273c01f8acd003a) (w 0x14ec2ee8ef70b3e 0x400481670a7e 0xc00689b1001e 0x3bdc5ec8b18803b)) (q (w 0x11340d340218006 0xfc2ee85df15ea 0x4004816702ba 0x8400189b1001e) (w 0xe4a013c00d003a 0x57c0f580b306a2 0x9c01e81c918c2 0x3c4d8801d0042)))) (q (q (q (w 0x400680090292 0x440fe401d8006 0x59c29f85dd1ab6 0x400680090282) (w 0x249a008c01d0006 0x3c441cb88c7003e 0xedc3d189a70052 0x8604d862a803f)) (q (w 0x50c0fe8dc5003e 0xa200fc14102ce 0x8c00b83350042 0x318401680b30032) (w 0x74008801f023a 0x50c001800f001a 0x240a081670292 0xb343c940038002))) (q (q (w 0xc0a4800b0156 0x600080090282 0xa8c02340039f5a 0xe54023400990ee) (w 0x4041e0400b8b96 0x135c00788c711ce 0xb8a006c003113a 0x59c09980af000e)) (q (w 0x4007852f01c6 0x460008f70800f 0x10fc00384671229 0x5e006800f0022) (w 0x33ac484833b0015 0x400788671186 0xe5410180468017 0x66377887310d2))))) (q (q (q (q (w 0x13b437082ff1aa1 0x20b460a82a30876 0x21dc005894f0dee 0x1bcc3ee80250dde) (w 0xe0c186400b801e 0x7e0008d70803b 0x10fc003801d0ddd 0x33aa00ec00d0022)) (q (w 0x1b5c18f8d0101e6 0x1e1c1c18311059e 0x35c403583b70dde 0x2a010c00f0002) (w 0x231c00080211ae2 0x10fc6d18007003a 0x1e00680170022 0x2e233857104b5))) (q (q (w 0x5040078339015d 0x5740074017801a 0xddc492401d8022 0x8e00e8021801a) (w 0x961c182d71465 0x3c379879911f2 0x10fc0068023122a 0x41457b40238022)) (q (w 0xc4416786d7063e 0xedc3c3800f00d6 0x1bbc1c188c7004f 0x8c0008d71087e) (w 0x94377402d8022 0x44006843f005a 0x2b52010c021004b 0xb62258d73096e)))) (q (q (q (w 0x79c05784310451 0xb40b3821f05ae 0x4401180250042 0x40078007002e) (w 0x10c2001c003001a 0xde41af81c104ce 0x10fc00540078282 0x360d883b68017)) (q (w 0x3c00f80110015 0x3a005c0011f5a 0x10fc46380010116 0x22740008fad0022) (w 0x9a00bc89d09ae 0x10fc00586ef0706 0x7c0008fad0022 0x47d688c68017))) (q (q (w 0x24493400b8016 0x26000800f1cb2 0x1bc401580d10735 0x6400081050a4e) (w 0x1bbc43b82a3054a 0x3eb4008843f0012 0x7c007800b0002 0x260008fad118e)) (q (w 0x2e00a81670a5d 0x325c25381b90385 0x2724225809f1812 0x5c004800b06ee) (w 0x198006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1687704),(3,120408469921839),(4,1245216),(5,1008920126656020513),(6,34458186136019935823126550),(7,46),(8,249),(9,7600774715381147320367),(10,1008920126656036897),(11,1294488),(12,2072728),(13,87420973490310),(14,16107618336),(15,231),(20,9297861653860079493152),(23,136904298946705),(25,1013423725880680583),(42,14698537099),(53,139104395567159),(55,8301967164614095544462),(66,74962256289203565623631904),(69,4206109880624634658847),(72,1116978479159509025),(73,1008893738108370977),(78,1117005966950015008),(83,359),(87,819742553691848850),(108,11437674913581332963359),(129,13208413754460270616614),(160,14698143899),(179,10671595675),(191,11946770586),(221,12013690994),(231,139104395993241),(246,10671562899),(271,10671595662),(280,74961665777186334172373024),(315,136904298848413),(324,1360113478899384334),(355,10671570959),(363,12617769117),(369,693630217910894639),(389,10470162465),(392,103366039797807),(398,7674777883151541780594),(402,1396146124410372118),(443,16979845277),(450,13892837515),(451,10671595670),(469,74961665939322517894856736),(475,432),(486,175925887434800),(543,136351656902713),(549,85772108693537),(608,1035941725292814383),(664,30239925518358),(702,1035951069262037025),(781,132506252345520),(831,16443138162),(875,30790016974870),(889,413),(899,424),(909,4169428074854378496017),(920,16643465271),(921,3449143),(927,10604380193),(934,132506251927705),(935,420),(952,31132791689943105130586126),(977,3547457),(995,15033679905),(1095,1008919575892967457),(1148,1441214007192518703),(1220,10604478497),(1223,932332544308953226),(1235,96723215973965194959642656),(1254,139103322103961),(1257,3481903),(1305,16912711741),(1375,1080987069696835665),(1380,113810125037703),(1382,131951059410991),(1439,114363102478471),(1520,8486322008206566809616),(1551,247715023680618510),(1554,76170628652453336196546705),(1591,1013424829015400495),(1660,121510666264714),(1762,87421443252359),(1801,1116992772810154000),(1819,11806461172968749006865),(1836,9150620988537844391975),(1928,1116992773615460380),(1949,113252852031503),(1976,2039922),(1985,932332544376094855),(1995,123155772473377),(2006,1499250),(2053,716157012946329734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x9dc225802f1849 0xc00b80090016 0x6ec05740218032 0x3eb40078141000e) (w 0x112a003c0170002 0x2400582d7184a 0x1c00c8003002e 0x31bc30d8914800f)) (q (w 0xe0c1e688f90542 0x10fc3798799000e 0x5c004800b0042 0x400780031f5a) (w 0x4006800e8007 0x22c19e8910800f 0x3c0008111000e 0x2274008801f118e))) (q (q (w 0x1f1c0008fad000f 0x2e0a182e28013 0x1e6448a873111f1 0x44007874d0de6) (w 0xc0038989118e 0x307c0a180d90012 0x231c088874f0e66 0x360078f3b000e)) (q (w 0x1d404a800b183d 0x3c006803300de 0x1c4c488c70222 0x1cfc00080090006) (w 0xcf472c4007800e 0x1d3c39986d7064a 0x3eb4003889c8013 0x46c7c140078002)))) (q (q (q (w 0x6a005c05505c6 0x263a006c1ed1b8a 0x340014017870a 0x3c0a0800a801b) (w 0x24a005c0030002 0x402a00ac0151592 0x1a00ccdc50126 0x7b400c401b801a)) (q (w 0x660038003003a 0x2afc3b88167058d 0x15f45668f97111e 0x7446380150032) (w 0x7c0038003001e 0x8670980288033 0x3c00d809d0461 0x33e437c40238022))) (q (q (w 0xc7433f8005167e 0x1ac23c84c10622 0x47b888c70756 0x269c1c18231001e) (w 0x3dc400583b70f46 0x1c000800f06ee 0x64011801b003e 0x233471b8926800b)) (q (w 0x840148f11072e 0x1e8c4d3838305ae 0x3c0028f71076e 0x1600d80070002) (w 0x17c0bf82cf0a61 0x6fc00981c101f2 0x231c00a81670406 0x6c002857d1f2e))))) (q (q (q (w 0x1c001800f003e 0x7c0e78084800b 0x1400789cd0022 0x28cc4d3400b8006) (w 0xedc3d18011001a 0x14007801d0e9a 0x2e0058003000e 0x2f8442381031099)) (q (w 0x1c6c43e401190a2 0x4e0f088871106 0x24400980a70021 0xc6c0044011918e) (w 0x1d407c8289079a 0xe1c4e987a30706 0x1c1c1db82d7043e 0x7c5668f710022))) (q (w 0x344638001001e 0xc2a004c0070016 0x1400680090e9a 0x5c0058003000e) (w 0x3eb4003800303da 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h53 h55 h59 h61 h80 h95 h96 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u34 Z1800 34),(R u123 Z2629 123)⟩,⟨⟨Z314,Z3952,Z314,Z314⟩,Z1135,Z2016,Z2948⟩,⟨⟨Z518,(R (R Z4136 u53 53) u117 117),Z518,Z518⟩,(R u82 Z1316 82),(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨Z664,(R (R Z1499 u95 95) u125 125),Z2342,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),Z1850,Z2680⟩,⟨⟨Z336,Z3978,Z336,Z336⟩,Z1182,Z2043,Z3003⟩,⟨⟨Z550,Z4164,Z550,Z550⟩,(R Z1364 u59 59),(R u43 Z2229 43),Z3319⟩,⟨(R Z721 u80 80),Z1533,Z2368,Z3618⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3900,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u34 Z1922 34),Z2795⟩,⟨⟨(R Z403 u80 80),Z4040,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1224,(R u43 Z2067 43),Z3087⟩,⟨(R Z617 u80 80),Z1404,Z2269,Z3424⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z1573 63),(R u63 (R u43 Z2401 43) 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3924,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),(R Z1982 u55 55),Z2901⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1259 u17 17),(R u34 Z2119 34),Z3196⟩,⟨Z643,Z1453,(R (R Z2323 u111 111) u125 125),Z3498⟩,⟨(R u32 Z791 32),Z1746,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z941 u17 17),(R u34 Z1811 34),Z2647⟩,⟨⟨Z318,Z3958,Z318,Z318⟩,(R Z1154 u55 55),Z2020,Z2966⟩,⟨⟨(R u43 Z525 43),Z4140,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u82 Z1325 82),(R u43 Z2174 43),(R u63 Z3265 63)⟩,⟨Z668,(R u32 Z1503 32),Z2351,Z3582⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R (R Z1877 u33 33) u53 53),Z2692⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,(R u32 Z1191 32),Z2047,(R Z3013 u114 114)⟩,⟨(R Z562 u107 107),(R u123 Z1376 123),Z2235,Z3324⟩,⟨Z725,Z1545,Z2374,Z3635⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3908,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1052,(R u98 Z1938 98),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1232 u96 96),(R u43 Z2077 43),(R Z3094 u59 59)⟩,⟨Z621,(R u32 Z1412 32),Z2281,Z3460⟩,⟨Z779,(R u32 Z1620 32),Z2448,Z3722⟩⟩,⟨⟨⟨Z275,Z3934,Z275,Z275⟩,(R u82 Z1108 82),Z1988,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1268,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨Z648,(R Z1470 u61 61),(R Z2327 u125 125),Z3521⟩,⟨Z795,(R u43 Z1763 43),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,(R u98 Z1828 98),Z2656⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,Z1161,Z2029,Z2977⟩,⟨⟨(R u43 Z531 43),Z4156,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u82 Z1332 82),(R (R u43 Z2191 43) u59 59),(R u63 Z3269 63)⟩,⟨Z694,(R u32 Z1512 32),Z2358,Z3595⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,(R u82 Z1008 82),(R (R Z1899 u97 97) u117 117),(R Z2699 u114 114)⟩,⟨⟨Z348,Z4028,Z348,Z348⟩,(R u32 Z1200 32),Z2054,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z575,(R u123 Z1387 123),Z2242,Z3331⟩,⟨Z747,(R Z1552 u96 96),(R u63 Z2385 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3914,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1072 u81 81) u117 117),(R u98 Z1948 98),Z2875⟩,⟨⟨(R u1 Z426 1),Z4055,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2096,(R u123 Z3101 123)⟩,⟨Z628,Z1428,(R Z2297 u61 61),Z3465⟩,⟨(R u32 Z783 32),(R u32 Z1630 32),Z2458,Z3735⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3938,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),(R Z2006 u111 111),Z2922⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R Z1285 u81 81),(R u98 Z2148 98),Z3222⟩,⟨Z653,Z1479,Z2331,Z3542⟩,⟨(R u82 Z906 82),Z1778,Z2598,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u81 81),(R u98 Z1838 98),(R Z2671 u50 50)⟩,⟨⟨Z332,Z3972,Z332,Z332⟩,(R Z1178 u119 119),Z2039,Z2992⟩,⟨⟨Z541,(R (R Z4160 u53 53) u117 117),Z541,Z541⟩,Z1342,Z2223,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z716,Z1519,Z2363,Z3614⟩⟩,⟨⟨⟨Z176,Z3886,Z176,Z176⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z392,Z4032,Z392,Z392⟩,Z1212,Z2060,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R Z613 u80 80),(R u32 Z1399 32),Z2265,Z3339⟩,⟨Z761,(R u63 (R u32 Z1563 32) 63),(R u63 (R u43 Z2394 43) 63),Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),Z1962,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,(R (R Z2114 u97 97) u107 107),(R Z3123 u128 128)⟩,⟨Z633,(R Z1441 u96 96),Z2307,Z3491⟩,⟨(R u32 Z787 32),(R u98 Z1735 98),(R (R Z2482 u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨Z305,Z3944,Z305,Z305⟩,Z1126,Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R u18 Z1299 18),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z658,(R (R Z1495 u95 95) u125 125),Z2336,Z3559⟩,⟨Z917,(R (R Z1793 u97 97) u107 107),(R (R Z2616 u55 55) u59 59),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3829,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z935,(R u34 Z1801 34),Z2630⟩,⟨⟨Z315,Z3955,Z315,Z315⟩,Z1141,Z2017,(R u123 Z2954 123)⟩,⟨⟨(R u43 Z519 43),Z4137,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u82 Z1319 82),Z2166,(R u63 Z3236 63)⟩,⟨Z665,Z1500,Z2343,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z1852,Z2681⟩,⟨⟨Z340,Z3979,Z340,Z340⟩,(R u32 Z1184 32),Z2044,Z3004⟩,⟨⟨Z555,Z4165,Z555,Z555⟩,(R Z1366 u59 59),(R u43 Z2230 43),Z3320⟩,⟨Z722,Z1534,Z2369,Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3901,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1932 98),Z2799⟩,⟨⟨(R Z404 u80 80),Z4041,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1227,Z2070,Z3091⟩,⟨Z618,(R u32 Z1406 32),(R Z2270 u107 107),Z3439⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u32 Z1607 32),(R u63 Z2402 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3928,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R Z1983 u55 55),Z2904⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1260 u17 17),(R u34 Z2122 34),Z3197⟩,⟨Z645,Z1455,(R Z2324 u111 111),Z3500⟩,⟨Z792,(R u43 Z1751 43),(R (R Z2487 u80 80) u128 128),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z948,(R u34 Z1813 34),Z2652⟩,⟨⟨Z319,Z3959,Z319,Z319⟩,(R Z1155 u55 55),Z2021,Z2968⟩,⟨⟨(R u43 Z528 43),(R (R Z4153 u53 53) u117 117),(R u43 Z528 43),(R u43 Z528 43)⟩,(R u82 Z1328 82),(R u43 Z2177 43),(R u63 Z3266 63)⟩,⟨Z669,(R u32 Z1504 32),Z2354,Z3587⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1880,(R Z2694 u114 114)⟩,⟨⟨Z344,Z4022,Z344,Z344⟩,Z1192,Z2051,(R Z3015 u114 114)⟩,⟨(R Z563 u107 107),Z1381,Z2236,Z3325⟩,⟨Z726,Z1546,Z2375,Z3639⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3909,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u98 Z1942 98),Z2859⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1233 u96 96),(R u43 Z2080 43),(R Z3096 u59 59)⟩,⟨Z622,(R u32 Z1413 32),Z2283,Z3462⟩,⟨(R u32 Z780 32),(R u32 Z1623 32),Z2450,Z3724⟩⟩,⟨⟨⟨Z276,(R (R Z3935 u53 53) u117 117),Z276,Z276⟩,(R u82 Z1109 82),Z1991,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z472,Z4111,Z472,Z472⟩,Z1273,(R u34 Z2132 34),(R Z3201 u61 61)⟩,⟨Z650,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨(R u32 Z796 32),(R u43 Z1764 43),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,Z960,(R u98 Z1829 98),Z2664⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,Z1167,Z2031,Z2978⟩,⟨⟨(R u43 Z532 43),Z4157,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u82 Z1334 82),(R (R u43 Z2193 43) u59 59),(R u63 Z3270 63)⟩,⟨Z695,(R u32 Z1513 32),Z2359,Z3596⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),Z2753⟩,⟨⟨Z349,(R (R Z4029 u53 53) u117 117),Z349,Z349⟩,(R u32 Z1202 32),Z2055,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z588,(R Z1388 u95 95),Z2249,Z3333⟩,⟨Z748,(R u63 (R u32 Z1557 32) 63),(R u63 (R u43 Z2388 43) 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3915,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1074 u81 81) u117 117),(R u98 Z1950 98),Z2878⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1239,Z2097,(R u123 Z3105 123)⟩,⟨Z630,Z1430,(R Z2299 u61 61),Z3467⟩,⟨Z784,(R u32 Z1631 32),Z2459,Z3737⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3939,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),Z2932⟩,⟨⟨Z498,Z4127,Z498,Z498⟩,Z1288,(R u98 Z2151 98),Z3223⟩,⟨Z654,Z1481,Z2332,Z3543⟩,⟨(R u82 Z907 82),Z1779,Z2604,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z967 u81 81),(R u98 Z1839 98),(R Z2673 u50 50)⟩,⟨⟨Z333,Z3975,Z333,Z333⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z2997⟩,⟨⟨Z543,(R (R Z4161 u53 53) u117 117),Z543,Z543⟩,Z1343,(R u43 Z2224 43),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z718 u80 80),Z1520,Z2364,Z3615⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z1021,(R u34 Z1916 34),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R Z400 u80 80),Z4033,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1214,Z2063,(R u123 (R Z3068 u107 107) 123)⟩,⟨(R Z614 u80 80),(R u32 Z1400 32),Z2266,Z3341⟩,⟨(R (R Z771 u80 80) u95 95),(R u63 Z1569 63),(R u63 Z2396 63),Z3684⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3919,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),Z1965,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,(R Z2115 u97 97),Z3177⟩,⟨Z634,(R Z1442 u96 96),Z2309,Z3493⟩,⟨Z788,(R u98 Z1736 98),(R (R Z2483 u80 80) u111 111),Z3756⟩⟩,⟨⟨⟨Z308,Z3945,Z308,Z308⟩,Z1129,Z2013,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z513,Z4131,Z513,Z513⟩,(R u18 Z1302 18),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z659,(R (R Z1496 u95 95) u125 125),Z2337,Z3560⟩,⟨Z922,(R (R Z1794 u97 97) u107 107),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,(R u34 Z1802 34),(R u123 Z2640 123)⟩,⟨⟨Z316,(R (R Z3956 u53 53) u117 117),Z316,Z316⟩,(R Z1151 u55 55),Z2018,(R Z2963 u125 125)⟩,⟨⟨(R u43 Z522 43),Z4138,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u82 Z1322 82),(R u43 Z2171 43),(R u63 Z3246 63)⟩,⟨Z666,(R u32 Z1501 32),Z2344,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1854,Z2690⟩,⟨⟨Z341,Z3980,Z341,Z341⟩,(R u32 Z1187 32),Z2045,Z3007⟩,⟨⟨(R Z560 u107 107),Z4166,(R Z560 u107 107),(R Z560 u107 107)⟩,(R Z1367 u59 59),(R u43 Z2231 43),Z3321⟩,⟨(R Z723 u80 80),Z1535,Z2370,Z3620⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3902,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1936 98),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,(R Z1229 u96 96),Z2074,(R Z3092 u59 59)⟩,⟨Z619,(R u32 Z1407 32),(R Z2273 u107 107),Z3445⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 Z1617 32),Z2435,Z3718⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3930,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4108,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨Z646,Z1464,(R (R Z2325 u111 111) u125 125),Z3505⟩,⟨(R u32 Z793 32),Z1752,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3763⟩⟩⟩,⟨⟨⟨⟨Z88,Z3837,Z88,Z88⟩,Z949,(R u98 Z1826 98),Z2654⟩,⟨⟨Z320,Z3960,Z320,Z320⟩,Z1156,Z2025,Z2969⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,(R u82 Z1329 82),(R u43 Z2179 43),(R u63 Z3267 63)⟩,⟨Z670,Z1509,Z2356,Z3589⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,(R u82 Z1000 82),Z1882,(R Z2696 u114 114)⟩,⟨⟨Z345,Z4024,Z345,Z345⟩,(R u32 Z1197 32),Z2052,(R Z3017 u114 114)⟩,⟨(R Z564 u107 107),(R u123 Z1382 123),Z2240,Z3327⟩,⟨Z729,(R Z1547 u96 96),Z2377,Z3641⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3912,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,(R u98 Z1943 98),Z2871⟩,⟨⟨(R u1 Z423 1),Z4049,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1234 u96 96),Z2083,(R u123 Z3099 123)⟩,⟨Z625,Z1418,Z2285,Z3463⟩,⟨Z781,(R u32 Z1628 32),Z2453,Z3725⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,(R u82 Z1113 82),Z1997,(R Z2911 u128 128)⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,Z1274,(R u34 Z2134 34),Z3220⟩,⟨Z651,(R Z1473 u61 61),Z2329,Z3536⟩,⟨(R u32 Z797 32),(R u43 Z1766 43),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3849,(R u1 Z102 1),(R u1 Z102 1)⟩,Z961,(R u98 Z1836 98),Z2665⟩,⟨⟨Z330,Z3969,Z330,Z330⟩,(R Z1176 u95 95),Z2033,(R Z2990 u50 50)⟩,⟨⟨Z533,(R (R Z4158 u53 53) u117 117),Z533,Z533⟩,Z1337,(R (R u43 Z2195 43) u59 59),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z703,(R u32 Z1515 32),Z2361,Z3602⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,(R u82 Z1010 82),(R (R Z1903 u97 97) u117 117),Z2767⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,Z1205,Z2056,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z590,Z1394,Z2261,Z3335⟩,⟨Z749,(R u63 (R u32 Z1560 32) 63),(R u63 Z2390 63),Z3668⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,Z1958,(R Z2880 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,Z2109,(R u123 Z3106 123)⟩,⟨Z631,Z1436,(R Z2300 u61 61),Z3488⟩,⟨(R u32 Z785 32),(R u34 Z1719 34),Z2460,Z3739⟩⟩,⟨⟨⟨Z300,Z3940,Z300,Z300⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),(R (R Z4128 u53 53) u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z656,Z1490,Z2333,Z3546⟩,⟨(R u82 Z910 82),Z1782,Z2610,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R u98 Z1840 98),Z2678⟩,⟨⟨Z334,(R (R Z3976 u53 53) u117 117),Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),Z2041,Z2998⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,Z1344,(R u43 Z2226 43),Z3317⟩,⟨(R Z719 u80 80),Z1525,Z2365,Z3616⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z1023,(R u34 Z1917 34),Z2793⟩,⟨⟨(R Z401 u80 80),Z4034,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1215,Z2064,Z3071⟩,⟨Z615,(R u32 Z1401 32),Z2267,Z3385⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z1571 63),(R u63 Z2398 63),Z3686⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3922,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),Z1971,Z2897⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,(R (R Z2116 u97 97) u107 107),Z3194⟩,⟨Z637,Z1447,Z2311,Z3495⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z309,Z3949,Z309,Z309⟩,Z1130,Z2014,(R u123 Z2941 123)⟩,⟨⟨(R u43 Z516 43),Z4132,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u18 Z1303 18),(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),Z2339,Z3561⟩,⟨Z924,(R (R Z1796 u97 97) u107 107),(R (R Z2620 u55 55) u59 59),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u17 17),(R u34 Z1810 34),(R Z2643 u119 119)⟩,⟨⟨Z317,Z3957,Z317,Z317⟩,(R Z1153 u55 55),Z2019,Z2965⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,(R u82 Z1323 82),(R u43 Z2172 43),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z667,(R u32 Z1502 32),Z2345,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1867,Z2691⟩,⟨⟨Z342,Z4017,Z342,Z342⟩,(R u32 Z1190 32),Z2046,Z3010⟩,⟨⟨(R Z561 u107 107),Z4167,(R Z561 u107 107),(R Z561 u107 107)⟩,(R u123 Z1371 123),(R u43 Z2233 43),Z3323⟩,⟨Z724,Z1536,Z2371,Z3632⟩⟩,⟨⟨⟨Z194,Z3906,Z194,Z194⟩,Z1051,(R u98 Z1937 98),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u1 Z417 1),(R (R Z4045 u53 53) u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1230 u96 96),(R u43 Z2076 43),(R Z3093 u59 59)⟩,⟨Z620,(R u32 Z1411 32),Z2276,Z3456⟩,⟨Z778,(R u32 Z1618 32),Z2446,Z3719⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3931,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z1985,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,(R (R Z4109 u53 53) u117 117),Z455,Z455⟩,Z1267,(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨Z647,(R Z1469 u61 61),(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨(R u32 Z794 32),(R u43 Z1754 43),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3841,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,(R u98 Z1827 98),Z2655⟩,⟨⟨Z323,Z3963,Z323,Z323⟩,Z1158,Z2028,Z2971⟩,⟨⟨(R u43 Z530 43),Z4155,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u82 Z1331 82),(R u43 Z2183 43),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z671,Z1510,Z2357,Z3591⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,(R u82 Z1007 82),Z1893,(R Z2697 u114 114)⟩,⟨⟨Z346,Z4025,Z346,Z346⟩,(R u32 Z1199 32),Z2053,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z565,(R u123 Z1383 123),Z2241,Z3328⟩,⟨Z735,(R Z1548 u96 96),Z2380,Z3642⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3913 u53 53) u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1071 u81 81) u117 117),(R u98 Z1944 98),Z2872⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,(R Z2089 u33 33),(R u123 Z3100 123)⟩,⟨Z627,Z1423,Z2294,Z3464⟩,⟨Z782,(R u32 Z1629 32),Z2456,Z3733⟩⟩,⟨⟨⟨Z288,Z3937,Z288,Z288⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z2912⟩,⟨⟨Z488,Z4113,Z488,Z488⟩,Z1280,(R u98 Z2145 98),Z3221⟩,⟨Z652,Z1478,Z2330,Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1769 u33 33),Z2594,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z962,(R u98 Z1837 98),(R Z2670 u50 50)⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),Z2034,(R Z2991 u50 50)⟩,⟨⟨Z539,(R (R Z4159 u53 53) u117 117),Z539,Z539⟩,Z1341,(R (R u43 Z2196 43) u59 59),(R u63 Z3272 63)⟩,⟨Z704,(R u32 Z1516 32),Z2362,Z3613⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,(R u82 Z1011 82),(R u34 Z1906 34),Z2768⟩,⟨⟨Z363,Z4031,Z363,Z363⟩,Z1211,Z2057,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R Z612 u80 80),(R u32 Z1395 32),Z2262,Z3337⟩,⟨Z750,(R u63 (R u32 Z1562 32) 63),(R u63 Z2392 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),Z1959,(R Z2881 u55 55)⟩,⟨⟨(R u65 Z440 65),(R (R Z4060 u53 53) u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,(R (R Z2112 u97 97) u107 107),Z3111⟩,⟨Z632,Z1440,(R Z2302 u61 61),Z3489⟩,⟨Z786,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2472,Z3745⟩⟩,⟨⟨⟨Z302,Z3943,Z302,Z302⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z657,(R Z1494 u95 95),Z2335,Z3553⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1791,(R (R Z2615 u55 55) u59 59),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),(R u98 Z1841 98),Z2679⟩,⟨⟨Z335,Z3977,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),Z2042,Z3001⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,(R Z1363 u59 59),(R u43 Z2228 43),Z3318⟩,⟨(R Z720 u80 80),Z1532,Z2367,Z3617⟩⟩,⟨⟨⟨Z187,Z3897,Z187,Z187⟩,Z1025,(R u34 Z1918 34),Z2794⟩,⟨⟨Z402,Z4038,Z402,Z402⟩,Z1218,(R u43 Z2065 43),Z3086⟩,⟨(R Z616 u80 80),Z1403,Z2268,Z3422⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z1572 63),(R u63 (R u43 Z2399 43) 63),Z3691⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3923,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1088 18),(R Z1979 u55 55),Z2898⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1256 u17 17),Z2117,Z3195⟩,⟨Z638,Z1452,Z2320,Z3496⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨Z310,Z3951,Z310,Z310⟩,Z1132,Z2015,(R u123 Z2942 123)⟩,⟨⟨Z517,Z4135,Z517,Z517⟩,(R u18 Z1306 18),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨Z663,(R Z1498 u125 125),Z2341,Z3572⟩,⟨Z926,Z1799,(R u123 Z2628 123),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
