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
private def s2574520 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102815948431499) (lf 132506252353741) (lf 3293443)) (node (lf 96216999387271) (lf 133603213598867) (lf 1117012018828214424) (lf 3359055)) (node (lf 100615582834823) (lf 103366643826842) (lf 123709823844560) (lf 3539327)) (node (lf 990895282651873428) (lf 15638012103) (lf 1099011914909499570) (lf 119859250413626))) (node (node (lf 11208351879) (lf 12685025453) (lf 133605361344659) (lf 3522841)) (node (lf 97316511015049) (lf 12416622741) (lf 53332555817045) (lf 3318163)) (node (lf 972878684850667668) (lf 139100906021037) (lf 1612345848116297766) (lf 86871619387416)) (node (lf 18144022470673) (lf 5436448843) (lf 1117027414004367540) (lf 123159932829786))) (node (node (lf 5033287691) (lf 97318524477583) (lf 14832836821) (lf 3211559)) (node (lf 14161191059) (lf 1515577) (lf 123709890978005) (lf 3309933)) (node (lf 85232590957988797898440714) (lf 12617973936) (lf 1117020816129196200) (lf 119857237147676)) (node (lf 30239724199943) (lf 43435743043599) (lf 13872528070709319761976) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 16174686377) (lf 6510288969) (lf 3211577)) (node (lf 17044108140563) (lf 16711622825) (lf 6510338127) (lf 3408249)) (node (lf 120409073868939) (lf 12027736546106405347334) (lf 13577380161131920359472) (lf 131951999451166)) (node (lf 7046766601) (lf 62128917192783) (lf 1056831) (lf 7046766601)))) (node (node (node (lf 9799024774) (lf 95669055742090) (lf 132506252353681) (lf 3482023)) (node (lf 96217938911371) (lf 1482805) (lf 12765570287955624935450) (lf 3342675)) (node (lf 819738705199775878) (lf 1548349) (lf 15101264080) (lf 100065222246416)) (node (lf 18144022454295) (lf 15638143177) (lf 66528306159669) (lf 131953878499386))) (node (node (lf 13356032135) (lf 15906349229) (lf 1744981) (lf 3522845)) (node (lf 936845489248256140) (lf 9002857885867424759956) (lf 68725718605909) (lf 3473761)) (node (lf 1269787) (lf 12684992669) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 53328528793617) (lf 7315496973) (lf 2040039) (lf 133055537627226))) (node (node (lf 9597722763) (lf 96768768655502) (lf 14832803989) (lf 3457327)) (node (lf 12013756563) (lf 66524279136281) (lf 139103053766869) (lf 3457393)) (node (lf 120407194837147) (lf 1507504) (lf 68727060930605) (lf 131951865233436)) (node (lf 96218610196615) (lf 114912858300615) (lf 68727329366109) (lf 2031736))) (node (node (lf 1171471) (lf 32439284441139) (lf 8120901657) (lf 3522875)) (node (lf 2080579607) (lf 33539064422427) (lf 6376087583) (lf 3187075)) (node (lf 51129505521691) (lf 126457260597382) (lf 132506990739632) (lf 100067235512366)) (node (lf 12416589993) (lf 53331750395921) (lf 8658067569) (lf 12416589993)))) (node (node (node (lf 2617368583) (lf 7315234859) (lf 7718215763) (lf 3490065)) (node (lf 113810124955783) (lf 3825639445) (lf 121510733373595) (lf 3490135)) (node (lf 31338296188951) (lf 68723570860077) (lf 1884387) (lf 123154966773776)) (node (lf 86441664369572614550798350) (lf 50033081294923) (lf 13724918087124272185396) (lf 119860592590926))) (node (node (lf 92919001325703) (lf 25841409253391) (lf 6241853525) (lf 3473695)) (node (lf 1812111379) (lf 11437260579666835947542) (lf 53332555767837) (lf 3162467)) (node (lf 50029859676187) (lf 9298010295745849426076) (lf 66528037642313) (lf 131951596797976)) (node (lf 53328528744465) (lf 14832771277) (lf 1892535) (lf 1835104))) (node (node (lf 11476787339) (lf 62125695688721) (lf 5570617367) (lf 3309875)) (node (lf 10182981059645284720658) (lf 12416639157) (lf 123709890928797) (lf 3359091)) (node (lf 120407060603019) (lf 1745101) (lf 139104396091565) (lf 95668115193886)) (node (lf 127005338427527) (lf 936862535504150670) (lf 14020102025498824769596) (lf 138554572243056))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 136904298930389) (lf 3195205)) (node (lf 3691175955) (lf 11584834534455803985946) (lf 1843297) (lf 3416479)) (node (lf 85837127663781805736230924) (lf 7047028807) (lf 1990771) (lf 119858981978166)) (node (lf 15637881001) (lf 123709085573325) (lf 8657969249) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 11879686315) (lf 7718199315) (lf 3326229)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 120960977617050) (lf 3440987)) (node (lf 101715094462601) (lf 12685107381) (lf 57731273482311) (lf 133050571571216)) (node (lf 10671571086) (lf 113813212455051) (lf 139104664576213) (lf 131955220676686))) (node (node (lf 900812294115631238) (lf 11142112670088899641358) (lf 14564368595) (lf 3195173)) (node (lf 5570256915) (lf 12416639143) (lf 68725718556701) (lf 3359079)) (node (lf 50029859659795) (lf 4228309039) (lf 132506789404873) (lf 86871887822876)) (node (lf 1482925) (lf 15906480269) (lf 66528305946681) (lf 138553498501216))) (node (node (lf 13624500363) (lf 16174686383) (lf 1540282755110715414) (lf 3424567)) (node (lf 117108525703317) (lf 12416622745) (lf 8265136760400524181660) (lf 3277173)) (node (lf 102815008776331) (lf 6912811079) (lf 1974385) (lf 119857371365406)) (node (lf 1384489) (lf 1712209) (lf 139104597409980) (lf 1384489))) (node (node (lf 43433863667727) (lf 102816619602099) (lf 123709622395033) (lf 3342661)) (node (lf 87421443301523) (lf 103916399583387) (lf 106390194929471084095537232) (lf 3408255)) (node (lf 121506572230797) (lf 7047028745) (lf 1666395641519685682) (lf 131953610063926)) (node (lf 32438747488267) (lf 132505178595529) (lf 3219847) (lf 32438747488267))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 123709085556881) (lf 3326211)) (node (lf 96217938927759) (lf 837769598330101906) (lf 1794139) (lf 3457359)) (node (lf 100615985488019) (lf 103366643761306) (lf 123709823844560) (lf 83572547584016)) (node (lf 990895282651873420) (lf 14564335817) (lf 2007157) (lf 123157785346106))) (node (node (lf 13355835527) (lf 11879686285) (lf 119860996235410) (lf 3244315)) (node (lf 114908697059465) (lf 16443187381) (lf 53332555817037) (lf 3375457)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 53328528793629) (lf 6241755211) (lf 1135041812513849524) (lf 126458467762266))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 16443449557) (lf 3309863)) (node (lf 10403111059) (lf 31339772813337) (lf 123709890977997) (lf 3285391)) (node (lf 87421711769747) (lf 12617973936) (lf 1117024664621220008) (lf 123155772080156)) (node (lf 56628540203047) (lf 12322848423588720623630) (lf 16712114361) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 16174686353) (lf 8120967257) (lf 3277113)) (node (lf 30238247673875) (lf 16711622809) (lf 6510338079) (lf 3424633)) (node (lf 8043492070650799079562) (lf 113812943986823) (lf 132507057660081) (lf 133051511095326)) (node (lf 11879653543) (lf 53331750412305) (lf 778303) (lf 11879653543)))) (node (node (node (lf 1105927) (lf 102266125508746) (lf 8855378520966094717072) (lf 3514795)) (node (lf 113810124955787) (lf 3825639475) (lf 12765570287405265141786) (lf 3359063)) (node (lf 819742003801809030) (lf 33539064504349) (lf 123709823844560) (lf 102264245534736)) (node (lf 18144022454287) (lf 14564270217) (lf 68727329415253) (lf 133053390143546))) (node (node (lf 22541666230281) (lf 15906218125) (lf 5973385299) (lf 3359007)) (node (lf 936845489248256136) (lf 1499191) (lf 68725718605901) (lf 3490145)) (node (lf 17044376608787) (lf 16980091053) (lf 1908841) (lf 123155503644696)) (node (lf 18143888220177) (lf 14027432139) (lf 2039991) (lf 136354072559706))) (node (node (lf 10403029131) (lf 96218677297294) (lf 5973368903) (lf 3506479)) (node (lf 14161240211) (lf 66524279119897) (lf 139103053766861) (lf 3482023)) (node (lf 102814874558611) (lf 178126521466952) (lf 68726792233005) (lf 133051376877596)) (node (lf 127005338443943) (lf 114912858300559) (lf 68727329235005) (lf 2064508))) (node (node (lf 17043571204103) (lf 63225610018867) (lf 66526963769429) (lf 3350935)) (node (lf 30238247673863) (lf 32439015923739) (lf 778319) (lf 3219847)) (node (lf 51129237069845) (lf 1646665) (lf 132506990543024) (lf 1425454)) (node (lf 11879653513) (lf 62128917192777) (lf 8658067553) (lf 11879653513)))) (node (node (node (lf 4764852231) (lf 4094042157) (lf 63227623530515) (lf 3522833)) (node (lf 113811198697607) (lf 7852204085) (lf 120410684874907) (lf 3539287)) (node (lf 31337759301641) (lf 68723570860061) (lf 16242229475) (lf 126453501706256)) (node (lf 86441664369572614550765582) (lf 50033081278475) (lf 13724936101522781667380) (lf 123159127523406))) (node (node (lf 110511187370119) (lf 34637770711055) (lf 7852499029) (lf 3490079)) (node (lf 3422724115) (lf 11437260579666835849238) (lf 68725987057741) (lf 3260771)) (node (lf 32437539397643) (lf 4228341815) (lf 66528037642281) (lf 133051108442136)) (node (lf 160532187676712) (lf 15906513101) (lf 136355684073654) (lf 131956428636256))) (node (node (lf 13624270987) (lf 11879702701) (lf 1540282755513466950) (lf 3391797)) (node (lf 10182981059645553156114) (lf 12416639145) (lf 139103322218701) (lf 3391859)) (node (lf 120409073885339) (lf 14228750536) (lf 139104127393965) (lf 100066161770526)) (node (lf 819750800968704134) (lf 114363102478478) (lf 14020102025498287898684) (lf 136355683172466))) (node (node (lf 25840603750411) (lf 63225610002451) (lf 123709622493337) (lf 3227973)) (node (lf 2080563207) (lf 11584834533905444192282) (lf 53332555800609) (lf 3441021)) (node (lf 103914386186389) (lf 5973352521) (lf 64329148424243) (lf 123157516910646)) (node (lf 15637749897) (lf 132505178595533) (lf 3162371) (lf 15637749897)))) (node (node (node (lf 10134560903) (lf 12684992683) (lf 12470512453668838203410) (lf 3375385)) (node (lf 82209907429036952849072136) (lf 12148170901) (lf 120960977551514) (lf 3490139)) (node (lf 119307280507017) (lf 12685107373) (lf 57731273482279) (lf 136349106503696)) (node (lf 10671538318) (lf 120410416439435) (lf 139104664576181) (lf 133054732320846))) (node (node (lf 900812294652502150) (lf 11142112669538808283150) (lf 14832804051) (lf 3227941)) (node (lf 10134659219) (lf 12282388631) (lf 68725718491165) (lf 3424615)) (node (lf 32437673615371) (lf 4228309023) (lf 132506789404841) (lf 100066027552796)) (node (lf 12081004712) (lf 1695823) (lf 13872528070710125199448) (lf 1884262))) (node (node (lf 15944059559947) (lf 11879686289) (lf 1777753) (lf 3506487)) (node (lf 954862087250813074) (lf 16711622837) (lf 9298154428528259072156) (lf 3309941)) (node (lf 120407194820747) (lf 6912860231) (lf 13577380161132188991568) (lf 123155906297886)) (node (lf 3825541159) (lf 62127843434573) (lf 139104597278908) (lf 3825541159))) (node (node (lf 87420906365067) (lf 102816485367955) (lf 136904298930329) (lf 3211591)) (node (lf 100615582834835) (lf 102816351084699) (lf 106390194929471084095537184) (lf 3441023)) (node (lf 121508719730837) (lf 99135754527527676485877768) (lf 16443662547) (lf 136351656640566)) (node (lf 1342097980676988938) (lf 114912858284177) (lf 3227907) (lf 1342097980676988938))))) (node (node (node (node (lf 1204359) (lf 837765199746654346) (lf 132506252353737) (lf 3350935)) (node (lf 113810124972175) (lf 1089971177462849682) (lf 50033349713947) (lf 3490127)) (node (lf 100615985488007) (lf 846779546229620890) (lf 15101296856) (lf 85771570872336)) (node (lf 990895282651824268) (lf 15638077641) (lf 68727597867123) (lf 126456320278586))) (node (node (lf 11208417415) (lf 15906250925) (lf 133055135768722) (lf 3391773)) (node (lf 792713258540826760) (lf 12685058197) (lf 68725987057755) (lf 3408225)) (node (lf 972878684850667656) (lf 12685058205) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 18144022437905) (lf 6241787981) (lf 1135043461982617780) (lf 1785946))) (node (node (lf 5033385995) (lf 96768768688294) (lf 14564368533) (lf 3162411)) (node (lf 12013723795) (lf 66524279136309) (lf 139103322218715) (lf 3375473)) (node (lf 87421711769739) (lf 1540280) (lf 1941613) (lf 126454307012636)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 16712016057) (lf 1966192))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 6510288921) (lf 3326265)) (node (lf 1677910035) (lf 9150418326558640242840) (lf 778331) (lf 3449251)) (node (lf 8043618171440365453450) (lf 127007486173319) (lf 132506789224625) (lf 136350046027806)) (node (lf 12416524455) (lf 62127843434513) (lf 210015311609918) (lf 12416524455)))) (node (node (node (lf 1006706695) (lf 1417261) (lf 1728595) (lf 3547567)) (node (lf 113811198697611) (lf 7852171315) (lf 121510733439179) (lf 3408215)) (node (lf 819742003734659206) (lf 68723570860085) (lf 23757373539) (lf 113259361976336)) (node (lf 18144022421519) (lf 15638012041) (lf 68727597867093) (lf 136351925076026))) (node (node (lf 40134926016521) (lf 1433647) (lf 6241820755) (lf 3408159)) (node (lf 936845489248239752) (lf 34638441930803) (lf 68725718605853) (lf 3514795)) (node (lf 17044376608779) (lf 16980091037) (lf 66528037642343) (lf 126454038577176)) (node (lf 53328528777241) (lf 14832738507) (lf 1990887) (lf 138553095848026))) (node (node (lf 11476770955) (lf 1450033) (lf 5973368855) (lf 3522863)) (node (lf 14161436819) (lf 66524279021593) (lf 139103053766813) (lf 3506545)) (node (lf 120407060603027) (lf 1679561) (lf 1639371844329504812) (lf 136349911810076)) (node (lf 100616656707719) (lf 113813078204559) (lf 14020102025498824900700) (lf 133057014022256))) (node (node (lf 25840603766799) (lf 63225878454323) (lf 66526963769417) (lf 3547567)) (node (lf 3691192343) (lf 11584834534455804051498) (lf 778271) (lf 3375485)) (node (lf 51131384569877) (lf 5436416071) (lf 132506722107568) (lf 102266795671606)) (node (lf 15637815465) (lf 53331750363153) (lf 8658034801) (lf 15637815465)))) (node (node (node (lf 4764917767) (lf 7315267629) (lf 7718264915) (lf 3178773)) (node (lf 113811198828687) (lf 93091568025198314593337364) (lf 120960977617098) (lf 3359067)) (node (lf 84628054252200188107210772) (lf 68723570810909) (lf 1982691) (lf 1179664)) (node (lf 86441664369572064459407374) (lf 1486230763086635018) (lf 139104933028083) (lf 126457662455886))) (node (node (lf 110512261177481) (lf 11142112670088899674150) (lf 6241820693) (lf 3522847)) (node (lf 3422740499) (lf 11437260579116744491030) (lf 53332555702301) (lf 3309923)) (node (lf 50031738724379) (lf 4228341807) (lf 66527500509225) (lf 136349643374616)) (node (lf 1417385) (lf 14027432077) (lf 2039929) (lf 133055940280416))) (node (node (lf 11476885643) (lf 11879702697) (lf 1540282755513466902) (lf 3359031)) (node (lf 86321931657363) (lf 12416639129) (lf 123709890863261) (lf 3424627)) (node (lf 102815008776339) (lf 1630279) (lf 131957301805228) (lf 102265185058846)) (node (lf 1035923583082487942) (lf 114363102445710) (lf 139104664395965) (lf 138554706460786))) (node (node (lf 25840603750407) (lf 11289668611578937106450) (lf 136903762026649) (lf 3260741)) (node (lf 3691241495) (lf 103916399648939) (lf 53332555735073) (lf 3359103)) (node (lf 121506572230805) (lf 7047094345) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 1400875) (lf 114912858316945) (lf 3187075) (lf 1400875)))) (node (node (node (lf 11208302727) (lf 11611234445) (lf 133605361361107) (lf 3424537)) (node (lf 82209907429036952849055752) (lf 16443154611) (lf 120410617757850) (lf 3539291)) (node (lf 828746454143238280) (lf 12685107357) (lf 57731273252903) (lf 138548129792016)) (node (lf 87421510402190) (lf 113263389532298) (lf 139104933028021) (lf 136353267253326))) (node (node (lf 1138699) (lf 97318524510375) (lf 16443416787) (lf 3309861)) (node (lf 10403094675) (lf 12282290327) (lf 105180088500219139439820828) (lf 3457383)) (node (lf 50029859659787) (lf 4228243487) (lf 136905372803241) (lf 102265050841116)) (node (lf 1368103) (lf 44535523139655) (lf 13872528070710125199416) (lf 131956831289446))) (node (node (lf 24740957921293) (lf 16174686381) (lf 6510288981) (lf 3522871)) (node (lf 954862087519248530) (lf 136901614280857) (lf 6510338139) (lf 3252619)) (node (lf 120409073901723) (lf 5302181895) (lf 13577380161132188991536) (lf 126454441230366)) (node (lf 7046766631) (lf 53331750412361) (lf 139104060407996) (lf 7046766631))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 136903761928345) (lf 3424585)) (node (lf 87421443301511) (lf 846779546229620890) (lf 106390194929471084095471648) (lf 3473791)) (node (lf 846763051944411276) (lf 14027399367) (lf 16443662515) (lf 138550679928886)) (node (lf 1342104577746755594) (lf 132506252353743) (lf 3260675) (lf 1342104577746755594))))) (node (node (node (node (lf 1204363) (lf 102266259734699) (lf 123709085524113) (lf 3449251)) (node (lf 113811198713999) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3277139)) (node (lf 819742003801809042) (lf 102816283967642) (lf 15101296848) (lf 86871082516496)) (node (lf 1302559) (lf 14027399305) (lf 66528306159701) (lf 1523770))) (node (node (lf 13355901063) (lf 12684992653) (lf 133055538421906) (lf 3440925)) (node (lf 936828446616682632) (lf 16443220149) (lf 53332555816989) (lf 3440993)) (node (lf 972878684850651272) (lf 16980091061) (lf 15503777959) (lf 113259898847256)) (node (lf 53328528793625) (lf 7315628109) (lf 2040051) (lf 131956025983066))) (node (node (lf 5033517067) (lf 96768768688270) (lf 16443482325) (lf 3440943)) (node (lf 14161207443) (lf 66524279136297) (lf 123709890977949) (lf 3441009)) (node (lf 102815008792731) (lf 1540272) (lf 68727060930637) (lf 1277980)) (node (lf 10847144907794660253702) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 1982578))) (node (node (lf 918828892453707914) (lf 1466419) (lf 8120901705) (lf 3391803)) (node (lf 30238650343447) (lf 1531963) (lf 6376087631) (lf 3506553)) (node (lf 33537319477275) (lf 113263121064070) (lf 132506990739664) (lf 138549069316126)) (node (lf 15637749927) (lf 62128917192781) (lf 8658067577) (lf 15637749927)))) (node (node (node (lf 2617319431) (lf 4094009387) (lf 6107603027) (lf 3383707)) (node (lf 96217938911367) (lf 4094107701) (lf 121510733439131) (lf 3424599)) (node (lf 1253401) (lf 33539064438813) (lf 23757471843) (lf 119856431841296)) (node (lf 86441664369572614550798358) (lf 1663051) (lf 68727597867061) (lf 138550948364346))) (node (node (lf 84122371432583) (lf 26941189349415) (lf 7852433491) (lf 3440927)) (node (lf 1204243) (lf 11437260579666835947558) (lf 68725987057749) (lf 3539297)) (node (lf 32437673631771) (lf 139100905971869) (lf 66527500755017) (lf 1245208)) (node (lf 53328528777233) (lf 15906480331) (lf 1990839) (lf 126458870415456))) (node (node (lf 10403045515) (lf 62125695688749) (lf 5973270551) (lf 3162419)) (node (lf 29139004497941) (lf 11511308765289616048152) (lf 139103322218709) (lf 3539313)) (node (lf 102814874558603) (lf 1745097) (lf 1639378441399271468) (lf 138548935098396)) (node (lf 127005875364007) (lf 114363102478534) (lf 14020102025498824900668) (lf 136355548954736))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 66526963769369) (lf 3178821)) (node (lf 2080563219) (lf 11584834534455804051482) (lf 6375989279) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 1085497268139327664) (lf 113261912113206)) (node (lf 12416524425) (lf 62128917192721) (lf 8658034785) (lf 12416524425)))) (node (node (node (lf 4765048839) (lf 7315365933) (lf 6107586579) (lf 3277077)) (node (lf 6420178585566483398790) (lf 12416622771) (lf 990912328639266970) (lf 3391835)) (node (lf 84628054252200188107210760) (lf 68723570745373) (lf 1892455) (lf 131951059927056)) (node (lf 10671571094) (lf 120410416455883) (lf 136905641320629) (lf 1687630))) (node (node (lf 110512261243017) (lf 11142112670088899674126) (lf 7852433429) (lf 3178789)) (node (lf 3422773267) (lf 12416639155) (lf 68725987057693) (lf 3342691)) (node (lf 32437673615379) (lf 4228341791) (lf 136905372803303) (lf 138548666662936)) (node (lf 1482921) (lf 15906611405) (lf 66528306077753) (lf 136354475212896))) (node (node (lf 13624369291) (lf 11879702673) (lf 1540282755513368598) (lf 3408183)) (node (lf 99516339658901) (lf 16711622839) (lf 139103322218653) (lf 3506547)) (node (lf 120407194820755) (lf 5302198343) (lf 138554371571884) (lf 113260301500446)) (node (lf 1035927981128999046) (lf 113813011087502) (lf 139104597410012) (lf 138555109113976))) (node (node (lf 43432789794823) (lf 11289920815357093109778) (lf 136904298930377) (lf 3293509)) (node (lf 3691175943) (lf 103916399648923) (lf 53332287299617) (lf 3383707)) (node (lf 103914386186381) (lf 5436416009) (lf 1666395641519816754) (lf 1490998)) (node (lf 32438747504683) (lf 123709085573321) (lf 3195139) (lf 32438747504683)))) (node (node (node (lf 10134610055) (lf 15906218155) (lf 120410819158163) (lf 3490073)) (node (lf 114908697059469) (lf 12685090997) (lf 1810525) (lf 3244381)) (node (lf 972861642219094152) (lf 16980091067) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 18144022470681) (lf 119860459298954) (lf 1135043461982863540) (lf 138552290541646))) (node (node (lf 1812062219) (lf 97318524510351) (lf 14295916693) (lf 3326245)) (node (lf 12013707411) (lf 828762948696850582) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 50031738740763) (lf 12685090993) (lf 132506789159081) (lf 113260167282716)) (node (lf 30239724216359) (lf 44535523106831) (lf 13872528070710125068344) (lf 133056342933606))) (node (node (lf 86321394720907) (lf 11879653521) (lf 8120901717) (lf 3178809)) (node (lf 1237015) (lf 12416524441) (lf 794719) (lf 3375481)) (node (lf 120409073868947) (lf 6912794631) (lf 13577380161132188794928) (lf 1294366)) (node (lf 7046897705) (lf 44535523123217) (lf 1139544861982818492) (lf 7046897705))) (node (node (lf 87420906365063) (lf 133603213631667) (lf 1117015867454554312) (lf 3162443)) (node (lf 100615985504407) (lf 103366643826858) (lf 106390194929471083827036192) (lf 3506559)) (node (lf 990878240020267148) (lf 14564270279) (lf 16309182643) (lf 113262180548666)) (node (lf 102816082665643) (lf 123709085573265) (lf 3285391) (lf 102816082665643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4a3ecc38306a5 0x8da3edc3d706fa 0x1bdc35c47dd80da 0x18ae37b862a8d73) (w 0x1cc23efc46f0e59 0x1f863e787b308de 0x1f7e3e087df0f5d 0x1e0a3f1c6e50dc5)) (q (w 0x1b9435347e5827e 0x13fc3f4c6e30fcf 0x1fb629685ba8fd7 0x1fbe3d1813f0f09) (w 0x17923f8c62b0d45 0x1b7a307c60f0dea 0x1b8c2df47f38dee 0x1bdc35146e38c0e))) (q (q (w 0x1fde37b86f48feb 0x13fc3fcc5e50d46 0x1ef41f787128ff7 0x1d841f787068ffb) (w 0x1af630486bc8fff 0x17943fbc7f70dbd 0x1fce3f986549003 0x1f62401c3850a85)) (q (w 0x201e1ea88058756 0xfd61fa83fb06a5 0x18d21fdc7e90b7d 0x1b7435f48098c1a) (w 0x153e1a5854f0ce6 0x8d2308c6ad0c21 0x129c3a4480b8386 0x1bfc2f2480d8f4e)))) (q (q (q (w 0x17943068700901f 0x1b2c31846358c6a 0xd541ea46318c92 0x204e07e819a9023) (w 0x22403c80707ad 0xffc1ea48158502 0x193e374864e902f 0x64a40cc2a30b49)) (q (w 0x206e19d81a701ce 0x176240ec2970505 0x201240fc21b043e 0x126428285070872) (w 0x1b7433948218936 0x12f625e834b0d3e 0x7ee2fa864503f5 0x17fe2ff86750695))) (q (q (w 0x142233ac2d90375 0x80c004482388f2 0x1bbc37886a4904b 0x20a61fe8508904f) (w 0x1aaa415c0950331 0x1b2c341482d8d5a 0x20be13083488d07 0x1a12418c4050a11)) (q (w 0x20ce32586858d5a 0x98441ac3270375 0x20de1a483450442 0x13f232cc6070cb1) (w 0x53c00448398fe2 0x1bdc34a483b8296 0x199a41ec6a30d2b 0x20fe31686678de2))))) (q (q (q (q (w 0x22420c6950dd9 0x21160a18843828a 0x7ee0d981fb0c6d 0x19e2423c2210661) (w 0x212631f834b0c0a 0x133c425c3f706a5 0x1414284884d89a6 0x2146261884a909f)) (q (w 0x141a37dc6fb0bc9 0x11cc1a984d307e2 0xd4a429c84f08f2 0xd1a42ac4d3099e) (w 0x215e19585dd044a 0x126a42cc2df0ce9 0xe5242dc4cb072e 0xd2c33785f50cfe))) (q (q (w 0x19fe3048648872b 0x11cc42ec3f106a5 0x1414283885f88f2 0x218e0ad800890c3) (w 0x1bdc32a486582ae 0x219e305865a8cab 0x1a3a434c6330566 0x21b6317886b8dca)) (q (w 0x1bdc345486f88ae 0x18ba438c6df0d17 0xecc2eb48738cb2 0x1bf243ac3530b42) (w 0x19262f286490d96 0x3fc08e46cb8472 0x1834326487785aa 0x218e43188208c9b)))) (q (q (q (w 0xcac43cc253068d 0x132e265835290f7 0x21f63b984630ef5 0x1bba43fc68b0d45) (w 0x182c31948818de2 0x198437586388c67 0x1aac27e46618366 0x9540dd460b8c16)) (q (w 0x221618d83191107 0x221e0ac808b0331 0x6ea444c31b10b1 0x564004488b84a6) (w 0x19bc1a5488d8332 0x6cc302863e911f 0x5640aa80088c0b 0x22461cd849a8c7f))) (q (q (w 0x65a449c0890331 0x225e0aa889581f2 0xbfa445c2551115 0x226618d83430432) (w 0x6ca44dc3190375 0xb3a2fcc5f90c72 0xeb41ce46398cc2 0xbbc33386568cc3)) (q (w 0x1bdc340489d856a 0x227e1e286a30d03 0x1a34450c6f10d2d 0x229635d85229147) (w 0x2292453c415090d 0x17c43db46078c0e 0x9741a348a58bda 0x6ec455c32b1153)))))) (q (q (q (q (q (w 0x20dc16982d1115b 0x11240bd80dc915f 0x14c04b417b854a 0xd4a04bc3d5079e) (w 0xfc428383cf075a 0x5ee05d817a9163 0x22ce09381250a0a 0xa9405e817301b9)) (q (w 0x21dc4598197088a 0x5ce16a834501fe 0x22ce3df84150f45 0x2f4224817501b9) (w 0x22d614d80dc82eb 0xcf411c86310325 0x15a41c285408c63 0x4bc3a248b78ad6))) (q (q (w 0x1bfa45cc7850eba 0x18d40c946ff8d5a 0x1ecc2f787ce8c6b 0x9e417f48a5914a) (w 0xe242b648bb8632 0x182436448bd8706 0x1ee425687a08c13 0x7a41a346c98e86)) (q (w 0x22fe15185c305ca 0xb92460c36507a9 0x1ec2461c1b50372 0x32414248c589be) (w 0x1b52463c2ff0606 0xeac1cf46d58dca 0x292465c3d71193 0x1b42466c04d00a2)))) (q (q (q (w 0xecc2ab46d18dee 0x7c437bc56d0ad2 0x23462a0856c919f 0x22dc2ab834d0766) (w 0x1264330849c91a7 0x235602881988cc3 0x235e3b881c30f45 0x170246cc29f0661)) (q (w 0xf641ea48db8dbe 0x15a41f9855691bb 0xa7c18048df8ada 0x86c10448e1852e) (w 0x17ca471c301060e 0x431b88e58dd2 0x161c2df48e78366 0x23a623785be8b0f))) (q (q (w 0x1b4a475c5850ec9 0x2543b546d38de2 0x23be22280dc91db 0xd1408e81250632) (w 0x23ce1c5803891e3 0x2475c8eb0ecd 0xda22f9c5f50be6 0xf4c2d885f586fa)) (q (w 0x1c1cd810907ae 0x40c00448f58006 0x1bca47cc10511ef 0x5240cc46e38dc6) (w 0x23d647a819c91f7 0x23d247ec02707a9 0x16142bc48f582b6 0xacc3f985c091ff))))) (q (q (q (q (w 0xf5c2fa83d29203 0x92410c820a8beb 0xcc41a149038496 0x241e0ae8498920b) (w 0x19a2484c3f906a5 0xb24474460d8c1a 0x14960e185248cd3 0x176a474c0910335)) (q (w 0x2352485c5830612 0x16c428948d580aa 0x132426545138b5e 0x243606381968997) (w 0x176a487c4430b41 0x160c2ed429d853a 0x57c24c4911893e 0x86c11082469227))) (q (q (w 0x245e0f18246922b 0x240c48cc0550495 0x175c15385a09237 0x9c4177491d8bba) (w 0x2486123876a923f 0x17722b1c5630aa9 0x16143cf4923888e 0x21462608850924b)) (q (w 0x22493c5050a12 0x2444094929811e 0x24b618f85da9257 0xd4a35dc6e50d75) (w 0x11041a9492f8986 0x24ce1d5839c9263 0x159c2b581ed0a81 0x24d623b83528a83)))) (q (q (q (w 0x2249bc37f06a5 0x1304497493980a2 0x24f623485be9277 0x176c49fc2290aa9) (w 0x21724a1c5d71283 0xa7c1a3485d87ee 0x239433749458692 0xd12337c34b0002)) (q (w 0xa0e40e82830532 0x2076134826f11cd 0x16962ea82a70b49 0xd1c1a281e905c9) (w 0x1016202835291cb 0x14124a3c07b0331 0x12044a4c5090762 0x1e924a5c34d06a2))) (q (q (w 0x30c0cd494d89ca 0x1e5a4a8c199129f 0xc6c181495389d6 0x212642481b292ab) (w 0x255e1a482210689 0x256628383830a09 0xd4a4adc4430bad 0xfbc27f4035806a)) (q (w 0x1b3635686cc92bb 0x13ea4afc06d0e11 0x63a4b0c18f0fe2 0x222a4b1c4ed01d2) (w 0x1bc4316496585a2 0x25a6201850692cf 0x1fde2f287f70b7d 0x1fe427d496b8b0a))))))) (q (q (q (q (q (q (w 0x25b645086f88ff3 0xae01582cd022d 0xb361c883930cdd 0x126424a80570739) (w 0xac4439819292df 0x25ce1db855692e3 0x63a4bac15d0601 0x1a5a4bbc13f066e)) (q (w 0x103c337469792ce 0x11cc1a94967882e 0x24d24bdc47912f3 0x1004202493588e2) (w 0x159c1128972880b 0x1fc427f497d8ada 0x25fe097818e8fe3 0x1fac2e04981866e))) (q (q (w 0x1c7a3f5c52d08de 0xea4c1c7030342 0x261605680a90032 0x25a48bc9170495) (w 0x13ea04bc3d50042 0x1aaa41ec487107a 0x219c34846ab8d9a 0xac2433c2b10d9b)) (q (w 0x1f9c27d498790e6 0x1fc40c7468f8d1e 0x3d4437818e8fcf 0x97c1a447f18676) (w 0x26260f181d490df 0x1a424c5c32d0689 0x115c37fc5e50dfe 0x263e37c85e4931b)))) (q (q (q (w 0x1fe24c8c4b70ff1 0xc741a24993894a 0x1bbc37886f8932b 0x1be62e686ef8bca) (w 0x1da233cc6790695 0x46405247698676 0x1bd43fa84f8932f 0x1a4635686908deb)) (q (w 0x1fd607a833b1319 0xbcc4c6c60d0e01 0x19b432e49998bca 0x179415887010cbb) (w 0x267607682c91337 0x8e1e98023079d 0x47a4cfc31305dd 0x268607e819b0032))) (q (q (w 0xda24d1c65d0569 0x63a011c3cf0046 0x1a8436d49a581ea 0x269e1a585930cee) (w 0x115228fc52d0a3d 0xd2a4d4c6a710d6 0x4fc24446738ce6 0x19de33b834a9357)) (q (w 0x179210ac2150a9d 0x1fc004454f8dea 0x227e44f84fe8deb 0x127234dc6ad0d35) (w 0x26342f249ad82c2 0x26be07a82b0931b 0x1d424c6c98d05dd 0x133c2eb47518ed2))))) (q (q (q (q (w 0x26c618483428ed3 0x25b62f2896d090d 0x26ce28384410a11 0x15a24dac31d0601) (w 0x3140cb49b78a56 0x26ee03781909373 0x169245ac0bf1169 0x17b43f645a5888e)) (q (w 0x206e271881a8fdb 0x25da334c5ef0cd1 0x22c47a497789d2 0x25762f8895c91eb) (w 0x22724d2c33b1349 0xcec4b8489d8666 0x264e26e899292e3 0x20f23f3c4e30fcd))) (q (q (w 0xd34458483d89ba 0x1fae2f787ea9163 0x24dec1a512ed 0x180c00046018c02) (w 0x17de2fb80008c07 0x22fdc5fb0001 0x18dc0d940018bfa 0x18de31d81b28bfb)) (q (w 0xa520d9c63d0365 0x19c41a542958ca6 0xdee33e837a8697 0x179231dc7010bc9) (w 0x1bc431245e58dfa 0xa5637882948c4b 0xdea30ec6e50c39 0x1ab430f437b8dca)))) (q (q (q (w 0x184e33686128c3f 0x18a2310c66d0c41 0x1ba435846298cda 0x191637486448c7b) (w 0xd2a2fbc6eb0bed 0x1b742fd434b8dd6 0x18de36e86368bf7 0x1aca329c6dd0ce5)) (q (w 0x1b0c000466d8d86 0x180635086008003 0x1862338c6a10ced 0x19ac33246198cd6) (w 0x180e33586028ccb 0x26922b1c3b30ac5 0x17ac4c9466b89da 0x19de27687f48ce7))) (q (q (w 0x19f6233845f0ce1 0x2342350c6b50a1d 0x1ab62ab8225036a 0x4d44cf46b18a82) (w 0x1b0e02a82088d67 0x1b7600380cb11c5 0x1152328c6010ca1 0x8a372c5bf10e2)) (q (w 0x14c1cf46e9872e 0x155a375c3d5079e 0x1bc62b3856d044a 0x180a37ec9410ed1) (w 0x3ce0c980f301de 0x19ba380c0270335 0x5fa3b4c35d06ae 0x1fd60a281990092)))))) (q (q (q (q (q (w 0x263a438c329068d 0xa9406d48d19142 0x65c0bf81830176 0x264e26a89689283) (w 0x1a224cfc0510411 0x9740dd46898c06 0x26fe0988962934b 0x12624d8c2c11361)) (q (w 0x270622a8129081a 0x63a4e1c3ab0929 0x121a4e2c80f0c66 0x228c22a48419082) (w 0x1bb42e849c7890e 0x1b9607686e49393 0x6ea4e5c2c10689 0x17424e6c2db05c2))) (q (q (w 0x273e18981351082 0x11524e8c43d0bb5 0x8400449d381da 0x1b9616486e493ab) (w 0xd244ebc2610375 0xd5c16649d98632 0xb4c0dd49db86ba 0x153433886c093bb)) (q (w 0x277e03f819a8d83 0x44c1a4824d0135 0x1a4408409b8582 0x6944b1481188ae) (w 0x273e25689ce93c3 0x21224f1c3250375 0x1582424c5490a8e 0xb042db8349049a)))) (q (q (q (w 0xd1411082648b6f 0x16dc2e049e58692 0x1b7c2dd86c50dbe 0x97418d83468b6f) (w 0x4c4256848693cf 0x27ae16a834493d3 0x9924f6c24d068d 0xd141a4822103d6)) (q (w 0x19ba4f7c17305aa 0xf842a749f186ba 0x2474220895a93e7 0x153635f854c92b7) (w 0x1bc235fc263068d 0x247229cc34d0a72 0x2221ec5d7087a 0x84c2e7491d818e))) (q (q (w 0x97c0dd49f58abe 0x12fa4fcc32713ef 0x85225fc6530d3e 0x14b42ad8561074e) (w 0x174441384fa842b 0x190e32181c68ca7 0x190a34fc31f0605 0x26a427d46438c02)) (q (w 0xc0c14c8284904f 0x20e40c749a9860e 0x126c06584249073 0x27f6202850693f7) (w 0x18d24ffc35b08a5 0x33436e4a0181d2 0x4940bd8126819b 0x151c2ad417b868a))))) (q (q (q (q (w 0xb321edc3db0dbb 0xe7424d4a0386ba 0x49c05d80dc940b 0x98c1a44a07824a) (w 0x182e305880e9413 0xd4a505c2e302f5 0xd2223ac47d08ea 0xec43ec447d85c6)) (q (w 0x27ec24a47d98882 0x283614f81ba93f7 0x15d2507c14d0931 0x168a508c6fb0daa) (w 0xf642b645a3854e 0xd5c07882cc8adb 0x27fe20a89fe81e3 0x39c0c74a138dfe))) (q (q (w 0x285e1d88352942b 0x176250cc0610149 0xc6c1a14a1b8aa2 0x287e0428198943b) (w 0x8e1e7837f0045 0x274a510c39713f5 0x6bc27e49d388ca 0x4b40794a2387de)) (q (w 0x160c2e340f38322 0x289e2c285d0944b 0x19ea3f4c7e909f5 0x96c4fc4a298696) (w 0x20d24fcc349068a 0xd3c26c4a2b8656 0x28b62b982b089b3 0x24c2517c0f50325)))) (q (q (q (w 0x96c42c4a31875a 0x1a6c2444a33868e 0xebc2b34a35901e 0xfce1f98908946f) (w 0x24261a6835108fd 0xf5c51cc0570331 0xebe1d786ac9477 0x1502356ca370de1)) (q (w 0xa0418343af875e 0x19d612d86748a83 0x126251bc46309fd 0x1084507441f883e) (w 0x1b5e34886d6941f 0x24fa51ec1e303a5 0xece2ed85d70766 0x15822ebc3510aa9))) (q (q (w 0x1aae1f7895d0d56 0x115249fc3290375 0x1054229495d882a 0x28fe1bf86ea88a7) (w 0x40c0cb4a41869a 0x161420a86e49487 0x141c23b8854948b 0x39c4b84a478a12)) (q (w 0x292e2cd85d89493 0xbc2526c25d13ad 0x15444e64a4f8c1a 0x294e1f8893494a3) (w 0x194a52ac2250bb1 0x9d2329c4b7035e 0x15d42bb8413055a 0x17f435b864f0a1a)))))))) (q (q (q (q (q (q (q (w 0x174213ac8490c0a 0xab62f085850dc6 0x150a209c0850335 0x295e1c486e383da) (w 0x29662c7858d1091 0xc4c299853104e9 0x16ec3f68317062a 0x16142e885cd0b7e)) (q (w 0x220435186d10bc2 0x9d635387e30d4a 0x279218ac2190411 0x4940cd81eb0142) (w 0x296e09a84868b9b 0x174a52ec07b0011 0x14cc4244a5f8626 0x4ec3014a618a62))) (q (q (w 0x13441a94a63826e 0xa641834a6589aa 0x54c1814a678606 0x841208a3c94d3) (w 0x29ae04683d6947b 0x29b648b81d70495 0x1262497c441125d 0xf52537c4410872)) (q (w 0x31c3304a71812a 0x14442c085b294e7 0x232e4658a7094eb 0xbfa53bc9590901) (w 0x7c49c4a7984fa 0x6641808303018a 0xffc2834939832e 0x29f616f834894f7)))) (q (q (q (w 0xca44f14a7f84be 0x2a0e12d81ba9503 0x19d61a28675068d 0xc94542c2d90689) (w 0x21c612d8870950f 0x24da140c2810601 0x24de1e983d5075a 0x612544c3250689)) (q (w 0x912545c183017a 0xc6c44d4a8d8396 0xc0c06482fe951f 0x60411380649523) (w 0x13a40c84a9382fe 0x6bc39c4a958262 0x132e2658498952f 0x2254cc64d046d))) (q (q (w 0x10ec50b4a9b818a 0xf5250bc49d0936 0x87c0dd48c99192 0x2a7e10189a8953b) (w 0x285a51dc08b1475 0x285e1eb83d306fa 0x15e2550c15b0331 0x19142fe4aa384e2)) (q (w 0x2a9636985788c8b 0xaba11ac64d0469 0x97450e4aa784e2 0x168e2ea85a29553) (w 0x26b4212843b0935 0xc00381088bab 0x7dc0fc88e6935b 0x2ab621d84249557))))) (q (q (q (q (w 0xfe4378838107a9 0x13244e884ca87f3 0x134442e44c9869e 0x2302265c5050a12) (w 0x28c428349d18122 0x2ac62a985dc955f 0x2152559c39f07ad 0x141a55ac7d9147e)) (q (w 0x23142828ab794a6 0x2aee1d6839e9573 0xa1a55ec5710a29 0x16b453a4abf8532) (w 0x16c02e88e69583 0x87c269855480b7 0x239e2ec85db05fe 0x2b0e03880790e0d))) (q (q (w 0x2b0c3ab806d0e19 0x2b0e1f285608e1b 0x1d4e19e83390ea5 0x1152562c0790c69) (w 0x4bc39f4ac781ea 0x1d22564c77f0eae 0x2b2e3c48761025e 0x25c2566c4b709f5)) (q (w 0xf841e1497181ea 0x148c119860e959f 0xd6c34086b9078a 0x1db42d5878c8467) (w 0x2b4610d820a8d73 0x2b4e07e808f0335 0x20f256ac1571129 0x13c4ea4ad788c6)))) (q (q (q (w 0x6ea4eac247048a 0x2244944ad98636 0x1d463a987509253 0x1d4e3b583390eed) (w 0x275256dc8250605 0x67256ec3031522 0x16fa0cec0f902aa 0x10544e747e98fd2)) (q (w 0x2b7e14f82fe939f 0x2b860f481e50489 0x2b5e2f0841515ad 0x108a571c321118d) (w 0x248c2d04ae58876 0x7fc48a83029247 0x2b7e14b8ade95cf 0x2ba60f481e50485))) (q (q (w 0x1e622cfc9230b3d 0x1d3a491c3e307de 0x1daa575c4a5094e 0x6b439e4aed83fe) (w 0xcd43b54aef8e4a 0x1d34237871e95e3 0x17841f1889e95e7 0xfbc3f5489f8bc6)) (q (w 0x1dda57ac1b10fd7 0x7940eb43338666 0x91c122808f15ef 0x1a0416683c295f3) (w 0x1ec43f587c48d03 0x1fae3dd87c90e5e 0x6ea37ac07b0de9 0x2bf61698afb85a2)))))) (q (q (q (q (q (w 0x2bac3a084b70f59 0x2496492879a95d7 0x2bfe3e585850f8d 0x2c0638e85850e31) (w 0x2c0e2f185e10fd1 0x5640cc80510605 0x178c2f08a44960b 0x178c4e34a4588d2)) (q (w 0x7a410c81ba938f 0x2c262ca85d8960f 0x19a347c68f12b9 0x2c2e05280ab076a) (w 0x209e2f185e1104d 0xc409288ef0239 0x2b4c397403181fa 0x2c3618c834491df))) (q (q (w 0x259e1c9839112cd 0x1552477c8ef0ea5 0x2c3e2ed85d9076e 0xcec3af4b118546) (w 0x23bc58ac7771627 0x2c5e0ac819891df 0x223258cc63f0331 0x24a43a9419d833a)) (q (w 0x6760ce88971637 0x6ec18c827b05f9 0x9ee11f825304aa 0x23bc58a819d0e5d) (w 0x51c4948198833b 0x2c6c0cc42fd8ea6 0x2c6e047824a91df 0x1fac58ec5ad0f8d)))) (q (q (q (w 0x178c27884a715ae 0x103456047eb8f92 0x12b452289c70f8e 0x1fac3d888e70f96) (w 0xb044e687c908d2 0x1ddc0878345117e 0x96438a819d0356 0xbe417d824904ae)) (q (w 0x37c0128b1b03fe 0x243d2808f0336 0x4a417e87530e8e 0xbf6477815d02b2) (w 0x1fae17e81550331 0x22fe003890d0cc1 0x136e1a6834f09b5 0x1a7c473c23f068d))) (q (q (w 0x239c181469f863e 0x2bac36448ef82aa 0xd5c1ae86808d93 0x13ec44f840f0d46) (w 0x3b423283e3104e 0x17840d887770f2e 0x1e9438a80af0bc6 0x136e26d89588d03)) (q (w 0x136c1a9840b1365 0x155e4a585570ad2 0x6ec0f882e10f62 0x1a40ce810f0d02) (w 0xc7418d869f0106 0x25445f88ef0632 0x8fc1a482fd02aa 0x155a340c7530fd6))))) (q (q (q (q (w 0x1b240dd81f105c2 0x8fc45f83490d02 0x254041819d021e 0xc7418d81550d3e) (w 0xbf43f588ef0632 0x26e4183419d8ea6 0x2c5417e8155033a 0xbf61708348833b)) (q (w 0x155e18c8b110689 0x1a0624f845b0a09 0x123e2c0848f15c9 0xd4a34fc1d10491) (w 0x82a201c403080e 0x2b843f5c24900a2 0x209e0f481e5036a 0x14e244fc31f0685))) (q (q (w 0x238229cc34f080a 0xe242a148ef8d86 0x20ce41982388a87 0xf4a372c4690dc9) (w 0x1baa486c3ff010e 0x4d451a49b9875a 0x11a439249c7866a 0x105452d4a358f1a)) (q (w 0x2a0443c81ba948b 0x2b96082800895af 0x1caa575c8f90335 0x1eda588c46308d2) (w 0x2c46588873508ca 0x95458dc2d30691 0x2c86232872e963f 0xcac1a14b238f62)))) (q (q (q (w 0x912592c1bb04a6 0x73c45b4b2780a2 0x6d410d8229048a 0x2cae1c380389653) (w 0x922596ca610abd 0x25ec4184b27964e 0x10243864b2f869a 0xd341fc4b3187fa)) (q (w 0xd341cf87da87f3 0x2cce29e86f68fb7 0xd1250ac19f1429 0xb8c4ca4b3585c6) (w 0x200640087ec966f 0x27da59cc12f0e75 0x131c4104b3b84b6 0x2cb65968560967b))) (q (q (w 0x168a2b1c2250ac5 0x13a44d54447888e 0x26ae2f38a268b47 0x2572513c4ed158d) (w 0x3f44ef4ac789ca 0x13a627489e8967f 0x27fa4ddc4ef1375 0x67c4df49e989ce)) (q (w 0x27fe1c18a40937f 0x22c2517c4ed145d 0x139c50948b186a2 0x1106220893689cf) (w 0xc22abc1b90aad 0x55c45f4031836e 0x24de0da8b32917f 0x25aa400c5ed1001))))))) (q (q (q (q (q (q (w 0xd34374496b8bce 0x27ce2f889f28dd3 0x26a329c5eb0ca5 0x17b42db409b8222) (w 0x41c002810a8223 0x42e2f483da820f 0x114a1edc4df13a5 0xcec517445389ca)) (q (w 0x274e2708ace8b6f 0x2a7a509c7d90881 0x140184a2f800e 0x138627089f28063) (w 0x8ca465c0951195 0x17b410a423389d6 0x27ce10f8554842b 0xd6c1f180710789))) (q (q (w 0x230c50e44df89be 0x15c248839e943b 0x1ee40d1874e9483 0x2b3e25689aa953f) (w 0xb32599c0250335 0x127c24c4b41881e 0x2d1646183429687 0x2d1e3cf83e30e39)) (q (w 0x2d2638283e30e7d 0x2bf2291c35b0a45 0x2d2e1a483470652 0x2d360db85b103a9) (w 0x7c15f85af157d 0x1fac1224abf800a 0x2d3e0a18a428fd7 0x17d23edc7db06d1)))) (q (q (q (w 0x1544ea4b5180b2 0x2d56047875e96a7 0xb9c1228ad10685 0x86c57e4ad1964e) (w 0xccc1228ad1068e 0x1f0c29687d695a3 0x244328892964f 0x2b4415c834890cb)) (q (w 0x24c428442b98666 0x1c3a568c94b0a0e 0x16143294b57894e 0xd6c3cb46538626) (w 0xcd415c876a96b3 0x16e02d809c8573 0x27f204ec33f0bb1 0x20c0cd4335893e))) (q (q (w 0x1c441f2879296b7 0x66415e891896bb 0x2bc419980890336 0x32416882be857b) (w 0x240818a430376 0xccc575808f0482 0x2bc412a8253057a 0x23400442418572)) (q (w 0xcdc120875e8573 0xaf618989aa8483 0xcce3df852d0fa5 0xcde3dd852d0f91) (w 0x1e823dfc0c9057d 0x1e1a575c7b5158e 0x1b0c1804af18482 0x22ee18c81b91176))))) (q (q (q (q (w 0x286a5afc33d0ebd 0x2c0a2a8c5510b3e 0x2bf250dc46f096e 0x2c0e1a2834704b6) (w 0x2bf218bc3170365 0x2d861a483470636 0x2d8e3e385850f91 0x1f325b2c2790375)) (q (w 0x1eaa5b3c7d10b0a 0xd0a5b4c74d095a 0x2db61708b6b84aa 0x180a5b7c0e9158d) (w 0x22ea5b8c12d0256 0x288a5b9c1bb16ca 0x27da511c5e30bc2 0xd141a4831b0632))) (q (q (w 0x7360e682be96eb 0x176213fc27f05fd 0x11a4563459f8b3e 0x167c2eb85a096ef) (w 0x1b5c2bc45d7961e 0x12b442089aa8af3 0x167a2f1c4150bc6 0x1c1a36bc5d7044a)) (q (w 0x1c104484184a2 0x2d0e2068b4296f3 0x16a5bdc68b16ed 0x16ec2e085890226) (w 0x1b3c36386130fc6 0x1bbc4d5405b8ac2 0x95454641138bce 0x184e0af89d48b13)))) (q (q (q (w 0x5ea363c60f1391 0x1b3e1a4850503d6 0x212453084670b75 0x3b448049c98bce) (w 0xac2480c2c908d2 0x70c3b74b7d84e2 0x4bc3a04b7f8f2a 0x2e0e51583449703)) (q (w 0x2e025c2c12f0e8d 0x98417e4b81827e 0x29445c1cb83170f 0x294404e856894a3) (w 0x2765c185c50b86 0x17160de81f50489 0x1d1c0d781ad0e05 0x604025806494a3))) (q (q (w 0x17bc3fd4065830a 0x2a9e1208aa69707 0xc010820b048d 0x4d409f87388417) (w 0x2e2e098873c9713 0x2e3639280e90ea9 0x1d7c07a80e90e45 0x6940d387108e47)) (q (w 0x2e461938344971f 0xaca11ac2350c75 0x9044c64b9381ea 0x2e5600f8196931b) (w 0x2e5e0ed82930365 0x2a8a575c69115d5 0x28c01c4aa3882a 0xd6c3dd40a3870e)))))) (q (q (q (q (q (w 0x70c3dd4b99878a 0x2e7611c87771737 0xd1a5cfc4d512f5 0x96c1a34ba184ae) (w 0x2e961ad83c49747 0x1daa5d3c61d0d4d 0x7241244917922e 0x2ea625786708393)) (q (w 0x19e236ec3e70db9 0x2ea25d5c4b3095e 0xb143024ba98966 0x50c44a4bad858e) (w 0x2ebe0418198912b 0x251a5d8c0931205 0x17ca4a3c009028a 0x18dc2a64bb38276))) (q (q (w 0x18de527863a8a9b 0x100a527c3ff0a11 0x2ed6284850509a2 0x1925dbc99312f6) (w 0xfc43744bb98542 0x2ef64bd89269777 0x28825d4cba90365 0x90a510c3510986)) (q (w 0x744794243837a 0xa7c1528121023a 0x23ce2538a5a803b 0x2efe4fe84710a09) (w 0x100a48fc241123d 0x2f06282850708e6 0x2f0e28385630bbd 0xd4a5e2c82705c9)))) (q (q (q (w 0xede2b588bd076e 0xabe16381bf055d 0x141a45ec1371765 0x98c1dbc9b3076e) (w 0x2f1e26189349767 0x7e40e081bf1039 0x130c4bd481d83ee 0x6ec16d83449793)) (q (w 0x2f3649a88309797 0x21745e7c9350a11 0x24d25e8c4d109aa 0x1356283850909aa) (w 0x17f62fe863d0a19 0x123a31ec4090a0d 0x2b0a065c5810196 0x2154282448f8d8a))) (q (q (w 0x2f56263850697a7 0x14125ebc97b0a01 0x2f1c2844bd9926a 0x101c42a4bdb8a0e) (w 0x46e08d80a697bb 0xa640db801d057d 0x1d2c2c2874e803b 0x2f8623187c897bf)) (q (w 0x1e72328c65104ed 0x13ec27e846307c6 0x17ec311814097c7 0x17ee04982488283) (w 0x1942311c2490ed5 0x24c34f4651816e 0x2f9607a87768d3f 0x1b024eac9d50ed5))))) (q (q (q (q (w 0x261c3354be7881e 0xd825f5c0f517d3 0xfbc3e84a299452 0x2fbe25b874697db) (w 0x1daa292c35b0a49 0x2b9c3b54825904a 0x2fc603c879695cf 0x1c125f9c0930495)) (q (w 0x118c38d4bf580da 0x28da5f1cbe309f6 0x28da5fbc74d1692 0x2fdc25b87d7168e) (w 0x248c38a4a3797c6 0x2f8e25b87ca9247 0x1daa5fbc38d0071 0x1054274488b9116))) (q (q (w 0x2586098896097f3 0x288e25b82751445 0x2fee31985b70eed 0xa12363c4a50d8d) (w 0x70c3654b7996f2 0x258625389608d97 0x19e22b6c52b0ad9 0x129438740f381e6)) (q (w 0x12c433c4bfd8e3a 0x1b438a4bff896a 0x300e09f89c49803 0x20ce0e188331749) (w 0x642602c5a70f8d 0x16c43dd4b85970a 0x302607a8770980f 0x1d1a605c9a30d25)))) (q (q (q (w 0xe842444c0d8262 0x128c4c7860b1142 0xc00281628743 0x35c197818082c7) (w 0x303e138898c865f 0xc02291c1c30a45 0x1f640bf4c1184fa 0x15a411486f69827)) (q (w 0x305625287a48ad3 0x275c2eb4c178f96 0x27a43dd4c19863e 0xcac2a849e98f2e) (w 0x306e09781908aa3 0x1f2259dcb3b068d 0x30763e587c5013a 0xd1a60fc5ef0bd6))) (q (q (w 0xb644564c21934a 0x6ea41bc83705be 0x6a438a48ad90ae 0x68c0d487049847) (w 0x29fc5158674984b 0x1f1412887148ceb 0x21064208760984f 0xd22614c3191509)) (q (w 0x2a12444c3471112 0x6e41324c2b864e 0x2a5c3834c2d836e 0x1e43aa4a97984a) (w 0x2b641a24c2f8efe 0x2602614ca7f1852 0x2ce43b64c318346 0x30ce0d087429673))))))))) (q (q (q (q (q (q (q (q (w 0x2e8a2cdc59b161d 0xfbc3fd4c358636 0x30e60368634986f 0x275e1a4832913ad) (w 0x30ee0d381a30e3d 0x30ec39081ad0e71 0x1c9c237879c9877 0x1eac09f878c987b)) (q (w 0x3106237878c987f 0xf8c38d846f0e05 0x30f627d84fd187a 0x2e8a621c0710e29) (w 0x1c2a5d1c1bb0656 0x11bc3eb4c4580da 0x31043924c478e6e 0x312625b874c9883))) (q (q (w 0x312e3e884b70e91 0x1c0a624cc490fad 0x31360c8896300da 0x313e39b89bf0e9d) (w 0x31460d481b10e41 0x314438381a70e05 0x30865408c2098a3 0x1c3a417c2d3105d)) (q (w 0x8e2629c79100e2 0x1e9c3878c5304a2 0x1c9c0d6873e98a7 0x1ca4252873698ab) (w 0x248c2a78bfd0362 0x1d222a7c4f11622 0x31542708731035a 0x1e9c13a87a898ab)))) (q (q (q (w 0x9d63d587410f5a 0x5f40c1844901b5 0x271443589c098af 0x20424e0c0e90df6) (w 0xf6437d863510d6 0x2b244e248118ff6 0x270262ccb5f158a 0x11940d387f9093e)) (q (w 0x15460dc85509383 0x25da4e0cb5f1381 0x1e443cd8ac710da 0x2d7c4e08ac50efe) (w 0x16bc0748465034e 0x11940d3881098b7 0x316e62d8b5f01d2 0x1e943e38c170d1d))) (q (q (w 0x11940d385af1382 0xb441a249c181d2 0xc7c04e85510376 0x2d9445d85d68aa3) (w 0x27cc17f45d7863e 0xd142cf82b70aa6 0x15442d585d70372 0x27042d7831f045a)) (q (w 0xc7c1a2455198b6 0x15441698c5b1382 0x63c03c8ac88aa3 0xf843fd45d78326) (w 0x2ff460a8bec9383 0xd125b2c4ff09f6 0x21c40dd4bed93c6 0x1c3c09f870a97fb))))) (q (q (q (q (w 0x30560c9818f00da 0x125a2ebcb5f0bad 0x25ac3e64c5b82a2 0x1fb43a24c5d8fa2) (w 0x1f145f18c5f97be 0x9e613c88ba98c3 0x1fb245dcc5d0f9d 0x1c6c3fe87171602)) (q (w 0x236e30788da8ffb 0x1e4214ec3270539 0x63c03c8c2f027e 0x2c3a62ecb5f0326) (w 0x14b446d4a5594aa 0x1e2457a870a98c7 0xa1a57ac78d0f0a 0x15443af429d853a))) (q (q (w 0x14ee29d86f68aa3 0x24fa632c5510e5d 0x2a1c0dd4c67950e 0x31ae504871498d3) (w 0x3162636c22504c9 0x1d1a637cb5f1022 0x1f1c3e487150ca6 0x1582329c7cb0f0e)) (q (w 0x31c629683ef04a2 0x1c6c3a6806d1835 0x2a5c5af84630f1a 0x6d412f89049837) (w 0x31c43e24905836e 0x9843e487bb0e2a 0x2d7c30786c5127e 0x31cc53f8a8298e7)))) (q (q (q (w 0x31ce54383450692 0x25c09188b5057d 0xd3c1c08389071a 0x64204bc6f10d62) (w 0x1ff40368c711596 0x1b2437480970f76 0x1fe451b80df07b2 0x2a5c60d8c6f1706)) (q (w 0x1b7c36286a3045a 0x1f2440786330c1e 0x2d7c2a8872f18e6 0x16ac2d885af09e2) (w 0x1b7c63087f8812f 0x1d22091cb5f0c1e 0x1b7c09181a318be 0x28242318b5f0c1e))) (q (q (w 0x1cbc63987c9012e 0x15442d885af0b56 0xb5439740978ebe 0x25e2a880970247) (w 0x25c19689eb18c9 0x1ac612886aa871b 0x1d0245ac9f91849 0x1f224fcc98112ee)) (q (w 0x30045c24c1b8b56 0xfb40794b8596be 0x1cf438584b100da 0x3ce1d28b5f170a) (w 0x29fc1a288571069 0x1fe43fd849f01e6 0x306c407863308c6 0xb541c6809716be)))))) (q (q (q (q (q (w 0xe3404b88b518ca 0x25e3af8c6505aa 0x18d438684631021 0x1a8c51b40f396be) (w 0x2aa45b9438d8c1e 0x319416a822d07db 0xfbc6254811812e 0x1b7c3fc87fb0ffa)) (q (w 0x16d423187fd8c1e 0x20d45418348906b 0xb544ca8b5f04f2 0x306c2d7809718ca) (w 0x204611685b11022 0x1b241ec83af0935 0x13c43fc87fb093e 0x14fc15f82f708c6))) (q (q (w 0xe3406f88df03ce 0x25c4ca8b5f01e6 0x6d460d85b50b62 0x2044130834314fe) (w 0x29fc41a8c6505aa 0x2d7c4ca85af1022 0x319416a8c1b012e 0xc741a040f38b62)) (q (w 0x2dd461180f285ef 0x3ce04b8c6505aa 0x30b463685ab0b3d 0x227c11685af07da) (w 0xe3604b80f3063e 0x9842d785ab0dad 0xc7c44f838d036e 0x2dca1c6c09701e6)))) (q (q (q (w 0x227c1c6825b04be 0x48c0798097045a 0x1fe204bc75f0aa2 0x3ce27886c91622) (w 0x48e54489d70689 0x2d221c6cb110ca5 0x1fe43fd8b47096e 0x311c25b8af287db)) (q (w 0x1a8c52883ed187a 0x2f8c5ef43ed8c1e 0x1ba4378852b0b76 0x1fec36f8c4907b2) (w 0x183c1f680f30ff2 0x2bc452884f11622 0x16bc2d885ab0246 0x1c141f7874881e7))) (q (q (w 0x248c2a787fa8247 0x1fec4c8812287db 0x1c7461b87d08a7f 0x13c4588853f8a7e) (w 0x2354102454f94a2 0x2451d8798840b 0x1c5463884df06aa 0x1a0c43587bb08ae)) (q (w 0x2c442f286fb0c12 0x41457887c909e2 0x78c15f85ab01be 0xd244f282870b62) (w 0x25c1168b4f1512 0x1c0a26fc5af01e6 0x1f84304846f18e2 0x310451145518fbe))))) (q (q (q (q (w 0x1e242d582410f1a 0x1e3c385873d0f16 0x1ac43e846538482 0x2d8c2e846b18e3a) (w 0x1f242a885e48dd3 0x194c2d885ab0ffa 0x3cc2d784df14a2 0x2c9c35840f389e2)) (q (w 0x1ec55044df8fa2 0x194e03d8a388aa3 0x251c358c10513bd 0x25c07986f1969e) (w 0x1cf42f187808fbf 0x1f8662a87f88bc7 0x9043c785e30f15 0x1b242fa81290fc2))) (q (q (w 0x1ec2a886530332 0x1f2415f81030012 0x96c13183310532 0xd2458881d50612) (w 0x24142d585b1068a 0x3cc35885af0fbe 0x3ce04b84f1045a 0xa1c15f80211311)) (q (w 0x2d3c2d88a870692 0x211a2f1c0ff0336 0x178c1a28349003a 0x22329c0ff0b5e) (w 0x24142d881d50f7e 0x194c59f85af0bc6 0x3fc0cb819b009e 0x3ce04b822d01e6)))) (q (q (q (w 0x290a0eacaf50e49 0x154400485e382ae 0xea3dfc6b10ca7 0xee05280a9070e) (w 0xea3efc24111b5 0x1ec0cc804b1506 0x161450d47fd8012 0x1e3c3c5878d0e7a)) (q (w 0xe32408c2410e4a 0xca4454438d89e2 0xb4c1688c20908f 0xb5c2d7838c9153) (w 0x315a1c6c0f305aa 0x5140cc8049127e 0x3ca45acb4f0012 0xfb21c6c38d1152))) (q (q (w 0x41447481970292 0x754120854f116a 0x13c42d88b11071a 0xb5416882c1012e) (w 0x75607982d305ae 0xe361208aef1021 0x1bc446c8229116d 0xb5c35f82630b62)) (q (w 0x25c0ea80f305a6 0x153e35888b487db 0x66c36480850fc1 0xe340818a4302ae) (w 0xb4c0ea83ed0a9e 0x2c44160809705a2 0x3cc16b82d509e2 0x75435887fd0b5e))))))) (q (q (q (q (q (q (w 0xb5404b82d105a6 0x1c43ce40f381e6 0xeb452041d58e36 0x28e00c80a287db) (w 0xbc2177c24105dd 0x90417942f18482 0xbb612082ec85e7 0x2e922a7c2410d65)) (q (w 0x137447944eb89d6 0x1bc62718c308d67 0x2afa3f0c2410c1d 0xcec50a47fd8042) (w 0x1b3e16f86ce9023 0x31c236ec5e90db9 0x133c37e48a98bda 0x22d627689708dfb))) (q (q (w 0x2faa00ec29f0039 0x13b43f848d58676 0x1b2e19c86ca8fe3 0x20e246fc2411331) (w 0x9045ce44e389c6 0x1aae2f886aa9073 0x1b1a272c4e51731 0x13744b046c78bd6)) (q (w 0x13be2778ac491e7 0x1a3a31bc2410c6d 0x179c596468f89ba 0x24fe19d8b92920b) (w 0xaba4b0c24116f9 0xcec4d742af8672 0x1bf62cc86fc92e3 0x23ca26ec4dd0d8d)))) (q (q (q (w 0xcf427746c78346 0x20ce19c883289df 0x175202dc5ed00b5 0x27641a248f380a6) (w 0x26264f38afd13ce 0x24943f6499981e6 0x2812492c7990f2a 0x1984212843b06a2)) (q (w 0x1f2c51187c6935f 0x1c543e287c90e8e 0x275e2788b110a7e 0x1cc43e78b671279) (w 0x1ba44ae87d48f9f 0x2c1434588810612 0x23dc35186a504ea 0x3fc588853f16ca))) (q (q (w 0x6640cb801f01be 0x1f4a4aec4f10d92 0x105438c87cd1152 0x1b2429f82751166) (w 0x2c445b286a90c12 0x9d441e85b109e2 0x2664588853f16ca 0xd1213ac4f10d92)) (q (w 0x137c374853f8612 0x1a9444085b11332 0x13c4364899916ca 0x49400c800889bf) (w 0x3fc0cd84df08b6 0x4a40ac815504ea 0x2664079809712ba 0xc0c10c899e84eb))))) (q (q (q (q (w 0x51c18e81990682 0x7c479800889bf 0x5740cc81971486 0x2400c88f08dd3) (w 0x225c0cb819b02b2 0x1ba413a8a5101fe 0x3cc04b822d09be 0x1ec47b42758b56)) (q (w 0x18fc3588199032e 0x25c13a84df8d62 0x275a13ac5af01e6 0x88c13248b394a2) (w 0xc745a78c57068e 0xb5416882d3028e 0xb5c4cc822d1166 0x25c079827505aa))) (q (q (w 0x88e079809709be 0xc6c13f8219068d 0x3cc13a822315fa 0x167c1128c1881e7) (w 0x227c116831f04f2 0x2d5a111c5ab01e6 0x1fec406812307de 0xadc17f41238ff2)) (q (w 0xb5c2cf8a9d04eb 0xc7c11182d305a2 0x30b436b422381e6 0x9fe29686aa84f3) (w 0x1e143c6870b04a2 0x9042d882b78f12 0x22a438541238246 0x18243c487850f1a)))) (q (q (q (w 0x13ec3fc86a90482 0x216c2aa843c85af 0xadc12087fb1246 0x16c416b849f0932) (w 0x73400442b78246 0x48c0ad8157050e 0x27dc09141cd836e 0xc9c1a4898b0446)) (q (w 0x48e07983450656 0x48402780bd02c9 0x2c4407f81970336 0x88c278812308b6) (w 0x48e07980971316 0x56c0ab8ae50399 0x262c111825f056e 0xd141958349012e))) (q (q (w 0xc9c0dd80f30246 0x48e07983450656 0x116c58880ff0b99 0x5d414e41cd8692) (w 0x3fc0cb82bf017a 0x78c0f58a5110ee 0xc9c1a4898b04be 0x73409181bb068a)) (q (w 0x13c41a283270656 0x8b411180f3012e 0x1fe424f88ac812f 0x2f62788b1115e2) (w 0x29441968279068d 0xb4416a80bd1746 0x3cc116809705a6 0x16ac07988af0446)))))) (q (q (q (q (q (w 0x2f612f8b1a812f 0x6ea079c2d11721 0x7364558123905e 0x25a0f5c0bd0375) (w 0x31b41a340978b5e 0x9e607981ba8447 0x173a14ec0970f61 0x220425c85bb14c2)) (q (w 0x263c08982cb0fc6 0x904189896b0df6 0x14642ba42b78b0a 0x1b443f184530b76) (w 0x105437686f30d16 0x1b450087368597 0x2d7c4758b010b0a 0x10f60368a0085af))) (q (q (w 0x1cba25cc7050e3e 0x2d7c3af8715087a 0x1c6c21e873489bf 0x1ca221ecb5f0eca) (w 0x11a43974519939e 0x2e3461c870a8aeb 0x18cc62684b9025e 0x3a44c044b9901e)) (q (w 0x12e65af84b88b9b 0x22043a38acf0f49 0x1aa62c287ed0dc2 0x1e9c25682cb1355) (w 0xb2e2c286a90e92 0x1f242ba86a98f76 0x1aae37487c70612 0x2b1c1af80e500b5)))) (q (q (q (w 0xf64088868b08a6 0x6ac1a984691366 0x1f443d68b270f86 0x1f5c3ea871d0e6e) (w 0x76426d86ab0e9e 0xd244f2831d049a 0x252c11686e9068a 0x86413a405b853a)) (q (w 0xb4c56c834704ca 0x16c4116805b05a2 0x16e14e822d13de 0x3964a5840b15a1) (w 0x1bb43928b7b0f01 0x9d608989ab0482 0x120422287f50011 0x1bfa355c50512b2))) (q (q (w 0x1e3c3d68b770482 0x131c13a86d18e6e 0x414355849f0f8e 0xa1c15f87c901be) (w 0x30b40f18331169e 0xd244f283090442 0x16c14e89ef068a 0x1a044b541e3845a)) (q (w 0x1f3c3f086de850f 0x11a43ef46ab8f12 0x1b5e39b878f164e 0x1fda374c10511d1) (w 0x16143c382410aea 0x1aae35587c90dae 0x44c1208a350559 0xa744f786aa855b))))) (q (q (q (q (w 0x78c160805b045a 0x90419988da8d57 0x1f4c3c587cd08d2 0x78c16086ab0e66) (w 0x16c116829d13de 0x28d428c871e80b7 0x9044b641e388d2 0x1eac5b4878d082a)) (q (w 0x1a5425688a68a33 0x90436f873d0f02 0x1a562c2896b0b7e 0x1a540f1c58503c5) (w 0x1aae12088d08d2b 0x16a28cc6950a31 0x2bec5ba405b8b62 0x16c34acc35017a))) (q (q (w 0x66c05083488daf 0x1bce07f82d502e6 0x6ec54481e30d51 0xd2411083090de6) (w 0x1f243e580bd068a 0x1f1c14e805b0dae 0x1e04256873c8d53 0x10543558a5a8dff)) (q (w 0x1aae3d58b690f1a 0x1ac432985b10d51 0x280c1e1465380b6 0x236c3418531078a) (w 0x1e7c23482410bca 0x1cdc3c787d10f5a 0x4a421485190fae 0x240578a4306a6)))) (q (q (q (w 0x1a403d808507b2 0x89c26d803b130a 0x252c35881bb10e2 0xb041688b3b067e) (w 0x1bcc36b80bd0ca6 0x297a01dc29d00b6 0x236c376858f14c2 0x12b4214860f0fee)) (q (w 0x1d2c1a984690482 0x1e2c3ea87cd0f52 0x136c01d87330fa6 0xb440dd88710f7e) (w 0x252c36b86530582 0xa7402d80bd0de6 0x6437980388077 0x3fc59781730336))) (q (q (w 0xb444d2405b905e 0x5ce4178345068e 0x13c04c45198076 0xd2411081228133) (w 0x1e4420c89f08247 0x115c01e8371074e 0x16ec2e78ac708aa 0x1b7c376886b0012)) (q (w 0x120430786fb0852 0x127c37f85050482 0x161406f810304ea 0x2d3415f410383c6) (w 0x40c36842758532 0x1f5a081c0df09b6 0x9d214cc74d0d56 0x40e14c83090206)))))))) (q (q (q (q (q (q (q (w 0x41608287fd0335 0x2b441fe822d0205 0x16c0918a8909b6 0xec4c48519020a) (w 0x153452f4103853a 0x186c37683910056 0x18dc30789c703ee 0x12b40d583fd0f36)) (q (w 0x1d2c06f8ad1026a 0xa24544827509b6 0x6ec3d484690482 0x1f4c38c878b0faa) (w 0x88408281030e66 0x20bc2ac822d0692 0xa7401d898900b6 0x1bfa015c5190612))) (q (q (w 0x78c15687f70482 0x26dc46d41038b0a 0x1cdc3c784690482 0x211c11482990206) (w 0xcfc3e383090376 0x16c41782c105a2 0x146414e803b1312 0xd24131802a80b7)) (q (w 0x1272015c03b00b6 0x240ad819900a6 0x125a02dc9b3084a 0x66428280530872) (w 0x24202815b0982 0x178c1a2810500b6 0x15bc1c48ad080b7 0xa1c15641038a12)))) (q (q (q (w 0x8a42d888b68247 0xb440dd825d068e 0x20bc4c4802b00b6 0x203a015c29d0076) (w 0x2c4439580e915d6 0x2c9a01dcb5f0eb6 0x10f202dc8db12d6 0x1c6c39a8765034a)) (q (w 0xa1e4f0873684eb 0xab63b38c4f0f59 0xafe39781a50e29 0x2a0c01584df0ebe) (w 0xd1416882d3068e 0x1c3c0d28728887b 0x26fc3a545198eb2 0x1c12329c7330ec6))) (q (q (w 0x1ce438f86a9834a 0x14643298113095a 0x18cc156827509be 0xc640f58b5f101e) (w 0x10f4184831b063a 0x1b2408941eb8056 0x10f63db87b50f72 0xb2e22d82cb180d)) (q (w 0x1aae03681a11529 0x1d9c38e87ad0e9e 0x18cc16586b196be 0x1d2a165cb5f101e) (w 0x1d8c38c87a90d56 0x2fe43b246ab96be 0x1aac165874d0f56 0xb544f286cf0d62))))) (q (q (q (q (w 0x203c319898f1142 0xc2418e822d087a 0xac5af81eb13d6 0x7ac16a8c29012e) (w 0x14241ec890483d7 0x116c51a845f061a 0x26f2165c96b0246 0x1e3c3d686d181d2)) (q (w 0x1d9c38e86d78e6e 0x1ea2379cb5f0596 0x1d8c38c878b0da2 0x9d437986d18e66) (w 0x9343e781bb04b6 0xd1c16082d305a2 0x25c01d81eb068a 0x18cc30786df0d8a))) (q (q (w 0x1bce0158b5f101e 0x116c3dfc7ed0f89 0x44c2c2849f0a0a 0x1f5436b87668fab) (w 0x1b7c2d887bb0e2a 0x2d7c40786330c1e 0x7ac13a86d10612 0x203c31980970076)) (q (w 0x1b46379802b16be 0x541b882cd0e7d 0x12b44c6848b016a 0x2e2420a8ac708a6) (w 0x1e9c2988848802b 0x14142408429002a 0x127c37f85cf03be 0x44c2c283ff0b76)))) (q (q (q (w 0xa2456881e30246 0x1b7c19884db055a 0x1bec435860f0dda 0x203c319898f1142) (w 0x48a00aca810612 0x21c41a482ad0582 0x203c319801504b6 0x2a0414c40158612)) (q (w 0x194a00acb5f002a 0x2f400a87a91502 0x203c31986f30da2 0xac01d81eb16be) (w 0x7644e44015812e 0x12a44c681bb04da 0x44c09f8a870b9e 0x1e8421e87830b0a))) (q (q (w 0x1ed43dc875b0f66 0x183c37686df0f6e 0x1eec3ea87ca8077 0x183c36f85b10f92) (w 0xc241a482210076 0x7ac00a82d5068a 0x1f1c04b802b16be 0xee4c18720802b)) (q (w 0x2d63b3819f0e9d 0xec05a846912d5 0x8644aa815309be 0xd1c16082d304ca) (w 0x545af822d068a 0x1d220f1c02b04ea 0x1eec2968761033e 0x141422d85bb0b62)))))) (q (q (q (q (q (w 0x44c307849f0dbe 0x137c01d80b50b0a 0x9d40f18309063a 0x1a5414e802b16be) (w 0x1c640d284de83c7 0x78c34a87630e66 0x20144fd41e38056 0x11cc49781eb8a0e)) (q (w 0x6ec156c6cf08f2 0xb541a2831b0632 0x78e00a829d03c6 0x1eba21ec31d14d1) (w 0x2c442c288010b62 0x25c3db87b90f66 0xb5c49e44a996be 0x1d9c38e8737034a))) (q (q (w 0xb0412687cf0596 0x1b7c3628345068e 0xb2e13a8b5f0c1e 0x1c543ea82870ecd) (w 0x131c41087bb0252 0x16c41108c2d0662 0x1b7c00a822d0692 0x2d7c40786330c1e)) (q (w 0x12a4165830904ea 0x12e2143c02b03c6 0xca43b38737016a 0xb0416889dd0246) (w 0x9d41658309050e 0xac0f184a916be 0xa1e4e4876084eb 0x3a42eb819f0979)))) (q (q (q (w 0x1cc403c83c506ae 0xa1c1d38a610f32 0x77c0dd8289064a 0x116c24085bb0852) (w 0x14144ac8a7b07b2 0x44c2e7849f0a0e 0x1bb436f85850246 0x18cc2f286830c1e)) (q (w 0x8841848b5f101e 0x1d3c05a898083bf 0x1e3c0dd80e9064a 0x8840ef87670e6e) (w 0x77e5af880f0c66 0x1e3c3a780b50b99 0x48c43887670e6e 0x25141a482c113ba))) (q (q (w 0x25c581830903be 0x203c31980150906 0xac0f184a916be 0x260205ac275017a) (w 0x21c44f14123833e 0x2c0c07481230e9a 0x2d439a878d0eca 0x203c3198275017a)) (q (w 0x2d60158b5f03c6 0xf6408885b10665 0x48c3a584c70a0e 0x1e2c3e6846901d2) (w 0x1ed439987d30ec6 0x183c00a8097016a 0x2d7c0f1880f0c66 0xab413240b58056))))) (q (q (q (q (w 0xb541a283490442 0x78e4bd850883bf 0x2f0426084c30806 0x8b414e81df04cb) (w 0x1d0a00ac0b5002a 0xd24091822113c6 0x203c1608633068a 0x1cac3c1896b01d2)) (q (w 0x1ee43ad89891622 0x2d641787b70f6a 0x2a0439c81ab09bd 0x20bc01587210e0e) (w 0x67c3544123802a 0xac26f81df8076 0x20bc0918a8104eb 0x540b9801504c6))) (q (q (w 0x102413a8122850f 0x277442382290206 0x5cc14389450692 0xac5af8097016a) (w 0x6844c040b5802a 0x1d0c06f86330207 0x1e0c192801d101e 0x1d6c4c487110376)) (q (w 0xd241108a09105e 0x27f2091c2d5068a 0x9d6282817388e6 0x1d9c3b18113093e) (w 0x2d7c19a8112850f 0x1ac449789fc855b 0x1c64081874a8597 0x11cc16582ad0f16)))) (q (q (q (w 0x37c0808039024e 0x282419882a5003a 0x226c4078633165e 0xa1c41783490442) (w 0xd1418480970246 0x2d7c00a80b505aa 0xb541a28a810056 0x40e00a882f016a)) (q (w 0x1d3406f81a10c69 0x1c6c192801d00da 0x88408187650376 0xb5450483450692) (w 0x20bc0158b5f016a 0x256a00ac5ab002a 0xae4278555156a 0x44205ac3450656))) (q (q (w 0x40e29683e50466 0x2d42f188f50011 0x1e1451a81030efe 0x2f43c6870b0f12) (w 0xc7c082894b0b62 0x291439f4103868a 0xd6c3d141238f22 0x65a119c457158e)) (q (w 0x13aa04cc19b0132 0x14243e081d507b2 0x37c119845b0aea 0x256424f81230132) (w 0xcb411680b501ca 0x4144a585b1017a 0x218a04cc345063e 0x264091c4c50bc6))))))) (q (q (q (q (q (q (w 0x179443588a10d06 0x40c12086fb131e 0xd1418f829d020a 0x123c3cd4099802a) (w 0xd2412680b50c1e 0x1e2c12080bd0e32 0xc7c2d887cd0666 0x41404c8123068a)) (q (w 0xd1418f829d1296 0x27a43d24099802a 0x21ac01587c90aea 0x2d7c4a585b10df6) (w 0x14142b1895a8057 0x1aaa05ac4c50a0e 0x2d4015880f0c66 0xa74196809916be))) (q (q (w 0xd141a480bd0656 0x21d4283402b802a 0x1b3c23c847310aa 0x54079829d0056) (w 0xae00a83451456 0x266282890f1785 0x26426785a114a9 0x3cc1a380970f62)) (q (w 0xac1698a2b002a 0x5407981cd002a 0x28fc56840158b56 0xf94275402b8a12) (w 0xae4a5802a812f 0x141a00ac5af0029 0x9543b54099898a 0x1c2c13f8782816b)))) (q (q (q (w 0x2f612087890f0a 0x2f4081c4630f05 0x16c19940bd8482 0x2bfc400405b91b6) (w 0x48e2ba82410f76 0x1cc456589630ec1 0x90440786330246 0x4bc4e241238f0e)) (q (w 0x1cda0eac241039b 0x11a438f8733057a 0xf64280849f04ff 0x183c36286ed0ac2) (w 0xa1e22d82410a5a 0x1e0c3858a230e79 0x9043c7878b0f12 0x1d0c15b8782853b))) (q (q (w 0x1ee43da87b30e56 0x2c44547829d106a 0x48e5478122853b 0x3a454781d50f19) (w 0x48c3a687350eca 0x9041c687828247 0x2a3c4b2834483ab 0x543b58b6104aa)) (q (w 0xa7452887b0855b 0x9544b283450f92 0x18cc4bf429d84ae 0x203c3ad87430f06) (w 0x1d6a05ec0bd106a 0xade54b87111866 0x3fc15b80bd0f91 0xd14198801d01be))))) (q (q (q (q (w 0x94c2d8829d05aa 0x1f2205ec24d04ae 0x2c440ea88bb00b6 0x7540e7824483ab) (w 0xcc416082d50436 0x2f44a283470692 0x2f44b28bec817b 0x2f45a5825304aa)) (q (w 0x2f600a876b055a 0x29c20e7c0150ed5 0x2494568850906fe 0x14b40888ac307b2) (w 0x1eec3e286df0d8a 0x1f4424f89aa83ab 0x116c14385050f9a 0x6940d58738850f))) (q (q (w 0xa1c0ea81230076 0x183c37687bb0e2a 0x75618487870482 0xa1e3a2819f0eb9) (w 0x95412681d50179 0x16c44b2834504ae 0x75600a82ad0ed6 0x48c2f1810510c9)) (q (w 0x1cd438d81ab0532 0x9540ea87d30e9a 0x16c44b2834504ae 0x2a0400a82ad0ed6) (w 0x1dac12a8965068a 0x12ec3374105802a 0x104420c835f06b2 0x220422a84571356)))) (q (q (q (w 0x1fb436f86e10d16 0x1cf40048585007a 0x48e3c7878b0f12 0x142401184791461) (w 0x2b0c1ec89250a0e 0x2c0436286df0222 0x75629688010c1e 0x2b2c14cc1a11389)) (q (w 0x7543a487170ec2 0x49a091c1230482 0xa620eac5091656 0x1e143ae88b90482) (w 0x116c09187450e26 0x3ec08080ff03aa 0xcc4152801d01be 0x94c12b8255049a))) (q (q (w 0x319c16a83450612 0x1dac2d88255017a 0xb541a28015055a 0x6840e640fb820a) (w 0x1d3406f80ff0eca 0x1c6c1208325003a 0xd1407d86b90376 0x95c129810505aa)) (q (w 0xab43b582ab04aa 0x16c45d401d802a 0x1bbc13f8a3480b7 0x16c22d8505093e) (w 0x277419487c915e2 0xd1c4a282ad017a 0x741a482d50582 0x25140dd401d8b62)))))) (q (q (q (q (q (w 0x20bc3b5825900b7 0xd1c594876a817b 0x5400e80bd04ba 0x118c3dc40158b5e) (w 0x2f610d81ba803b 0x1faa07dc32910f1 0x67c3a140ff83ce 0x1ef412887128203)) (q (w 0x48e0cf872e820b 0x1e920e6cbb30a11 0x6ac38341d5981a 0xee0ef803b0e72) (w 0x6ae18481f505d9 0xd22081c1030f19 0x2c7c0dd41df84aa 0x5407981cf10f6))) (q (q (w 0x3ce0de8902802b 0x73e3ae89810e89 0x141c1a385630bb9 0x91a13fc4d7065a) (w 0x22458b429980b2 0xa760d1875e8113 0x1e42155c1471271 0x1262156c77f1806)) (q (w 0xfcc1e742bd899a 0x15c02785f48597 0xb46276875e80af 0xb4e16886e912a5) (w 0xb5600381610ba9 0x127424d84c10849 0x55c20f42d7918a 0xcce0ad88908663)))) (q (q (q (w 0xb5a19ac5e305a1 0xcd4004815b0736 0x254c2d782d105a6 0xaec18342d3929a) (w 0xb5e073872e8577 0xff41f886fd10b9 0xd6628488c4866b 0x24e21afc2c90e5d)) (q (w 0x10744b7438d82ba 0x11a439343a786a2 0x253449d8506883f 0x24ac004448f918a) (w 0x169440c83448953 0x2440cb8a9b14ea 0x23d4262848d0922 0x25641bf8023100e))) (q (q (w 0x23142d683591046 0x123c1a782d105a6 0xd22248c953129a 0x14a451e81d303ca) (w 0x29c404885150b66 0xd641c4837f100e 0x123c1a782d105a6 0x23145ed849112a6)) (q (w 0x141446241d3929a 0xdfe1018a6c86b3 0x123e4a881090335 0xd241a388c311b1) (w 0x130442589528923 0x74c1d888c5129a 0x29d419882828763 0x16b424084390886))))) (q (q (q (q (w 0xfdc16882d306b2 0x25340e988c512a6 0x204c00442838762 0xcc420e84950796) (w 0xb4419981d310ba 0xec44a68283118a 0x94294428392a6 0x12440cd8a570212)) (q (w 0x12540a483cb0792 0x120421c8a6f0662 0xb4416983590b66 0xfdc1fe83b1129a) (w 0x14540e988c512a6 0x25e41ac40258506 0x254c1fb83f10762 0x9601288c503a6))) (q (q (w 0x57424d83cb0331 0xec44a682d1004a 0x1412012c1d312a6 0x944a1885d0886) (w 0xec44a983f107fa 0xe9a012c1d3118a 0x214455c42839276 0x74c4628025129a)) (q (w 0x9a414a402592a6 0x30406d40cf819e 0x36e1af87c88183 0x300c31a806f0e1d) (w 0x74e01282ad004a 0xa56012813f090d 0x1d6a156c9770d2e 0xb46628872b171e)))) (q (q (q (w 0x1642169c1f10375 0xb6c54443318db2 0x70c324823a8667 0x86c1024359804a) (w 0xec62f487c486bf 0xbf21e4c5e70f91 0xb7c0ef43cb84aa 0x2a1c07d81bb07e3)) (q (w 0x12e614b834487ef 0x63a25dc4070a11 0x136225ec02510d2 0x17b43e244d9869a) (w 0x29fc0dd44df8f92 0x140612f82fc89db 0x15d639f819f0e4d 0x1d943bd81311021))) (q (q (w 0x164601287350e9a 0x13a639f84e90ead 0x173638981c30e11 0xaaa29dc1b50a75) (w 0xb7c17b42ab863a 0x1ef40e1877885ef 0x1756037870a8b9f 0xc7c5878a551439)) (q (w 0x178e012896c8baf 0x63a324c0250fd1 0x940c9418f804a 0x13fe01284fe8327) (w 0x64227dc02509f5 0x940ca4191804a 0x12260128488832b 0x13f2243c025090d)))))))))) (q (q (q (q (q (w 0x9427c44fd804a 0x115e012845689f3 0x115222cc02508b1 0x942454455804a) (w 0xf0e01283c28917 0xf1a1e2c0250789 0x9431a43c7804a 0x18c601286308c6b)) (q (w 0x25aa329c0250ff1 0x944cd4683804a 0x1a5e012899c8d2b 0x1fda307c0250c1d) (w 0x9431d46a9804a 0x1aae01286fa8c77 0x203a358c025131d 0x942f246b9804a))) (q (q (w 0x1b4601286e48bcb 0x271236bc02511bd 0x943fd46d9804a 0x1b9601289c68dc3) (w 0x2842374c02514b5 0x9430546ef804a 0x1bce01288108c17 0x44a37cc0250df1)) (q (w 0x944c64113804a 0x1bf60128b828df7 0x1b2a11ac0250469 0x9441946cb804a) (w 0xe8601283a08dff 0x292231bc0250c6d 0x946074707804a 0x1c660128c628e2f)))) (q (q (q (w 0x27e2119c0250465 0x9460a4721804a 0x1cce0128acc8e63 0x31623a1c02511b5) (w 0x9462e474b804a 0x1d7601289908e9f 0x270200ac0250029 0x946014761804a)) (q (w 0x9601281ce8ec7 0x11520e7c69108ad 0x1eea3c5c5e110ce 0x9643b5479b96b2) (w 0x1ebe43684588f53 0x6d40f489730add 0x111c2b285c68adf 0x840eb44478a12))) (q (q (w 0x18b445084868043 0x1e4420a84e88f6b 0x13ac3d144e98f3e 0x25dc5c544e589ca) (w 0xec43e5479f831e 0x1ee603781928763 0x6423decb5b0ed5 0x2e433747cd825e)) (q (w 0x2c433747cf885a 0x2c40c74435886a 0x13e2058c0e1022a 0x17bc23186b9105a) (w 0x98c4cb8a0881c3 0x1f5642c83408fa7 0x1f7e0ca88090c75 0x1f862828175023d))))) (q (q (q (q (w 0x1f3a3f4c00716a5 0x196449f47ed8026 0x9443ee47f58c5e 0xae23eec18716be) (w 0x23241eb42b997e6 0x1fe60af8a728fef 0x178a1f6c3ed07a1 0x4bc46a47fb882a)) (q (w 0x1b3422b47fd84e2 0x201e20a848a9003 0x2d42406c29f0bb5 0x203e104899f0006) (w 0x171a408cadf118d 0x21b422a42dd85ba 0xe061c086ea9033 0xb56104805905a9))) (q (q (w 0x144e2c085131581 0x85e10b821105e1 0x2f4a375c2710f15 0x37408f478b8976) (w 0x20ce4188bd2823f 0x81a41ac06f0e29 0x1b2c3b6420785aa 0x121a16ac8390f0a)) (q (w 0x20fc178476d882a 0x212620a8458907f 0x1c86390879f0f01 0x2aca3cfc70107ad) (w 0x18242f2484b8006 0x218e348845890b7 0x652432caa50d61 0xf0422c486780f2)))) (q (q (w 0x9d21e0c48b032a 0x13ea434cb2f14ca 0x7243b544a5894a 0x27e04f8c128393) (w 0x47a224c44901b9 0xc0a08fc34f0706 0x94c56e4383863a 0x912436c1ff0636)) (w 0x10c2470042 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,16644497536),(14,1135030259722166361),(16,8486322025807343861928),(17,1035947225267167434),(18,708171221535739103332985470998),(21,9150598490336823730328),(24,6789163014883785252999),(26,954875282531164297),(29,711654513233231905),(43,1035941724151701638),(45,11812569256),(50,66498447197157976588845200),(68,102816082550923),(75,12322934004626023915534),(76,139103322202320),(77,82209907469565501607387150),(78,16980582641),(79,65591937160266257146192015),(81,114910240563337),(88,5801462419665033234209012604674067),(90,11879653422),(94,103915929821352),(96,954879131560116373),(101,9003105606939358675099),(102,116011027513491),(103,8458052024947925037261734990290969),(109,136349642858551),(112,544988887400448062),(114,74962256266685568695599248),(120,225330477507074489898825342982),(121,837765747488931879),(125,11745468573),(127,8597020504648110669993),(128,8264843959342521901081),(129,1117015865373171770),(130,8855473062466562695215),(131,100066162573463),(133,13577366650333038239821),(136,15200662114420969373776),(137,4612231017210392854588),(141,65591900248762061748813964),(143,517519691585255102223878340744),(145,83565098557469),(160,27202970889757340920266758),(177,981871590655615111),(185,1085491220020142233),(186,121508115734677),(189,995414277253963912),(199,10551816850933027127318),(200,10551816850933027127310),(201,10551816850933027094542),(202,10551816850382935736334),(206,12550848575),(213,1414234198319259698),(217,222104838832168),(228,792726452680319022),(230,132506252345489),(231,235851150311446),(233,36225641522074530447049402923450884118),(234,119857236664347),(239,12349464745),(241,123709018439833),(245,8929237562552559018196),(253,1918668573440794230794),(258,837765199746654367),(259,1089991518025253035),(261,6862981525173181931655),(266,7464233779847732961745848897241160),(267,1414190210337841178),(273,8855504611858042912912),(281,103371644061172647422713878),(282,4722645732437975711782),(288,516155),(289,792729753094307879),(306,123709756219537),(314,132506252443801),(316,139100503244968),(317,6899879516919020281999),(319,16980385949),(320,1094478076094660755),(321,8966131050149819564232),(323,8486213928416270622745),(330,12765561280206010277919),(332,914327493124669579),(334,86867928424477),(341,12550660253),(342,27808651527885493341773846),(343,11437526291494759424041),(347,1008893188419747873),(348,7637740269920173834383),(349,842273747041992855),(350,1139531116342124698),(351,83572547657759),(357,1085484072322023622),(358,27506161805062804009533446),(360,1008893188151312417),(361,128105521250476),(362,747785303826006048140717056014),(363,83566574952471),(366,9187577554574280925337),(374,1414163272303001642),(375,1414163272303001626),(376,1414163272302936090),(377,1414162721943142426),(379,842269898684211353),(382,16711549097),(394,97318457401482),(395,14905532195049333653533),(407,9335043392731394293913),(408,14757935755252007075892),(409,16711590045),(410,1139544311488717007),(411,136354877808745),(421,216059672625224),(428,38689426536200734379425806),(431,851282595832750239),(445,127243279833567804797796360),(447,69520134529876093897367686),(448,8597164637430520316105),(449,102815746990234),(454,120409141239967),(458,3099404326940615180298),(464,38689205305888334693007386),(467,1094495670428672206),(471,76171477306276165937881288),(472,16913399937),(473,1139544862251253969),(475,1085491219818741936),(480,57496048109911268933630241918958125078),(481,1504246261309063182),(482,1504246261309030414),(483,1504245711217672206),(484,16644055165),(485,16711540905),(493,1540284404378034201),(502,8154397743114857177230),(504,11745435801),(505,132505379938511),(506,116562259992721),(507,11745337497),(508,1135039611141693582),(509,13023977843319485694008),(513,123709286916241),(514,132506252378321),(521,113810125013137),(527,927825094242934862),(538,28110329535413350150782982),(542,120409073991837),(544,995414828620832910),(547,5050919227134362721644771410378929),(548,995394484165582994),(553,1540294300586934342),(554,188022394601494),(555,188022394503190),(556,188021991850006),(570,136903761952921),(574,16711549081),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(583,819742553557549190),(584,76171477058551796005568664),(594,106390195055573522862243872),(596,932332544308953226),(604,12617949363),(605,123709555286161),(606,153521491862174761384094679062),(607,37480131907821365445066780),(612,1139531116543705242),(613,123709555335325),(618,136904298856605),(620,1008927827197239452),(621,1135030815786868892),(622,4612208489316584243260),(623,16644964481),(624,4169401060405654708286),(625,2596388617443280787467614304813078),(626,12323460989004412477454),(627,38689869442725882091921470),(628,856730677555827116400691798094),(629,1504258905759932430),(630,98967590477969),(631,4722722293080878473238),(636,12987084341976316444752),(637,12987084341976316444704),(638,12987084341976316379168),(639,12987084341976047943712),(640,16711491729),(649,1117026864315646130),(652,8043492068451037167649),(655,13208413754460270772294),(657,13208337187767436369967),(658,13208332681419029930031),(668,1135039612752502985),(669,1135039612752101545),(671,1507389),(672,1094477525197996179),(673,1117024664621359272),(678,4132561606655254822952),(679,11585118278274758623261),(680,120407194738827),(683,139104328573109),(689,15906513073),(692,1135039612819316912),(694,132502963167313),(695,76171219011321789555351721),(698,7600761203478323535903),(700,1544798451580682290),(707,113643749955256794804297784),(708,127005338452137),(712,708176662587380121594640662619),(717,9335147007960497430700),(719,9335169527061367193780),(721,12765561280205473407007),(722,136355885326525),(731,1288059732145463310),(738,96768767647783),(742,8486322008206566809616),(743,8855473083357954695207),(746,6862837357200896417807),(747,76473708774696118262349976),(753,4722780864068645797914),(754,28455206974),(761,213856219643910),(762,1035941727305842822),(763,216055242899462),(764,216057524879400),(765,932341891634348167),(766,459421591307386920),(767,220457719136328),(768,222652312666118),(769,224851335921670),(770,224853617901608),(771,1896072624640409638),(772,3481969),(773,4722803382616404246560),(774,3547451),(775,27717009470),(776,3514641),(777,8080516174183870578843),(780,3350805),(782,3449113),(783,3514649),(784,3547417),(785,96768164479022),(786,3416349),(788,3547421),(789,3383583),(792,14508844000472858901004302),(793,3514655),(794,4722645723640808783886),(795,576493741612023834),(796,4427475311459307946008),(797,28992077886),(798,132506252443793),(799,102815008776326),(801,30829305680793252013359110),(802,164380478373928),(804,316949224343182217754622492704),(806,3547439),(807,3186995),(808,34456525915544701768908806),(809,4722803382616941117472),(810,3383607),(812,3449143),(814,3547447),(816,986403780940742794),(818,3350841),(819,3416379),(820,13872496542762679066649),(821,1288059732145463322),(822,3285347),(823,3099395317538511470598),(824,222656742391880),(825,4612122917624927993888),(826,16979796113),(827,576509135513116703),(828,224306009833544),(830,222659225526348),(831,3481903),(832,15100256345),(833,4612231017210124419128),(834,3514703),(836,186368428949510),(837,3383639),(839,316947410253454002462004609046),(840,3514711),(842,4722645736836559159318),(843,4722911452513108901913),(845,3514715),(847,1040445325188653191),(848,27112915043),(852,4722911482202137542712),(853,28186771518),(854,1135039612819472587),(856,27918336062),(857,12765583798204147130397),(860,28723642430),(861,3449191),(862,3481959),(863,16174776465),(864,4132561611054912176172),(865,95669055742107),(867,316941969865886777400950497302),(868,1135030266030686301),(869,4722830383871055749134),(870,2810167),(871,123709555024025),(872,4722911482201734832153),(873,3416435),(874,3449203),(875,576493191252230170),(876,4722645723640808816662),(878,13577366650333038387277),(880,4722803380417380991008),(881,1117024664621220017),(882,38689020838445948128845853),(884,12765561280206010277917),(885,319423289999938316094423883798),(887,4722888963654916128830),(888,10551974491763392094230),(889,10551785325185745502233),(890,87420973490319),(891,1135039612819210412),(892,4722929496601989447742),(893,576493741612089370),(894,4464548963385447268384),(895,31132791689943105130586126),(896,109412078436487),(899,16926990841650492131713038),(902,927828394320977935),(907,4722884429816101527578),(908,38690090848697359949873208),(912,708167595791297905581151739926),(913,100066162573335),(920,5801308944721869720671272428625942),(921,106390195055573522660458525),(929,4722911475605067776056),(933,4178636939805184104210838994542614),(935,5801308950768048777592174132060182),(936,100067236364351),(937,12215238719),(942,38690238350584107506073629),(944,38689795628726339617931296),(945,38688983814345163366719510),(948,3099408830539973672970),(950,1558308699163549722),(965,139103322177681),(973,15436726343),(975,932356184211570823),(980,16174686254),(983,157785422086166),(986,1292583676697788442),(988,86441110967250403264217105),(990,87421241925678),(991,13873032473868390686808),(998,86440483764441098257408014),(999,28110587807869520008265734),(1001,8892019777293851410572),(1002,103365905580185),(1004,14832836817),(1005,69521278340611848713355398),(1006,11142342353119804121105),(1007,4722645723090717425678),(1008,68010047157495888950247560),(1009,3449209),(1010,8264979067335235330075),(1011,2596388616234354967852985130106902),(1012,96768768565387),(1013,837766299459616934),(1014,230281935322067132098109628426),(1015,8486484160886587252763),(1016,3246942239185514520602),(1017,3088695),(1018,1292563883072208927),(1019,981898531508961418),(1020,8080601748622493769866),(1021,4722884447410435112986),(1022,34758794281953104350142493),(1023,8855148803293056737310),(1024,170979964272662),(1025,1117024664621293736),(1026,119311240405195),(1027,1558308699096301594),(1028,3547423),(1029,91277699689437103546294314),(1030,1139544860908789941),(1031,1035941725427040427),(1032,8929070911222122463402),(1033,87421443227783),(1034,1094477525801844870),(1035,1013423728900579470),(1036,157785824837654),(1037,10551974489564368805902),(1038,2176963526717933445159),(1039,139104596893867),(1040,123709823869082),(1041,123709018415257),(1042,842267148361449518),(1043,102266997956777),(1044,132506252411087),(1045,113811198828698),(1046,3514721),(1047,16174735529),(1048,132506252411081),(1049,139104395993304),(1050,79170139054095),(1051,16980517017),(1052,91282385702865980080119822),(1053,102814874558598),(1054,316941969902793790644325449754),(1055,1292566082363932698),(1056,8855148803289835233310),(1057,716158662817759366),(1058,87421711769734),(1059,16174653597),(1060,1540294300586786838),(1061,8043712773423704948871),(1062,1139534415615631567),(1063,139103322177743),(1064,1013431426891784399),(1065,139103322103961),(1066,139103322218696),(1067,16980345005),(1068,12416549017),(1069,24764219454),(1070,123709286916303),(1071,1013429227197423769),(1072,123709823770777),(1073,235850747658262),(1074,4722888963653842223154),(1075,86441110967258649601458198),(1076,132506251927705),(1077,3449175),(1078,12550791341),(1079,12349415569),(1081,2547999),(1085,16979976365),(1086,1117015865104736310),(1087,2892119),(1088,3416445),(1089,98967926202540),(1090,103916399632559),(1091,113812004135051),(1092,12550799513),(1093,12081045550),(1094,842260551291748486),(1095,213310893555784),(1097,96217939001483),(1098,87421711753363),(1099,102815008759955),(1100,102816686686381),(1102,18136064257745605194104854),(1104,3416411),(1105,2842967),(1106,136355549806721),(1109,16980517037),(1112,123708951339206),(1114,2066283061724913590286),(1116,8486340030308973068315),(1118,1751932692720738310),(1119,120410348970131),(1120,1040445877024571527),(1121,1116994424628682904),(1123,8929070911221921120426),(1125,8043712770123626700938),(1126,792727552393306248),(1127,9298244482376448442537),(1129,76171477306276163790143656),(1130,2066283061724913590298),(1131,8486484158686758821927),(1132,9298010295746184970396),(1134,113812742193233),(1136,102816753819802),(1137,842270998531358858),(1138,1116996073896181912),(1139,103365838463119),(1140,113810125013127),(1142,113810124955694),(1143,6899915549015916511403),(1148,100615985488010),(1149,120407194837134),(1150,936862532081139847),(1151,13651153631026661179442),(1152,38690090808142421100380185),(1153,837765749099577482),(1154,911161652310523858267926855728),(1155,990912328639144095),(1156,136354476007629),(1157,139102985822269),(1158,1013423729169260689),(1160,139100838338653),(1161,990912328639144083),(1162,103915594293390),(1163,93469830922286),(1164,788221204657979531),(1165,837765749099683982),(1166,116008611299462),(1167,11585073225236054728730),(1168,96768432914478),(1169,1080977169931051089),(1171,123709756735695),(1172,96217938935951),(1173,113810125037703),(1174,139104597278907),(1176,121510599164104),(1177,114912791191690),(1178,136904298930380),(1179,1135044011469701289),(1181,123709890977992),(1183,1396146674501730335),(1184,66498742214450520209424524),(1185,1139544862251253964),(1186,1482928),(1187,716158662213771398),(1188,15101264077),(1189,136354543018136),(1191,87421577486478),(1192,10671513742),(1194,102815948423322),(1195,1507501),(1196,15101296841),(1199,6715263390866586460175),(1200,11437499272096421175318),(1203,3357681263619953197062),(1204,123709823754385),(1207,990912328639299788),(1208,1396146674501828639),(1210,986391685037965471),(1213,123709622419609),(1214,1135039612819579088),(1219,10588710352276196573206),(1221,16980050077),(1225,123708816728209),(1226,12550865053),(1231,95669055742095),(1232,972864940955304071),(1233,15975159621249294188566),(1235,37481017459623294560436276),(1236,8929066404872709161106),(1237,14020088512500852293692),(1238,100065759912075),(1239,8929210533253850742922),(1240,11811659833),(1242,102816283861146),(1244,8154442779661491069126),(1245,86441110967250403264249873),(1249,990912328639324365),(1253,1540153),(1254,16711622828),(1256,1040445877024710791),(1257,12322934001327489499150),(1258,792727003308638254),(1261,3357685767219580559378),(1266,1080965077316993168),(1267,16174768301),(1270,1540145),(1273,131957301805227),(1274,7708226811946787237148528652976173),(1277,1089992070801293514),(1278,132506252443860),(1279,119861331747017),(1283,65289816507438526236926088),(1284,16174743697),(1285,1121517817746890888),(1286,103916265373864),(1287,1094495670428213395),(1289,121510599188622),(1291,986402131404865678),(1292,6494033123002691993736),(1295,113810125045905),(1296,1089994819580321997),(1298,1121523865061097589),(1299,1540279456575709215),(1300,30830707804499984368852998),(1301,16980091048),(1302,767558189680284468151704805398),(1303,8929066404873044705419),(1305,103366509404305),(1306,1116994972370542650),(1309,113812742332555),(1315,139104932864208),(1317,1139544312226742453),(1318,16174710961),(1319,123709555335313),(1321,1121520016837714127),(1322,1139544862250991793),(1324,37783396502006285545832488),(1326,716152614832693382),(1327,114852675792881974466011165),(1328,37783396483989687744757812),(1329,1842004685268148230),(1330,123709890822301),(1331,102816485294234),(1333,932356186829086859),(1334,8486322025257252274310),(1336,936862535235526815),(1339,9150598491436939378840),(1340,1094478076094881962),(1341,123709823770769),(1342,11812544665),(1343,11342651537),(1344,12684951709),(1345,98967926145169),(1346,12617949337),(1347,12147990681),(1348,12349513885),(1349,990895282651816076),(1350,1040428282691272873),(1351,12685107368),(1352,103366643761299),(1353,66498447057536491931697290),(1356,15975159617400802197518),(1359,9298167905236373741599),(1360,120407194714251),(1361,13651113095329869160503),(1363,11437499272096421175334),(1364,132503702012077),(1365,17833574512392270791196678),(1366,133055739748498),(1367,1013429227130282184),(1368,1139531665762648237),(1371,1121520017039106255),(1373,121510666264714),(1374,1859699),(1377,111225898279992691517685777),(1379,1540294300586934294),(1380,7600896314770914394139),(1384,1117016416606290072),(1385,96217938993287),(1386,120407194804371),(1387,98967791927453),(1389,6936818041062713081990),(1391,102816753819818),(1392,101716571013289),(1393,76473487157030168680571050),(1395,842268248410013742),(1396,833262149740863630),(1397,129666223386726824151810070),(1398,102815948431406),(1400,1523775),(1403,1035929631335964806),(1404,69520060742900351029821599),(1410,103366643671179),(1411,101716906614955),(1412,1139547611231781052),(1413,53199082445646305766228104),(1414,12550865077),(1415,1139544862250991788),(1416,136354475475033),(1417,10603716663),(1418,12215107647),(1420,102815008669830),(1422,1892466),(1424,10201342041),(1425,15033630809),(1426,1139511872875520168),(1431,132506252288153),(1432,8892344068353730928655),(1433,91819892392071),(1434,16711647385),(1435,136901748301977),(1436,6863008536317665730587),(1438,123709756252314),(1439,87421443252359),(1440,27506124911574656590430214),(1441,120406858768467),(1442,9150431837357253959832),(1450,96216865103902),(1453,96217938968721),(1454,8265069165717538734161),(1461,103366442475689),(1462,136901815558313),(1463,12618090910408165810201),(1464,1841989291971141638),(1467,12618117945200270843926),(1468,73146727512274246242238635),(1471,8486430115490425069607),(1472,981870484633411611),(1475,16712081577),(1476,711654509138894875),(1482,87421510344839),(1483,1819518574713471015),(1485,126447528566823),(1487,1013431426757140633),(1488,12617900177),(1491,2892057),(1492,37782510950181812616658984),(1493,1837537373954220104),(1494,1842038771873669164),(1495,96217939001489),(1496,7637789812264853913735),(1498,123709554925713),(1499,123705595469969),(1500,544755279439176704206725947536),(1501,1035951624051876045),(1502,1013430326574809241),(1503,136905372737756),(1504,123709823328401),(1506,74960263838168427487682712),(1507,1121520017106231513),(1508,1013431426891849881),(1509,136901815533736),(1510,1121528813467566281),(1511,136904298856652),(1512,1121520017106133149),(1514,123709756670109),(1515,1013430876397731993),(1516,136904298954956),(1518,1139534415615631505),(1520,16643792985),(1522,12214067223),(1523,33853944749290886498156588),(1524,153521491862228804579623125014),(1527,85770296369245),(1528,113252852031503),(1530,5756032695184325312527),(1531,1049431081818857606),(1533,1932144297847808014),(1534,98967322075281),(1535,1837521980522823709),(1536,79167991570447),(1538,2039922),(1540,981884780364947479),(1541,12654745687981574897686),(1544,1094478076094881946),(1547,138553095626845),(1550,8322482288),(1551,8657961057),(1555,131951059410991),(1557,16980025497),(1559,7600896314764337471503),(1562,12550774929),(1565,711654513232846881),(1567,9150566947541339070491),(1569,79170139185167),(1570,6862837345655286128655),(1577,6125881977415719326687508350492710),(1581,8117553796212875042955),(1587,103915124400281),(1588,94569275564185),(1589,16174743568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f2438cb3f1119 0x11e425d487587de 0x204243bcbc110aa 0x21e610c82251612) (w 0xd4a446c4a70911 0x29ec4b483a712b2 0x6e42ce8b0e874f 0x226e49b80209123)) (q (w 0x2f2a44fc08507a9 0x229e4f38b87151e 0xbfa454c8ef15bd 0x2a8a361c3010d86) (w 0x3d451389610b72 0x1b54435869d0cba 0xe022dcc4150d32 0x10e44b7434d869a))) (q (q (w 0x1a6661382388703 0x19e622e84610cf1 0x1a761a38b070689 0x14562d685150a51) (w 0x22b62f584b70c15 0x1ae2446c1351119 0x22be1ad81cf839e 0x293a459c5850df1)) (q (w 0x141c1ff80870882 0x12b43a3408787fe 0x30243ac48b78f96 0x2aba3acc45308ae) (w 0x1cf223cc3ff08f2 0x1ce639c87410b46 0xffc23c8abb0a05 0x140e4bd8a4e88f3)))) (q (q (q (w 0x140a1ccc4790732 0x1e221ccc399072e 0x126223cc7a7027e 0x15f42bd83010b4a) (w 0x268c31d45038b4e 0x169613886d68afb 0x1b5e38182c90e35 0x1b3622b86cd12c1)) (q (w 0x2ac056804900cd 0x57c066866080cf 0x39c3b140ad800e 0x92c3b540cd8482) (w 0x262c470869c82bf 0xc8e0a383230606 0x1a72381c8590689 0x24c245dc345052e))) (q (q (w 0xe2e08e81210716 0x16da318c06d0c61 0x1d7a3d7c0f50f5e 0x15e422a48c58c6a) (w 0x194c5a184548af3 0x2f62464c6ab10d6 0x1e92468ca651326 0xd6c42448db882a)) (q (w 0x213c5298a469093 0x134c1908ab091bf 0x248c5ae87b28643 0x19262f786488f67) (w 0x22423b1c2410ec5 0xf941e24891864e 0x23ae12b834891c3 0x1f7e0c38b130fbd))))) (q (q (q (q (w 0x1194477c0ed08ad 0x23ce0ce8af091e3 0x23d604a894f1055 0x5247bc0290fed) (w 0x248e2f0890f8b56 0x2540cd49258ea6 0x56410182ba925f 0x23cc49788f915e2)) (q (w 0x15a15dc9250ebe 0x1fa441540578006 0xaec3cb48f984ae 0x61c4918b148577) (w 0xeac1ea42bb8576 0x216c2b043ab87ae 0x243e26f890e90b7 0x541e4c3c90f95))) (q (q (w 0x141c4ff8854802b 0x248e1fe884f0132 0x13ea492c1b915c5 0x16a43dd492f88c6) (w 0x24de0ae875e9263 0x281a49cc5a917c1 0x110c0f54037806e 0xc400441eb8a0a)) (q (w 0x15462a880088063 0xd0249ecad5167e 0x155a4a6c25f05be 0x17ac399455784b2) (w 0x202e19c880a8e67 0x129243ac5f110e9 0xe141a644a58bd6 0xe1612087cc869b)))) (q (q (q (w 0x1cc23e6c0070ff1 0x61c3a7433d867a 0xcee19d84bc8e63 0x15ba067c30b019d) (w 0x6e445444bd83e2 0x47e1c3811e8adf 0x1d723a7c22110f1 0x9341a445eb8bd6)) (q (w 0xffc04283d28ebb 0x17b62f687188ff3 0x33a1acc33906b1 0x179c45940cf8586) (w 0x1c662f887608587 0x662281c5030b01 0x5240cb4581933e 0x21e623186488ec3))) (q (q (w 0x20821b1c36307a9 0x10041c048a982ba 0x1f1a1c0c09913fa 0x24541a344018b5e) (w 0x22ac00a45af84a6 0x20bc13c80149167 0x6843a040159166 0x16ac00a890e84f3)) (q (w 0x30ec080872a802b 0x6ec41383488203 0x1cae16486a88b57 0x1d5c3c8813f0efd) (w 0x33606687268e83 0x1dfa417c28b0ca1 0x1d5c3c8876f019a 0x1ec40d3872e819b)))))) (q (q (q (q (q (w 0xae412547578ebe 0x126c556849c8573 0xb4454382b69167 0xc5e1478316921f) (w 0xffc3fc8aaf149d 0x70c0af47f989b6 0x103422a4915837a 0x254e0a98b3c929f)) (q (w 0x234626a840711a1 0x6ea1ccc3991219 0x243643d83f11856 0xb7c4bd803710a9) (w 0x134c26784d7036e 0x1c412886fe806f 0x133e00187f6836f 0x88411285c30bb1))) (q (q (w 0x27412d825313ca 0x2e2439e44d3836a 0x1bfe5c087810262 0x1c544adc1a10e8d) (w 0xd1c26988e492bb 0x134e00a81b90656 0xd612f803500cd 0x49a033c7b5031d)) (q (w 0x26ec38447b5870e 0x1ae407a86330ede 0x242c55149638db2 0x242e3698667123e) (w 0x23924b2c13f0f49 0x6524b5c015065a 0x200c284487390e6 0xa8c40645438a86)))) (q (q (q (w 0xc0c13e869c901b 0x28b422a496d8602 0x1b824b7c68b0caa 0x23543ad497388c6) (w 0xa426749778ee6 0xa604a824b14da 0xf1a267c3770869 0x113c15943c78d0a)) (q (w 0x143c35b8bad0e86 0x19742f286bd0a42 0xc64608444f8c76 0x1af618c8a788a43) (w 0x1bee37d881d0c6d 0xa520f9c1f317ed 0x2a8a14ac4150b72 0x2e5447d45b98b0a))) (q (q (w 0x4fc24549798292 0x294c282497f882a 0x1fda4c0c4d517a2 0x1b845754983804e) (w 0x2dbc3b249858d72 0x11524c4c7ab0e6a 0x7c47e498d8d22 0xc046837e91fb)) (q (w 0x263e4dc83ce86ff 0x1382040c0810ed5 0x2eb2235c4af08d6 0x11ac5d58a6113ea) (w 0x1b1416283e109c2 0x1b7c2dd85310dda 0x228c243446b8c1e 0x12be20a86ea890f))))) (q (q (q (q (w 0x1bba375cc430f2d 0xb3435a858b0a1a 0x23ca451c3930c02 0x279c16948f3802a) (w 0x22f2169c349128a 0x9040c9818f00d6 0x264623187328483 0x39c37982c9130d)) (q (w 0x225c37a88708de7 0x14144b489348deb 0x261e18e86be90e3 0x1b3a4c9c1531369) (w 0xc244e5499788f6 0x207437d86951333 0x18ec32682370472 0xb0437d82b29337))) (q (q (w 0x9341a383490612 0x1bee31d865d1336 0x266e597893b04e9 0x2efc2618bcd1275) (w 0xede1db8828933b 0xaca4cfc42906a5 0x11a447749a38592 0x1106220850891df)) (q (w 0xf0207fc1b501fd 0x1fda077c41701de 0x8202cc3d700b2 0xf062aa89f3036a) (w 0x59e0b481671355 0x1bda089c3130225 0x5412c8569168a 0x2a9c2e282ec82d3)))) (q (q (q (w 0x15a618f8346882f 0x1716384806f0edd 0x954129859b0375 0x15a618f856904b2) (w 0xd1c12a85570375 0x7fc4924557863e 0x7fe00a85690aae 0x87c2cf85c3103d)) (q (w 0x249410c83430372 0x2d1210fc31f002a 0x5440f82190b2a 0x1bcc3a34343863e) (w 0x1cbc3bb875f0f92 0x169c2eb45578b2a 0x4a400a87510aae 0x9fc0ff82ff04ce))) (q (q (w 0x87c1a18955063e 0xd1c3a788e48687 0x6e418f8015068a 0x25ec1c387e08aaf) (w 0x58c08681e310aa 0x1a7426b84c51522 0xc7c00a896d10ae 0x15a6190821f0372)) (q (w 0xd0c04e88c31551 0x47a1a1c0150ad2 0x55440a885501fa 0x1a742ab82ff03c6) (w 0xc8c42b8b0512da 0x6e418f83210686 0x268440a411f843e 0x176426c859908fe))))))) (q (q (q (q (q (q (w 0x8940ba815d05fe 0x2c144b6869d05c6 0xc8c42b8345068e 0x47c10f81b9063e) (w 0x1dec46a876482eb 0x1eda190c97710f2 0xd0e3b2871b0352 0x1c242df87f312e1)) (q (w 0x21ca23fc1a908c6 0x1c444b880f500da 0x13e223fc47f0ee6 0x1d6c3ff846307f6) (w 0x160c190834308fe 0xbfc45285d904ce 0xb8c1128129093e 0x30d442b869d0582))) (q (q (w 0xd141a389e712da 0x47c10f81b9063e 0x7fc00a87530ed6 0x2c3a08fc55702ea) (w 0x27408f831f0b2a 0x231c5bc86c282eb 0x7fc18f80150b3a 0x47c5878175023e)) (q (w 0x23920bac09d063e 0x1dda10fc3450ade 0x17bc27f4225802a 0x1ca423487aa8643) (w 0xd0e22b8459082a 0x14ac27d85c10f6d 0x6f429487e30d46 0xcec1aa862f0c56)))) (q (q (q (w 0xfee08087f10cd6 0xc7c00a8175043d 0xc7c08f870303fe 0x18d40978c44823f) (w 0x5d631a8bf50db2 0xd120ffc5f1183d 0x30142b88349088e 0x7fc3d8847b05c6)) (q (w 0x7fc3d8847b0a0a 0x134420284d4843f 0xc4c076889c880b 0x2efc2028747026a) (w 0x16a439787bb0386 0x9c44ce821f0f4a 0x1ddc2da8c05183a 0x1f140ff87b1002a))) (q (q (w 0x116c07684ae843f 0xb240ff87b11066 0xe02223c0150eee 0xe064918833098a) (w 0x7fc3d884470f4a 0xd6c40082b2888f 0x3b42d687bb0386 0x248c419879708b6)) (q (w 0x178416484470f8e 0x7fc3d880150eee 0x20cc42a8172888f 0x1f2c223872f165e) (w 0x1e1c10f87c90bce 0x5ce3e281ff0f62 0x1f2c2f388a70f91 0x5ce3e28173023e))))) (q (q (q (q (w 0x1784553809b0569 0x192c308865904e2 0x1eec41c81c30c8e 0x169c03887c70b52) (w 0xc9c0dd825f0e2a 0x1d741a48957068a 0x237c3cb80150eee 0x156426f8a4707b2)) (q (w 0x7fc3d885e90f96 0x26c26989cc8137 0x137c08f87870e5e 0x5cc2f487cb0ab2) (w 0x141401b89e48137 0x26c171847b10ee 0x15642f484df0f96 0x8b40ff87b102e6))) (q (q (w 0x26e1fe83b6806f 0x14a20b9c3fd07a5 0xa0c3e341ff86aa 0x291c5ee8870843f) (w 0xffc2208a7a8507 0x25440b28198876f 0xc2c13682ee888f 0xc2e24f890a84db)) (q (w 0x137a23fc26114f9 0xdc3b5834704b2 0x134622d8ac6895f 0x2c3c52a85530781) (w 0x542d485c30bb2 0x12bc04e80370ed6 0x2745b68891164a 0xf0601b876b095e)))) (q (q (q (w 0x1daa04bc06f012d 0xcac01b84af9106 0xf02193c3c1064e 0xc9c1a4432b9456) (w 0xcac1e0831f104e 0xf24193c0370ed6 0xec619383b08657 0xf0601b876b04b2)) (q (w 0xec444d85a90655 0xdc3b580150782 0x2732193c32b064e 0xcac1a483470436) (w 0xdc3b58259064e 0x56c44940378762 0x66c0ac8982864f 0x39404a882b091e))) (q (q (w 0xb6c14b897509b6 0x95c44283450376 0xa5e00a825504a6 0x1c6a0dbc3e5036d) (w 0x68439a87b70732 0xcae3a6819f0346 0x4021ccc5410f8d 0x11f21d8c18701f6)) (q (w 0xdc35c43c184ae 0x134e01b885a8793 0x1bda26ac3550685 0xb4e4f3825905a6) (w 0x1bba19bc3370f89 0x136601b84150b0a 0xdc25585470df1 0x4f41c9848a89bf)))))) (q (q (q (q (q (w 0x3be09c80ee8a83 0x15f22a3c9db0785 0xce42d282710462 0x1c45bf4339806e) (w 0x37c19c45538b9a 0x1a40cc819b0252 0xb6e16d8b0c8aaf 0x11bc39589110ca5)) (q (w 0x9f43e34569806e 0x15be2cb87c684fb 0x1f1a2bec5710b41 0x15c41424595902a) (w 0x13fe01b84fe850b 0x16fa27dc03709f5 0xdc2e04597806e 0x166e01b85ba8b33))) (q (q (w 0x1f1a2cec0370b79 0x15c4212441d883a 0x109e2b88426884b 0x1f1a210c4210f8d) (w 0xdc2af457f8afe 0x156e01b855a8abf 0x15722cfc0370ba5 0xdc27e455d806e)) (q (w 0x13e601b84f889fb 0x16ca2d0c0370ba1 0x15ec3e345a78ae2 0x158601b85608af7) (w 0x161a2d6c0370c69 0xdc3294587806e 0x16ee01b86948b67 0x1f9a2dec0370d2d)))) (q (q (q (w 0xdc41e45bf806e 0x170e01b86768b83 0x1aa22e8c0370c1d 0xdc31d45d3806e) (w 0x176601b86aa8baf 0x17922f0c0370d61 0xdc36845e5806e 0x17a601b86d88bcf)) (q (w 0x139a2f7c57113f5 0x283c3e344e7806e 0x183e01b86e08be3 0x1f1a308c571145d) (w 0xdc37240cb8196 0xa0614087c68c6b 0x182a31dc0371585 0xdc271460b806e))) (q (q (w 0x191e01b890089c7 0x8d2325c5711441 0xdc3634235806e 0x19de01b86ca8ca7) (w 0xe82277c03709dd 0xdc31b43a1806e 0x1a3e01b868e8c6f 0x1d0a34ac0370e2d)) (q (w 0xdc52f4697806e 0x1aae01b874a8d53 0xd62358c0370ec5 0xdc2f14359806e) (w 0x74e01b81d28bc7 0x81a35cc0370ff5 0x15c44d742078ae2 0x1b2e2b888108d8f))))) (q (q (q (q (w 0xb52368c571118d 0x144c3e342d5806e 0xe9e1d387c68a27 0x22ba2d2c0370b49) (w 0xdc49746d9806e 0x1b9601b88c88dc3 0x73a377c0370fbd 0xdc46241cf806e)) (q (w 0x1be62b889a88de7 0x21920f5c57103d5 0x140c3e34703806e 0x1c262b888b28a07) (w 0x1f1a388c03712c5 0xdc395471792da 0x33601b80cc8e57 0x1f1a290c5210f8d))) (q (q (w 0xdc45146bd8d7a 0x11ae01b846a8e87 0x1f1a37dc0370df5 0x15c44c24335866a) (w 0xdc2274571806e 0x1d2e01b8972889f 0x5d21fdc03707f5 0x292c3e34037806e)) (q (w 0x1d3e034862282eb 0x2b6a3a8c1b5119d 0x118c3d542818502 0x7b407f47538f42) (w 0x1d6e03488dc81ff 0x1d1a3aec2710b75 0x160c2e9429d853a 0x1dc0ca45138a26)))) (q (q (q (w 0x1d960d685ea8ec7 0x125624a84390bdd 0x25022f7c08f0ed5 0x2a4a1dac353076a) (w 0xd4422289ad013e 0x141c0cc8197076a 0x27e0a484c712b2 0xed6563886b0bb1)) (q (w 0xe1c01c80a31025 0x11ec171850902f6 0x52459e4039932e 0x5ee18e87168147) (w 0x1a523b9c5c90c15 0x1b433b477b8252 0x1d3409a87aa8cef 0x152e2a5859e8e9b))) (q (q (w 0x19ec1a585f90622 0x7741b8801706c2 0xd2e1f384f883bb 0xd8642c802f024d) (w 0x1bba1b8c4630bd9 0x9c43c045f98672 0x1e1a33dc5bb076a 0x160437c47c792c2)) (q (w 0x2b1a2c0c1590c22 0x15da243c415090e 0x14523efc50d172e 0x20640c947e78a56) (w 0xa6c05f82848fe3 0x179a05fc3010302 0xb24341429b8b0a 0x3b41da87ad0f56)))))))) (q (q (q (q (q (q (q (w 0x1fee07689608fe7 0x184220bc271082d 0x21fc190461182b2 0x2b1c1388c0a8fff) (w 0x92a400c45b0eee 0x200a408c08f03a2 0xd94294856503da 0x2434f81d113a2)) (q (w 0x18442d48abd11ea 0x2c4427c43658b62 0x16a43d887b30d92 0x174456986a3052e) (w 0x67412c82570c7e 0x6640ae8147002a 0x2c6214bc11f06ca 0xa5e14b824903a2))) (q (q (w 0x21ac3e684d50a29 0x176406f810903e2 0x29f40ce81970692 0x16a40e58a8d05f2) (w 0xd940dd808f002a 0xa5c18c88830632 0x543658344811f 0xa5c04788e7033b)) (q (w 0x7c620a8702811f 0x151a047c08f0ed5 0x1db214bc8e107ca 0x8440fe4365895a) (w 0x12b6128867683fb 0x105e1608309082d 0xea26ac31d068d 0x131c430454783c6)))) (q (q (q (w 0x184643183c88acb 0x23f442e85a70839 0x19de00a80c7021a 0xf44246839717ad) (w 0x214442f8504891b 0x7c08386771182 0x19de00a80c7021a 0x11ec24688510a09)) (q (w 0x7c01381070cee 0x123600a80c7021a 0x11d400d82e3024d 0xeac212843f020e) (w 0x31c0868027003e 0x6e41424425802a 0x11d637c88e30412 0x1f5a212c4251809))) (q (q (w 0x1ffc22a401d803a 0x37c3e487b108c6 0x23f41ec848d081a 0x109400a80c7021a) (w 0x1c540d487b08cef 0x123433b869f8ebe 0xd8443684748cef 0xb044b081030006)) (q (w 0x197422a887d024e 0x10741e485d70d22 0x19dc1fa8439087e 0x37c1dd82bb084a) (w 0x123400d8107081a 0x9c1eb849311fa 0x54063810d003e 0x70c1288630820f))))) (q (q (q (q (w 0x1f143bb87150f76 0x7c013884a8577 0x108c1a88015021a 0x1c92083c0c7020e) (w 0x285a1fac755034e 0xe5c21144258736 0x124c0cc435186a2 0x9c1eb83ab073e)) (q (w 0x9e083891d0122 0xd3c51d8b1d06d1 0xc06384270846 0x2a82063c107004e) (w 0x9c06381070116 0x31e0298298804f 0x1dac38686ef0ebd 0xa665d0876a820f))) (q (q (w 0x8d42eb85531531 0xda607689a2869f 0xb4a1cbc9450b55 0xb4e12c8347063e) (w 0x106a1d5c75111a5 0x184421580b90d12 0xfc03b835b0db2 0x45a03bc5ad0bd2)) (q (w 0x108e1d28115099e 0x259c1de80f708ad 0x13d41ee85e30912 0xef61e4869b0d22) (w 0x16ca1eec4c70a15 0x20fc0c7442788de 0x11d63e784548873 0xad449f803f105d)))) (q (q (q (w 0x202432e866b0b6e 0x128c25089a6891b 0x12861aa85c28927 0x25141a4899d1789) (w 0x1662267c259002a 0x23cc1e4450b8a5a 0x154e47985d68793 0x2fa2232c46509fd)) (q (w 0xc2417645ab91e6 0x9140d583408baf 0x23cc0e183688357 0x132c5cf8860848b) (w 0x19de1aa88b08c63 0x8da11cc8f30471 0x23cc11d423791e6 0x63e479818e8477))) (q (q (w 0x6420c9c8f30325 0x23cc0ca419191e6 0xac647982b0832b 0xad2159c8f30565) (w 0x23cc2d642b591e6 0x16ce47985b28b5b 0x19ca341c8f30d05 0x23cc2dd467391e6)) (q (w 0x16f647985bc8b77 0x17422dfc8f30b7d 0x23cc2e945d191e6 0x138647984e08ba7) (w 0x17822ecc8f30bb1 0x23cc2f245e191e6 0x17a647985e88bcb 0x183a273c8f309cd)))))) (q (q (q (q (q (w 0x23cc305460f91e6 0x138e47984e28c17 0x1bf2323c8f30c8d 0x23cc11a468991e6) (w 0x137647984dc846b 0xe82329c8f30ca5 0x23cc62943a191e6 0x17b647985ec8d93)) (q (w 0x17aa34bc8f30d2d 0x23cc38c45eb91e6 0x178e47985e28dfb 0x1c820e9c8f303a5) (w 0x23cc35c471991e6 0x1c8647987b88d73 0x2c2070c8f301c1 0x23cc34c40b191e6))) (q (q (w 0xb0e47982c28d33 0x22b236cc8f30db1 0x23cc372475191e6 0x73e47981ce8dcb) (w 0x1c0a379c8f30de5 0x23cc388470391e6 0x1d56479896e8e23 0x19a395c8f30e55)) (q (w 0x23cc269406791e6 0x1d0e479874289a7 0x1bea235c8f308d5 0x23cc2b846fb91e6) (w 0x113e479844e8ae3 0x137a01bc8f3006d 0x23cc26c44df91e6 0x1d2e479874a89b3)))) (q (q (q (w 0x15a2077c8f301dd 0x23cc1a7456991e6 0xdc64798370869f 0x1d92089c8f30225) (w 0x23cc308476591e6 0x1d76479875c8c23 0xed233dc8f30cf5 0x23cc43343b591e6)) (q (w 0x1d8e47987628f67 0x2002289c8f30a25 0x23cc3f947b991e6 0x1dce47987728f9b) (w 0xda23f8c8f30fe1 0x23cc03b436991e6 0xef647983bc80ef 0x10e2213c8f3084d))) (q (q (w 0x23cc246443991e6 0x7c647981f0891b 0x173c2a9865d0565 0x4023bcc7790ed6) (w 0x61c37f4101830e 0x123e00a848e8dff 0x1faa202c405177d 0x6d401a420b8416)) (q (w 0x6d60c386aa806b 0x74a248c0150921 0xba411b41d385ce 0x1c02b870885d3) (w 0x10062d884010736 0x29ac2938919142d 0xe6c001808d0bea 0x22c03e869e811b))))) (q (q (q (q (w 0x10fc53b4527884a 0x125c0bf85051302 0x1241cd8565098e 0x78a024c527084a) (w 0x10fe43088510986 0x1f429380490076 0x151a024c4250116 0x149e26388510986)) (q (w 0xf2215dcbe50575 0x1ebc3bb454797f6 0x1a415d82cb06aa 0x1034024842500fa) (w 0xe6c24e849b0876 0x2c74046876b0802 0x1d7c1cd80070e12 0x17d2024c4250116))) (q (q (w 0x124027839b0006 0x22e5f285e880fb 0x1c2c0d183ff0f05 0x1bbc19c806d0e7a) (w 0x5441e981610252 0x1ddc07a808d0ed6 0x1004024804f0736 0x1f658e807c809f)) (q (w 0x56c03e804f0ebd 0x56c3af404f8092 0x4a4045407d8092 0x1004024807d009e) (w 0x161c139866e8093 0x284c410404f8562 0x15cc4c6407d924e 0x3b439585bb0792)))) (q (q (q (w 0xe943e7408d8592 0x16cc01f801306da 0x69c40d866b08ca 0x115431985d10d46) (w 0x56e1e4869101da 0xbba0b0c6b10f55 0x167a021c2ed0086 0x10d210bc311042e)) (q (w 0x13fc1bb800d0946 0x20b408b811509f6 0x16ac01f865b0c3e 0x39c0d387070562) (w 0x3409e84228577 0x63c40d84fb09fe 0x187c319882d022e 0x1702006c0e7034e))) (q (q (w 0x9dc09e84a30ae6 0x185c32785f30bfe 0x2cc21b80d30c2a 0x45c08a8379001e) (w 0x1942059c28d034e 0x442518375009e 0x206c27d84ff027a 0x188431586af031e)) (q (w 0xacc14680b30c36 0x1b9c32d86690b32 0x69c07382bb001a 0xb24393400d88de) (w 0x2ccc004404f8f3a 0x2b1c27986b88167 0x92209ec18d0316 0x5412b88eb15ee))))))) (q (q (q (q (q (q (w 0xd6c1e383c8831b 0x66418488e684ef 0x1694138812905da 0x39c2d542bb83ea) (w 0xbbe13882cb8592 0x1caa19cc2630921 0x19642ec43c788de 0x1a544cc85ba87a7)) (q (w 0x197415a440184e2 0x95c17e805a884b 0x20344b5405b85a2 0x70c08242fd9316) (w 0xb242f641058d32 0xc7407d87ea886b 0x2a0412a834903ca 0x10962128552886f))) (q (q (w 0x10ee2fc8c2f0ddd 0xabe15785fd0aed 0x1b22232c82d09f1 0x24a43b544a391ae) (w 0xd7e1af869c8ae7 0x27e263809f0a09 0x1c522c3c1db0c71 0x99c2dd45a591c2)) (q (w 0x113c30385d88b83 0x13d4109859e889f 0x19c42ad855d0366 0x84e2c686dd14b2) (w 0xfac07085c90ab5 0xb1c162859b0426 0x1a5c44086c50dbe 0x38623185e10ba2)))) (q (q (q (w 0x251a109c9790aa1 0x2cfc422819701f2 0x7c52e810c89eb 0xca419284ec8aa3) (w 0x25340308c6889db 0x154408d455d89da 0x1d7c25083ec8237 0x46c08e84130142)) (q (w 0x432050c0150eee 0x541b081211086 0x13843cb410d92ae 0x43422d87d90142) (w 0x1f140be8185093e 0xd040dd826301ae 0x1574276894d12ae 0x28416c8bfc8143))) (q (q (w 0x15ba050c4ed129a 0x116c48482a9076a 0x255c1c581210376 0x1d7c3d280f51466) (w 0x50c0a680c90186 0x28406a8a8b02fa 0x13c4276894d0aba 0x65a050c0150eee)) (q (w 0x138424f817f0176 0x13c45918a090f8a 0x1d7c0a18a1f0f2e 0x30e050872f034e) (w 0x127c29d84e10f89 0x5fc1968a81067e 0x30c0cb80bb02fa 0x287c3cb86d90f76))))) (q (q (q (q (w 0x3b42788b230286 0x543bb81a70ebe 0x66205dc0a10e5e 0x30e00a81970aa2) (w 0x6ec27c8175182d 0x96c19f83d90ac6 0x32605280a703d2 0x1fc064801b0335)) (q (w 0x20b406181450012 0x84c3d283b50792 0x3b40d3875f0176 0x13c459180150eee) (w 0x422064c0a10e5e 0x21420980a70036 0x13e427083d90f2e 0x262c5048c170f8a))) (q (q (w 0x2c8c05d82130192 0x20b40d3875f09e2 0x54050872f0792 0xf641e88796810b) (w 0x305c3e284f909c2 0x13c4591898b1412 0x1a444788355105a 0xe7c00a87770792)) (q (w 0x2403f80630426 0x69c3af808500be 0x772053c0a10e5e 0x305c134851d09c2) (w 0x1e1c34b87c50f96 0x51c3e486bf05fa 0x16ec159817702f2 0x29c16080c3139a)))) (q (q (q (w 0x2c8c10987a5081e 0x69c3af80ed09e2 0x154c32e85e11102 0xf2434883db11e2) (w 0x28439780150eee 0x144a053c08500c2 0x16ec3e48267011a 0x1ddc07682c1139a)) (q (w 0x125c60b40bb802a 0x28243e284e1093e 0x1e5c1ce80bb1316 0x1840538143143e) (w 0x1034042805f00c6 0x1d7c1e4869107b6 0x2843978b23034e 0x17e00a877709e2))) (q (q (w 0x37c029894f18b5 0x23ec4bc87610012 0xfbc27c849f182e 0xca40dd847f0f8a) (w 0x20b43488345064a 0x1cbc44a898b0792 0x1c540d4875f0362 0x28942d0406180be)) (q (w 0xd14633830903da 0x118c27987c908fa 0x262c3e5806108b6 0x178444081b10e5e) (w 0x2ea2030c05f0e2a 0x88c2ef40638b1e 0x127c03187cb10f6 0xfbc298853309f2)))))) (q (q (q (q (q (w 0xca442385830f8a 0x118c2cb8697041a 0xb7c16c87c90376 0x1b7c03082c105c6) (w 0xf242e8872f105a 0x17e02f87150362 0x13e41a583eb0729 0x18d426e882d085e)) (q (w 0x23e43b583c90bc6 0x129c3e284e10f2e 0xc4c01e893d0f4a 0x6b439786750f96) (w 0x1d1c14e81af0e2a 0x5643c387d300be 0x6640cd81290096 0x6bc38a829d00f6))) (q (q (w 0x17c3a381ad0e5e 0xf241de846480c3 0x104c0cb87970252 0x2cfc030800901f2) (w 0x1e9425380150eee 0x1c540d6872f127a 0x17c3a3829d035e 0x14ac15382dc80c3)) (q (w 0xd143e284d30376 0x1404504824d04b6 0x118c3e482e308fa 0x1cbc030845b09ee) (w 0x1d1c0d781ad0e2a 0x129c305805f80be 0x1b0435440618f4a 0xe543e583e1042e)))) (q (q (q (w 0x4d4253803d0cea 0x24f43d286f50f0e 0xb3407b86fa807b 0x2d6c3cb80690ed6) (w 0x2bc07c84130336 0xe84215803d0012 0x1a6c333888d0d66 0x17441e485e10dda)) (q (w 0x1ddc02f806106e6 0x1e1c09a8b3f002a 0x1d1c49e87a50dea 0x1d1c25385b309ea) (w 0x17c49e87a509ea 0x2b540248008807b 0x1f144958837182e 0x16cc1f183ef0f2e))) (q (q (w 0xf438a805f0c1e 0x15ac1ec875080f7 0x6ec63382290e8e 0x11fc02f8945068e) (w 0x159a042c8370f96 0xf642a280fd03e6 0x12dc3548121024e 0xd143a382a50ea2)) (q (w 0x9740dd82d9150e 0x11fc01e805f010a 0x174437688370f96 0x28603d845b010b) (w 0x1eec2bb851b0569 0x30142d4858304e2 0x9342b0852b0b8e 0x11343e482e308fa))))) (q (q (q (q (w 0x543bb805f0e96 0x1f141f7807b08b6 0x1b1401e87150142 0x19742f086d30ba2) (w 0x2eb42ce40a18aa6 0x156c3b98bab0a92 0x1f2419b846d042a 0x10c43e287bb00be)) (q (w 0x1c0c2958a24814f 0x301412682710ac2 0x21d405382e308fa 0x24e404287c507de) (w 0x1a8c36286df08b6 0x17c05085d100f6 0xf438a80150eee 0x160401881ba80f7))) (q (q (w 0xb6c60283450442 0x225c00a82e308fa 0x1d1a018cbe10556 0x65c0a3815d00c2) (w 0xf8c07e807b0f0e 0xf438a892b0f2e 0x1e5c1f1860e80c3 0x18444b8009110e)) (q (w 0x17c03d87870062 0x5ea018c03d0e2a 0x1abc404866b0252 0x17c08f87cb094a) (w 0x3d43d286530e8e 0xc43af80150eee 0x118c60287c8807b 0x1e1a01ec03d00c3)))) (q (q (q (w 0x3d402f803d0d62 0xc43af80150eee 0x2cdc3a3403d8f4a 0x19c23181310f92) (w 0x17c08f8c170d1e 0x1d7c00a877701ea 0x1e9401e84150062 0xb044c5874680cf)) (q (w 0xab446a8c17094e 0x19c3c38271027e 0x17c3d2803d082a 0x1d7c00a877701ea) (w 0x17c2f4403d8062 0x1ddc018875f01ea 0x2742aa4067802a 0x36411583b90afa))) (q (q (w 0x6040c185dd0bb6 0x4bc3a3832d065e 0xc43af80670252 0xc3c2c3407b8f0e) (w 0x247c13682b50dc2 0x18ac33386590d46 0x1bc43fe862d0c5e 0x127c2668747025e)) (q (w 0x3d4087805f00f6 0x9c401e80310ebe 0x1ee00a87770f0e 0xad4370830d0b0d) (w 0x1964351891f042e 0x18bc31586671102 0x3d433588d50c5a 0x152c2ff408584e2))))))))) (q (q (q (q (q (q (q (q (w 0xb3c31c86630622 0x29e14985a08143 0x1184050c0a1051e 0x1b8427d81db08ba) (w 0x19643518961056a 0x18b4317862b1102 0x11742bc40af84e2 0x16ca05dc4110b16)) (q (w 0x1bb2061c05f08c2 0x76c21240c98ba2 0x43c06480c30142 0x9c403d87cb0176) (w 0xc43af80f50f0e 0x1802050c0150eee 0x19740d982b50022 0xb144d586af0622))) (q (q (w 0x32405086e1058e 0x4dc09d80af0b6e 0x1ec3e5810f010a 0x1d7c07a878704e2) (w 0x17c00a87770062 0x3d43c382710b76 0xc43af80150eee 0x1c541e0876a810b)) (q (w 0x298c12080750143 0x17c2308679111e 0x1d7c00a877701ea 0xdb43f640af8062) (w 0x1b3451380c389fe 0x235445a803f01ea 0x25c432d882d0d22 0x2bc3e440c984e2)))) (q (q (q (w 0x196c31980c908c6 0x17c4b888b511aa 0x3d43c382710176 0xc43af80150eee) (w 0x1ec3e580850966 0x17c057866a8193 0xc43af80150eee 0xf22057c4630f92)) (q (w 0x9c405d80af0c66 0x543bb80f50f0e 0x21425980310ebe 0x1e5a057c07b0f96) (w 0xd541df83d907aa 0x21ac351845709fe 0x1a402f862f0c56 0x289c06184568177))) (q (q (w 0x4ec1e48691105a 0x17c05780bb0cd6 0x1e1c018875f01ea 0x21425980150eee) (w 0x13fa057c07b0f96 0x2eac33c845706da 0x24e43dd40c38966 0x3d400b81c508ae)) (q (w 0xc43af80150eee 0xc44186860481ef 0x30c07b8a63123e 0x21ac35182b503b6) (w 0x18bc31586670cb2 0x32405785b70c5a 0x9c403d87cb010a 0x1ddc07a805f0f0e))))) (q (q (q (q (w 0x1ee018875f002a 0x1f2405f849f0dc1 0x17c59b831d02a6 0x21601e807b002a) (w 0xb3c148828f02dd 0x3d446a82b503b6 0x18bc32c862d0c4a 0x14fc0b740af8cd6)) (q (w 0x2bc139826b01a2 0x189408786190cca 0x543bb866b0c5a 0x1f12057c7c905c6) (w 0x30e1f383e918d6 0xb8c06180af0cf1 0x12dc3e484e308ba 0x2143a387331322))) (q (q (w 0x17c335862b0d46 0x1d7c00a877701ea 0x1ec08f87cb0062 0x24fc32c8626810b) (w 0x1c5402e81c502e2 0x21bc16786050f76 0xc640dd81d90b52 0x226418080d10612)) (q (w 0x543bb826704d6 0x1d1c3328619021e 0xad202ec7c9166e 0x18ac32a85b70022) (w 0xc5c05340af81ea 0x25c415a81db059e 0x1ac05040a781ea 0x19c4053406b80ea)))) (q (q (q (w 0x13f431780c30cb2 0x1bb403586a30b6e 0x4ac5b8805d015e 0x11843e48b370e8e) (w 0x1ddc02f845d08c6 0xc43af810f002a 0x4a403d811f0f96 0x180a02ec665010a)) (q (w 0x115c01f84190026 0x202434585b7144e 0x3d427d86af0d46 0x17417187c88143) (w 0x1ddc02f80a108c6 0x214018875f002a 0x1f242c2887880bb 0x1f2c02f82c105c6))) (q (q (w 0x16ca050c07b023e 0x16ca057c05f08c6 0xea42cf40c980be 0xc04068830902e2) (w 0x197c053826704d6 0x1ac2f986010c2a 0x18a432e88810b6e 0x13f435786a51012)) (q (w 0x32422e86790186 0x2cdc3a3812d0256 0x17405080af0f92 0x43c00a877700be) (w 0x47c3e580310ebe 0x176042812900f6 0x12dc3a3831d017d 0x214094805d093e)))))) (q (q (q (q (q (w 0x5403d811f0f96 0x82412a82f680bb 0x60c10e804d0376 0xc740a9827d0606) (w 0xb7c5b5404d9326 0x298c2f4406b95ae 0xd4c005836b1756 0x1e5c1cd83510012)) (q (w 0x1dac27784990936 0x35c06c80d500d6 0x1ddc07a805f0302 0x1e1c018875f002a) (w 0x127c25b8747009a 0x19aa035c03d00ba 0x116c53187f10176 0xcc1b581251756))) (q (q (w 0xd4400483530016 0x103420e80270736 0x17c424c849b0f2e 0x3d402f876b09de) (w 0x77c25b8747093e 0xca419281bb05be 0x1d7c00a877700d6 0x1d1c02687870062)) (q (w 0xf402e849f096e 0xce0e88bb0804f 0x17c01381290bd1 0x1d7c00a877701ea) (w 0x15ec15e40278062 0xf42ed80670252 0x9c3e5805d065a 0x4bc033404d893e)))) (q (q (q (w 0x47c3c3804d0e8e 0xc43af80270f96 0x1f241f987be804f 0xd6c3cb8c0507aa) (w 0x2c743dd404d86aa 0x1a435387e3009a 0x1a1c20d842f0852 0x16dc009803f0002)) (q (w 0x19ac05c805d08ae 0xf424186af1012 0x13ec351868b08aa 0x1ddc07a802700be) (w 0x184018875f002a 0x3cc15a400180ba 0x154c2d6865d00d2 0xc60008b20804f))) (q (q (w 0x2c743f480c70e11 0x1b643e287bb04b2 0x1c018805f0dfa 0x1cbc07680490f2e) (w 0xf600a87770002 0xd541ec8a710ebd 0x17c0e7860f004e 0x183a026c78704e2)) (q (w 0x95c3e2871507de 0x24da02ec05f04b2 0x73c372804d02b6 0x3b401e803100be) (w 0x543bb80010e5e 0x16a43dd86d90f2e 0x543bb80ed180a 0x13601880010e5e))))) (q (q (q (q (w 0x186307856d0d2d 0xbbc3af40678f8a 0x244c09481570f0e 0x19743e3406b8932) (w 0x160c34987cb125a 0xb242f383db0536 0x1ddc000872f01da 0xbbc5aa407b802a)) (q (w 0x21609487871236 0x1f2c3af8bef07f5 0x21408f815d02a6 0x1ac094800903a2) (w 0x13c403d840d0932 0x3b4164803d00be 0x1343e48b1d157a 0x1ddc000872f0062))) (q (q (w 0x1d54351403d802a 0xf424f84fb10f2 0xb24018805f163a 0x1cbc076804d0f92) (w 0xf600a87770002 0x1eec02e837100cd 0xb24018805f007a 0x4397804d0f92)) (q (w 0x170a018c0150eee 0xb24030403d82b6 0x1ddc02f8673183a 0x1e94000872f002a) (w 0xfbc3e282590f8a 0x1d1c1968ba10e2a 0x16cc30787cb094e 0xc43d2805f0ce6)))) (q (q (q (w 0xc40008b228063 0x2a044f6403189e2 0x14f43a3890705aa 0x1ab43b28c170a6e) (w 0xfbc3e28c1d013a 0xf5444f80690e2a 0xf6c1aa840d079e 0xf6424f875f11e2)) (q (w 0x16cc01e86910c9a 0x17c1e485530c1e 0xc43b5872f0eee 0x459180150b6a) (w 0x14040dd403d89e2 0x3b436c8930809b 0x543bb84f11646 0xf43cb80010e5e))) (q (q (w 0x25ac33987ca807b 0xf43e4846f00be 0x1763a380010e5e 0xdd41d285cb097d) (w 0x19a42cc84fb0866 0x18ac21c87e30d46 0xcec0c7881d0c5e 0x11bc16485bf0b56)) (q (w 0xf1c3e4406181ce 0x1cbc00a8777007a 0x174430d40678002 0x22f430a80d3022a) (w 0xc43b5805f00ea 0xf43e4846f0592 0x1cbc00a877701ce 0x108a035c1370002))))))) (q (q (q (q (q (q (w 0xacc19084fb001e 0x187432c86a3022e 0x11bc164862f0c56 0x163c2c6806a801f) (w 0x3c0c987cb00ce 0x1dac02e80610276 0x39c01e87c90062 0x1cbc00a87770ebe)) (q (w 0x602007c05f0002 0xaf426684c90182 0x184094800f065a 0x1f24018876b00be) (w 0x1743d28747007a 0x1cbc00a87770ebe 0x2c40a0400f8002 0xfc03a861f0c66))) (q (q (w 0xb2c15887070cb6 0x3c3c3899304ce 0x1dac02f875f01ce 0x543bb82c90062) (w 0x1cbc01e87c908de 0x1743d287470002 0x16142f88108801f 0x1b7c27d8669093e)) (q (w 0x25ac3e585d10d46 0x3c0a48979032e 0x1ddc02f805d0f4a 0xf43e4846f002a) (w 0x3e3a380010e5e 0x34c2dd80b70c6d 0x18c2e5861703ee 0x10cc0f084bf0bfe)))) (q (q (q (w 0x19a42cc8377074a 0x45408b832109f6 0xb2430d86a30dbe 0x17c24185d108de) (w 0xf43e480310ed6 0x543bb80010e5e 0x124a02ec00f0512 0x19a42cc83790eba)) (q (w 0x1b7c08b84a509f6 0x1e942e8861b0d46 0x1ddc164805f00ba 0xf43e4846f002a) (w 0x3c14480010e5e 0x14842c2864880bb 0xc8c0a387cb182e 0x17c3d2800d0ebe))) (q (q (w 0x11bc00a87770592 0x4397803d0f92 0x363c3800f0e8e 0x1e1c00685c11325) (w 0xf43e482c900ba 0x543bb80010e5e 0x543bb80ed0e8e 0xbc2006c0010e5e)) (q (w 0x1e1c184813303f2 0x199c301892d0ad2 0x160c24f8bff0f96 0x16cc2f585e106ea) (w 0x17c344872b0d2e 0x11bc16480310ed6 0x3ac006803d0f92 0x1cbc00a877701c6))))) (q (q (q (q (w 0xa342dd400f8002 0xc633886db0b26 0xde427f8ba7022d 0xb2434b803106ea) (w 0xf43e4800f08de 0x543bb80010e5e 0x12dc25a84b100be 0x1f24237872b001a)) (q (w 0x1ddc000872f007a 0x1f2423785b3002a 0x17c000872f007a 0xf421387c88063) (w 0x17602f80010e5e 0x4540b5816d123d 0x196c32b861f0cce 0xc7c2b4406192c2))) (q (q (w 0x12dc3e580610f0e 0x34007803100ba 0xf43e482c908de 0x543bb80010e5e) (w 0x9c415a400180be 0x3e436876a801b 0xc623480e902c1 0x1dd201ec0770f45)) (q (w 0x1763b7877109ce 0x11d2030c46b0d05 0xdb4009803f074a 0x17a42d685b30d22) (w 0x15c43d083c9039e 0x8cc3c84063876a 0x3b44358067876a 0x1e8202ec05d0bb2)))) (q (q (q (w 0xc243bd406b8fca 0x216390870a80f7 0x201a006c0f50019 0x18cc07786ff0e86) (w 0xf2434d84150d22 0x29e22d83b48143 0x16da057c52d01c1 0xd7422940b18fea)) (q (w 0x143435a867d0c02 0x136426f80ef0a82 0x2024348869b0b0a 0x21dc2a983c90f1e) (w 0x1dfc3c6870b0e4a 0x117c51440b7882a 0xed40ca836f0026 0x154c40487b30c22))) (q (q (w 0xf2434d848b0746 0xad205cc6b9082a 0xecc04c40bb85d6 0x2fe262838103d6) (w 0x2cf424a81511265 0x30626385070a0a 0x1daa04cc3350131 0x1bfc35c40c38486)) (q (w 0xfe41d78172818f 0x19f435040c987fa 0xf54034819481a3 0x1162069c35508a2) (w 0x3561ad8277090a 0x1154201845b07b9 0x62424c840d083a 0x23aa06bc4c70252)))))) (q (q (q (q (q (w 0x19640e989610582 0x29c5da40d98bb2 0x1c8406c87810e16 0x1cc438c87410ed6) (w 0x18cc0c380f50cd6 0x2c7400a87770792 0x3660ed8642814f 0x13bc3868265009d)) (q (w 0x76c2fb8641038e 0xfc09b800d0022 0x17642d685e90cb2 0x3d40c382710b76) (w 0x1c9451a808c8023 0x16b4037870b04ca 0x443bf878d01ea 0x24ea008c0a70a2e))) (q (q (w 0x1dda053c5050976 0x2cf2008c0150022 0x17a40da80e18252 0x16a40088b1c81c7) (w 0x39e00087b08023 0x36415a40118022 0x3661388961026e 0x116c009808d0e4a)) (q (w 0x1a4431884cb0686 0xfc2ec86590792 0x18a009cc3f0dfe 0xfe2f4806b08c6) (w 0xcf41a18355102d 0x30fc01f80130c62 0x18cc34880690dfe 0x145c1e485ad0bd2)))) (q (q (q (w 0x183a009c0f50022 0x110201fc5ad0eb6 0xda4392886110a2 0x240c13881bd0f1a) (w 0x196403487b1004e 0x18e02485d90b5a 0x9c408184a1007d 0x18c2788049004e)) (q (w 0x9e07a80130022 0x1c5201fc45b124d 0x1ec401f84a1102e 0x442d6806900da) (w 0x9c3b580f50026 0x2c7411285a90002 0x192c5de80da8003 0x107c3ce401192c2))) (q (q (w 0xff4434802a8027 0xfe23386c0804f 0x402fc05f0f61 0x196407a801080c7) (w 0x18c00a87770bb2 0x10543a940118f0e 0x3d41aa84a10c22 0xd241a686e280d7)) (q (w 0x25840de82c10a52 0x3a655e80f5001a 0x3a43c081030769 0x176432c80f500d6) (w 0x1842035c0150eee 0x1ddc07a835511b6 0x116c26540eb802a 0x1e0405c83b50dfe))))) (q (q (q (q (w 0x1ac07580e90f1a 0x145c2ec86590022 0x1dac00a877701ea 0x249c49d8ab68023) (w 0x462d4801080d7 0x95c129890f0375 0x16a05cc34904aa 0x16e05c82e30762)) (q (w 0x1cba074c14d1679 0x1d1c4ae819f04ca 0x44019800901d2 0xce00080630092) (w 0x1464387863112b5 0x83c0fd40e9830e 0x25fc02081db051e 0x6544b0891f05e6))) (q (q (w 0x202432e860d1142 0x1ee456386930d1a 0x1ddc13880f508b6 0xa541954041827e) (w 0x10428284cb093e 0x10611680150eee 0x68439286310e79 0x3a2075c70b034a)) (q (w 0x21c07580330082 0x4600080630022 0xce387898104f1 0x8da008c5a90021) (w 0x1062a9864d1556 0x93411785d70681 0x1434149857681d7 0x298c35b80eb0082)))) (q (q (q (w 0xb0400681c1037e 0x4dc32c86d50c1a 0x17642a985bb0316 0x145c0c382710876) (w 0x400a877701ea 0xe8c3e740418022 0x13841ab835d144e 0x1141e486910b86)) (q (w 0x1142d48102808b 0x10ec1e4868513a6 0x1dfc3c48c2f0f06 0x1ddc07a81870082) (w 0x2e2022c011002a 0x61c13885bb0582 0x2e600a877701ea 0x24343c7858500c1))) (q (q (w 0x1e0c3c6810307ea 0x61c05c877f0f12 0x4400a80010eee 0x1dac02d80450ed6) (w 0x1160008187008a 0x116c02dc08d0e49 0x543bb80a704ca 0x68459e873c80c3)) (q (w 0x10402280610e16 0x3d40c3843b0252 0x4400a80010eee 0x117c14b80b68173) (w 0x1e041da8b770272 0xf2434286910172 0x1ddc07a85170876 0x1e243bf8045002a)))))))) (q (q (q (q (q (q (w 0x1e340c38011185e 0x2f1c43840418082 0x16a402040b7814e 0xf14540873e8083) (w 0x73c22d850907b2 0xd241a2801704aa 0x4ec160800d01b2 0x1a1432c818b025e)) (q (w 0xf242ec84010b76 0x1ddc138876b01ea 0x25642054017802a 0x145c00b40b98a0e) (w 0x10402280110002 0x1c941fb873c8023 0x1e3200bc1a50342 0x31a030c061016e))) (q (q (w 0x116c2828bb5093e 0xb04030867b0f02 0x4400b870b11d6 0x3d402280410ed6) (w 0x4600080150eee 0x7dc30086b70fbd 0x10c176813714c6 0x176436a82710d2a)) (q (w 0x1060e085530c1a 0x1042fc818b05d1 0x154c306864d01d6 0x9c407a85bb0582) (w 0x1ddc2ec8659001a 0x9640d54041802a 0x340de80410ed6 0x16ec32c860d0582)))) (q (q (q (w 0x9c407a85d90aa6 0x428b80150eee 0x10245ea40438022 0x6940cf870b0e7a) (w 0x282022c99b0e4a 0x1dfc532878f06ba 0x20a441885051066 0xed4308845b06de)) (q (w 0x543bb80f50a2e 0x18c0228781082a 0x600080430022 0x29450c81770fa9) (w 0x458e4011805e 0x25943d987968003 0xbe1e4863301ea 0x10e37f87b30ae9))) (q (q (w 0x1ddc02081c30019 0x3d4200400d802a 0x70c05d83588083 0x18607a818b008b) (w 0x6f431b89b10565 0x1964123824903ea 0xc421a40638bb2 0x11e43f78c3f0e52)) (q (w 0xbb2018c5e90d62 0x6f412581f50a7e 0x9c44b082b50582 0x154c30685d90cb2) (w 0x142a050c5ad00d2 0x1e543ce804f0026 0x10240e6404f8f32 0x116c053870a8177))))) (q (q (q (q (w 0x1e243bf86d9012e 0x1ddc07a80e70f0a 0x400a83c90d0a 0x1e04424877e812f) (w 0x284c5dc40c78f0a 0x132c54483251296 0x35c45c40d98c62 0x13c22d86d90f66)) (q (w 0x61c13280a7016e 0x18cc3bb80f501ce 0x174436f83c90d22 0x1d12053c001002a) (w 0x4a40978061167a 0x61c053870d0dde 0x25c3bb80f501ce 0x400a85530cba))) (q (q (w 0x5e00b870a80c3 0x1d8c2f18b410b45 0x4fc077836b093e 0x146402780e50172) (w 0x18cc07a81871296 0x1b7c1e4869b0d22 0x6dc38540a78ba2 0x1d1206bc7850efe)) (q (w 0x4a454940eb8342 0x82a077c4450bd2 0x3842f440f38b5e 0x54073877701ea) (w 0x4a4034807c81c3 0x39c07a85e90b5a 0x2b2203ec0150eee 0x17a4050802500ee)))) (q (q (q (w 0x18cc241818701ea 0x3843c380010792 0x3cc0c6402580fa 0xe1403485c504ae) (w 0x38403e80250e76 0x41e486330f0e 0x10dc0324025802a 0xec42e80fb088a)) (q (w 0x2eec293897b0a0e 0x1de0c38087124e 0x2e8412b8417074d 0x1f6306865d11d6) (w 0x103403e89c30171 0x1414283845b144e 0x1f61e486910aa6 0x99405b82570921))) (q (q (w 0x1f426384c512ba 0x943bb8077012e 0x96000801501ce 0x29ec4a580ef0901) (w 0x260426580f512b2 0x39c3bb84c70aca 0xeda03bc049002a 0x39c2d6803700d2)) (q (w 0x1dac03b801517ca 0x9143924037804a 0x1a43e488b9008a 0xffc40b8bd501a6) (w 0x170c5138355057e 0x3d422d897b126a 0xdc3bb89271776 0xf243488633030e)))))) (q (q (q (q (q (w 0x5407385530cba 0xde012876b0002 0x1dac07380f501c5 0x543bb8037004a) (w 0x25c006806080ef 0x943b5803700ee 0x25f2006c5530cba 0xe042838ad10712)) (q (w 0xff44cd8927133a 0xde073800d004b 0x25644fe80c1043d 0xdc073800d098e) (w 0x1de12c849080c3 0x1c3416b8b390321 0xce403b876b036a 0x266c0c3899d0702))) (q (q (w 0xdc1e48633001a 0xde03080e7002a 0xec4ce83810671 0x344cd8061006e) (w 0x1e32006c0e7030e 0x1e143c48725086a 0x1861ff802a806f 0x1fdc02c800314d9)) (q (w 0x1b5c1594059802a 0x1643b5806d0b9a 0x3a409f86ef00d2 0xd5401b803100c2) (w 0x116c2a985c30cba 0x260431884cb05ae 0x3407380150eee 0x5404540598002)))) (q (q (q (w 0x3d42f440618dfe 0x164006806080ef 0x25ec0cf872880c3 0xe3c1d684890e72) (w 0x127c2e1835507a2 0xffc5278a7b08b6 0x1bfc3778069030e 0x1a6c3bb80f5001a)) (q (w 0x257407380150792 0xda02cc05900c2 0x2ed4391845b0062 0x340c38bb711a2) (w 0x407380150eee 0x18600a8be48063 0x63c0e980850e81 0x340c3803100c2))) (q (q (w 0xc61e4863300b2 0x13c22d86d90f75 0x1645db88d1176a 0x3d400085d10dbe) (w 0x18607380150eee 0x1e2400b80d70ed5 0x1143f7407d8002 0x61c3b581070e1a)) (q (w 0x3012022c5530cba 0x1464053813f0082 0x18403e804507ee 0x61c3bb803101ea) (w 0x400680e7002a 0x1bfc03b403180b2 0x543bb800d0062 0xacc10d82428083))))) (q (q (q (q (w 0x2e8412b82c111b2 0xbc617404591d6 0x19740c380450ed6 0x3d437780690aa6) (w 0xbe00a87770dfe 0x7bc57488cd1615 0x95c43d829f05ca 0x10c3b588eb1742)) (q (w 0x164017828310ee 0x1bbc03483c90c66 0x3401886ff01ea 0x39c00a80410eee) (w 0xbe018804112ba 0x135c25e829f05c9 0x98c31e8349068e 0x101443480150812))) (q (q (w 0x10620280268063 0x3342d681d30ba9 0x3543a04043830e 0x1160c3818b0fde) (w 0x1dac12c8063002d 0x1bbc03480178e1a 0x1a440218519008a 0xb5c01880410792)) (q (w 0x40c3877710d2 0xbc00680e7002a 0xbc05d80e68063 0x11041e680228083) (w 0xff44148507131e 0x1bfc00a87108047 0x3401780230062 0x106020800101ce)))) (q (q (w 0xd1c0f782271419 0x98c05580a90692 0x1bbc03480170812 0x8c020877701ea) (w 0x39c00a8001030e 0x3401886ff005e 0x23d4059891a8003 0x65a006c82b012a)) (w 0xb0406f834500f6 0x5e1388aa7056a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523743),(6,932347389192429706),(7,12550774830),(8,53198529038824893100179591),(9,1117005967486820430),(10,183),(11,11437697461266552381478),(14,1135043460572610649),(16,8486322025807343861928),(17,1085493969134764239),(18,132506252435663),(19,9150670551779823444125),(20,69521278340602505079373983),(21,9150598490336823730328),(25,616562149685185440221948551199),(26,7822356348136871657617),(27,614090803521065521106322407479),(28,9187491980130221498512),(29,711654513233231905),(30,569518308734706939948716777494),(31,36574138604956336763011116),(36,14698537099),(38,136901278662801),(39,931005871798895170287752036407),(43,126457729998987),(45,56220658967277447064010807),(46,69521278336098901424799769),(47,1835041),(50,66498447197157976588845200),(51,103371644061222677013790742),(53,1121520016971915464),(64,79724190687278),(67,123708951093393),(68,102816082550923),(69,100057705865242),(70,544998782736457753),(71,8523238029752802369582),(76,1139534415481397362),(77,132506252337328),(78,16980582641),(79,8302021221553922089112),(81,123709756268701),(86,986401580642582675),(87,37783396483986388672765985),(88,2066283055127843823630),(90,11879653422),(91,136904298946705),(93,16175079569),(94,103915929821352),(95,139103322202227),(97,792727002435403815),(99,846820508149536209131448778774),(100,76171477306276167078764686),(101,9003029042994028437618),(103,126034796605192810220724249),(104,544998233719119948),(107,569514684613822455748688797743),(108,614086269200669231857888526478),(109,136349642858551),(114,74962256266685568695599248),(115,224),(117,8486204891525571403793),(120,225330477507074489898825342982),(127,128105588318377),(128,1008892088638775327),(130,747788327763697386282146979854),(133,13577366650333038239821),(136,15200662114420969373776),(137,4612231017210392829981),(143,2072763),(145,83565098557469),(158,103367400765086941483098127),(175,93469629595694),(177,981871590655615111),(179,114852565094406978030247963),(180,9298276038363923734680),(189,102814874550386),(198,1035924131294593158),(202,1288046537603203086),(206,103366643761267),(228,792726452680319022),(231,5906153494),(234,119857236664347),(241,123709018439833),(248,63779392675890),(254,1342132616232787978),(255,1044962122310926407),(258,837765199746654367),(259,986383987449880691),(267,114859537981668596111482906),(274,54),(282,26391433527334),(283,1360113478899417102),(284,1360113478899384334),(285,1360112928808026126),(290,11437526317883374034969),(306,123709756219537),(314,132506252443801),(317,6899879516919020281999),(318,102816485367922),(319,16980385949),(320,6936818041062712983666),(321,139104932864145),(322,819754100241612915),(323,8486213928416270622745),(332,12617654318),(341,12550660253),(343,503669413082284390307216468482192503595052),(345,1396146674501730326),(346,1396146124410372118),(347,1008893188419747873),(348,932341341542989970),(349,94907133970377143730266167),(353,563016481593196636),(360,1008893188151312417),(361,16174768303),(362,91282385720947998554710030),(363,83566574952471),(365,16711639221),(374,1414163272303001642),(389,1032518461565267796311451033626),(394,97318457401482),(403,120408268595339),(408,14757935755252007075892),(409,16711590045),(410,1139534414810308722),(411,136355549855849),(412,76171477306251973191991441),(417,103372308143979643743551510),(423,69520835506133846121111594),(428,463901001343385614),(431,837768498415755423),(433,936862535436583047),(434,12765709912188456771610),(436,1396182408629633049),(445,127243279833567804797796360),(447,8486434621845811880075),(449,102815746990234),(454,120409141239967),(458,3099404326940615180298),(459,102266393977004),(460,842266599142613106),(467,1013430877135446130),(469,76171477306276164394156204),(474,63228026224662),(475,123708950847630),(481,1504246261309063182),(484,428),(485,16711540905),(489,311),(504,11745435801),(513,123709286916241),(514,136905372737693),(526,120410819158130),(528,120410684416114),(542,120409073991837),(543,123709756661913),(547,8043618173089699971210),(548,995394484165582994),(551,36574212369422328099340326),(553,1540294300586934342),(575,16174620825),(579,4243165518152599814166),(580,1558296054712582170),(581,1558295504352788506),(582,8782565626241584057686447997763590),(583,87421376118918),(584,9298276008123595718808),(586,990912329109028979),(593,6125881981042939786662924838977583),(596,932332544308953226),(598,4169428061659701960721),(599,98967926177838),(604,12617949363),(613,123709555335325),(615,8892344073853169164440),(616,1540350377290588182),(618,12550799517),(621,1135030815786868892),(626,12323460989004412477454),(628,856730677555827116400691798094),(629,1504258905759932430),(631,355810211233259542),(640,16711491729),(641,68312389427989571186147442),(650,127558852591782),(652,8043492068451037167649),(655,13208413754460270772294),(656,102816485163122),(657,13208337187767436369967),(658,13208332681419029930031),(659,68010231800605599151030305),(668,1135039612752502985),(673,1117024664621424808),(675,100057705865230),(678,4132561606655254822952),(679,11585118278274758623261),(681,432),(683,5866582561836069412879),(687,1657386792527724592),(688,1657386792259289136),(697,87420973473838),(698,7600761203478323535903),(703,14161436786),(708,127005338452137),(712,708176662587380121594640662619),(714,842271545871089778),(718,1693419988130267192),(719,1711436585126035516),(720,1711436585662906428),(722,12323073621712030973966),(723,136354878374003),(726,17594266599438),(731,1288059732145463310),(732,111830250545370408986042423),(733,30790016974870),(734,66524144877593),(736,98410049232918),(742,8486322008206566809616),(743,8855473083357954695207),(744,413),(745,66528238829624),(748,420),(752,416),(754,424),(756,17594266632214),(759,87420772081710),(765,932341891634348167),(772,3481969),(774,3547451),(776,5503500310),(777,8080516174183870578843),(785,96768164479022),(792,123708950945945),(793,3514655),(794,3394610777814538248221),(797,13577312602188029493265),(799,102815008776326),(802,164380478373928),(803,544992733207773209),(806,3547439),(814,3547447),(816,986403780940742794),(822,3285347),(827,123708951339079),(831,3481903),(832,15100256345),(833,563016481593032760),(834,3514703),(840,3514711),(843,66527433523256),(844,11142914363599129722894),(845,3514715),(846,12617941163),(852,14020088505352482938909),(860,63228093358106),(861,3449191),(862,102816485294194),(864,4132561611054912176172),(865,846779546229653676),(867,8080601730480216293491),(869,6936818046562150465651),(871,123709555024025),(872,6936818044912748806259),(874,3449203),(884,12765561280206010277917),(885,113259361722383),(887,247715023680618510),(889,86863566258190),(891,1135039612819210412),(892,6899902032168378056819),(896,109412078436487),(902,927828394320977935),(907,103366643630194),(913,100066162573335),(934,9150566931048664883227),(935,96768163692559),(937,1117015867520663641),(939,123155906756641),(940,103371201177208933120147526),(948,3099408830539973672970),(950,1558308699163549722),(956,72544035498902454085812246),(965,139103322177681),(973,15436726343),(975,932356184211570823),(980,16174686254),(983,3025581310300999901198),(985,10551893420373029634070),(986,7969934802677914607764),(990,87421241925678),(998,76171477202630144535486489),(1005,69521278340611848713355398),(1006,11142342353119804121105),(1008,68010047157495888950247560),(1011,127006881923177),(1019,981898531508961418),(1020,76170628652453336196546705),(1021,11437499272096421175321),(1026,119311240405195),(1027,1558308699096301594),(1028,3547423),(1029,11142297321521979711530),(1031,1035941725427040427),(1032,1040427732599824519),(1040,123709823869082),(1041,123709018415257),(1042,842267148361449518),(1044,132506252411087),(1045,113811198828698),(1049,139104395993304),(1050,79170139054095),(1051,16980517017),(1053,102814874558598),(1056,8855148803289835233310),(1062,1139534415615631567),(1063,139103322177743),(1065,139103322103961),(1068,12416549017),(1070,123709286916303),(1072,123709823770777),(1076,132506251927705),(1083,139103321661585),(1086,1117015865104736310),(1088,3416445),(1091,113812004135051),(1092,12550799513),(1093,12081045550),(1099,102815008759955),(1108,1013430877135790239),(1109,16980517037),(1115,138548934844507),(1117,12617932971),(1119,120410348970131),(1125,8043712770123626700938),(1129,76171477306276163790143656),(1131,8486484158686758821927),(1135,139104932864207),(1136,12322933991431280402446),(1137,842270998531358858),(1140,113810125013127),(1141,12349464721),(1142,113810124955694),(1143,1540297597712261145),(1147,8043712753078981705863),(1151,13651153631026661179442),(1153,837765749099577482),(1154,911161652310523858267926855728),(1158,16979976345),(1159,1008905832937685025),(1162,765690008891220007),(1163,93469830922286),(1168,96768432914478),(1169,139104395993295),(1171,123709756735695),(1178,136904298930380),(1181,123709890977992),(1183,1396146674501730335),(1185,1139544862251253964),(1186,1482928),(1188,15101264077),(1189,136354543018136),(1190,103365435662481),(1193,123709756498077),(1194,102815948423322),(1199,6715263390866586460175),(1204,123709823754385),(1213,123709622419609),(1217,8043712744282888683655),(1219,132503701790865),(1220,846825948315508283489259511896),(1225,120409074057373),(1226,12550865053),(1227,136904298537113),(1229,132506252435609),(1230,136905372737755),(1231,13691846741),(1238,100065759912075),(1242,102816283861146),(1258,792727003308638254),(1266,1080965077316993168),(1267,16174768301),(1285,1121517817746890888),(1306,1116994972370542650),(1315,139104932864208),(1318,16174710961),(1324,37783396502006285545832488),(1328,37783396483989687744757812),(1331,102816485294234),(1342,11812544665),(1343,11342651537),(1345,98967926145169),(1346,12617949337),(1348,12349513885),(1351,12685107368),(1352,103366643761299),(1359,9298167905236373741599),(1374,1859699),(1379,1540294300586934294),(1384,1117016416606290072),(1385,96217938993287),(1386,120407194804371),(1387,98967791927453),(1391,102816753819818),(1392,101716571013289),(1395,842268248410013742),(1398,102815948431406),(1404,69520060742900351029821599),(1413,53199082445646305766228104),(1422,1892466),(1432,8892344068353730928655),(1434,16711647385),(1435,136901748301977),(1453,96217938968721),(1467,12618117945200270843926),(1475,16712081577),(1485,126447528566823),(1495,96217939001489),(1499,123705595469969),(1501,1035951624051876045),(1502,1013430326574809241),(1503,136905372737756),(1508,1013431426891849881),(1511,136904298856652),(1523,33853944749290886498156588),(1528,113252852031503),(1536,79167991570447),(1538,2039922),(1562,12550774929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb52017c45f007d 0x32018c069020a 0x36415802900aa 0x812014c0010ebd) (w 0x7c201fc35f0372 0xd22020c2710b0a 0x10e00a825915f2 0x10c4a280bd068d)) (q (w 0x9641cb404384b2 0x1ca416487fa808b 0x70c11c40558f56 0x1c143a2807104a2) (w 0x23202cc73f0e92 0x2fc04c406188d2 0x19745cd801680c7 0x116c42740778aa6))) (q (q (w 0x1dac4298077006e 0x540148063001a 0x214c19a802a806f 0x35a01bc063006e) (w 0x1dc3c3407b80ee 0x1934375869880fb 0x1dac5cd80858aa6 0x1cba04ac877121a)) (q (w 0x25e1ad87c911de 0x1eea04cc0350375 0xdc04a804f012e 0xf242e886910dbe) (w 0xc2c35c403781ce 0x11ec01c8504812b 0x1c9407680c68073 0x5c48a87ba8143)))) (q (q (q (w 0x154c30682bb0cba 0x1a43e2807b0ed6 0xe4050879709ca 0x301405f86910506) (w 0xa452383d911be 0xdc03dc3c90d0a 0x116c284403781ce 0xb242b0869707b2)) (q (w 0x2862e886c50a5a 0x1cba053cbc910c1 0x2863e487c50142 0x29c248824d0f76) (w 0x28e01480a3124e 0xc40cc8057088d 0x154c32686310ff2 0xc600a800d0ed6))) (q (q (w 0x1f1419b824f089d 0x1eec0e180a10f92 0x343b5807d0062 0x3600a80a30052) (w 0xc61938ad30011 0xc43b581c30109 0x1d7c13287bb15aa 0x1daa018c001001a)) (q (w 0x25c027405784ae 0x1b7c03ec3c90d22 0x1eec018800d0ba2 0x59402580a48063) (w 0x2edc12b80f90232 0x2d6c4758baf0106 0x1f2c2dc87a48097 0x147a042c7870f92))))) (q (q (q (q (w 0xf941ad811101a2 0xcdc38a87970216 0x1b143e487c50f96 0x176435d85d10096) (w 0x1e5a000c0010ebe 0x43b583370a46 0x176436a86bb010a 0x63dd800d0062)) (q (w 0xc64a4840b0a11 0x1b7c006800100f9 0xdc07387bb0ba2 0x249c23b806a8003) (w 0x12e00a809e801b 0x141c23888050929 0x1a4481406b8a0a 0x130c5e783d909d6))) (q (q (w 0x6f4193879700d6 0x1a1403b80170ed6 0x1e1c2a9865d0792 0x30143dd8029001a) (w 0xf2c1998ad680d7 0x1d1c2a787a480fb 0x1dac03e80978f96 0x154c306807704e2)) (q (w 0x301403587870052 0x39c01b800100d7 0x1f24122872e8003 0x154c32e8837006f) (w 0x1eec45580450ed6 0x9401140458002 0x37c06d82b28047 0xb5403482310336)))) (q (q (q (w 0x124419c824d069e 0x266c267804b0ed6 0x8c2a9865d0c9a 0x2f9a012c0150052) (w 0x1ba435482170722 0x1d1c3d281350c6a 0x148c29787870f96 0x10c3cb876b0f92)) (q (w 0x9d423f8869093e 0x18341e4869b0ab2 0x1aec2e886ed0aa6 0x9401480230bb2) (w 0x154c32e8036804b 0x10c07f8168806f 0xa401280370ed6 0x11400080e70f76))) (q (q (w 0x16842078330804b 0xc4c37482690cda 0x1d1c3d280970a1e 0x1eec03b85250f96) (w 0x1bb435d87970f0e 0x176434d876b0c1a 0xf2402185530ba2 0x8c4ce8b87093e)) (q (w 0x16d40148405177e 0x40128023813a 0x16c3c6400181ce 0x16f438f4025946a) (w 0x15404a874d026a 0x178432e802504e2 0xaec01f40258aa6 0xfe049876a806f)))))) (q (q (q (q (q (w 0x1daa021c22d0411 0x20c3b540458406 0x16e11f876a80ab 0x1daa03bc1cb0ed5) (w 0x94c3b5407d847a 0x24e11689e48107 0x1daa04ac8cb0ed5 0x2b843b5409d95a6)) (q (w 0x28613d876a813f 0x238a051c6130ed5 0x2ebc3b540a5845a 0x2ae116880e8153) (w 0x1daa059c22d040d 0x8b436140b987e2 0x86010876a817b 0xc52056c22d0159))) (q (q (w 0xae43b540c1845a 0x3361bf876a818f 0x1daa068c5fb0ed5 0x20443b540d38502) (w 0x226044876a81ab 0x1de206bc2d30ed5 0x6343b540e1845a 0x3a62c4876a81c7)) (q (w 0x1daa043c0870ed5 0xf2c3b540ed864e 0x7dc18882ec81df 0x183436a82c5055e) (w 0x154c2ec86830cba 0x18c07340f384e2 0x36c34187c880c7 0x249c006845b014e)))) (q (q (q (w 0x18c58e800d8f96 0x250a031c00101ce 0x252c42e884d0886 0x237c491884f0056) (w 0xae073806310a6 0x176436a85a90109 0x2c74015800100c6 0x234397402b8002)) (q (w 0x100c4a5809880c7 0x405f8b1c810b 0x208c012408d81ce 0x145413f836706fa) (w 0xac07480d50a86 0x1f9a012c0e70002 0x1694128863b06aa 0x116c03140998e2a))) (q (q (w 0x1f1404c878b10ee 0x942ab87970f92 0xac00b8037037a 0xf2434285d10d8a) (w 0xa42a9860d0cba 0x2343c380e70002 0x18a00bc001163a 0x20cc22d87c9106e)) (q (w 0x40738017163a 0xb0c3408682802f 0x3b406a8008804b 0x161422580f280c7) (w 0x1f2c38a88e111fe 0x155c3cb87c90f8a 0x1a1456a826500c6 0x145c2ec86d50792))))) (q (q (q (q (w 0x33c530406384e2 0x44c012842d0b3a 0x12c3a3872f01b6 0x174436f85e100c6) (w 0x1b5413888ff0f8a 0x1f243e585850bb2 0x9402087a4804b 0xac01b87c90f96)) (q (w 0xa400b85530c1a 0x963c380e70002 0x960128b1d0001 0x14d41ef802d06f5) (w 0x15343b486c1005e 0x122420783930722 0x4d437486a9042e 0x1d1c38a826f04d2))) (q (q (w 0x1f243d287cb012e 0x9d43cb80bb093e 0x1764015899b10d2 0xf2434d85d10dda) (w 0x942ac85530c1a 0xa63c3801701ce 0x1f243e580db0d05 0x24ec58e850508b6)) (q (w 0x5c07380250a72 0x2c72012c0290002 0x1f243d287cb0082 0x5c0008787004a) (w 0x39c2d4807a8003 0x16a403540178002 0x5e0738001002e 0x39c00b85a90045)))) (q (q (q (w 0x600a87770002 0x1fda00bc38f07ad 0x127c28240238fb6 0xf243488066804b) (w 0xae17380008053 0x2016c11f0001 0x9f4000402f887a 0x10618c8000806f)) (q (w 0x2025c5950001 0x574000406382a6 0x1ae0ac800080cf 0x203dc2fb0001) (w 0x51c000408d829e 0x2660aa8000812f 0x2053c31d0001 0xbfc00040bf8296))) (q (q (w 0x3561828000819f 0x206dc3010001 0x2bb400040ed860e 0x116022800081e7) (w 0x207bc31b0001 0x80400040f985ea 0x3fe17c800081f7 0x2081c8970001)) (q (w 0x279c00041058c7e 0x42e1cc8000820f 0x2086ca910001 0x2554000410f951e) (w 0x44e57380008223 0x208acadf0001 0x2cdc00040a18142 0x28e0518000822f))))))) (q (q (q (q (q (q (w 0x208cc83b0001 0x2654000411b986a 0x4861558000823f 0x2052c0a50001) (w 0x1b4400041258d96 0x4ae1c68000824f 0x2096c3830001 0x2f4000412f936a)) (q (w 0x2b60568000817b 0x2007c00f0001 0x22a400041338df2 0x4de2818000826b) (w 0x209cc7170001 0x261c000413b92a6 0x5062908000827f 0x20a1c6bd0001))) (q (q (w 0x33400041459112 0x51e4c98000819b 0x20a4c2db0001 0x2094000414b94ce) (w 0x53e0bd8000829b 0x20a8c02b03f9 0x22400040d381a6 0x23e04780008113)) (q (w 0x20a9c8870001 0x13540004155833a 0x606b800082af 0x6ea015c02b0919) (w 0x1c8c2d640d7922e 0x35e08980d682b3 0x108409b41138296 0x30a09bc14d0096)))) (q (q (q (w 0x3d42db82b500d2 0x1d7a061c65d1012 0x342045c1290116 0x35a068c03f11ee) (w 0x42c0a58009007e 0x31c01f88f681af 0x31e067810d0096 0x1e9201ec03d0f21)) (q (w 0x1c04011410d8d72 0x25647680cd012a 0x56e0cc88bf0ae5 0x6ea04ec09d0209) (w 0x222c0e4415d81de 0xd8c1a941618376 0x107424c416590ba 0xfc0b241698982))) (q (q (w 0x35c28881371776 0xfe07381690092 0x3b2024c045026d 0x144402481378afe) (w 0x14c08941658b4e 0x42c0048165093a 0x262d385110092 0x3cc024c14102c1)) (q (w 0x1eba029c5a70012 0x1e5c3cd8777106a 0x103402980810ebe 0xfc00480030cc2) (w 0xc33081370b4e 0xe2d3803f0012 0x2a12004c7230685 0x20644580538082))))) (q (q (q (q (w 0x1bdc46981e70c45 0x2d40eb815e8217 0x27c1a441139242 0x28409940218042) (w 0x4ca010c1130042 0x1bca002c021000a 0x8c010c72300d2 0x1c12022c04501a2)) (q (w 0x13c034806f01c6 0x1ddc2d685e90262 0x34c0538723007a 0x1143af85d10dbe) (w 0x5040dd80b514fa 0xe00185a701e6 0xc024806902b1 0x6ec05a8a7d0ebe))) (q (q (w 0xe07985a70282 0x42c03485470ebd 0x3cc001802d0f52 0xf606680d68007) (w 0x99c3bb80c30aa5 0x1d7c0a5888b01da 0x12ba001c08b0006 0x58c01140458286)) (q (w 0x6ec05c803a8047 0x5040a780870093 0x39c001803d01e6 0x2ef401d403d8b4e) (w 0x8a037cbbb00c6 0xd1c34e805b01b2 0x39c043806f01fe 0x1140a2803a8047)))) (q (q (q (w 0x1bc01180c7014e 0xf40738087001e 0x8e00180cd0b4e 0x2e401d84030069) (w 0x5a441084c30376 0x4e407b814f0282 0xf643a784e4806b 0x15d41a48ad103ca)) (q (w 0x1d7c05a80b90d0a 0xd426d81bb0792 0x4e4016814f01ee 0x8c00180e70282) (w 0x20401d40238b4e 0x3fc1a38299006b 0x32c032403d80c6 0xa8c150803b1296))) (q (q (w 0xa6434e8345150a 0x116079807b01fe 0x55a02dc0571241 0x20c49040659116) (w 0x19401d80b90376 0x1a4022814300b6 0x1d7c31980f5032a 0xc3bb80e70792)) (q (w 0x8c09485a70a22 0x3cc0a4815c8007 0x6ea022c0030047 0x11400240658222) (w 0x17a2002c003180a 0x2cd43af877705ae 0x14094800301fe 0x3bc0878126800b)))))) (q (q (q (q (q (w 0x301400280030292 0x282c01d40058006 0x141449d8387080e 0xea022c13b0a12) (w 0x11ec49a893b12d2 0x11609d804508ee 0x524077802300c9 0x8c094810c8047)) (q (w 0x140228505093e 0x73a011c0e70006 0x24d439180290cee 0x8c022845b08f6) (w 0x301400280e70006 0x19c0ad40038006 0xc03385a7007e 0x1404a8002800b))) (q (q (w 0x40c0a680ec8047 0x136c2f780e50096 0xb404481990242 0x169c00180e70152) (w 0xfe0008023000a 0x123a022c09d0005 0x46c02b8b0b0036 0x136c07280550f7a)) (q (w 0x140738045005a 0xfc03580970046 0x6ea001c0010006 0x5240778005801e) (w 0x22dc35c40038006 0xe00a80028047 0x21f420a80f50c21 0xf2434887590ea6)))) (q (q (q (w 0x4bc0208048807f 0x188a022c0f301b6 0x1dc05a8a7d0042 0x36c07980410376) (w 0x29f409140218006 0x6ec3a3875f00ae 0x3cc02080a7008a 0x86076802101b6)) (q (w 0x8601080f91175 0xc074814b0009 0x11604580218042 0x1c3c42c80570691) (w 0x6a40d3813d0e52 0x7fc004404981e6 0x1f405a88590a86 0x1243d88347068a))) (q (q (w 0x3d43778abd01e6 0xf24348803d0ebe 0x4a400180450eee 0x2c74000802101fe) (w 0x45454440018006 0x2605f89d51116 0x1bbc387806900b5 0x1d7c07a81a10046)) (q (w 0xd2011c7770252 0x1d1c01180a300ae 0x11401680010012 0x50c00240018042) (w 0x2c72002c00301d2 0xc2d880030002 0x2c72000c0030b52 0x400180f3011e))))) (q (q (q (q (w 0x14007808e8013 0x600080030012 0x21042e787dd0b99 0x19fc386834f0476) (w 0x16443d540038bca 0x36c07b80aa800b 0x1a72004c001050a 0x2400380430436)) (q (w 0xd643dd40078002 0x1ddc3af879700f2 0x1e00381f50002 0x132004c2c10b81) (w 0xedc073400f8236 0x1d7c60085468043 0x140407389970076 0x169c09681110376))) (q (q (w 0x1c72003c001000e 0x1df43b387c3095a 0x84432281508047 0xf2431985b6806b) (w 0x202c1268944807b 0x7d425c80d4808b 0x1042f2867f008a 0x1c00087770f76)) (q (w 0x1160e18234800f 0x1262f2867f046d 0x3a025c11b0375 0x99438d400f8292) (w 0x45f8803c809b 0x8438a40558ebe 0x401e806900da 0x74563402180aa)))) (q (q (q (w 0x2ddc39b401d8f5a 0x1d7a01ec7ad0fae 0x8600a87770042 0x1edc3c981670f65) (w 0x15654f87470346 0x15e39b82650e39 0xada026c04d0e69 0xb8c049405b8096)) (q (w 0x1b1c07d80b280cb 0x1be0568063005e 0x1ecc38682650ae9 0x15c02681670dde) (w 0x1d1c02a819f0342 0x3d42d4802d00de 0x1bb41e486330eee 0x13600080210ba2))) (q (q (w 0x45c0ab8a8305a1 0x1eca02bc14900b6 0x1a6c31984e903aa 0x864092406f8792) (w 0xb042dd8267017a 0x1bc0538157068a 0x1ddc07a804d005a 0x251402d404d8002)) (q (w 0xadc080826314fe 0xbc05388ba80b7 0x243c526402f828e 0x16e02d813f02ae) (w 0x152037c0530375 0x174431986ed001e 0xb407a82b70792 0xec4cb806480ab)))))))) (q (q (q (q (q (q (w 0x13a032c001016e 0x1b7c386807904ca 0x15403285d10dde 0x43bb80f500c6) (w 0x8402680070252 0x2a144a68a82809f 0x4c05381190022 0x1c3403c84e9001e)) (q (w 0xf24377869b00d2 0x3d4016804f0052 0x1c09480010eee 0x1e43774011809a) (w 0x3d4031899b0aea 0x4e09480010eee 0x1bbc22d8b310a11 0x4402d80130052))) (q (q (w 0x3d402680070252 0x5401080010eee 0x4e02f80208023 0x1ddc0168011001a) (w 0x140402b400d802a 0x122c03480168053 0x5e1e4869b0dde 0xca026c08d0181)) (q (w 0x12a027c1490096 0x1c3c025c05314fe 0xd5400b40558e52 0x15420a81310c22) (w 0x1ddc07a819f0342 0x1a0c4c44017802a 0xd1422d803d0582 0x1d1c05384cb0c62)))) (q (q (q (w 0xf2434885a9002e 0x4c008802d001a 0x8400a877701ea 0xb8408f82b68027) (w 0x1eaa00bc0570052 0x1e8c3d387a1015e 0x10c425583948053 0xed43b6880706de)) (q (w 0x5c01f801d0052 0xb41e4869b0d22 0x1ddc07a86ef00e6 0x14040274017802a) (w 0x1344012401d8066 0x1ddc07a801d0eda 0xda402a401d802a 0x543bb88d70f56))) (q (q (w 0xed4340876c804b 0x1b400b801d004a 0x1c07a81290dde 0x1a6c32e80150eee) (w 0x4c1e485530d22 0xeec0108001001a 0x1bc01d400d8022 0x5e2d480268027)) (q (w 0x121c00b8129000d 0x149c00988690a32 0x3d4130845b093e 0xff441480bb0a0e) (w 0x41c02d87770136 0x84008800d002a 0x6e402140078ebe 0x360528133050a))))) (q (q (q (q (w 0x4ca008c0c50149 0x1eaa006c00d00a2 0x4e3b8872900c2 0x408489ad0021) (w 0x65c0cc801f002a 0x6ea00bc0070023 0x54006401d8d9e 0x40cc80170206)) (q (w 0x1c082800d800e 0x1ca41b28736802f 0x116c3bb805d00b2 0x1a6c26d80150062) (w 0x7e2a9864d0792 0x2e1c010c1070375 0x42d4801e804b 0xb400780970252))) (q (q (w 0x1c073800d00ce 0x1c9a007c149004a 0x1f341da845301e2 0x127c282845b0eee) (w 0x1a6c00988070d72 0x267c00a83c90d22 0x39c26d81291296 0x414005800f012e)) (q (w 0x1c0068067005a 0x3dc34e81548017 0x11cc06e811d10b2 0x3f40cd80190fc2) (w 0x39c0058053020a 0x1c0068099012e 0x2444c188e88017 0x19c005806b002e)))) (q (q (q (w 0x13ba003c007001a 0x43bb879705ae 0x360038c048017 0x912007c0071639) (w 0x54005401387a6 0x3243e2400b8ebe 0x2c432380690a5a 0x1cbc3dd82c90386)) (q (w 0x2c00080e70f92 0x1d7c006802d001e 0x33a005c0150eee 0x1f0a004c3450012) (w 0x11407087c1120a 0x50c1a281f50582 0x97c0dd82890082 0x37c00d8b0b049a))) (q (q (w 0x39408d807f0336 0x5401680070242 0xd4c2148ad107b2 0x42e886c51296) (w 0xd2200bc00d001e 0x50c0dd82610756 0x41400b81070086 0x136c035800f0002)) (q (w 0x1c090801100ce 0x1e7a00bc00d005a 0xe7c00b81050122 0x252c008806b00ce) (w 0x2c008c0e7001a 0x1d5c005c0150eee 0x46c0068084802f 0x5c005802f0076)))))) (q (q (q (q (w 0x6e143872c8033 0x6401b80410179 0xec08d83a70982 0x2c0038001005e) (w 0x1340044017802e 0x26053814f02ae 0x1400d80130e5d 0x543bb83c90c66)) (q (w 0x3400b800f0012 0x1ddc00380010e46 0x1ddc00880150016 0x1cc01a4005802a) (w 0x2e0a984a88013 0x1f42006c04b0009 0x4600a80010046 0x39a009c0eb0e25))) (q (q (w 0x7200bc005087e 0x4e426180f712f6 0x3d437781291042 0x5c38682250ebe) (w 0x14c003800104ca 0x8200bc00501ce 0x14029801988fe 0xac58e85cc8037)) (q (w 0x1b44af807501ea 0x3400085530a8e 0x162003c007002a 0x4c40fa8129025a) (w 0x1c3425180030dde 0x400b85530c9a 0x1d7c3bb80f50036 0xe0078015001a)))) (q (q (q (w 0x8e402280090b3d 0x24c126830903b2 0xb041458349068a 0x4c0e1893f056a) (w 0xc4308631093e 0x1ddc07a800f0022 0x1974440875f000e 0x6c2a985e10c9a)) (q (w 0x54000800d005a 0x1ed2001c00501ce 0x3dc42c81e312f6 0x4ac261893b0892) (w 0x40c0908053026a 0x1e00280e70006 0x174a004c00d0e29 0x11c52c8035058a))) (q (q (w 0x1241ab85330f96 0x18ec2af83c30f92 0xb41f2807111c2 0x179430483c90d0a) (w 0x39c001800d0072 0x1e5c0008251000a 0xb426d803108b6 0x3400180070242)) (q (w 0x1f14112800901ce 0x2c00280530032 0x280030206 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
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
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1057,Z2051,Z3325⟩,⟨Z332,Z1280,(R Z2273 u107 107),Z3680⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3886⟩,⟨(R Z720 u80 80),(R u98 Z1828 98),(R Z2963 u125 125),Z4055⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1113 82),Z2109,Z3439⟩,⟨Z385,(R u82 Z1328 82),Z2330,Z3756⟩,⟨(R Z614 u80 80),Z1535,(R (R Z2616 u55 55) u59 59),Z3919⟩,⟨Z779,(R u34 Z1906 34),(R Z3015 u114 114),Z4124⟩⟩,⟨⟨(R u1 Z207 1),Z1161,(R u98 Z2154 98),Z3500⟩,⟨(R u65 Z441 65),Z1394,Z2356,Z3816⟩,⟨Z643,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2697 u114 114),Z3951⟩,⟨Z934,Z1971,(R Z3096 u59 59),Z4156⟩⟩,⟨⟨Z287,(R u96 Z1226 96),(R u43 Z2228 43),Z3582⟩,⟨Z513,(R u96 Z1438 96),(R u63 Z2390 63),Z3859⟩,⟨Z664,(R Z1769 u33 33),(R Z2884 u55 55),Z3977⟩,⟨(R u18 Z986 18),Z2019,(R u63 Z3236 63),(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1072 u81 81) u117 117),Z2057,Z3335⟩,⟨Z340,Z1288,(R Z2300 u61 61),Z3706⟩,⟨(R Z562 u107 107),Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3901⟩,⟨Z725,(R u98 Z1839 98),Z2969,Z4061⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),Z2117,Z3458⟩,⟨(R Z403 u80 80),Z1337,Z2335,Z3761⟩,⟨Z618,(R u96 Z1540 96),(R Z2643 u119 119),Z3930⟩,⟨Z786,(R u34 Z1924 34),(R u127 (R u123 Z3049 123) 127),Z4130⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3540⟩,⟨(R u65 Z449 65),Z1404,Z2361,Z3829⟩,⟨Z648,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2768,Z3957⟩,⟨Z949,Z1985,Z3194,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨Z300,Z1236,(R u43 Z2233 43),Z3596⟩,⟨(R u43 Z519 43),Z1455,(R u63 Z2398 63),Z3866⟩,⟨Z675,(R (R Z1796 u97 97) u107 107),(R (R Z2907 u119 119) u128 128),Z4017⟩,⟨(R u82 Z1007 82),Z2026,(R u63 Z3266 63),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1083 18),(R u43 Z2067 43),Z3397⟩,⟨Z344,(R u18 Z1302 18),Z2311,Z3722⟩,⟨Z571,Z1509,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3909⟩,⟨Z748,Z1854,(R Z2989 u50 50),Z4104⟩⟩,⟨⟨Z175,Z1141,(R u34 Z2128 34),Z3464⟩,⟨(R u1 Z411 1),(R Z1364 u59 59),Z2342,Z3765⟩,⟨Z622,Z1551,Z2664,Z3936⟩,⟨Z795,(R u98 Z1942 98),(R u127 (R u123 Z3062 123) 127),(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u43 Z2185 43),Z3560⟩,⟨(R Z483 u2 2),(R u96 Z1421 96),Z2368,Z3833⟩,⟨Z653,(R u98 Z1739 98),Z2794,Z3963⟩,⟨Z962,(R Z2006 u111 111),(R Z3200 u61 61),Z4164⟩⟩,⟨⟨Z310,Z1248,Z2261,Z3633⟩,⟨(R u43 Z528 43),(R Z1471 u61 61),Z2435,Z3875⟩,⟨Z697,(R u34 Z1802 34),Z2912,Z4040⟩,⟨(R u82 Z1011 82),Z2039,(R u63 Z3272 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1103 82),(R u43 Z2080 43),Z3420⟩,⟨Z349,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3737⟩,⟨Z599,(R u96 Z1527 96),Z2597,Z3915⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1882,Z2997,Z4110⟩⟩,⟨⟨(R Z190 u66 66),(R Z1154 u55 55),(R u98 Z2145 98),Z3489⟩,⟨(R u1 Z424 1),(R u123 Z1376 123),Z2348,Z3784⟩,⟨Z631,(R u63 Z1571 63),Z2679,Z3940⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3087,Z4140⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1217 96),(R (R u43 Z2196 43) u59 59),Z3575⟩,⟨Z498,(R u96 Z1432 96),Z2377,Z3847⟩,⟨Z658,(R u43 Z1754 43),Z2859,Z3971⟩,⟨Z970,Z2011,(R (R Z3225 u125 125) u128 128),Z970⟩⟩,⟨⟨Z320,Z1262,Z2267,Z3641⟩,⟨Z539,Z1481,Z2456,Z3882⟩,⟨Z706,(R u34 Z1815 34),(R (R Z2935 u59 59) u61 61),Z4046⟩,⟨Z1037,Z2043,Z3320,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,Z2052,Z3327⟩,⟨Z334,(R Z1282 u81 81),Z2276,Z3684⟩,⟨Z550,(R (R Z1497 u95 95) u125 125),(R (R Z2483 u80 80) u111 111),Z3895⟩,⟨(R Z721 u80 80),(R u98 Z1836 98),Z2965,Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),(R (R Z2112 u97 97) u107 107),Z3445⟩,⟨Z386,(R u82 Z1329 82),Z2331,Z3758⟩,⟨Z615,Z1536,(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z781,(R u34 Z1910 34),(R Z3016 u114 114),Z4127⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),(R u98 Z2157 98),Z3505⟩,⟨(R u65 Z443 65),Z1397,Z2357,Z3823⟩,⟨Z645,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2699 u114 114),Z3952⟩,⟨Z935,(R Z1982 u55 55),(R u123 Z3101 123),Z4157⟩⟩,⟨⟨Z288,(R u96 Z1228 96),(R u43 Z2229 43),Z3585⟩,⟨Z515,(R u96 Z1439 96),(R u63 Z2392 63),Z3860⟩,⟨Z666,Z1779,Z2901,Z3978⟩,⟨(R u82 Z997 82),Z2020,(R u63 Z3246 63),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1074 u81 81) u117 117),Z2060,Z3337⟩,⟨Z341,(R u18 Z1290 18),(R Z2302 u61 61),Z3716⟩,⟨(R Z563 u107 107),Z1506,(R (R Z2487 u80 80) u128 128),Z3902⟩,⟨Z726,(R u98 Z1840 98),Z2971,Z4062⟩⟩,⟨⟨Z158,(R u82 Z1121 82),(R u34 Z2119 34),Z3460⟩,⟨(R Z404 u80 80),Z1341,Z2337,Z3762⟩,⟨Z619,(R u96 Z1541 96),Z2647,Z3931⟩,⟨Z788,(R u98 Z1932 98),(R u127 (R u123 Z3051 123) 127),Z4131⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1181 u95 95) u119 119),(R u43 Z2172 43),Z3542⟩,⟨(R u65 Z450 65),Z1410,Z2363,Z3830⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2773,Z3958⟩,⟨Z950,Z1988,Z3196,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z305,Z1239,Z2235,Z3613⟩,⟨Z520,Z1464,(R u63 (R u43 Z2399 43) 63),Z3868⟩,⟨Z678,Z1799,(R (R Z2909 u119 119) u128 128),(R (R Z4029 u53 53) u117 117)⟩,⟨(R u82 Z1008 82),Z2028,(R u63 Z3267 63),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1087 18),Z2074,Z3399⟩,⟨Z345,(R u18 Z1303 18),Z2320,Z3724⟩,⟨Z573,Z1510,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3912⟩,⟨Z749,Z1867,(R Z2990 u50 50),Z4105⟩⟩,⟨⟨Z176,Z1146,(R u34 Z2134 34),Z3465⟩,⟨(R u1 Z414 1),(R Z1366 u59 59),Z2343,Z3771⟩,⟨Z626,(R u63 Z1566 63),Z2665,Z3937⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),(R u123 (R Z3068 u107 107) 123),Z4137⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1210 96),(R (R u43 Z2191 43) u59 59),Z3564⟩,⟨(R Z484 u2 2),(R u96 Z1425 96),Z2369,Z3835⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,Z3964⟩,⟨(R Z964 u81 81),(R (R Z2008 u111 111) u119 119),(R Z3201 u61 61),Z4165⟩⟩,⟨⟨Z314,Z1251,Z2262,Z3635⟩,⟨(R u43 Z530 43),(R Z1473 u61 61),Z2448,Z3876⟩,⟨Z703,(R u34 Z1810 34),Z2922,Z4041⟩,⟨(R u82 Z1012 82),Z2040,Z3317,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1107 82),(R Z2089 u33 33),Z3432⟩,⟨Z378,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z600,(R u96 Z1528 96),Z2598,Z3916⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1893,Z2998,Z4111⟩⟩,⟨⟨(R Z191 u66 66),(R Z1155 u55 55),(R u98 Z2148 98),Z3491⟩,⟨(R u65 Z434 65),(R u123 Z1383 123),Z2349,Z3787⟩,⟨Z632,(R u63 Z1572 63),Z2680,Z3944⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1958,(R Z3092 u59 59),(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨Z249,(R u96 Z1222 96),Z2223,Z3578⟩,⟨(R Z509 u66 66),(R u96 Z1433 96),Z2380,Z3848⟩,⟨Z659,(R u43 Z1763 43),(R Z2880 u55 55),Z3972⟩,⟨(R u18 Z972 18),Z2014,(R (R Z3226 u125 125) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨Z328,Z1267,Z2268,Z3644⟩,⟨Z541,Z1490,Z2458,Z3883⟩,⟨Z716,Z1824,(R u123 Z2941 123),Z4048⟩,⟨(R (R Z1046 u17 17) u53 53),Z2044,Z3321,(R (R Z1046 u17 17) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1070 u81 81),Z2054,Z3328⟩,⟨Z335,(R Z1285 u81 81),Z2294,Z3686⟩,⟨Z555,(R Z1498 u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3896⟩,⟨(R Z723 u80 80),(R u98 Z1837 98),Z2966,Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),(R (R Z2114 u97 97) u107 107),Z3452⟩,⟨(R Z400 u80 80),(R u82 Z1331 82),Z2332,Z3759⟩,⟨(R Z616 u80 80),(R u96 Z1538 96),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨Z782,(R u34 Z1916 34),(R Z3017 u114 114),(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3517⟩,⟨(R u65 Z446 65),Z1398,Z2358,Z3826⟩,⟨Z646,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2753,Z3955⟩,⟨Z937,(R Z1983 u55 55),(R u123 Z3106 123),(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1231,(R u43 Z2230 43),Z3587⟩,⟨(R u43 Z516 43),Z1444,(R u63 (R u43 Z2394 43) 63),Z3861⟩,⟨Z669,Z1791,Z2904,Z3979⟩,⟨(R u82 Z998 82),Z2021,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1076,Z2064,Z3339⟩,⟨Z342,(R u18 Z1297 18),Z2307,Z3718⟩,⟨(R Z564 u107 107),Z1507,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3906⟩,⟨Z729,(R u98 Z1841 98),Z2977,Z4063⟩⟩,⟨⟨Z160,Z1129,(R u34 Z2122 34),Z3462⟩,⟨(R Z405 u80 80),Z1342,Z2339,Z3763⟩,⟨Z620,(R u96 Z1542 96),Z2652,Z3934⟩,⟨Z790,(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127),Z4132⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u43 Z2174 43),Z3543⟩,⟨(R u65 Z452 65),Z1414,Z2365,Z3831⟩,⟨Z651,(R u98 Z1735 98),(R (R Z2776 u50 50) u53 53),Z3959⟩,⟨Z951,Z1997,(R Z3198 u61 61),Z4162⟩⟩,⟨⟨Z308,Z1242,Z2240,Z3620⟩,⟨(R u43 Z522 43),(R Z1469 u61 61),(R u63 (R u43 Z2401 43) 63),Z3873⟩,⟨Z690,(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z4034⟩,⟨(R u82 Z1009 82),Z2029,(R u63 Z3269 63),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1089 18),(R u43 Z2076 43),Z3412⟩,⟨Z346,Z1311,(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z588,Z1519,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩,⟨Z750,(R (R Z1875 u33 33) u53 53),Z2992,Z4108⟩⟩,⟨⟨Z186,(R Z1151 u55 55),(R u34 Z2135 34),Z3467⟩,⟨(R u1 Z420 1),(R Z1367 u59 59),Z2344,Z3773⟩,⟨Z628,(R u63 Z1568 63),Z2667,Z3938⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3071,Z4138⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1213 96),(R (R u43 Z2193 43) u59 59),Z3572⟩,⟨Z486,(R u96 Z1426 96),Z2370,Z3837⟩,⟨Z656,Z1746,(R (R Z2802 u114 114) u117 117),Z3965⟩,⟨(R Z966 u81 81),(R (R Z2009 u111 111) u119 119),Z3222,Z4166⟩⟩,⟨⟨Z317,(R Z1256 u17 17),Z2265,Z3637⟩,⟨(R u43 Z531 43),Z1478,Z2450,Z3880⟩,⟨Z704,(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨Z1023,Z2041,Z3318,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1108 82),Z2096,Z3434⟩,⟨Z379,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3741⟩,⟨(R Z612 u80 80),(R u96 Z1529 96),Z2604,Z3917⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u97 97) u117 117),Z3004,Z4112⟩⟩,⟨⟨Z194,Z1156,(R u98 Z2151 98),Z3495⟩,⟨(R u65 Z437 65),(R u123 Z1387 123),Z2351,Z3789⟩,⟨Z633,(R u63 Z1573 63),Z2691,Z3945⟩,⟨Z917,Z1959,(R Z3093 u59 59),Z4154⟩⟩,⟨⟨Z261,(R u96 Z1223 96),(R u43 Z2224 43),Z3579⟩,⟨(R Z510 u66 66),Z1436,(R u63 Z2385 63),Z3854⟩,⟨Z660,(R u43 Z1764 43),(R Z2881 u55 55),Z3975⟩,⟨(R u18 Z974 18),Z2016,(R (R Z3227 u125 125) u128 128),(R u18 Z974 18)⟩⟩,⟨⟨Z330,Z1268,Z2269,Z3654⟩,⟨Z543,(R Z1494 u95 95),Z2459,Z3884⟩,⟨(R Z718 u80 80),(R u98 Z1826 98),(R u123 Z2942 123),Z4049⟩,⟨(R (R Z1048 u17 17) u53 53),Z2045,Z3323,(R (R Z1048 u17 17) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1071 u81 81) u117 117),Z2055,Z3333⟩,⟨Z336,(R Z1286 u81 81),(R Z2299 u61 61),Z3703⟩,⟨(R Z561 u107 107),(R (R Z1499 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3897⟩,⟨Z724,(R u98 Z1838 98),Z2968,(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),(R (R Z2116 u97 97) u107 107),Z3454⟩,⟨(R Z401 u80 80),(R u82 Z1332 82),Z2333,Z3760⟩,⟨(R Z617 u80 80),(R u96 Z1539 96),(R u123 Z2640 123),Z3928⟩,⟨Z784,(R u34 Z1922 34),(R u127 (R u123 Z3045 123) 127),Z4129⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3539⟩,⟨(R u65 Z447 65),Z1403,Z2359,Z3828⟩,⟨Z647,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2767,(R (R Z3956 u53 53) u117 117)⟩,⟨(R Z940 u17 17),(R Z1984 u55 55),(R Z3123 u128 128),(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1235,(R u43 Z2231 43),Z3591⟩,⟨Z518,Z1447,(R u63 Z2396 63),Z3863⟩,⟨Z674,(R (R Z1794 u97 97) u107 107),(R (R Z2906 u119 119) u128 128),Z3980⟩,⟨(R u82 Z1000 82),Z2025,(R u63 Z3265 63),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1081 18),(R u43 Z2065 43),Z3341⟩,⟨Z343,(R u18 Z1299 18),Z2309,Z3719⟩,⟨Z565,Z1508,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3908⟩,⟨Z747,Z1852,Z2978,Z4064⟩⟩,⟨⟨Z172,Z1130,(R u34 Z2125 34),Z3463⟩,⟨Z406,(R Z1363 u59 59),Z2341,Z3764⟩,⟨Z621,Z1545,Z2655,(R (R Z3935 u53 53) u117 117)⟩,⟨Z792,(R u98 Z1937 98),(R u127 (R u123 Z3057 123) 127),Z4135⟩⟩,⟨⟨(R u65 Z231 65),Z1186,(R u43 Z2179 43),Z3553⟩,⟨Z471,(R Z1420 u32 32),Z2367,Z3832⟩,⟨Z652,(R u98 Z1736 98),(R (R Z2778 u50 50) u53 53),Z3960⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),Z4163⟩⟩,⟨⟨Z309,Z1247,Z2242,Z3632⟩,⟨(R u43 Z525 43),(R Z1470 u61 61),(R u63 Z2402 63),Z3874⟩,⟨Z694,(R u34 Z1801 34),(R Z2911 u128 128),Z4038⟩,⟨(R u82 Z1010 82),Z2031,(R u63 Z3270 63),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1094 18),(R u43 Z2077 43),Z3417⟩,⟨Z347,(R u82 Z1316 82),(R Z2324 u111 111),Z3735⟩,⟨Z590,Z1520,Z2594,Z3914⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1880,Z2995,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨Z187,(R Z1153 u55 55),(R u34 Z2137 34),Z3488⟩,⟨(R u1 Z423 1),(R u123 Z1371 123),Z2345,Z3774⟩,⟨Z630,(R u63 Z1569 63),Z2678,Z3939⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3086,Z4139⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1216 96),(R (R u43 Z2195 43) u59 59),Z3574⟩,⟨Z497,(R u96 Z1427 96),Z2371,Z3840⟩,⟨Z657,(R u43 Z1751 43),(R (R Z2804 u114 114) u117 117),Z3969⟩,⟨(R Z967 u81 81),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4167⟩⟩,⟨⟨Z318,(R Z1260 u17 17),Z2266,Z3639⟩,⟨(R u43 Z532 43),Z1479,Z2453,Z3881⟩,⟨Z705,(R u34 Z1812 34),(R (R Z2934 u59 59) u61 61),(R (R Z4045 u53 53) u117 117)⟩,⟨Z1025,Z2042,Z3319,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1109 82),Z2097,Z3437⟩,⟨Z383,(R u82 Z1325 82),Z2329,Z3745⟩,⟨(R Z613 u80 80),(R u96 Z1530 96),(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨Z778,(R (R Z1903 u97 97) u117 117),(R Z3013 u114 114),Z4113⟩⟩,⟨⟨(R u1 Z205 1),Z1158,(R u98 Z2152 98),Z3496⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2354,Z3813⟩,⟨Z634,(R u96 Z1643 96),Z2692,Z3949⟩,⟨Z922,Z1965,(R Z3094 u59 59),Z4155⟩⟩,⟨⟨Z275,(R u96 Z1225 96),(R u43 Z2226 43),Z3581⟩,⟨Z512,(R u96 Z1437 96),(R u63 (R u43 Z2388 43) 63),Z3858⟩,⟨Z663,(R u43 Z1766 43),(R Z2883 u55 55),(R (R Z3976 u53 53) u117 117)⟩,⟨(R u18 Z985 18),Z2018,(R Z3229 u128 128),(R u18 Z985 18)⟩⟩,⟨⟨Z331,Z1274,(R Z2270 u107 107),Z3661⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),Z2460,Z3885⟩,⟨(R Z719 u80 80),(R u98 Z1827 98),(R u123 Z2954 123),Z4053⟩,⟨Z1051,Z2046,Z3324,Z1051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
