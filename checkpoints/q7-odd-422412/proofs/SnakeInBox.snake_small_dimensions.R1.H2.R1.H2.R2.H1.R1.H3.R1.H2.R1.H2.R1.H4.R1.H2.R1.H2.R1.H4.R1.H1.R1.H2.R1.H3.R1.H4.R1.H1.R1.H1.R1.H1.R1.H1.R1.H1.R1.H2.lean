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
private def s2522541 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906349229) (lf 1089990970819895442) (lf 3391803)) (node (lf 114359947870344) (lf 31339772796967) (lf 6241869853) (lf 3391859)) (node (lf 101715094446217) (lf 35738222026781) (lf 1639371844329504812) (lf 1523770)) (node (lf 12081004712) (lf 15638012103) (lf 1794235) (lf 12081004712))) (node (node (lf 10134610055) (lf 96218677297294) (lf 14564368533) (lf 3293515)) (node (lf 12013723795) (lf 100617260679318) (lf 63229100089443) (lf 3441023)) (node (lf 6107127827) (lf 532543) (lf 16175169744) (lf 128657491050586)) (node (lf 127005875364007) (lf 128656552321162) (lf 3326211) (lf 127005875364007))) (node (node (lf 5033385995) (lf 63225610002451) (lf 118761685827734) (lf 3490139)) (node (lf 1677910023) (lf 136902151184567) (lf 127558852821158) (lf 102265050841116)) (node (lf 103914654638221) (lf 12953551032) (lf 1099011914909499570) (lf 136355683172466)) (node (lf 15637881001) (lf 5033746447) (lf 3440927) (lf 15637881001))) (node (node (lf 1171471) (lf 7852171315) (lf 136903762043033) (lf 3178857)) (node (lf 118209782145171) (lf 33539064487963) (lf 136905372803273) (lf 105565330604086)) (node (lf 4362346525) (lf 12027736550504451858438) (lf 13872528070710125068344) (lf 4362346525)) (node (lf 129204227498123) (lf 63227757764691) (lf 3359023) (lf 129204227498123)))) (node (node (node (lf 1204363) (lf 26941189349415) (lf 7852433491) (lf 3277117)) (node (lf 3422724115) (lf 11437260579666835947542) (lf 121510733455517) (lf 3342709)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 131957302051020) (lf 128655746220096)) (node (lf 30239724199943) (lf 15638143177) (lf 8658034801) (lf 30239724199943))) (node (node (lf 13355901063) (lf 62125695688745) (lf 48934106488855) (lf 3490127)) (node (lf 14161436819) (lf 35737953558569) (lf 16242229475) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 4228309039) (lf 64329148424243) (lf 128658296356966)) (node (lf 1035923583082487942) (lf 7315497035) (lf 3514795) (lf 1035923583082487942))) (node (node (lf 11476787339) (lf 102816619602099) (lf 5973401673) (lf 3375457)) (node (lf 47832447000599) (lf 106115288703129) (lf 66528037642343) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 1675403390463148084) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 183623408467982) (lf 3178789) (lf 32438747504683))) (node (node (lf 122887) (lf 12416622771) (lf 977398781112287384) (lf 3441003)) (node (lf 963870386017198226) (lf 11584834534455804051482) (lf 1117024664621220008) (lf 128655075131446)) (node (lf 2214830105) (lf 117661167575174) (lf 136905641107641) (lf 2214830105)) (node (lf 1053944579064430763) (lf 63228026183699) (lf 3178801) (lf 1053944579064430763)))) (node (node (node (lf 2617319431) (lf 11142112670088899674126) (lf 6241820693) (lf 3522881)) (node (lf 3422773267) (lf 101717107957911) (lf 121510666272924) (lf 3449251)) (node (lf 7969822190145161560200) (lf 106115557073053) (lf 62129454063665) (lf 1572928)) (node (lf 10847144907794660253702) (lf 6107537483) (lf 8657969217) (lf 10847144907794660253702))) (node (node (lf 11342651529) (lf 11216124826914795126824) (lf 1540278906820018198) (lf 3342675)) (node (lf 99516071190675) (lf 66524816023605) (lf 1612345848116297766) (lf 117657945423896)) (node (lf 120407060603019) (lf 35738222010417) (lf 1666395090623021106) (lf 1884262)) (node (lf 3825541159) (lf 14832738507) (lf 3277077) (lf 3825541159))) (node (node (lf 10537246859) (lf 102816619585683) (lf 5973385241) (lf 3539297)) (node (lf 5838659591) (lf 136902151184553) (lf 13282160193960348811304) (lf 136349911810076)) (node (lf 2214780943) (lf 14228750536) (lf 136905641074869) (lf 2214780943)) (node (lf 58827026554891) (lf 925777) (lf 3309861) (lf 58827026554891))) (node (node (lf 10805698701) (lf 12685090997) (lf 1558296054712647754) (lf 3244397)) (node (lf 84628054252200188107210772) (lf 12685107379) (lf 1630362445917274154) (lf 105565599039546)) (node (lf 106113677893785) (lf 7047028807) (lf 136905573990584) (lf 106113677893785)) (node (lf 3288703019) (lf 120410953392339) (lf 3277107) (lf 3288703019)))) (node (node (node (lf 4764917767) (lf 96218677297294) (lf 16443416787) (lf 3260741)) (node (lf 10403094675) (lf 101167352135846) (lf 1585337443753328672) (lf 3416479)) (node (lf 3959660571) (lf 851282596235411612) (lf 13577380161131920359472) (lf 133055269191766)) (node (lf 127005338443943) (lf 7181262859) (lf 3195139) (lf 127005338443943))) (node (node (lf 1812062219) (lf 63225610018867) (lf 118211661586583) (lf 3359067)) (node (lf 117108525703317) (lf 101717107974297) (lf 128108608643239) (lf 133051108442136)) (node (lf 981886983818403978) (lf 96718788228421268288176160) (lf 134706483716307) (lf 1917034)) (node (lf 12416524455) (lf 15906480269) (lf 3522841) (lf 12416524455))) (node (node (lf 11611119757) (lf 1089973376486105234) (lf 136903762043093) (lf 3408231)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 132506789404873) (lf 117659421818926)) (node (lf 1288063580436086798) (lf 6912925767) (lf 66528306077785) (lf 1288063580436086798)) (node (lf 10994736881380184383498) (lf 16174948553) (lf 3309863) (lf 10994736881380184383498))) (node (node (lf 87970460827784) (lf 16443220149) (lf 990912328639266970) (lf 3457393)) (node (lf 119307817394327) (lf 846779546229620890) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 160532187676712) (lf 7047159881) (lf 1990875) (lf 160532187676712)) (node (lf 7315365933) (lf 120410953375891) (lf 3424567) (lf 7315365933))))) (node (node (node (node (lf 141838208024582) (lf 15906218125) (lf 1089990970954113170) (lf 3440955)) (node (lf 114359947853960) (lf 31339772796951) (lf 6241820701) (lf 3424627)) (node (lf 119309428007061) (lf 11658617006051033448476) (lf 132507057873101) (lf 117660629778496)) (node (lf 1368103) (lf 13490512009) (lf 133056612221114) (lf 1368103))) (node (node (lf 11208351879) (lf 35737416622125) (lf 16443482325) (lf 3342667)) (node (lf 14161207443) (lf 1515577) (lf 194620672491619) (lf 3473791)) (node (lf 3959644171) (lf 4228341815) (lf 16175136976) (lf 131956025983066)) (node (lf 127005338427527) (lf 128657491845258) (lf 3350935) (lf 127005338427527))) (node (node (lf 10403029131) (lf 11289668611578937106450) (lf 118211594469526) (lf 3244381)) (node (lf 3691192343) (lf 101717107875993) (lf 127558852591782) (lf 105563585773596)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 2007157) (lf 1982578)) (node (lf 15637749897) (lf 183623811153990) (lf 3473695) (lf 15637749897))) (node (node (lf 3154239499) (lf 4094107701) (lf 136903762026649) (lf 3211625)) (node (lf 118209782145159) (lf 33539064422427) (lf 136905372803241) (lf 117659958689846)) (node (lf 270365) (lf 127008023060679) (lf 13872528070709319761976) (lf 270365)) (node (lf 102816082649227) (lf 63228026216531) (lf 3408175) (lf 102816082649227)))) (node (node (node (lf 9799024774) (lf 26941189316623) (lf 6241853525) (lf 3350935)) (node (lf 1812127763) (lf 11437260579666835849238) (lf 121510733389981) (lf 3252619)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 131957302050988) (lf 131954281152576)) (node (lf 56628540203047) (lf 14564270217) (lf 1056889) (lf 56628540203047))) (node (node (lf 13356032135) (lf 62126769446959) (lf 1540279456911474758) (lf 3539279)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 16242262243) (lf 100065759117336)) (node (lf 102814874558611) (lf 516151) (lf 1666395641519816786) (lf 131956831289446)) (node (lf 1035927981128999046) (lf 6241787981) (lf 3547567) (lf 1035927981128999046))) (node (node (lf 13624270987) (lf 100617462112403) (lf 8120901719) (lf 3440993)) (node (lf 3691175955) (lf 136902151184565) (lf 62129454243881) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1675405039931916340) (lf 8117414155484147122316)) (node (lf 58827026571307) (lf 1712209) (lf 3195173) (lf 58827026571307))) (node (node (lf 385039) (lf 12685058227) (lf 1117012018828214424) (lf 3457387)) (node (lf 963870386017198214) (lf 11584834534455803985946) (lf 1925227) (lf 131953610063926)) (node (lf 4362346525) (lf 126457260597382) (lf 136904835801273) (lf 4362346525)) (node (lf 1053937981860438154) (lf 12470404365078758055954) (lf 3211569) (lf 1053937981860438154)))) (node (node (node (lf 1543626759) (lf 11142112670088899641358) (lf 7852433429) (lf 3547567)) (node (lf 5570256915) (lf 101717107859607) (lf 6241853521) (lf 3506553)) (node (lf 1269787) (lf 864795044787683500) (lf 13577380161132188991568) (lf 119861129461846)) (node (lf 10847144912192706764806) (lf 7181279307) (lf 1056833) (lf 10847144912192706764806))) (node (node (lf 13490135177) (lf 11216124835161333661736) (lf 119311441748167) (lf 3359063)) (node (lf 99516339626131) (lf 66524816023593) (lf 1612345848116068390) (lf 119856968712216)) (node (lf 120409073868947) (lf 35738221944865) (lf 16443662563) (lf 131957099724906)) (node (lf 3825606697) (lf 14832771277) (lf 3211543) (lf 3825606697))) (node (node (lf 11610988683) (lf 133603213631667) (lf 8120901705) (lf 3162467)) (node (lf 5838921751) (lf 136902151184537) (lf 13282196222757367775272) (lf 1277980)) (node (lf 1812127759) (lf 1630279) (lf 134706416484532) (lf 1812127759)) (node (lf 58827831861259) (lf 7583965261) (lf 3326245) (lf 58827831861259))) (node (node (lf 10805698697) (lf 12416622741) (lf 1558296054712647706) (lf 3342701)) (node (lf 84628054252200188107210760) (lf 12685107371) (lf 1630361895557480490) (lf 117660227125306)) (node (lf 12953329821) (lf 5973352521) (lf 1121530463204868280) (lf 12953329821)) (node (lf 4094009387) (lf 133605092925651) (lf 3309875) (lf 4094009387)))) (node (node (node (lf 4765048839) (lf 11745444006) (lf 14295916693) (lf 3293509)) (node (lf 12013707411) (lf 101167352135830) (lf 1585337443753263136) (lf 3359103)) (node (lf 6107144219) (lf 4362592315) (lf 132506990739664) (lf 136353804124246)) (node (lf 100616656707719) (lf 58829979607051) (lf 3227907) (lf 100616656707719))) (node (node (lf 2885804043) (lf 63225878454323) (lf 118761685926086) (lf 3391835)) (node (lf 954862087250813074) (lf 136901614297269) (lf 128108608413863) (lf 136349643374616)) (node (lf 981886983751221386) (lf 96718788228421268019740704) (lf 16309313747) (lf 133057014022256)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 3244315) (lf 11342766217))) (node (node (lf 13758603405) (lf 1482805) (lf 119311441764505) (lf 3424615)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 132506789404841) (lf 136351119769646)) (node (lf 1288063580033433614) (lf 5839052807) (lf 66527500640313) (lf 1288063580033433614)) (node (lf 102816082665643) (lf 131955422757064) (lf 3162411) (lf 102816082665643))) (node (node (lf 936836692953890952) (lf 16443154581) (lf 1810525) (lf 3482023)) (node (lf 101715094462601) (lf 1548349) (lf 1941613) (lf 131953878499386)) (node (lf 1417385) (lf 7047028745) (lf 1990843) (lf 1417385)) (node (lf 12684992683) (lf 133605092909203) (lf 3473719) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 1062952877763674252) (lf 5973385299) (lf 3506491)) (node (lf 1204243) (lf 30239992635415) (lf 6241755165) (lf 3277173)) (node (lf 119309428007049) (lf 106115557187765) (lf 132507057873069) (lf 119859653066816)) (node (lf 30239724216359) (lf 14564335817) (lf 1056831) (lf 30239724216359))) (node (node (lf 13355835527) (lf 62125695688749) (lf 16443416725) (lf 3359055)) (node (lf 12013756563) (lf 35737953558581) (lf 194621209395299) (lf 3506559)) (node (lf 6107127819) (lf 4228341807) (lf 132506990739664) (lf 136354072559706)) (node (lf 127005875298439) (lf 5436448843) (lf 3449251) (lf 127005875298439))) (node (node (lf 11476770955) (lf 11289920813158069854226) (lf 1777753) (lf 3342685)) (node (lf 5838675991) (lf 136901614297257) (lf 127008761233574) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 12953551008) (lf 66528306159701) (lf 2031736)) (node (lf 1044936279962468488) (lf 183623811153934) (lf 3490079) (lf 1044936279962468488))) (node (node (lf 122891) (lf 7852204085) (lf 136903761928345) (lf 3342697)) (node (lf 819738705199775878) (lf 32439015923739) (lf 1080992019110232232) (lf 119858981978166)) (node (lf 270361) (lf 118210990497927) (lf 136905641238745) (lf 270361)) (node (lf 129205167055019) (lf 50033618214931) (lf 3457327) (lf 129205167055019)))) (node (node (node (lf 1105927) (lf 25841409253391) (lf 7852466261) (lf 3375425)) (node (lf 3422740499) (lf 11437260579116744491030) (lf 121510666338508) (lf 3375481)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 130307833036972) (lf 133053792796736)) (node (lf 56628003266567) (lf 15638012041) (lf 8658034753) (lf 56628003266567))) (node (node (lf 10268778631) (lf 62126769446957) (lf 1540279456911474710) (lf 3162451)) (node (lf 10182981059645553156114) (lf 66524279136281) (lf 1892455) (lf 102264782405656)) (node (lf 120407060603027) (lf 516143) (lf 1666395641519816754) (lf 133056342933606)) (node (lf 1384489) (lf 7315628109) (lf 3383707) (lf 1384489))) (node (node (lf 11476885643) (lf 133602945179827) (lf 5973401625) (lf 3490145)) (node (lf 5838659603) (lf 136901614280857) (lf 66527500755017) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 1745097) (lf 136905641320661) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 663629) (lf 3227941) (lf 58827831877675))) (node (node (lf 11745222795) (lf 12148170901) (lf 1794139) (lf 3539307)) (node (lf 963870385950048390) (lf 11584834533905444192282) (lf 1630362445917470794) (lf 136351656640566)) (node (lf 4362346521) (lf 5436416071) (lf 136905574121688) (lf 4362346521)) (node (lf 1053944578930204810) (lf 12470512451469814947858) (lf 3244337) (lf 1053944578930204810)))) (node (node (node (lf 2617368583) (lf 11142112669538808283150) (lf 14564368595) (lf 3178821)) (node (lf 5570453523) (lf 100617327796375) (lf 5973352481) (lf 3187075)) (node (lf 1946378259) (lf 864795044787683484) (lf 13577380161132188991536) (lf 128657222615126)) (node (lf 100617059377319) (lf 7181393995) (lf 3162371) (lf 100617059377319))) (node (node (lf 900812294652502150) (lf 1466419) (lf 119311441748119) (lf 3424599)) (node (lf 117110136283283) (lf 66524816023577) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 120409073868939) (lf 35737953509409) (lf 16443662547) (lf 133056611369066)) (node (lf 7046832169) (lf 15906513101) (lf 3375385) (lf 7046832169))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 5973286937) (lf 3309923)) (node (lf 84023517546404981246148614) (lf 136901614182553) (lf 13282196226605859799080) (lf 102266258800686)) (node (lf 1288063580436119574) (lf 5839069255) (lf 136355885252788) (lf 1288063580436119574)) (node (lf 10994520702001000833034) (lf 7583965257) (lf 3162407) (lf 10994520702001000833034))) (node (node (lf 14027071631) (lf 16443187381) (lf 1558296054712582170) (lf 3285391)) (node (lf 101715094462613) (lf 12550824107) (lf 15906726059) (lf 119859250413626)) (node (lf 12953329817) (lf 7047094345) (lf 136904768684216) (lf 12953329817)) (node (lf 7315234859) (lf 118211795902611) (lf 3326259) (lf 7315234859)))) (node (node (node (lf 11208302727) (lf 11745443982) (lf 14832836821) (lf 3342661)) (node (lf 14161191059) (lf 828762948696850582) (lf 1585337443484827680) (lf 3383707)) (node (lf 50031738724379) (lf 4362592311) (lf 16175169768) (lf 1753174)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 3260675) (lf 127005875314855))) (node (node (lf 5033287691) (lf 32439284424723) (lf 118761685926038) (lf 3440987)) (node (lf 1237015) (lf 106115288719529) (lf 127008828350631) (lf 1245208)) (node (lf 1286173) (lf 106115557171361) (lf 16309313715) (lf 136355548954736)) (node (lf 15637749927) (lf 5436432399) (lf 3359007) (lf 15637749927))) (node (node (lf 13758734477) (lf 3825639475) (lf 136903762043081) (lf 3457383)) (node (lf 118207768879239) (lf 1531963) (lf 136904835915977) (lf 1425454)) (node (lf 1318945) (lf 6912794631) (lf 13872528070710125199448) (lf 1318945)) (node (lf 96218878664843) (lf 1728595) (lf 3244331) (lf 96218878664843))) (node (node (lf 114358739894408) (lf 9002857885867424759956) (lf 6241869909) (lf 3539313)) (node (lf 119307280507017) (lf 35738222026805) (lf 62129722712141) (lf 133053390143546)) (node (lf 1482921) (lf 14027399367) (lf 1925339) (lf 1482921)) (node (lf 15906218155) (lf 1089990970954121427) (lf 3506487) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 6241820755) (lf 3522875)) (node (lf 1812111379) (lf 11437260579666835947558) (lf 12839352759550854397980) (lf 3309941)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 132507057627309) (lf 126456722931776)) (node (lf 56628540153895) (lf 15638077641) (lf 25636634686) (lf 56628540153895))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1761367) (lf 3457359)) (node (lf 14161240211) (lf 66524279136309) (lf 15705358563) (lf 3539327)) (node (lf 6107389979) (lf 516155) (lf 1990771) (lf 1785946)) (node (lf 819750800968704134) (lf 6241755211) (lf 3482023) (lf 819750800968704134))) (node (node (lf 10403045515) (lf 11289920815357093109778) (lf 5973401685) (lf 3318163)) (node (lf 47830433718279) (lf 136901614297241) (lf 1908841) (lf 119857237147676)) (node (lf 8117414157133615939732) (lf 12953518240) (lf 66528306159669) (lf 8117414157133615939732)) (node (lf 1400875) (lf 183623811121166) (lf 3522847) (lf 1400875))) (node (node (lf 3154239495) (lf 7852236853) (lf 1117012018962530504) (lf 3391851)) (node (lf 963853893275631750) (lf 11584834534455804051498) (lf 1117020816129196200) (lf 126456051843126)) (node (lf 532513) (lf 127008023044231) (lf 136905641238713) (lf 532513)) (node (lf 129204361715851) (lf 63227757748243) (lf 3522863) (lf 129204361715851)))) (node (node (node (lf 1006706695) (lf 11142112670088899674150) (lf 7852499029) (lf 3440961)) (node (lf 5570224147) (lf 101717107957927) (lf 121510666338460) (lf 3424633)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 1974385) (lf 136352327729216)) (node (lf 56628540137479) (lf 1663051) (lf 1056881) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 1540279456911376406) (lf 3277139)) (node (lf 86321931657363) (lf 35737953542169) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 102814874558603) (lf 1581121) (lf 1666395641519685682) (lf 136354877866086)) (node (lf 3288670247) (lf 14027432139) (lf 3178773) (lf 3288670247))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 8120901717) (lf 3514795)) (node (lf 3691175943) (lf 106115288604825) (lf 66527500754985) (lf 133051376877596)) (node (lf 2214813711) (lf 1745101) (lf 136905641320629) (lf 2214813711)) (node (lf 58827831894059) (lf 663625) (lf 3260709) (lf 58827831894059))) (node (node (lf 11745222791) (lf 16443154611) (lf 51133398212635) (lf 3178861)) (node (lf 1253401) (lf 103916399648939) (lf 1630362445917470762) (lf 1490998)) (node (lf 10805813401) (lf 5973286983) (lf 136905574121656) (lf 10805813401)) (node (lf 1417261) (lf 12470512453668838203410) (lf 3162419) (lf 1417261)))) (node (node (node (lf 2617434119) (lf 96218744414351) (lf 14832804051) (lf 3227973)) (node (lf 10134659219) (lf 828762948696850582) (lf 1585337443753328720) (lf 3219847)) (node (lf 1946378251) (lf 864795044787617948) (lf 13577380161132188794928) (lf 131955757547606)) (node (lf 96218610196615) (lf 6107521035) (lf 3187075) (lf 96218610196615))) (node (node (lf 1138699) (lf 32439284441139) (lf 119311441649815) (lf 3490135)) (node (lf 99516339658901) (lf 106115288719541) (lf 128108608643271) (lf 131951596797976)) (node (lf 981886983818403986) (lf 96718788228421268288241696) (lf 16443662515) (lf 136355146301546)) (node (lf 7046897705) (lf 15906611405) (lf 3490073) (lf 7046897705))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 8120901657) (lf 3342691)) (node (lf 100615582834835) (lf 7084382990303170461848) (lf 136905372803303) (lf 105564793733166)) (node (lf 1288063580436119566) (lf 56630687899719) (lf 2039929) (lf 1288063580436119566)) (node (lf 10994736874783114616842) (lf 16174948557) (lf 3211559) (lf 10994736874783114616842))) (node (node (lf 14027071629) (lf 12685058197) (lf 1558295504352788506) (lf 3375473)) (node (lf 119307280507029) (lf 12550758555) (lf 15772442795) (lf 126456320278586)) (node (lf 368681) (lf 5436416009) (lf 1990891) (lf 368681)) (node (lf 4094042157) (lf 133605361377491) (lf 3408183) (lf 4094042157)))) (node (node (node (lf 13355786375) (lf 11745411214) (lf 16443449557) (lf 3211591)) (node (lf 10403111059) (lf 101167352037526) (lf 1859683) (lf 3408255)) (node (lf 3959644179) (lf 4362592303) (lf 132506990739664) (lf 126458467762266)) (node (lf 100617059360903) (lf 119860459298954) (lf 3293443) (lf 100617059360903))) (node (node (lf 2885902347) (lf 63225878470707) (lf 972895731106496662) (lf 3473755)) (node (lf 1677910035) (lf 106115288719513) (lf 127558852821190) (lf 100066027552796)) (node (lf 103914386186389) (lf 106115490054304) (lf 16309182643) (lf 1966192)) (node (lf 12416524425) (lf 5436399631) (lf 3408159) (lf 12416524425))) (node (node (lf 112711552966797) (lf 4094074931) (lf 119311441666201) (lf 3539303)) (node (lf 118209782161559) (lf 33539064487979) (lf 136904835915945) (lf 102266795671606)) (node (lf 2214830105) (lf 56630687883271) (lf 13872528070710125199416) (lf 2214830105)) (node (lf 129204361732267) (lf 50033618231379) (lf 3309867) (lf 129204361732267))) (node (node (lf 114359947870348) (lf 1499191) (lf 6241869901) (lf 3359091)) (node (lf 119309428007063) (lf 35738222026797) (lf 62129722712109) (lf 136351925076026)) (node (lf 1482925) (lf 14564270279) (lf 1925307) (lf 1482925)) (node (lf 12684992653) (lf 981902380739747986) (lf 3522871) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd423a3c3d10785 0x1a742de4749870a 0x1d2e22b86b48b7b 0x1ada3a6c69d0c19) (w 0x18423a7c73d08ae 0x1d2c39746118b56 0x1d46348868e8e97 0xe14235460f8c1e)) (q (w 0x1d5622f83508ea7 0x192a2f0c69d0bc1 0x127434787578d22 0x59c24e468f8ac2) (w 0x1d6e264855c8eb3 0x1d7638f81270ded 0x16b62d6869b0b0d 0x1a6a3afc69d0c91))) (q (q (w 0x161c32487618d3a 0x19723b2c49d0ec7 0x1d9e25a865d8b4e 0x161c3b0c7610d19) (w 0x1dae151829a8ed3 0x171a3b6c1bd09d1 0x62c107476f8b56 0x1dce35285868ee3)) (q (w 0x171c2c385ab0d4d 0x1dd618086cc8b8f 0x1b5a3bbc0bd0535 0x3742204325864a) (w 0xc6c18e86de8ef3 0x1df609381568ef7 0x1b523bfc1cf0421 0x146236ac31f0636)))) (q (q (q (w 0x1a542f7455b8ab6 0x5e412285c90bdf 0x1e0e15582868f03 0x1e161c084bb09cd) (w 0x14722aac2750aa9 0xd23c3c523076a 0xe142204789803a 0xdf41b5478b86fa)) (q (w 0x59406181588f1b 0x684260478f8656 0x1e4e23085748f23 0x41a3cac2c90301) (w 0xc6c19c47978586 0x1e6e327864c8f33 0x18a23cec67b0c4d 0x16942fc46298c9e))) (q (q (w 0x4ac097800a8b4b 0x18e634e86388f3f 0x1a6430047a18c92 0x18723d2c5bf0f47) (w 0x1e9e2e983490b46 0x1e52350c6a10b0d 0x116c3aa4795859e 0x1ea60d0821a8eab)) (q (w 0x4da3d5c5a70bc9 0x17f209bc1390012 0x4e62e2828b0b52 0x17043d6c6910c69) (w 0x18ca3d8c42f0f5f 0x16942e046338d3a 0x179433d86a28f67 0x1ede10987b58b0e))))) (q (q (q (q (w 0x8722f3c5ab0bcd 0x112c37647b983ba 0x16a42e246ed8dc6 0x1ef623085708f77) (w 0x16a62d4864d0935 0x174a326c6150691 0xd022d1c1790b46 0xfe421e45d3860e)) (q (w 0x17de3d185f68f7f 0x18923e0c28d05d2 0xf1c32486258d3a 0x1f1634c863a8f87) (w 0x1cc43e3c4d70e7d 0x169c2e181588f93 0x68426145e58bca 0x1cb41f1871e8f97))) (q (q (w 0x1f3e18086d28f9b 0x161c19c874d0d35 0xc8419686d68e9b 0x1f4626484b28daf) (w 0x1f4e19685e50425 0x10f23eac78d0a45 0x116e22d87d787ea 0x148428e838709cd)) (q (w 0x1f6e0ca821e8fb3 0x1714352c64f0d49 0x1f762e381588b8b 0x1f7e1c283890a45) (w 0x1b6a2d3c5a70cf1 0xb6233cc6d90896 0x1a0a16cc17b02fe 0x180e30186838d22)))) (q (q (q (w 0x147233fc69d0cfd 0xed4286469d89f6 0x1f86291851d0db3 0x1f8e372818b0e3d) (w 0x16523f2c68d0ac5 0xc2e487e78d2a 0x72c0e887e982f2 0x1fb62a285608fd7)) (q (w 0x1a023f7c4570ac1 0x73c10a47f18d32 0x1a0434c86588fe7 0x165c2ca80028cb3) (w 0xb9c2fb828c8b2b 0x1a642f14597847e 0xc641a045e38c02 0x18060bd817d0bef))) (q (q (w 0x1a0637f81cf0db5 0x1fba2d5c5ab0c0d 0x71c1104607855a 0x19ae33d866a8443) (w 0xba236dc1fb0439 0x1a6433347ef847e 0x1fd625084f28ccf 0x18b23fbc5ab05cd)) (q (w 0x196a316c6150d2a 0xac221465b8d22 0x10741a847f9804e 0x1ff611a82a08ff7) (w 0x15b42ba82750aa5 0x200633584f08fff 0xa8414d81b90351 0xd1c13883449007)))))) (q (q (q (q (q (w 0xc3f38614900b 0x8f43f446158692 0xc440a14237846e 0x1e9c0bc423d80aa) (w 0x1f9e2c987108f4f 0x1242403c37f06d1 0x1de2247c48f069e 0x38c00544918eaa)) (q (w 0x3140aa477981c2 0x202e125829a9013 0x158234cc6990b7d 0x12623b0c5870ec2) (w 0xe5c30a480d8ec6 0xdf4261480f8722 0x1e941754811870e 0x562409c1191012))) (q (q (w 0x143240ac2890f66 0xe0c01a4817876e 0x6fe0df801f803e 0x5521c1c4d70a45) (w 0xd0a40cc127064e 0x1a6431d481b82e2 0x49c23a88190c77 0xf941ef86148d33)) (q (w 0xe5408d847487bf 0xc9c08c8154903b 0x31422687b0903f 0x1e8424c47b19012) (w 0x17140ab482188e6 0x126a2e2c06b0b0e 0x1a44350482387a2 0x5522fcc2890bf2)))) (q (q (q (w 0x14140c046918b8e 0x209e1688180904b 0x18d631a87570931 0x1d5e21687af02b1) (w 0x13a3d7c3d10a25 0x136c260404f80a2 0xf3c24e4829833a 0x20b622b84989057)) (q (w 0x1a962c386a50c6d 0x20c61ac882f885e 0xa2234fc69f0b0d 0x18741a448338656) (w 0x34c195882e8c3b 0x1a6c3af8496906b 0x18de32786368d37 0x1a9a3afc06902b5))) (q (q (w 0x161c17688378b56 0x20ee1b5843a9073 0x17fa41ec175068d 0xa421e45ff8c26) (w 0x34c144483f8876 0x20ee41f883a9083 0x20fe0158029053d 0xa6414d80270351)) (q (w 0x211606981549087 0x1302423c4c9095d 0x185c1a44849833a 0x130401583688c2f) (w 0x1db4262484b897e 0x135c2b6476d897e 0x213e09382ec909b 0x1392428c353087d))))) (q (q (q (q (w 0x49c23a4853837a 0x186e30d834890ab 0x161a42bc3d70a41 0x18b41a4469b8d36) (w 0x216622c883a8c5b 0x190242dc4630ae1 0x20dc2c346418c9e 0x1a8e3518586906f)) (q (w 0xba2313c6270cf6 0xbec1a0467b906e 0x21761ac83c2906f 0x2a3a3c3590e8d) (w 0x60c258485f8142 0x218e160857090c3 0x1d6a3c4c1bb0f11 0x164c3ac475b8b12))) (q (q (w 0x116e06c845a8eb3 0x1e0a303c58b0c0d 0xcac4224783863a 0xc8e19187c0908b) (w 0x204a3e0c32b1029 0x167c0014813864e 0x16862d080028b3f 0xa2ccc5990005)) (q (w 0x1674001459b8b36 0x16762e481788007 0x5e22e4c5cb02f1 0x173c0bc45cb8b9a) (w 0x5e62e881788b9b 0x161a1a4c6190691 0x193c2db45878d4e 0x16e630985b88b6f)))) (q (q (q (w 0x17522e7c6950ca5 0x1a542ed45d18d2a 0x166634b85988bab 0x166a2e4c6970b91) (w 0x1a2c2e5459b8d16 0x176e34586168b97 0x1732001c6750005 0x19d41a445cd8cea)) (q (w 0x184e32386208693 0x186a2cfc6470b3d 0x182c2fa46178c8e 0x168630585a08beb) (w 0x204a305c1bd0f09 0x5943d8461982be 0x10c40a983c88c37 0x1f143d6879d08ee))) (q (q (w 0x188634f86a10d46 0x148a323c39510b9 0x1484286817b09ce 0x194e18083368c9f) (w 0x1e9a33ac3b70a41 0x200a345c4cd099e 0x183234ac0070146 0x167c2f946978b5a)) (q (w 0x1a9e2a6884c8be7 0xffa3c2c3110689 0x1a5c19d47a78146 0x1dae11a876a8f63) (w 0xcda409c2a3106d 0x8c00546978d2e 0x1dde11a8776902b 0x134241bc5a10cc9))))))) (q (q (q (q (q (q (w 0xd12331c5c90cc6 0x135c425485d860e 0x219e1ee843c90cb 0x1a52434c5050a39) (w 0xd4c22146958152 0x21b6012844290d7 0xfb21b0c61f06c1 0xf4434d43ed8c5a)) (q (w 0x18b60db84d08c3f 0xcda34dc5a30ce5 0x28c200486f82da 0x12fa438c4410876) (w 0x1682439c36309b2 0xd8c25f487580d2 0x14841c3851c90ef 0x158c132854890f3))) (q (q (w 0x37c220487b8aba 0xeac1d383c290fb 0x1574316856090ff 0x176c32184868ac3) (w 0x190e18781808c5b 0xe72440c173068d 0x220e1e383c3007a 0x13b2442c3530881)) (q (w 0x1992443c3ad074e 0xe0426048898b46 0xd64215488b898a 0xd341b18870911b) (w 0x224626c8522911f 0x1226245848906a1 0x122e2e585dd03ad 0xd022d4c5a90ee5)))) (q (q (q (w 0xac0d345dd8582 0x962449c4c1097e 0x2256150829f04d2 0x10c244bc2a30675) (w 0xd4244cc3e7019a 0x11641a8489b89c2 0x137443b489d88ba 0x12fc1bf884a90ef)) (q (w 0x225e3088896913f 0x1196232846306a1 0x1ffa450c2d3068d 0x108e26b884d0846) (w 0x1d2620e83b30e91 0x228e1a684e10ffd 0x15d2452c5530ae1 0xe1c3ff48a785a6))) (q (q (w 0x16843114387869a 0x220c03280691153 0x220e1ac8899078e 0x17562ce85d503a9) (w 0x22ae35086830a55 0xa82456c4c7097d 0xf7421f48af84a2 0x22c613c8552887f)) (q (w 0x11d2087c031021d 0x22ce24c87a18f42 0x1a9445ac3e31119 0x22de21a829a8d4b) (w 0xe7245cc0c302a9 0x16403c48a99152 0x22f628183509177 0x17aa45fc5510ae1))))) (q (q (q (q (w 0x6a2118c2310b92 0x168a2f5c4e309ae 0x12c2460c22d045e 0x562267c4cf030e) (w 0xec43fd48c381a6 0x1dcc32084748763 0x38421e47fb824e 0xe2423348c587f6)) (q (w 0x231e100834488cf 0x1002464c6170d0d 0x144419d48cb882a 0x1d44306849d0ac6) (w 0x1dcc35085ad0f36 0x23361f1842c8a23 0x1d5a467c3e30855 0x18723abc0c507c6))) (q (q (w 0x1f022fac2430bea 0x16ac17547c18186 0xd441db851a91a3 0x234e26b84be8a37) (w 0x154a46ac2d10ae9 0x23662b788d7883e 0x11ca46dc2790add 0x28c00548dd823a)) (q (w 0x48c2d040a3804e 0x89c2ce48df823e 0x4942cf48e18446 0xabc19b48e38242) (w 0x89c0bc48e585fa 0x120441048e78446 0x23ae037821e91d3 0x1e8609387a1092d)))) (q (q (q (w 0x21ea3d3c4150f4d 0xb3c1a348c99192 0xc842c9877291db 0x190e188864291df) (w 0x2660a480990299 0x86a478c1bd0355 0xc140c048f38332 0x55a47bc30711eb)) (q (w 0x60c10948f98236 0x196632c852a91f7 0x110247dc5e711f5 0x1f62051c43b0146) (w 0x232c22048fd82f6 0x24061bf836a91ff 0xfe4481c443087a 0x24160f987e887f3))) (q (q (w 0x69a483c1a1053d 0x242625f84c5037a 0xa6a2f1c5e305cd 0x6a40be81b904b2) (w 0x8fc297490b912a 0x243e3f8852e921b 0xa1a488c5e7041d 0xe042204913847e)) (q (w 0x9448049158712 0x852480c443087a 0x111444245e38bc6 0x8c01284c4910b) (w 0x246626b84c0922f 0x22f248dc4c70a45 0x60c3fe491d8fbe 0x17962f282148ffb)))))) (q (q (q (q (q (w 0xf1a48fc3d10a31 0x1ed410a492186b2 0x248e03587dc8f6b 0x20a492c3d10789) (w 0x59435e492780b6 0x1bec08c86cc9253 0x1ebe2c787ae9257 0x177a3fbc7f70b0d)) (q (w 0x7560ea892d8b3e 0x24be10d81fb03d9 0x87410d80471029 0x24c60ba8344902b) (w 0xb3c1648181060e 0xcac19386de9267 0x95a499c2bf1266 0xbe249ac2f90af6))) (q (q (w 0x1c4249bc21b051e 0x24ce49989398642 0xda2192c3250de1 0xd64381493b9116) (w 0x6e410d493d8e0e 0x250620b83fe927f 0x23a24a1c4810da5 0x115c35448e98b0a)) (q (w 0x115c35949458da2 0x1b5419249478e4a 0x1b5648a84e6864b 0x25261d084790b05) (w 0xf0a4a5c4810d81 0x67c150494d872a 0x209e1658826929f 0x1cc24a1c9430e4d)))) (q (q (q (w 0x24d24a8c5470d16 0x23324a9c2f90142 0x128437346358c6a 0x255e182834292ab) (w 0xe461cb839107bd 0x78c1cbc06d0439 0x256e19586ee92b3 0x87a4aec2d1068d)) (q (w 0x2a4afc9170346 0x1bc10c496180da 0x13020cbc19712c7 0x25962bf857b0956) (w 0x259e0108027043d 0x15dc254496990be 0xe2442944a989f2 0x25b62b7857112d7))) (q (q (w 0x107c1a688530ae9 0x7b24b7c96d0aa6 0x5ec49f821f0092 0xcc08441b98372) (w 0x135c28e403382ea 0x25c61ca8474927f 0x12ba4b9c3d906a1 0xe2427446598cb2)) (q (w 0x13ba4bac56b0382 0x137c2604977839e 0xda400383fe92f3 0xc540bf831687ff) (w 0xc5e16085d2862b 0x1a8a4bdc58b0e89 0x28a3b3c4a10ece 0x8043ec497d8056))))) (q (q (q (q (w 0x2606160857492ff 0x260e225844d0d75 0xd1a4c2c4570d61 0x2a412c4987857a) (w 0x260c4c2871a9313 0x26161ca87389307 0x262e21d83811075 0x9624c6c0490435)) (q (w 0x263e14f82990142 0x24724c6c98d043d 0x15d43f0856f083e 0x263c1788298923b) (w 0x264e0de821e9323 0x22e24cac4e30fc1 0x76c49b48b982be 0xd0415e82b70302))) (q (q (w 0x1d6e3b4875a926f 0x1da630e80630b41 0x11a24cbc3d10939 0x1e9a4ccc34b069e) (w 0x77c10e4435886a 0x253e071894e8f4f 0x208a18dc31b11c9 0x164c43748238b1e)) (q (w 0x23960bd899490df 0x187a2c4c5890eb5 0x15144a8461f8b1e 0x3a400380ea8eb7) (w 0x3ae193877c81d3 0x17ca3bec32b1185 0x31c13082430082 0x14ac23984710116)))) (q (q (q (w 0x12841f188cd0a62 0x11c60b186d2818f 0x2252436c02110d9 0xf8c47448c3833e) (w 0x254625084b091d3 0x265629082010301 0x86c4c681fd03d9 0x267615b81809337)) (q (w 0xd2c286499f857a 0x268e1ac84b29343 0x1844d2c183043d 0xd04135829a934f) (w 0x1f624d4c99f0302 0x8740fe86db0bba 0x26ae10f81a10fb6 0x26b612c80070351))) (q (q (w 0x14824d7c3590e61 0xdac22049b180ea 0x7ec3d488fc9367 0x6543ec49b58402) (w 0x8414f49b78342 0x139e4d084e69373 0x20524d0c1a112d9 0x222c27449bb809a)) (q (w 0x13243a244e98982 0x2224269488b8e62 0x26f61ab83de9113 0xa6a459c4811165) (w 0x13124dfc56f04de 0xe5423b493b9276 0x270e1ca84f29383 0x22ca4e2c3cb0c9d)))))))) (q (q (q (q (q (q (q (w 0x1d429148b38b0a 0x6040ca8298938f 0xcf418383051393 0xc9c3804937926e) (w 0x27c05089371397 0x26d249bc32b0dde 0xd144ad899f0582 0x263400549cd868e)) (q (w 0x27464b38293139f 0x5ec4d580751329 0x24dc4e8834102fe 0xe3401a4995939a) (w 0x6040ca89ce871b 0xd044ca89cb060a 0x273449b896713a2 0x26540ba80e4932b))) (q (q (w 0x24de4e68967126e 0x1c6a4cac3171351 0x1cbc3a08725116a 0x192c31987510ac6) (w 0x260c24c85850c92 0x160426389151286 0x141c291864f0af6 0x267c0b980750a0a)) (q (w 0x23dc1a082a31266 0x6540d08995136e 0x5742c2821b043a 0x192e4ad8937139a) (w 0xbbc47b8195052d 0x192c0ed899f0682 0x192e4e5895b126e 0x26042b7841f1161)))) (q (q (q (w 0x1b72458c4e30bba 0xa6a325c64b065a 0xaf40c048b581be 0x24ce09a800a922b) (w 0x154a49bc2490301 0x7cc2ea49958832 0x18262e68608933f 0x16824d4c2d10681)) (q (w 0x168208ac117022a 0x5cc1a249ab8182 0x66c49b829a936f 0x230430e4027804e) (w 0x273e2c2882c939b 0x154a4dcc0231371 0x1f824e8c2530492 0x38414d44e789ce))) (q (q (w 0x27560d0829893a7 0x2602073c17501cd 0x235c2ba49d791b2 0xa224ecc56f11af) (w 0x1d41a249db847e 0x1dcc31483c893bb 0x278608c86c693bf 0x224a4f1c15701d6)) (q (w 0x324191489389ae 0xc8e250871e8193 0x1ac24f0c12713c1 0x1d92358c0d30186) (w 0xc9c48949e58b16 0x25f6002897c9227 0x1401181ed0439 0x27a608d86c093cf))))) (q (q (q (q (w 0x1ac435580c50dc5 0x244648885868dc7 0xa2a4f5c06b0791 0xec48249ed81a6) (w 0xcfa107c213041e 0x46445c49ef8546 0x19ee193867a93e3 0xce24f9c41f0aa9)) (q (w 0x9940bc49f58456 0xb0414c49f78362 0x37606e800a93f3 0x137c46a49fb81b2) (w 0x1f4e03587d289bf 0x19ea486c3e31219 0xe5439449fd8232 0x27fe1e383c506b2))) (q (q (w 0x1e0a500c2ab0f61 0xad44374a038bfe 0x20ae229882a90df 0x13a2502c0170321) (w 0x50a503c4c11326 0x79c10e4a0980a2 0x283617d833e9417 0x1652507c66b09dd)) (q (w 0xc9c2d64a118246 0x285626b856e9427 0x25e250bc3cb0ec9 0x7f43f049798332) (w 0x23442c34a19927e 0x286e0b3869691a3 0x1a9a34ec4c70d39 0x71c10e4a1d888a)))) (q (q (q (w 0x18410f4a1f80c2 0xc3c164881a9443 0x289632488229447 0x15c2513c1830431) (w 0x1652514c54f0596 0x9a41a04a2b819e 0xf4c4e64a2d84d6 0x18ee31d881c939b)) (q (w 0x86a517c02311e1 0x152a518c1c70306 0xc9c3f7454b8812 0xb5616a81808fdf) (w 0x12c425a837109a9 0x1f7c1db83509467 0x54c1464a358a42 0x47c5084a37842a))) (q (q (w 0x28aa51cc59d1423 0x73c3fb4a2b8196 0x152c29847f7864e 0x1a24251854b8a5a) (w 0x173e2ce85a30b9e 0x5e425185470a59 0x18c2cf46558caa 0xdd42694a3b80ce)) (q (w 0x7dc0fc85170a2a 0x145620e8a3489a7 0x226a28bc5931435 0x226e29085230a0e) (w 0x226c4b9c3d712e5 0x286e0e782e69137 0x25a251ac05900fd 0x6844838299131a)))))) (q (q (q (q (q (w 0x25b4137896e92d3 0x26340f6821a947b 0x21260e08848947f 0x157c2b1840d0a91) (w 0x152634d8500881b 0x148a34dc3a90a01 0x1402520c4d907b2 0x199c2794a438ce6)) (q (w 0x19945194a458d3e 0x9ac1388298948f 0x292e03580ea9493 0x1472526c195131d) (w 0xaac35f491d923a 0x17ce2f98246949f 0x2946185830d0301 0x4a62cd85bb0251))) (q (q (w 0x17ca2cdc21f0db9 0x138c29145bb8122 0x294e0f288e48be7 0x1a42181c6090605) (w 0xa942ce4609817a 0x194034812894ab 0x295e100893e8253 0xf1a52cc9230db9)) (q (w 0x107c4e844298852 0x296e26b8a150aea 0x1d3252ec06b02b1 0x62c3db4a5f8456) (w 0xe9403387688f6f 0x11d447c83e9080a 0x1f141b9876f08e6 0x1a7c2d48587101a)))) (q (q (q (w 0x16ca1f4c11b0902 0x1b2a06ac0d50b32 0xf1a2d9c73507d2 0x46c391473580d6) (w 0xb3416a47698d9a 0x120431d88f885ab 0x1214241861c8c77 0x121647d829e8907)) (q (w 0x121247dc1270d21 0x12163ee8587017a 0x29860ab81190da5 0x15d20cec19d131d) (w 0x34c3724a6389ae 0xe9423a4a658e26 0x1a7c2d487c514cf 0x24dc4214a6988fe))) (q (q (w 0x29b602c814894d7 0x1c4c36283e90e31 0x14003813a8d8b 0x29be09386de8e33) (w 0x263a083c0b7020d 0x1a0439b4a71837a 0x43e161810e8d03 0x1212539c0b70215)) (q (w 0x1ac1908587112e 0x33434844858b26 0x225e0338a3b11c6 0x15c2471c59114bd) (w 0x8fc33d49d193a2 0x268e0c589a294bf 0x1b4253ac03b0b3d 0x19c42804a4f949e))))) (q (q (q (q (w 0x11241e787648ce3 0x147410087e094ef 0xc4c0ff814494f3 0xd4c45687ae83ff) (w 0x153e2a7856e8f5f 0x185226ac83709a9 0x29a430e43e187c2 0x19c0a881530b42)) (q (w 0x26f4217483780c6 0x133443d48ad885a 0x168423e86870c3a 0x544066880d112e) (w 0x112c0338063115a 0x1a843d685ad0d1a 0x125c0a78a66899b 0x1f14266847f101a))) (q (q (w 0x112c2d6869f0c92 0x13360b186c2892f 0x10fa343c1cf109d 0xe6c23b443f888a) (w 0x62c4a8439b824a 0x21ee1838180909f 0x278a44bc11902ad 0x1bd4363806b02c6)) (q (w 0x228247cc8f9115b 0x163c39f48a182ea 0x299e0758700937b 0x1b022f1c1cf0bc5) (w 0x278e4f188f991f2 0x29ee0b381650d5d 0x29f63598a4b0d59 0x29fe0b281630d51)))) (q (q (q (w 0x1bfa4f1c32d13c5 0x1bfa540c725024e 0x29f45258a8388ae 0x115c3a24a7d928e) (w 0x23e2543c6bd150b 0x250c40648f980d6 0x2a0e54186ac9513 0x292a545c15d0689)) (q (w 0x1c72546c6510ede 0x1f2226c6bd089a 0x5cc4ae4a8f8406 0x126c1e8874e9523) (w 0x5a4366474f8932 0x5cc3c241698d6e 0x3140b289228d6f 0x220418c4a93865a))) (q (q (w 0xcb44914a958682 0x232620788c8952f 0x240a54cc41f0879 0x2a6e14f84430056) (w 0x2a5254ec3d10ec9 0xaf454ac17b02fa 0x15bc22e84e4953f 0xd02550c2c110c6)) (q (w 0x5cc0a64aa38622 0x23e454688ac954b 0x1d12553c76f151b 0x250c2de8649105a) (w 0x22b409388209553 0x250c5548a7d11f2 0x22b60b280ef065a 0xcfa533ca670e4d))))))) (q (q (q (q (q (q (w 0x218a53ec1730c86 0x14d629a853f116e 0x22de2b784b90a81 0x2aae21d8565097d) (w 0x2aac21b84bb1301 0xa6c4fc88b70a66 0x10dc26245338a6a 0x12ec22148b7852a)) (q (w 0x218c2b788b7053e 0x14d4299853d0a6e 0x2aa403589e28a67 0x2a9229ac16514fa) (w 0x1d3a45bc31100aa 0x29f64a18aa9151a 0x15e438e85330a69 0x10e426245339526))) (q (q (w 0x12ec3c345358526 0x21cc23583510882 0x1e240b980828f0f 0x22dc24683b30696) (w 0xa840d2800b00aa 0x22b40c080bb0a6a 0xf741fd83f30a76 0x2a4c2bc871d01de)) (q (w 0x15629982c1056e 0x1ac0ac86b71551 0x2ee0b2832d0302 0x12f4235841f0a81) (w 0xa84221843d06c6 0x2a4c38e80ef00aa 0xadc16080bb017a 0x126202ac5790a66)))) (q (q (q (w 0x1adc4a18aa9151a 0x14fc21e84450302 0xb0405d80bd00aa 0x1c741968533056e) (w 0x1560b28a930af2 0x218c55084591135 0x210c12685370302 0x2a4c38e82070582)) (q (w 0x2f454d436380aa 0x210c126853f0176 0x2a4c2bc871d040e 0x60225ec36300aa) (w 0xf7445685338d6e 0x81c15088030ff2 0x2f402a8a930e3a 0xd8c25e82b70176))) (q (q (w 0x52c55345358af2 0x127410182010ca2 0xcb432783cb0fb2 0x5cc53e420382ca) (w 0x60410183db0102 0x11ac1a78421083a 0x7c1b284450e32 0x110c21e89031202)) (q (w 0x2ec05e85350a7e 0x1541b184bd056e 0x1c74077832d0aee 0x1560b28a930af2) (w 0x152101c3d10e7d 0x49c3934055953e 0xe2c22043638e02 0x1520dfc035037e))))) (q (q (q (q (w 0x59454b40558af6 0x234c21b89808717 0x2f41c543db89ae 0x12f61968a5c8717) (w 0x275a101c2030939 0x177229ac2c1137e 0x1c29dc25904d6 0x14ea29fc2070bd6)) (q (w 0xb0414d84430152 0x14fc51e84bb0e3a 0xb0414d829f0a6a 0x110c25d851c8a6b) (w 0x1c05482010352 0x9ac12c871d0632 0xa6c14f88810682 0x2a4c02a838b040e))) (q (q (w 0x23e40a982ec8a77 0x71c3b785ab13c6 0x127435b84f90ca2 0xf2c25b80bb073e) (w 0x14143ec85210a3a 0x1114235834f0302 0x8d4221843d06fe 0x225415080090152)) (q (w 0xadc2be871d065a 0x1541c585350a76 0x2ee54980ef02ca 0x12e403c804b09f1) (w 0x1414102851d067a 0x14e0c0805303c2 0x182c1a883f50885 0x1414290851d07ae)))) (q (q (q (w 0x6fc029800b0302 0x14e15b81a51482 0x2ec02988250fb1 0x1541c585350e3a) (w 0x14ec15b80ef1526 0x10741a7894880a7 0x110c21e837f08d6 0xa8400480a50152)) (q (w 0x285c29140bb912a 0x110c21e84bb088a 0x3bc196878707e2 0x3bc05d85830956) (w 0x1d4c5478524834b 0x8c3fc8441082a 0x1b540c0801d0056 0x1c7405d81a50352))) (q (q (w 0x81c29d82b700a6 0x2a4c02a838b0a6a 0x80a00ec0ef02ca 0x14d41968763150a) (w 0x1540b28a930716 0x222c2b1401d803a 0x1ce2029c6a10ea2 0x1cfa05dc701039e)) (q (w 0x6963a2805380a6 0x80a0dfc0bd152d 0x5f40ce41e18ec6 0x7654f801c833b) (w 0x107c1bf83db08d1 0x2854469829b1302 0x80e1608a5b09ae 0xdfe2c088811511)))))) (q (q (q (q (q (w 0x1adc544438b865a 0xcb41c582b70302 0xe2e00e858102ca 0xe7e160831714d5) (w 0x22921edc0bd1245 0x275c272834d0712 0xe2616088430492 0xdfa25bc2bd1161)) (q (w 0x741c5832d057a 0xadc299437f82ca 0x1ac31d89451102 0x3bc2c0894702ca) (w 0x80c22b857f0e6e 0x3bc196857f0956 0x80e02a837f003a 0xf1c1d280410c29))) (q (q (w 0x55c22083530792 0x1ac05e80bf0182 0x114422281651246 0x18a4077898308aa) (w 0xe7c060c7730f76 0x7419682070406 0x12ec438420386fe 0x24dc0c089f90aa2)) (q (w 0xc5c16085711302 0x2a1c22285810e3a 0xdfc00e805501de 0xe24060438b9526) (w 0xcb410382030716 0x761bf801d00aa 0x80e22284df150d 0x1064222898b0e39)))) (q (q (q (w 0x11144c085710aa6 0x80c06082bd02fa 0xcb402a837f003a 0x1f9200eca9301de) (w 0x30626480558b5a 0x1f82077c94b0de9 0x2322101c17b09b6 0x162434683d307aa)) (q (w 0x13242d689e5101a 0xa421b880686ff 0xe2e0ae83468713 0x1bd225cc0bd0fb9) (w 0x1af2272c6c10236 0x202a27cc01d107a 0x112c3a2452581ae 0x112c38e45338e3a))) (q (q (w 0x14ee4b7898e8a6b 0x14fe42189ad131d 0x7427c82bf0d79 0x207c40c86c6803b) (w 0x17de0bd85f689f3 0x5a6406861f02d1 0x1d141e5891b0ac5 0x187e2d687650d1a)) (q (w 0xba20e1c1c30719 0xc9c17542e9864e 0xbb619382ec85d7 0x1dfa173c32705cd) (w 0xaec4df438d864e 0x193e19588b88c77 0x1eda360c32b13e1 0xc9c41c46c78652))))) (q (q (q (q (w 0x1a3e2c5868e8e33 0x134a18ec31d1401 0xc9c468417782ee 0x1d4e1968a3689a7) (w 0x27b2063c327018d 0xc9c4ed47638656 0x1e1e2c5882a8eff 0x286a3c4c32b1081)) (q (w 0xe141c347b7864e 0xe1e1938686870b 0x145a18ec58d0639 0x58c1f445178642) (w 0x21b401288fe87d3 0x1a1e0fe81808b1b 0x1c8c38b88e90d99 0x19fc06347178e76))) (q (q (w 0x273c32486330c72 0x1bfc35686f501de 0x1be437986f70dfa 0x29c2063c983064e) (w 0x3be36a817d057a 0x18ce14d89891535 0x207a33fc7570e4d 0x26e4073415f82be)) (q (w 0xa7c12882ef0432 0x1b740ca898f0532 0xaf400e834102fa 0x1bce128800a81cf) (w 0x1c9c38e862513fd 0x1c5c312c3d10c92 0xbe4089880d0932 0x1b4037800b04a2)))) (q (q (q (w 0x5740ed821d00c2 0x31c02947179286 0xa8c0ae827f0e2e 0x31431a40c79306) (w 0x1d0438d86bb0e4a 0x5744a1899d018e 0xd040b982bf1306 0x31600e86dd01ce)) (q (w 0xa8c0d285811395 0x3141a082bf1306 0x31e0d084e8818b 0x1b7407384ab018a) (w 0x15fc4e540c5803a 0xafc4c1815d03c2 0x2022062c0c50682 0x1b4c35e87010232))) (q (q (w 0x272c3b987bb0e3a 0x23dc321815d02ea 0x18d6524899083c3 0x31606280e703c1) (w 0x1d9a073c2bf0681 0x78639c8731135e 0x57432589830c3d 0x39c1a082a30c3f)) (q (w 0x12e414b40e7818a 0x1f6c10d806105de 0x1b7432588f7032a 0xcf4062815d003a) (w 0x139c3ec40c581ce 0x4644d7861a8973 0x1c7436986bd0e02 0x18d2062c0c51396))))))))) (q (q (q (q (q (q (q (q (w 0x5cc06244e78342 0xcf400e86dd09ce 0x1c72062c17501ce 0x2452073c74303c2) (w 0x20141a28347060e 0x69219ec0c503c3 0x7ec3d489831396 0xd1c18c82a3057e)) (q (w 0x24520d2c805068a 0x20141a283470622 0x7436e833d034a 0x20140c041a5818a) (w 0x26d436e433d930e 0x3140d2833d068a 0x15ec4e540c5803a 0x5741bf41a5818a))) (q (q (w 0x1cfc39887451306 0x5d406281a50a4e 0x2f44e587dc89cf 0xaf4063853d0542) (w 0x68410f806112d2 0x15ec36e815d09ce 0x1cc2273c0c5003a 0x314293874506fe)) (q (w 0x24a439f8983034a 0xd144c6892e834b 0xafc1a3461b8342 0x15dc273861b034a) (w 0x31400e857b0dba 0x18044bf84b8834b 0x187c46344e78682 0xadc15e81810fb2)))) (q (q (q (w 0x28fa300c4e70546 0x6f63f084b9037a 0x192c3b987bb14cd 0x184300878502ba) (w 0x6f447e81fd043a 0x742bd86dd0af2 0x12e606281a50aee 0x14840f681fb13b9)) (q (w 0x266c10d898d043e 0x12e42bd86dd0342 0x3140d28577003a 0x139c18881bc8973) (w 0x15dc2bd86dd0682 0x186e4b486dc8c03 0x69425c82bf0c02 0xa62062c01d018a))) (q (q (w 0x7436e41a590c2 0x8640cb89608973 0x94449b82ef032a 0x187e0ca8180832f) (w 0xd0418281971391 0x21c20cbc4b90ba6 0xd3c1b5846b0b02 0x1bc10285090696)) (q (w 0x6040ed821d00e2 0x21ec15e82b7068a 0x3140cb82bd056e 0x1be2bf857b0972) (w 0x92425c85d30c3d 0xafc45a80df053e 0x12ca037c0c500de 0x60c14a80a910d6))))) (q (q (q (q (w 0x1c6135898f04b2 0xc9c350865b034a 0x1cc444587010942 0xd043a1873f0e72) (w 0x2a1a0cbc0c500de 0x1bc4e58053057e 0x1d140cb81a58546 0x92603789ca832f)) (q (w 0x96645a823513f9 0x9641b5ca8706fd 0x5c41b5425982ba 0x57417d82590da6) (w 0x149c38083470682 0x65c03780c50492 0x3020cbc73f0e62 0x1bc3808327150e))) (q (q (w 0x1cc40cb82bf0546 0x20b2060c7450e7e 0x15f40ba86bd1286 0xc9c2d6864902ba) (w 0x2f40af41978e02 0x1c445a829b0d7a 0x1dbc32d81970686 0x1cc436985870d42)) (q (w 0x222c2bb8701064e 0x30403780c50e7e 0x5f4526406f834a 0x694440806e80e3) (w 0xaf44b4406f8e8a 0x12ac27b821a8183 0x1bc0d080c1018e 0x26343bc41978972)))) (q (q (q (w 0x31c0cb853d0542 0x31425c81a10182 0x1114433406f80de 0x6965308700832f) (w 0x9260be82bd0bed 0x1e042eb80010325 0x7dc12f81af0b92 0xe341c382eb042a)) (q (w 0x170c3d187ab039e 0x1b4a000c1270b7e 0x25c212cc7270236 0x96439c87730c82) (w 0x16042bf89430e4e 0x7840b9806f0c96 0x87407789c683c3 0x139c4cd81fd0526))) (q (q (w 0x3be12487d9037a 0xadc0cf89d312c1 0x60410d821d145a 0x1f64077850509ea) (w 0x31425c81e10492 0xaf403840ef80de 0x3be0b980ee80e3 0x1f6407788c70679)) (q (w 0x1bc25c81e100e2 0xfcc54c854080e3 0x1b54291878b06a2 0x141c4cd8293051e) (w 0x129c0de82bd11fa 0x1c42bb857b0c02 0x1bc25c8207018a 0x7ec4ee852080e3)))))) (q (q (q (q (q (w 0x25a415b81810d0e 0x68410d821f0182 0x1be03784b900e2 0x1c617d81c705cd) (w 0xd4c29887fd0969 0x30621e844107ba 0x274a000c0011495 0x27c00540c584a2)) (q (w 0x7860f1800a81df 0x302124c19511ed 0x9544e942598942 0xade0368a0a851f) (w 0x1efa15eca8700a5 0xf4449042bf81c2 0xdae03786d6867b 0x1f20d4c1bb0351))) (q (q (w 0x1af20a0c0810282 0x6ee38882bd056a 0x200a15ec06f1271 0x6ea128c25101c2) (w 0x1bc20ddc2bd00de 0x1bc1f9c3270642 0x1c440b38a9c88d7 0x12d639f806f057a)) (q (w 0x1ce412cc0df04b1 0x15fc39887430a6a 0x196c34f87f1088a 0x59c38844e78d42) (w 0xaf427384b489ef 0x1d3225ac57b0376 0x18740bc88c105fe 0x1cc42c4840f0c2e)))) (q (q (q (w 0xacc15883d307aa 0x59c02989e5101a 0x12d41f987110e02 0x2252029c73f00de) (w 0x1cc21e9c2a10152 0xd4c350865b0fa2 0x10f41e981830882 0x112c38e80df088a)) (q (w 0x1bc02981bb07e6 0x2532273c73f096a 0x1c9c3b9862907a2 0x11041a985770e72) (w 0xfcc06f843d07ee 0x14c222844b0e3a 0x1bc0dd84b509ce 0xfa435c40538e7e))) (q (q (w 0x1cb20ddc6a90d66 0xfa6364871f07d2 0x1c720d4c1a900f9 0xfde222844b087a) (w 0x37c5418819128d 0x5bc0a144b5817a 0x13360b384cc89cf 0x1872284c1670e0d)) (q (w 0x4c06685a114ee 0x15417f868a8a7b 0x183415a886f0636 0x4c53a45898b5a) (w 0x14c3a245c982f2 0x20340cb847280a7 0xb6a0cbc7730c82 0x2ac0ca82730206))))) (q (q (q (q (w 0xfec14788c50542 0x65a16dc0e104aa 0x1daa0cbc691017a 0x1a4428b867b017a) (w 0x27cc2a043fb864e 0xd3420a89b288e7 0x14d440644158802 0xd5c30a45f79286)) (q (w 0x233446780d1019a 0x1d0c398871d06af 0xdc406847d08fe 0x14d419087730c6e) (w 0x1c9c2bd806f0e22 0x6ec12c86ce8c03 0x65c22284570236 0x196c3418943101a))) (q (q (w 0x1b7435083e90b66 0x1aba0ddc06f0dae 0x197434180c101be 0x18fc31e844508ae) (w 0x46c1ca84751166 0x1b0c38484a10902 0x15fc19087070e1a 0x1b3c12c86ca87d3)) (q (w 0x115c08d86a90d92 0x250c4068197088a 0xfa4350865b0d06 0x65e300806f0afe) (w 0x13cc2ed81cb0ce1 0x12841ca878709da 0x199c3b9879b0a1e 0x1ce43a187310d3e)))) (q (q (q (w 0x1b74406847d08fe 0x3021f4c06f0dae 0x1a0c32d84a1037e 0x30639c84450d42) (w 0x106c18684170295 0x10f408789370802 0x14406f816f1006 0x106e00486b9037f)) (q (w 0x106c06081bf0e95 0x1b741f4844508ae 0x24029806f0dae 0x15fc4ac81970c02) (w 0x2a060c7270af6 0x151c2fa419784a2 0x214455853106da 0x2c25083e30856))) (q (q (w 0x1ce438e87430e62 0x20344f2847d08fe 0x1a8434187730c6e 0x6fe16e827f0a6a) (w 0x15fc060836b032e 0x15fc15e81be84a3 0x7dc19b41bf8182 0x11fc3a1875b0676)) (q (w 0x203402a87610c1a 0xfa6388836b8b5a 0xfa422287d50881 0x1b5406282a301c2) (w 0x2c07088af032a 0x1bc12882bd037e 0x1c9c2bd80c100a6 0x1d0c4d788ce8183))))))) (q (q (q (q (q (q (w 0x7e423784d2818b 0x12844bb84f30a92 0x1c4439882b10566 0x2ec3a183e90e72) (w 0x11fc34f86670e02 0x2f452c41bf901a 0xd7c1b683de83f3 0x2334396842f085a)) (q (w 0x18dc22580c484a3 0x105448140c58ee6 0x7e600481f9057b 0x3aa1afc4b50579) (w 0xd5c37e83df8a7a 0x11f43b986370f76 0xd5e01b880d08fe 0x9441ab83df0ded))) (q (q (w 0x1eec31b847d08fe 0xdc3b9880d13ca 0x1c02128c71d0896 0x2415e80bd11f6) (w 0x946060846b04a2 0x149c1abc49714cd 0x1c7419287730f76 0x1ce21efc7310dba)) (q (w 0x1bc1ef4415870e 0x200c11a841487bf 0x1c442c486bd01be 0x2034380847f08fa) (w 0xc9436e85870b56 0x105220dc06f0182 0x8d438085870b56 0x9441ef84b51006)))) (q (q (q (w 0xc9436e87730f76 0x1cc2235c06f0182 0x9441ef846b0836 0x23441b43df8182) (w 0x1eec20a8a6711f6 0x10562c385ab0ee6 0x162403f816f0d79 0x250c1e5806d00a2)) (q (w 0x20344f2847d08fe 0x106e19387310e22 0x1a2c2d182b30819 0x187417f82fd0d0a) (w 0x1d4453483fb0692 0x1cc438886a1024e 0xc9c20d844f08a6 0xf7c293806f0e02))) (q (q (w 0x292a128c2510182 0xc9436e87730f76 0xf7e060870100de 0x1cc2128c251056e) (w 0x11cc46242b786ae 0x2c14782550d2a 0x1c744e580c4851f 0x149431943578182)) (q (w 0x16241b586bd0546 0x11f423f87310e22 0x1bc4e58701101a 0xacc2b1436b81c2) (w 0xace2a3875b0b46 0x94400580c106d5 0x141428f436b86ae 0x1d9c15c86f90302))))) (q (q (q (q (w 0x1bf454183210f1a 0xfee1a986f10dee 0x7dc1708a690d15 0x8ec388833b066e) (w 0x113c25985590a5e 0x1a0c32d85ad0c1a 0x1bc39883270d42 0x384222844106a6)) (q (w 0x182c1fd87430546 0xf4c4e98183032a 0xfdc22083dd0152 0x2c070836b088a) (w 0x944060806f06ae 0x6021abc05307be 0xb0c0b78061146a 0x35c14d8a670572))) (q (q (w 0x250c1e585890d7a 0x1c443dd847d08fe 0x1dcc40687650e62 0x1bc0058255064e) (w 0x30412883570e02 0x35e16d800a8183 0x35c38e844b0181 0x1bc12883df06ae)) (q (w 0x96454340c18e4e 0x35e39887430e72 0x242a128c5810181 0x1fd439c425587b6) (w 0xe3c39887430176 0x11e434a825484b3 0x964406847b0dba 0x3042be869f0cce)))) (q (q (q (w 0x1bc12883250dba 0x96606f8a8684ab 0x112c38e82bf1216 0x9440608255088a) (w 0x6f40f782b284ab 0x22ac20783cf0c3a 0x1ce4250847907ba 0x11ec2d6868d0e62)) (q (w 0xacc52141bd8756 0x13cc26381f50aba 0x6f41c7852309da 0x1a3433383cb0756) (w 0x1a7c40687650942 0x1cc43a187390b5a 0x1c44287857d1272 0x14c060825104aa))) (q (q (w 0x1a0c06b41bd80de 0x1c4419086a10cb6 0x1114225871d0afa 0x15e4060806f037a) (w 0x182421e40c18182 0x2034222844b0d8a 0x4bc36b89430dba 0x2a2206bc11300de)) (q (w 0x6f6005812b0dae 0x1e7c381831f0bed 0x65c0de844b0cf2 0x1c9a0cbc0c100de) (w 0x4bc06b84030376 0x35e06081970012 0x112c1fb84b50e39 0x6ee0df8726832f)))))) (q (q (q (q (q (w 0x65c38e80a706bd 0x1dcc3dd81bb0896 0x1bc06b83250dba 0x35e06080530a1e) (w 0x3040cbc04d072d 0x24e440641bb81ae 0x6ec005812b1286 0x10f20dec0c100de)) (q (w 0x6f4222853504b2 0x6fe4dd800a837b 0x35c06081bd014e 0x60c4e580e681af) (w 0x272c1f482a3052e 0x6ec005809f014a 0x39e060806f01ae 0xfa407382a313a5))) (q (q (w 0x272c00580a50e4e 0x6ec06b80c100de 0x3bc05383f681af 0x3040dd80d70016) (w 0x39e099893281af 0x1c443e780bb09a5 0xe5c36e40ef8e02 0x44c026813101de)) (q (w 0x87403081a48377 0x1c443e784d3038e 0x1b743b987010f76 0xfcc005812d01de) (w 0x35c07381130376 0x15fc06bc0c100de 0x1c74062872681cf 0x7e2062c0e71396)))) (q (q (q (w 0xe5c06280e71396 0x312073c0c1009a 0x2c053809f1206 0x35c2be80c101ce) (w 0xada06bc57b018b 0x1c9c2c3876f0a4e 0x39e38e83250dba 0x1a3c1a6834f1389)) (q (w 0xa6c2a182a30aaa 0x29404f80a70a82 0x1c7422580e7037e 0x314060805300de) (w 0xa72029c0d7094e 0x6a403d814d0202 0x182417d823502de 0x162417587190d7a))) (q (q (w 0x1cc405d847b08fa 0xf2c02180470e02 0x203407787110b56 0x161c3b28a690016) (w 0x30436e83250226 0x1ee06b872700de 0x1bc19284150e01 0x113c06b86dd0e4e)) (q (w 0xa3a03dc07b08a6 0x129c062807b0012 0x6fc060407b80a6 0x11cc4e9407b80f6) (w 0x1ec05280a7118a 0x129c06280c100a6 0x3142bb80c50af2 0x14c03784f680a7))))) (q (q (q (q (w 0x1ee25089c280a7 0x1632052c3e707c1 0x1ee40c040c1800e 0x35e07083f8818b) (w 0x1fba073c8490339 0x128432c40ef8c06 0x6a626b889e833b 0x1c9a0ddc8e51125)) (q (w 0x11020dec73912e2 0x1c12012c0250042 0x7040c041bf82ce 0x5cc40287e103f3) (w 0x9462bb86b71102 0x105c1e586750919 0x2f4324843d0936 0x59c42a86990c72))) (q (q (w 0x1ce43938711072a 0x15dc23d82510fce 0xe543fd4255891e 0x95439c8727137a) (w 0x1c042bb847b064e 0x94424742558af6 0x96623086bc84a3 0x107424683b30a29)) (q (w 0xf443d0428f84aa 0x1ce4393873f072a 0x11ec3f3828f052f 0x94412a84450aee) (w 0x9444de829684a3 0x954222857708f6 0x1ed2128c57b0e02 0xecc33a42558316)))) (q (q (q (w 0xa5e1e88722851f 0x55214ec3650921 0x5ac36641398272 0xace3ba870a82d7) (w 0x1ce215bc31f13e9 0x193a15fc6d3103a 0x68c475411b8236 0xc961ee885085b7)) (q (w 0x4421a6c3d10e65 0x76c10243578062 0xd9c0d184c4840b 0xf1c1ca834c86bf) (w 0xc241a2434d8792 0x10d414d436582e6 0x253c070800a86cf 0x135c46b436b8542))) (q (q (w 0x87436e43b3942a 0xf7e27188d487b7 0xf7a1f0c2cb117d 0x5f427182d111b2) (w 0xd9e1b3854082fb 0x14fa1f3c3590861 0xe7e1cf884304d6 0x872011c0230355)) (q (w 0x27a21f4c21b145e 0xd021f9c1551032 0x12dc0c083f7860a 0x3021fcc2c1062e) (w 0x9d44ca40218042 0x1872060c84d14c6 0xb5a1fdc45108aa 0x15fc472440384ea)))))))) (q (q (q (q (q (q (q (w 0xcdc151861a881b 0x92c4e942b7856e 0x103e07087d68497 0x10561e6847f0935) (w 0x81618680590409 0xa6c21e826f1329 0x80610089b08837 0x168221ac4370ae9)) (q (w 0x24c30a4437817e 0x21c30a4093880e 0x6c448240878822 0x844045803f002e) (w 0x179c0ac81570426 0x2222208c2630ede 0x17c412241b7836e 0xcec2088338848b))) (q (q (w 0x106c2b944118c22 0x1146035815a8837 0x11ae0a287490221 0x20a237c5c702b5) (w 0x1d8a084c1090e92 0xc7c47144738bfe 0x123e0e78718891b 0x12461e887c30939)) (q (w 0x131224bc0530e1d 0x18dc46744b58342 0x14561f1847689e7 0x1cda077c0ef1219) (w 0x1e9c0c0451f8942 0x14fe11f86fa8a7b 0xbaa2a4c66f0a01 0xf8c21845558f4a)))) (q (q (q (w 0x13e41f986f48ab3 0x212c1be84be87e7 0x1ec42d3855a89f3 0x18dc218455b8d46) (w 0x15ce487869e8abb 0x11dc0ad83c10861 0x163601680808b13 0x1e5a2d3c8010d45)) (q (w 0x236a017c02f01b6 0xb2c2a745b384e2 0x15b420185748a9f 0x874011821a8807) (w 0x12c432e86a28047 0x95e05482568adb 0x198a2e3c22b0f61 0xa0451945db836a))) (q (q (w 0x169e1ca85a68503 0x55c0ac80cf0229 0x101401e8614822b 0x29a446e8855011e) (w 0x1eec0ab80130c82 0xdcc08c86910ee6 0x18721b9c5a9101a 0x191a2fac4470892)) (q (w 0x58432945f78c4e 0x9e40c046018642 0x1f9c49c869e8c07 0x1c8c09386fa8c13) (w 0x185e11f87188c17 0x10bc218840507dd 0xbfc51c81568c3f 0x1dbc06782a50552))))) (q (q (q (q (w 0x161c3ee87b10e9a 0x1672319c32f0fce 0x54c51582e905fa 0x17e45088a548c6b) (w 0x16ac11b86350d22 0x18d619787e70b0e 0xbfc154806500d2 0x183419c833b0c66)) (q (w 0x18ce19787e70b5a 0x42a31cc1e50439 0x20a039c10d00e6 0x65c0a2410d82ea) (w 0x1194005828f00ae 0xd9a0a2c52501f2 0x284c32441978af2 0x12741e5814086cf))) (q (q (w 0x9e42b8844506ce 0x7ec0ca818104e2 0x5b416e83150fce 0xc540a286bd0386) (w 0x26842d9827705ba 0x9ac14d82790ae2 0x7ec0ca818104e2 0x12842b641418e22)) (q (w 0x79419087430e72 0x1c440a087010af6 0x131c0c187310fce 0x7ec0ca81810b66) (w 0x38430c871c8283 0x1dbc0af41458016 0x1d0c25084b10cbe 0x79c39c84a7032e)))) (q (q (q (w 0x1b4c07c86bd028a 0x23dc18788050e02 0x15c426380bd0282 0x9ac13c85b30536) (w 0x60c0ca818104e2 0x7ec0e3873105f6 0xc6454883128283 0x604162829905de)) (q (w 0x5060fd81411492 0x1ad20a2c7e7152d 0xd1c53d415f82ca 0x1134466416d82ba) (w 0x1a843d687430e4e 0x2f438e89390fce 0x94c2c080e301b6 0xbbc1a040db8de6))) (q (q (w 0x26f400e41978432 0x94c1fc801d8dba 0x1bcc4dc80db032e 0x156206dc291052a) (w 0xc7c388419786b2 0x20c43e6842c8387 0x1f9c0e1877283cf 0x78c14a821884a7)) (q (w 0x9ae06d806d01b6 0x1b7213bc4190801 0x3dc4e8426b84d6 0x4bc02881430172) (w 0x5741a1816d099a 0x512028c29101b6 0x14413580bd0682 0x9dc2b840518522)))))) (q (q (q (q (q (w 0xbc402840db9196 0x1dcc3dd80ea80a3 0xa6c11a867a81d7 0x118c16b412f817a) (w 0x226c2a686a7142a 0x11a20a2c17b02fe 0x2854531841f0fbe 0x9ae195846e82db)) (q (w 0x9de0c08195147d 0x28a42a7896b13f1 0x25ec037424d849a 0x4be097869080df) (w 0xa7a148c4bb10a5 0x112c24c405180a2 0x1460288298852b 0x35a14cc64b1271))) (q (q (w 0xca43b840d7800e 0xbbe193889685af 0x178a178c58f132d 0x162c0294315864e) (w 0xa761a5829c80a7 0x23ea18fc32d0bc9 0xcac09c432d864e 0xd0e3f384968273)) (q (w 0x45215bc591056d 0x164c28841158656 0xd9e25b839e8657 0xdca190c3210821) (w 0x1f9c19c4373864e 0x155c0294339865e 0x956194825480a7 0x1242194c17f0765)))) (q (q (q (w 0x163c54e439f8b1e 0xd9e16083668767 0x1b621fcc4d71239 0x51649f8383028a) (w 0x10ea1f3c0d307cd 0x17b411944118a72 0xe04148441f8b96 0xc5c47a85dc8523)) (q (w 0x26e410f438180de 0x6844ea890710be 0x7221dc06f0582 0x1bc160829f12ce) (w 0x27e414f80a10016 0x208a226c06f0582 0x2c39f80e10c4a 0x14dc2bc89430536))) (q (q (w 0x57413b896f1546 0x17741a3838104f2 0x25b40cf819500c2 0x7421d82c1089a) (w 0x1b6c2ee40e180de 0x654037824d0302 0x38400e843b089a 0x93613c834081c3)) (q (w 0xb044b680e112de 0x74226806f0876 0x15dc126853a81c3 0x11344b680e10afe) (w 0x1bc160801d0876 0x740ca838081c3 0x9de03782c100a2 0x25b40ca82790189))))) (q (q (q (q (w 0xb042ee80e100da 0x77418c40c580de 0x5cc0628a490432 0xb0403685dd068e) (w 0x12e413b80e100de 0x25a400e40c5937a 0x76062806f0582 0xb0402882490681)) (q (w 0x17ac3f040c580de 0xc5c013857f018a 0x7403782c100a2 0x31652b83f8804f) (w 0x74160857706ce 0xc7a070c06f0bba 0x1ce405d83150eee 0x9c380806b01c2))) (q (q (w 0x5742ee82fb040e 0x60c03782c1068e 0x38610380e083bb 0x1edc30287bb0979) (w 0x17741a382fb02ba 0x9c38080e10e72 0xa7c05e89f9046a 0x38603782c103ba)) (q (w 0xd1c1a082010db5 0x1bc16080e10dba 0x274c38e41dd803a 0x1bc16089b90016) (w 0x1af433f87428403 0xd3c28685770afa 0x1484100842708d2 0x111407c806d00ea)))) (q (q (q (w 0x9e414d84e110c6 0xd0418c8a2d0b66 0x38436e834702ba 0xa6403782c1004e) (w 0x220403081dd003a 0x50200ec06f0582 0x7410f821d033e 0x38436e89690682)) (q (w 0x148200ec06f0582 0x250c0de402792e6 0x24e400e895a80df 0x1424476815e80eb) (w 0x30c37240e182ba 0xafc39340f98d66 0x7761b181bc8283 0x4ec09b80430299))) (q (q (w 0x7fe0ff8146826f 0x1c9c380806b0001 0x5d408540018e72 0x8060b887848217) (w 0x27020d3c203034d 0x77c0114203824e 0xd601a807c8493 0x1c9a13bc0470275)) (q (w 0x1cfc4928299930a 0x1c2c155873c8537 0x12041b942bf8dd6 0xc56512873e8583) (w 0x51a18bc7cf0e01 0x5bc00f4137826e 0x1d0a00fc07f00fa 0x1b9a03ec2ed047e))))))) (q (q (q (q (q (q (w 0x1194453407f81a6 0x10743a4851a8633 0xdce1e886fa86cf 0x10b4215835900fd) (w 0xfc0f8848a80ff 0x108a1c0c2e905ce 0x211a1b3c4d706ce 0x13921fcc3590942)) (q (w 0x73c269441d93c2 0x1dfc40987ee8847 0x17042d285bf0f46 0x10ee53786e48857) (w 0x1c8438983f90e3d 0x7436143f98e4a 0xab615682b50d7e 0x126c3ac84490905))) (q (q (w 0xab615686a8856b 0x255a226c5271145 0xed41c144638596 0x128437b446f927e) (w 0x255437444918df2 0x126e1bb8086892f 0x22a20ecc5df03b1 0x27921d2c041074a)) (q (w 0x70449b44b78896 0x230a14fc29f0542 0xd8c40442a1800e 0xae408344b98d7a) (w 0x14478898c820f 0x8c0fd81ed123a 0x279215cc34111ca 0x8ac19781c30ab6)))) (q (q (q (w 0x245c0d18a068387 0x13040e084e889cb 0xdf420888728383 0x1a9c426852306a2) (w 0xdf626b846f113a 0x7e2201c3890805 0x7e61a3880510ba 0x28e21f4c3e9138d)) (q (w 0x10241f744118636 0x11f41e7861c87df 0x10541fd880d0eca 0x11da288c7730f36) (w 0x19040908691011e 0x3342c444778ee6 0xf4421443e587ca 0x10dc1fd44298766))) (q (q (w 0x146e26b8a18886f 0x14a292c17111d9 0x17e20cfc19f0342 0x1f9c348869705c2) (w 0x18c430f4537865e 0xb6c1b487ca8a73 0x14ee00e871085b7 0xc4a2a7c12702b5)) (q (w 0x189c4a6431394ae 0x244c51882e68ab3 0x156e11f85ff0b56 0x112424a83910785) (w 0x18a41ac88310862 0x14c21c8c7730c6e 0x11fc32640918122 0x15e43a143c388fa))))) (q (q (q (q (w 0x15b62c5849c88fb 0x62412082390fd5 0x16141458289030a 0x257423181808313) (w 0x2ec4bd87e710ba 0x162e2bd87428b13 0x135c4b241898312 0x25ec0c1818b0e62)) (q (w 0xfdc3f3458f937a 0x17b411987d287ef 0xfdc0c081ad0b96 0x163c145828d04ba) (w 0x1f9c19785850ba6 0x143c0ae87390396 0x16942c489bd0176 0x6b41518188835b))) (q (q (w 0x62605d87390b4a 0x5740c485c10979 0x7437741898b12 0x1d0a12ec7e7035b) (w 0xf741a9857b033a 0x1f2421e84410a86 0x1e4c23087bd098e 0x143c3f386bd05a6)) (q (w 0x1c7406180bd12f6 0x26f412e818901a6 0x28ca0c4c0bb0e72 0x23dc3f3419d8cc2) (w 0xd4450e842e87ef 0x60c261881106a6 0xa8c2ff87ad0ec6 0x1b8c0b6866d0cd2)))) (q (q (q (w 0xdf418c84ef0e3a 0x127c255846f09f6 0x135c0dd851d0a46 0xc7a0ddc7e7003a) (w 0x1cc40c5806b02ca 0x62439c897b0376 0x97435e80c3040e 0x4642aa86c08313)) (q (w 0xc1418787010da6 0x6ee17d825d0fce 0x1f9c4bd88a10311 0x228c1a84189937a) (w 0x268a187ca2907c2 0x20ea18fc5fb0cba 0x21e449f83510832 0xf7c18781810a0a))) (q (q (w 0xf863f38189113a 0x15f439389e101dd 0xd0438082fb0622 0x6042a685d30e86) (w 0x159c271830f06a2 0x150c12e818909c2 0x3be3f383e10e3a 0x1df42e1879d1241)) (q (w 0x9740ae83cb00d6 0x257426f87310e3a 0xc3e3f382790302 0xd0420cc8270fcd) (w 0x1f9c0c480ef10d2 0x10bc1878522885f 0xf840c480ef10d2 0x1594434891c81df)))))) (q (q (q (q (q (w 0x3be0c480ef0ad2 0x1f9c20c824d0301 0x5fc2bb8552849b 0x138c28e430f869e) (w 0x3bc281830f049a 0x10642b740ef8312 0x1ac2a7424d81de 0x17f43dd8727061f)) (q (w 0x62c2c2823f051a 0x15f42bf870104ba 0x3bc20c8a150e62 0x15dc3a143e18312) (w 0xf860c483e1085f 0x13841a7883d08d1 0x9363f38419049a 0x9343de80c30d79))) (q (q (w 0xf84077841904ba 0x227423286b0849b 0x15c412e83e1049a 0x1af2126c0ef0832) (w 0x119408e871d0192 0x8fc2b88727113a 0x3bc2bb87430afa 0x1c0412e87310316)) (q (w 0xc4436982fb0ba6 0xd040fd84a9075e 0x6242828521127e 0x244a064c7e7049a) (w 0x1c042bb8743063e 0x131c398818b0afe 0x974282893f10d2 0x324151824d0312)))) (q (q (q (w 0x2f42c2830e81df 0x1c742be87270882 0x1eec259835301de 0x244c2fd85fd0cba) (w 0x15fc2bb87010e86 0x62c06482a30ad6 0x21a449f84c70e62 0x62412e824d0a0a)) (q (w 0x165a064c97b137a 0x7e453c40ef8b0a 0x295c011411d868a 0x87400e83e88313) (w 0x7e63f380c90dba 0xa2c15180c50681 0x30c0ac85c10b4a 0x135c23783190d7a))) (q (q (w 0x60c4bd815d03f2 0x1b7410e80610436 0x9743f385850192 0x25740c48418818b) (w 0x740628347068a 0x32436e87e712f6 0x63c11b40c5937a 0x7ec4134189830e)) (q (w 0x3144bd8347068a 0xf741cd418f8fce 0x6242bc85410e4e 0x1f143a182ed046a) (w 0x4e42df842b0f46 0x7bc0ae81c702aa 0xa8c39c81db0e02 0x129c398851d0ace))))) (q (q (q (q (w 0x30c0ef81fd127e 0x7ec1a082d30d7a 0x161406486dd018a 0x26f40c7825d0fce) (w 0x26944a8413992f6 0x17ec3e0865d00c2 0x1c040ae877f047e 0xa8c0ef873903b6)) (q (w 0x24fc398851d098e 0xb4c35e80c303fa 0x1b7406281fb0682 0x63c12e87e70192) (w 0x11f4393418992f6 0x1c0409c81270312 0x31406486dd03b6 0x180a0c4c9bd0273))) (q (q (w 0x10641a0857107be 0x77e3f389bd12f6 0x1eec3be89a701dd 0x71c11f82e70c0a) (w 0x57406486dd018a 0x3be0c7825d01a6 0x77a0f7ca5307ed 0x7bc06241898312)) (q (w 0x77e4bd80c90dba 0x5b40ef85770571 0x7409c84190682 0x25ec3f380c90dba) (w 0x4642aa881e82db 0x1b4c17d81df0e02 0x10640b880d30682 0x4e40b6815d04ba)))) (q (q (q (w 0x71c4bd89bd031e 0x5b63f3871d018a 0xdf42bd84190571 0x5b44de85770272) (w 0x1f9c06486dd003a 0x6ec0c040c992f6 0x624230817d0d7a 0xd0406281c70192)) (q (w 0x25ec3f381390832 0x314077871c818b 0xd0417d81df0e02 0x25ec3f381390832) (w 0x3164de80c90e86 0x1c2c159816b0e99 0x1712064c0c50df6 0x1e1453f40ef818a))) (q (q (w 0xf9209cc15d14f6 0xa941c0416d8242 0x13a0bec1b3047e 0x149c255404f80da) (w 0x626062833a80db 0x12720c7c5270801 0x31424c41bb818a 0x7be062856283bf)) (q (w 0xff20fcc0c50abd 0x31428941fb8a4e 0x9762938582849b 0xcda15cc54d0e85) (w 0x31428c430f818a 0xc7e06287988633 0x1fb219bc0c50fb9 0x149c3ff433b818a)))))))))) (q (q (q (w 0xdf6062880c869f 0x20821c0c0c50bf1 0x31441a43af818a 0xf86293887087bf) (w 0x18821f2c6a70e85 0x3142d643e9818a 0xff6062876087ef 0x161a200c0c50ac1)) (q (w 0x3143504419818a 0x119606287728857 0x1c62234c0c50d45 0x3143484499818a) (w 0x129e293888e893b 0x1a921c2c5270709 0x31450944a9818a 0xc6e062831a8957))) (q (q (w 0x2252259c5271215 0x3143b244c38a4e 0x138e062876689bf 0x19ea281c0c50b51) (w 0x3144ef4505818a 0x146606287f68a27 0x5da2a0c0c50e99 0x3144884177818a)) (w 0xa9b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4746623645330876234133825697210400),(1,220453289410566),(14,1581239),(15,7674741843358534189196),(16,1089990971020664967),(17,1035927981598785704),(18,118761685377159),(19,16175169748),(23,6752269527285920596103),(25,7969898769480768733332),(26,62871522074278510717927558),(39,7453272829182474403979),(40,1121499123901980838),(41,126456119214201),(42,4722911475605067776056),(54,15705333875),(55,1558374128561651738),(56,1414234198319259698),(57,7969822186296669536399),(58,63),(61,13355960682153648021546),(62,11585645181838706425882),(63,12618608874393092939858),(67,28110329535413350150782982),(72,13651108582383788711955),(73,28110587807869520008265734),(76,8117414157133615882380),(81,972895730300936330),(82,34759827421229969580310534),(93,128655343083563),(96,9187568552323835429075),(98,129),(99,74962256293718160435437736),(100,72542633564357355064770608),(106,25993897478173524536410118),(107,1035948325248360595),(109,9187568539678109270162),(110,968358042658816138),(112,126455179427873),(115,8929264587446643253417),(116,117659959230615),(117,4722776344524556075022),(119,34088014839834),(124,981884784526180375),(131,55315034689386229911437448),(132,66799055180945065252061320),(133,7969862735735947444372),(134,936854835633946760),(135,7969817691493806317718),(138,15090724712026558668814),(141,1288079524898250777),(142,1085496166010282144),(148,3320675157441081655311),(151,455617247535913049483471224858),(155,544759510679549847462585991314),(156,11611078689),(160,1558374128561651804),(162,75264598474126657528004790),(175,126454038577185),(180,72541305245646266141704254),(181,1080949679992610849),(182,104584702257691367991394323),(187,111234457600773039487164461),(188,222104838832168),(190,52174531574125303540517569615538561070),(196,11806208975238511067168),(199,981901281160478835),(203,12618090917005437362198),(206,960749673774033640112840310822),(207,100617059360889),(210,10552375365458622414862),(211,72846414748439485005226118),(212,9187564043226314383574),(214,1581110),(219,36271648864101102483046444),(220,1053944579802652841),(221,193519952724000),(222,1558374128561127450),(223,119859653066785),(224,9150666051479267647654),(225,38690090848684714022527008),(234,17531121683048928624328710),(236,14905446625006609326090),(238,1558374128561897564),(239,193520221224992),(240,842269349062525062),(243,6937183316949163393809462680076310),(247,1693419987324829752),(252,1693419988130267192),(253,981902380739747955),(255,544751652587908354480348020884),(256,106114483200153),(257,1558304301049856059),(258,1062952328142102685),(263,50179614501320403205255507223513284614),(272,96218408665131),(280,4132304886632685076520),(283,17833685210871661313736710),(286,58337054090517623562469515),(290,14757908699015465558034),(292,8671005642625088069800),(293,968375087236817043),(294,1657386792527921232),(296,133605495619799),(297,28724166703),(298,4722830383870988599310),(299,1089987120515678387),(300,136903762042904),(302,128657491705971),(309,576490990618198030),(315,981886983751221391),(320,59822521210098784730594229708680224808),(327,16175046861),(328,131957033328807),(330,12987084355170455969824),(331,131956025802833),(332,15705260107),(333,1504334232642338830),(334,118210990121095),(335,8597025012095827361942),(336,8929061901823173116039),(342,702645112874147868),(345,8855301932278463569979),(346,1010265462251754731707113406493),(347,792351447360743394244156686368),(348,136905641074802),(350,73148498570861897797746822),(351,9150666030035837517881),(352,576510784042172445),(362,136901614207129),(363,11142297321521979711530),(364,1116994424628682904),(365,8560329699376321978543),(371,1414163272303001642),(372,1414163272303001626),(373,1414163272302936090),(374,1414162721943142426),(375,1288061931168702478),(376,193521630511136),(385,2250764014361208225820),(391,11806208975238779568160),(393,75264524642091273853288628),(394,226515502202912),(395,102265050898493),(396,1657386792259289136),(397,11806208973589042167833),(398,544971292731113504),(399,11806208974139200765984),(400,130870942632526845019684878),(401,8486484121854260568154),(402,972895727079022663),(404,9187568552323835166893),(405,36574175403855696391241760),(406,576510784042172438),(411,34087008124942),(412,11806208975238779502624),(413,13872496542212319518776),(414,1504264404861640718),(417,9150620994039631102016),(420,220457719136328),(422,12323506033797517328398),(423,1121523865061326963),(427,7969822195093433688212),(431,1040455773166362759),(432,14462706768234112671750),(433,14631256091),(434,12953542813),(435,9187568552323835470024),(437,7932924208295196278922),(441,131953878245434),(446,50583440965664),(447,316949224269467305101136216096),(448,279253966913945622),(449,136905372786896),(450,136903225057395),(451,11585037213481465954351),(452,14564253847),(453,12953518113),(454,11142315338119512449038),(456,316943783254611695745219346438),(459,11745443979),(461,1558304301049856011),(463,508955141102370830),(466,32039854998553744164143110),(471,3394610785512663023642),(472,121510599155912),(473,62128313057312),(481,213311497658440),(489,8929174493463661822102),(493,11409670190),(495,48384350666807),(496,8043753311868605218931),(498,9187564043225643262066),(499,1540287703248683063),(500,3357699279667662995518),(502,34457559077345613054541842),(503,12470525977662262501394),(505,86446239720617420114886678),(507,3383358),(508,7261716727097430492021553269448794),(509,224306345377817),(510,544999332492329016),(511,8043744303020015943879),(512,931039717331005828323848421448),(513,616564264604325957923587162263),(518,136905372426409),(519,972895731307700371),(520,53171716140775940716398939242125008902),(522,1585337443686129696),(524,3539006),(525,616567288136468207895427080342),(526,119859250954267),(527,4132358931477682290728),(529,4722848401019082498074),(532,100949475293829449035997198),(533,3440702),(535,1925234),(538,9187523502031762817175),(539,3283862732437419278342),(541,981886985562406939),(543,968382781602865235),(550,1121528812863561843),(552,1288063581442752534),(557,118211795427475),(561,1121502422638174368),(562,3506238),(563,1117020815256895700),(564,3473470),(565,4239479217460481894408915371786376),(567,136905372786893),(568,1277985),(569,1950106471165780006),(571,4722776351121827168275),(574,1794162),(577,224306613780509),(578,824194469158314016),(580,121510733349021),(581,32038452888361113923944458),(582,508942496047685664),(583,4722848400468722704410),(584,8634112156672665083962),(587,8634112154473641828406),(588,32438948806682),(589,230281330858954635311359008774),(590,34087008157718),(595,8523377665534265466995),(596,4243215057748501389374),(597,3383355),(601,569508639874179046496250413171),(602,1040455772025577647),(603,544983389036855328),(604,86446239720615222769598496),(606,157233317150742),(609,6863013045421294633075),(614,12886179873),(615,13208413748962376736809),(617,576493741612023834),(618,297139463225581012236298698758),(623,48383880839200),(625,4243233078742872473638),(626,9150666051479267565703),(627,6936682921528952782988),(628,9150666051479267508390),(633,15827824379233628250182),(635,1572897),(636,1044962122311319761),(641,50582904094752),(642,32989308665882),(644,126456722931745),(648,15053119674931237617689),(649,40686628356110),(650,12765664862997775466522),(651,4362567736),(652,481918149437308975),(653,1121528814071767211),(655,9150638968851158327395),(658,106114214764697),(665,16644751449),(666,14362288217),(667,19647332230746032105062422),(668,1010262439420710375717817466898),(669,1499200),(670,1058444880223993998),(671,8855274888140710928435),(672,292768064666468384),(676,1747458235386396716),(677,112443752355270242096021554),(678,279249568330498086),(684,4722848418062922203198),(685,130872676851656352961331255),(686,1932092074401251350),(694,1585333595194130464),(697,4722888963653842223154),(709,1532018),(710,936836693692104839),(714,213856219643910),(716,216055242899462),(717,11141234734),(718,213308745809960),(719,222652312666118),(720,224851335921670),(721,224853617901608),(722,3449143),(723,4722852930459380727850),(725,3547451),(731,3514649),(732,3547417),(733,34456525915544701768908806),(734,3383583),(739,38689795484596856347287584),(740,15717659162145441464860687),(742,220455571390504),(743,7504788693721075031186426613301288),(744,3186983),(745,106115422945453),(746,17531343052985563827470346),(749,33853797224871843798065196),(752,3383599),(755,3547439),(759,3186995),(761,136905372598441),(762,224306345467980),(763,38689574294820702671994942),(767,3547447),(768,11806492703664504242205),(771,1693419988129865753),(772,3408064),(773,1080983769819512859),(775,3088705),(776,3547457),(777,3318091),(778,3099395317538511470598),(779,4722884429266077171738),(781,127005942538286),(782,224306009833544),(788,3514703),(790,3431499767861029175324),(793,2398355985198423080992),(794,10801235121241416860097930748334522374),(795,3514711),(796,129205167054990),(797,1121523862846480534),(800,3514715),(801,106115557032093),(806,213310893555784),(810,8195009592078595304595239553302568),(813,3449191),(814,3481959),(819,3416427),(821,3481963),(832,9150639005139001606187),(833,3449203),(835,130304208887976),(843,4722659250934311747616),(845,1639371844329496620),(846,16174129257),(867,4722830383871055749134),(877,103915594293390),(886,1117010367546597430),(922,183623811121199),(931,1504264404861640778),(932,14832836817),(935,106394622792095409355063328),(937,767614100285683728870908674075),(938,119311441690777),(940,193519952724033),(942,1035947773545725979),(943,1288063580033433607),(945,1396163716999208998),(948,1080983767806246939),(950,9150666051479267770566),(951,3547423),(957,102266795728959),(958,1288077325875019790),(959,11437499272096421175318),(961,11437526296992653131814),(962,106114483224733),(963,193522167259168),(964,1396163716999209010),(965,118211527385238),(967,157233853964302),(968,1044962122311065775),(970,106115288629401),(973,3514721),(974,3481935),(975,102814874558598),(981,3481903),(982,3449175),(983,13577844094016550699079),(984,4722659250934043246624),(985,2547999),(989,3514655),(990,1121530462063755417),(992,2066283061724913541134),(994,3416411),(995,136904835915888),(1004,1117025214578606248),(1005,100617059377294),(1008,132506856521900),(1009,8486484158686758821927),(1012,1918659564040838266886),(1013,32340684347767820887670790),(1015,11585073225236054728730),(1016,3416435),(1017,91277847263391892178780174),(1020,118211594215559),(1026,12953493664),(1031,3357685765020355543046),(1033,12952510521),(1034,96218677207186),(1035,130307833176236),(1037,869298094524833945),(1041,193521630543904),(1044,1085494518957400233),(1047,4722762847470307754006),(1048,4722830402015614976022),(1049,1396146674501828630),(1054,12953518233),(1055,109413756493959),(1058,1288077325875019802),(1059,13208413754460270772294),(1061,1044962122311319752),(1062,1121530463808970968),(1063,108203104088588605979025455),(1067,16175169741),(1068,9187514494833447813320),(1069,1121530461929537689),(1074,9187564043226314358984),(1081,1085494518957662409),(1082,224851335962634),(1083,1121523315976626377),(1086,972895730301067417),(1087,183624683593798),(1088,12953518237),(1089,6937411063155642406598053234081868),(1090,118207567044679),(1091,1630361895557636173),(1092,36271648864101102147436584),(1093,136354877808745),(1094,1540287703315832914),(1096,132506654998729),(1100,1540294300318351379),(1101,136905372631213),(1102,136903762043084),(1103,1044962122311344342),(1104,16711688345),(1107,1121523865061171353),(1117,779210707002572936),(1118,1085497818096500936),(1120,1842034374364004401),(1125,1089990971155439762),(1126,12618090910408166268950),(1129,1121528813870399686),(1135,224854087524358),(1136,1747432393037717551),(1138,136905372811433),(1139,1819489987075645487),(1141,11745411207),(1142,106114214789273),(1143,3506241),(1144,1049465169229701254),(1145,127005338452137),(1147,106115557187752),(1156,8523413684433464967302),(1161,11437499272096421175334),(1164,1121528813870399654),(1166,1121528813937164460),(1167,1657395039200673840),(1168,1504258906229702670),(1171,936861433173614728),(1172,1245217),(1173,1080966175620202523),(1174,164378196393990),(1176,12953551001),(1178,56826413423925238221193362),(1179,842273747646120104),(1181,1040455773099180166),(1182,1035945574924869696),(1184,995415378779332754),(1185,14631010397),(1191,968374537145409671),(1192,13208386729564038815782),(1193,56826413423925238221193367),(1196,12550791307),(1198,136902151053472),(1199,127008761045127),(1201,96218677297287),(1204,127005942538415),(1209,16174973137),(1210,131957033476281),(1211,13355929156955920621615),(1212,1121523315976298665),(1214,118761685573767),(1217,136353804386393),(1222,11745411211),(1225,128104850071694),(1226,134706416476340),(1228,119311374590104),(1229,1067481767030939814),(1231,18438258805648117498970122),(1234,11745214503),(1236,136902151209129),(1237,1841985993033531402),(1239,15435751495),(1243,12953551005),(1249,1630361895557619754),(1253,1523775),(1254,34155253821948813988233265),(1260,1121529363692978356),(1266,544983938792669216),(1267,8633913992245572591751),(1269,183623408468015),(1271,106115489857593),(1275,1819518574713471015),(1277,118207768879242),(1281,15975425339125202829350),(1282,10847144907794660253719),(1283,74962256293718159898493070),(1284,6936696433977169445003),(1286,106115221422141),(1287,1914089222441812010),(1288,213858971246598),(1295,11744403471),(1296,11745411087),(1297,106115020071065),(1299,96218677100583),(1301,213858702778378),(1302,12953493683),(1308,2176950012070290743302),(1309,222654258888719),(1311,1053944579131539622),(1314,4722848421910810181674),(1315,1010267275345448851108805279782),(1317,1288079525166833696),(1319,9150404801458388541468),(1320,103916399558813),(1323,1121528813870096557),(1327,4722884429816101527578),(1329,1121528813870317752),(1330,981902378725490711),(1331,1288149352677900302),(1332,4722776352771094609946),(1334,8117414164280642871450),(1337,65288783476248604570755222),(1341,12886147105),(1344,1117012566838542363),(1347,16644243545),(1349,12953550881),(1352,136902151053469),(1354,106115355836585),(1355,70371898556438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a2a7c0c50d8d 0x3145344553818a 0x134e06284d28aab 0x297a2afc0c50e9d) (w 0x3141bf4561818a 0x156062805486ff 0xcb20b4c0c502d1 0x149c010432d818a)) (q (w 0xf4e29383d28043 0x39a15ec5270579 0x9443a140e78a4e 0x956062825484a3) (w 0xca2060c5270181 0x31420a43298a4e 0xc860628320882b 0x1ec220dc5270835))) (q (q (w 0x149c4ca4563818a 0x15a606286008acf 0x20c22bbc0c50c2d 0x3145224579818a) (w 0x160e06285a68af7 0x17da160c0c50581 0x31414a4585818a 0x31429381e6852b)) (q (w 0x9ae062826a83cf 0x1d0a2c3c0c5105d 0x149c4ec4145828a 0x36e29380da8b13) (w 0x232a097c0c5025d 0x3142b9458f8a4e 0x164606286968ae7 0x1f2247c0c5091d)))) (q (q (q (w 0x314075407d8a4e 0xad606282b481d7 0xd9a2c9c0c5123d 0x31421143678a4e) (w 0x165e06285c68847 0x14420e1c0c50385 0x149c1504511818a 0x104606284108543)) (q (w 0x11da12bc52704ad 0x3142ac4477818a 0x31606283908a4f 0x283a159c2b30df5) (w 0x13ba1c8c4690942 0x11a433585830646 0x71c27d832380ea 0x169e25087308ab3))) (q (q (w 0x272c234866b09de 0x71c27d85590b02 0x87a2acc4f50e72 0x7a402485a98342) (w 0x52a2d6c4f503fa 0x204c17340b38166 0x16ce2ff85ab1226 0x1d1411f8a030831)) (q (w 0x16fe3bd87010dde 0xc9c11f85b30831 0x16fc38086ef0e22 0x16b428d898d0306) (w 0x7a42ac81c70a16 0x5020f4c4f503fa 0x5064a184650c82 0x136c03a8581003e))))) (q (q (q (q (w 0x1b40d389090982 0x12402280050ab2 0x142c28683b503c6 0x7e0fe84f503d2) (w 0x16040d3c0750281 0xd2193c4f503d2 0x1a1c193814b016e 0xd2c1da801f1052)) (q (w 0xbcc40b850d0a16 0x134022804903d2 0x13d403681fd000a 0x16040a0401f8ab2) (w 0x1a1c4af800b0166 0x1b40f587e109b6 0x14341dc850b0ab2 0x7b417b82f3102e))) (q (q (w 0x1d40fe84f5003e 0x13ec2c18738803f 0x1c9c27a8075038e 0x52200fc01f08fa) (w 0x254201ac0990276 0xf544e640458992 0x13611f83808093 0x10aa04cc23f091d)) (q (w 0x1452059c8cd0f5a 0x16540928157007a 0x27941be836d0786 0x1eec05980cd01a2) (w 0x152a01ec4650c82 0x168c34286650502 0x2ce15282a90b9a 0xaac0fc860f061d)))) (q (q (q (w 0xa245028286816f 0x50602c80828277 0x11320f4c2ab061d 0x1c420d4c8650352) (w 0xa8c09741eb862e 0x7b62a986dc825f 0x140a071c0e30541 0x157423240498092)) (q (w 0x11c02b807883f3 0x4320fec75502e2 0x1d5402b81fd08d6 0x3b407b80ff01fa) (w 0x7400280e502e2 0x1401880e481db 0x63c1284031803a 0xc43218a0881ef))) (q (q (w 0x7400280e502e2 0x44411e87948063 0x1407281710062 0xd1a018c0ed003a) (w 0x3940b8803101ea 0xd5a018c01d000a 0xc44321813f0f2a 0x3ec03c40fd82e2)) (q (w 0x10c02381711036 0x394076803101fa 0x602018c01d000a 0xc406e40438402) (w 0x37629981ee808f 0x6aa072c1b90301 0x3b600e88e50a36 0xeac078849b01e5)))))) (q (q (q (q (q (w 0xd1c40280e481f7 0x288c02140e58f0a 0x4b40a340438a4a 0x10cc1ff40fd8912) (w 0x43603a841881ff 0x446032812502ad 0x21d205fc0bf1355 0x15fc036412d8242)) (q (w 0xc94298413f8b16 0x5ec1244147895e 0x1204199804882e3 0x126116822f0606) (w 0x5ee20c806b0641 0x63e077803f1455 0x16420d5c44b0ad9 0x137a097c075025e))) (q (q (w 0x28ac1e141b980ea 0x1eec1e7811103fb 0x1d423284df06fa 0xf0c1b785268403) (w 0xd8211ec0750926 0xf24124c599079e 0xcdc31480cf078a 0x552128c07508ca)) (q (w 0xa0603a82890f66 0xa2639a862904a5 0x1d438582b30b21 0x6cc2e482ee8607) (w 0x3243dd823b03e2 0x127428284d30606 0xacc36686fb08ca 0x32603a870b02d6)))) (q (q (q (w 0x139a0b5c0750701 0xefc26f423b80b6 0x322159c0750b0e 0x21fc28140c99256) (w 0x17d40c883cd06b2 0xacc2cf85a10bb2 0x127419b812300d2 0x1d423286290aa6)) (q (w 0x86c038833e8567 0xc0e035826a80e3 0x84a188c07506f9 0x1d4108421380ea) (w 0x85603a82148423 0xce20c4c0750311 0x1d40aa431780ea 0x56603a815882ab))) (q (q (w 0x56a0abc07502ad 0x1d4145415b80ea 0xc3e03a830e8517 0xa32143c075050d) (w 0x1d419b428d80ea 0xc9e03a83e8864b 0xff2199c07507ed 0x1d4215433780ea)) (q (w 0xd1e03a84648673 0x12721a5c07508d1 0x1d4254435780ea 0xdb603a84e286c3) (w 0x83a1b7c0750a05 0x1d4289420f80ea 0xe0603a854086fb 0x15521dac0750a99))))) (q (q (q (q (w 0x1d41bf43b980ea 0x15603a805486ff 0xeca0b4c07502d1 0x1d419543b380ea) (w 0xfa603a83f28657 0x158a15bc075056d 0x1d431a43f380ea 0xff603a857887ef)) (q (w 0x15ea1ffc0750c65 0x1d42c2441980ea 0x79e03a81e68857 0x15ca0d2c0750349) (w 0x1d42c8446580ea 0x603a800088d3 0x12e2075c07501d5 0x1d42cb446b80ea))) (q (q (w 0x124e03a85108903 0x3ba23bc07508ed 0x1d406240ef80ea 0x126e03a8536818b) (w 0x10a224ec0750a4d 0x1d425b442980ea 0x5b603a816c8953 0x7a205bc075016d)) (q (w 0x1d40fc41e980ea 0x13603a804c83f3 0x1d7a228c07508a1 0x1d41c844af80ea) (w 0x12de03a87f28723 0xf209dc0750275 0x1d4088403d80ea 0x12603a80488223)))) (q (q (q (w 0x63a0bdc07502f5 0x24018407580ea 0x3de07b89408063 0xb020c7c9e7147d) (w 0xb8c10842c182c6 0x179c0ab84b9862e 0x94c08687bb0c22 0x18ec15d843484a7)) (q (w 0x136e120828c886b 0x21fc22484470c59 0xd2c3ce836f0eb2 0x56226fc3330c92) (w 0x7dc2ed44e3817a 0x145c1f983cf04ce 0x59c254833700aa 0xcde1d9873e80ab))) (q (q (w 0x20cc19d82410c29 0xa6c31483468483 0xcee44283c68537 0x752254c27b0acd) (w 0xe544e184ed03ea 0x254432e834a83eb 0x140e08980ee89eb 0x65c1ac88990251)) (q (w 0x142e515859c8253 0xa0e282828306ad 0x3ac17f803b0915 0xaa411f85050aee) (w 0x11fc043448b854a 0x77c0dd8377001e 0x16dc3cd80f301e2 0x20cc14080390bfa))))))) (q (q (q (q (q (q (w 0x21e06181650f82 0x6ec007812501f5 0x3cc0aa878f03be 0x5942db87bb0f36) (w 0x14a41d7400f8186 0xd24123812508fe 0x16bc2d885ef0b2a 0x440448413015a)) (q (w 0x59407980f106f6 0x9042dd401184c2 0x49400a847f06ea 0x5543c781df0376) (w 0x16d42dc85bd0ca2 0x7bc14582610022 0x3c34985fd0c0e 0x115c0b280c3010e))) (q (q (w 0x1124223880e801f 0xd841f1816d064e 0x190431b87bb06b2 0xd641be4011868e) (w 0x22629f86ea810f 0xbc41318379036d 0x183432483170312 0x11bc44e884c815b)) (q (w 0x135c194891c81e3 0x11bc44e8a6281e7 0x3ec13a80f081f7 0x4443c381fc81f7) (w 0xa1a092c7bb0f36 0xd0410d82a30306 0x1fbc17682fb038e 0x55611f85fd0c0a)))) (q (q (q (w 0x2fc192812d06ad 0xd1c3dd81110926 0xf141d3836e825b 0x5961a38629079a) (w 0x90c157825f061d 0x1a41ae83c8836f 0xd3414b83c68377 0x1934227831083df)) (q (w 0x804227864c83fb 0xd1c3dd81111456 0xbfc0d782308483 0x7a418e878305fa) (w 0x90e07786dc8463 0xa1a123c3210219 0x250c0b4425f8316 0x574476892882d3))) (q (q (w 0x16c3c5835084c3 0x40407a80790102 0x16e19f81370172 0x2c0a681030049) (w 0x984321402580b2 0xb24130818080f3 0x24a40ae8079067e 0x22ec24480248103)) (q (w 0x96005802d053a 0x1224080878b0105 0xc409881490286 0x24a40408059004a) (w 0x960ae8079067e 0x2bc07e845f0065 0x24a403c802501b2 0x41421e402582ba))))) (q (q (q (q (w 0xd42738109014e 0x364057818100b2 0x105c07b40098012 0x249a018c137087a) (w 0xc43aa81050e92 0x29b40c04031826e 0x10f407b805b04ee 0x2401880b90206)) (q (w 0x24023833f0592 0x574494833f0592 0x984321802504c2 0x2418489308013) (w 0x13dc0b186d31252 0x9605e804c8013 0x130a018c2190db9 0x21f4163841b0522))) (q (q (w 0x8ac123403381be 0x11e167883c806b 0x192419684150481 0x1a446f404d8666) (w 0x16e4d2828c80b3 0x43419285ff00c2 0x206090835680f3 0x20e01f80410831)) (q (w 0xa32053c0d30519 0x76c36e40af847e 0x36617f831e8173 0x1b7206fc4e50db9) (w 0xf427940f58c72 0xd8c1ab403d91de 0x3f600e817081ef 0x1940ab8041010d)))) (q (q (q (w 0x21fc1e7888d014a 0x3443b787ad0f3a 0xce41a583110372 0x1061ac83fd021a) (w 0x644080c59f0bb1 0x1dfc198817c8207 0x4261668a72820b 0x2ba063c0e7018d)) (q (w 0x21fc44140af81a6 0x39e41183d106b2 0x1caa090c0d10b41 0x1a430a41318766) (w 0x21fc44c83991242 0xd643a383d101ce 0xf540dc40e79046 0xe4434e84f4826f))) (q (q (w 0x1b920a1c1c70306 0x52636f86bf0582 0x5361b783bd08e9 0x1eec0ab80610b51) (w 0x49c3804171868e 0x9020bec72702e2 0x105437f86df0f0e 0x8f20c8c3470f36)) (q (w 0x8c20edc2011456 0x4943774219847e 0x55c1ab814d0e8a 0xd8c0a6c3470f76) (w 0x5f60be86090f8a 0x64a118c01906f9 0x13442a282fd016e 0x199430e88e10bae)))))) (q (q (q (q (q (w 0x5c2d085950b32 0x644f540b7844e 0x1954309859f073a 0x299a120c21505ca) (w 0x1eec0be86dd00d6 0x5f639384f7068e 0x91e07781710db9 0x13602684530401)) (q (w 0x49c1a386410299 0x136026832c829b 0x2b61e880ad0631 0x48c08f80b70481) (w 0x179c19283470c52 0x3bc1118227021a 0xccc324878702ca 0x4342f386110972))) (q (q (w 0xc74377424180d6 0x75e49681d684c3 0x3bc30487f10481 0x98e2be817c8483) (w 0x70a056c6770159 0x36405641c387a2 0x1ac01a40d98c1a 0x1b7403581a4806b)) (q (w 0x11a43dd82a312d2 0x1bba0d2c1eb068e 0x16ac52781190fde 0x1c040f5810d08d2) (w 0x1d120d2c1a503d7 0x1c741998649052a 0x9de131806d10e6 0xc52140c4b50db9)))) (q (q (q (w 0x122413b82918666 0x59c23d817d034a 0x9de21c83d2834b 0x87c02588570741) (w 0x44c13b84791336 0x1b40b884b5033e 0x5c08081928097 0x48c08f838d035e)) (q (w 0x91c0358553096e 0x179c13f84ad0482 0x12c36e4017821a 0x143c2368745002e) (w 0x12e131817d034a 0xa8c25a883f06d1 0x1d1400b80dd0dba 0x1a34025884b098e))) (q (q (w 0x1b4287846d0666 0x5e0be82630e02 0x21cc26c84f91121 0x5e131806d002e) (w 0x1bba025c1e90ddd 0x47c05b41018432 0x12dc07781650246 0x1e1c080806b0aa6)) (q (w 0x169419986490c1a 0x98408685e70672 0x12b439c87450e02 0x5e13180170a1e) (w 0x8ac06c85e10421 0x1bfc39e868100d6 0x70c37d41018dba 0x1ccc05b84b682e3))))) (q (q (q (q (w 0x594091811f0456 0x91c2a9878704a6 0x4342f384ad00d6 0x4040b883330c92) (w 0x1b425680c70dba 0x4ea05bc01704c6 0x16742e88a1101de 0xbfc17e80cf035e)) (q (w 0xc740f4849b1226 0x183437582bf0112 0x22619c85a50666 0x31e1d687af10fd) (w 0x31c0f5813d0c59 0x1e1c41183b30816 0x1924036817d08da 0xd1c31483330cee))) (q (q (w 0x1c0425682630112 0x59c00b80b70e8a 0xa0c2b440178e22 0xccc30681190602) (w 0x5c23e817c8113 0x2de0678158802f 0x166192805906ad 0x1bea063c2e50519)) (q (w 0x88436e4101806a 0x3ac1c3857700c2 0x4342d5823f024e 0x1b740cf821e8277) (w 0x1eec0758a4b00c2 0x1c043a28727068e 0x5f60a6872682e3 0x23aa0b8c70102e2)))) (q (q (q (w 0x5c20d2c053033e 0x88c28041718afa 0x1ac50882530cde 0x25dc20c83a901de) (w 0x340d286dd0176 0x1ce4250850f00a6 0x2ee30486670e62 0x168c09d863107d5)) (q (w 0xbfc0c180cb0812 0x1e24298852d05fa 0x7a448984cf02d6 0x2ec377823f0556) (w 0x18442ff865b0d06 0x1ce408684a10672 0x5c438087310e8a 0x21f454340bb802e))) (q (q (w 0x4ee1d984450a66 0xcac06e80bd087d 0x8fc155816b0a62 0x211c1a9813b0dde) (w 0x1ce439f84a11116 0xccc34687310e8a 0x2ec19c86830cb6 0x2ee0b880170e02)) (q (w 0xb7c277869b0831 0x168c33986890a96 0xce434182fd05fe 0x6d40d784f481bb) (w 0x128423483f301ba 0x2ee05d871081bb 0x4ee05d847d06c5 0x194117822d07ed)))))))) (q (q (q (q (q (q (q (w 0x88424c417187fe 0x14c0cf894f046a 0x5bc2c641a58486 0x1c7423581ab0796) (w 0x14c16086d3034a 0x192439380eb00c2 0x1c041a387bb0666 0x4ee09d8745002e)) (q (w 0x4ec377804d0e4d 0x11f2026c7010e8a 0xf22026c04d0176 0x28aa05dc921074a) (w 0xeac126413b8736 0x59c02641a589fa 0x6960d2861c8357 0x19404a85a10a71))) (q (q (w 0x1eec0ad84af0862 0x119c0e240958c6e 0xb0c0cd810f0842 0x5040838181005e) (w 0x24841a183cb005a 0x18a405e81510dde 0x5741a383fd07be 0x1c3c2258a7b0e0e)) (q (w 0x1334004893d0e3a 0x5e02681ab002e 0x44c0ff80770295 0x10941ab83e90626) (w 0x298c42680bd04ea 0x1eec22c80c1087a 0xe141b38973068e 0xf8c393402d802e)))) (q (q (q (w 0x21342a1852b005f 0x6e2026c3390d06 0x13e424f804d088a 0xe0c1e5802d0e3a) (w 0x5a016c01709ae 0x436e404d8706 0x11640a2827f05b6 0x1344b983d907ca)) (q (w 0x5c26b802d085e 0x4c0b84001895a 0x594243402d81d6 0x8bc0c4404d8c8a) (w 0x3061b1824680ef 0x1bbc1b1802d06ad 0x30439f87010e4e 0xaa403b40018002))) (q (q (w 0x1de03480b6805b 0xaf405bc2bb0495 0x1c743ed825d0a7a 0x1a436e80110542) (w 0x3ac07780bd00c2 0x1c040938731065a 0x91424c4011802e 0x11dc17e81c70006)) (q (w 0x10bc14c812f043a 0x4c03080650dba 0x9fc19680eb01de 0x40088701024e) (w 0x112407340018e4e 0x71c51340118e3a 0x8fc245807d050e 0x18407786ef0dba))))) (q (q (q (q (w 0xce42d280eb024e 0x1c04393810d0b56 0x1f6217800109d6 0x1bbc0ee811103b5) (w 0xcb43dd86410e72 0x1f43938701068e 0x159c21e40018002 0x1f623780f1113a)) (q (w 0x30621a85890526 0x135c03684bf1232 0x15f403640e78afa 0x5c00080e70352) (w 0xc64190867c81cf 0x2075c06b0456 0x1dbc27140f18afa 0xf1c222862b087a))) (q (q (w 0x1f1c51083d1073e 0x68425a835304ee 0x5a083c01700da 0xf44075410f8f8e) (w 0x131c08386dd021e 0xd4c25f40eb81e2 0x8ac190862b0e6a 0x1b74035873f07a2)) (q (w 0x3c4075806d0f22 0x8bc2e740eb81ce 0xbf417f82e1015a 0x155c275873f056e) (w 0x18340738701095a 0x91c19c86830666 0xeb427840ad802e 0xb8c31687390726)))) (q (q (q (w 0xadc41184470892 0x1834236873f0766 0x91c08c83330c92 0x182433380ad0e3a) (w 0x39c380800101d6 0x9a056c00108fa 0x39e0058397003e 0x39c075c3f110b1)) (q (w 0x3c622e844c81cf 0x35c07180e7002d 0x5c00080ad01e2 0x3420880d481cf) (w 0x2f411382230966 0x94c3068123023e 0x1ac19980ef0aa6 0x109c06b80e70dba))) (q (q (w 0x4056870104fe 0x39e2fa8310801b 0xe3c0c183d308f1 0xd6404380bb06da) (w 0x237c073847b0e62 0x2f406680d10226 0x11b40b2832502ae 0x21e1a386290f76)) (q (w 0xefc07388990b41 0xd1c31b836f079a 0x10205dc06500d2 0x22642d080cd8bea) (w 0x2ec398835910fe 0x18a4043806900ca 0x3438e83470c6e 0x3605680010e02)))))) (q (q (q (q (q (w 0x1a404980910b41 0xfec05f815906ae 0x115437c8491110e 0x2c35680370afa) (w 0xdbc06b80e30066 0x1eec1b981b9088a 0x4419c8683068e 0x192431486370cce)) (q (w 0xd1c30486dd0816 0x4041b781b90666 0x5c37b86fb06e6 0x22240d2401188da) (w 0xc6c22a87291182 0x8b401986b50afa 0x208c222840b045e 0x155c395813101b2))) (q (q (w 0x19dc324860d01ae 0xcec1d940378666 0xc9405e873f07a2 0xfea043c3470c52) (w 0x221c35e843700b2 0x111401987390942 0x15f4148873f0766 0x35c043806900ca)) (q (w 0x4401b86090cce 0x5c00080ad001a 0x18a421483248067 0x237c0664037868e) (w 0x594192815701a2 0x137a02cc3470f76 0x324066813d079a 0xd1c31b83591132)))) (q (q (q (w 0xf4415a84de810f 0xd641998649010e 0x16403480650b42 0xd1c31b83591132) (w 0x44019871d0e62 0x2b4000846d001a 0x92006c00108fa 0x3cc07d807d0546)) (q (w 0x4638080170dde 0x34c1ff84bd0209 0x6a403686ef09d6 0x4343dd85a50b56) (w 0x4438e83470672 0xad2008c0170e02 0x4a42d080a5079a 0x112444c81f900ca))) (q (q (w 0x34c3be884500ee 0x1bdc36f804106b2 0x18dc3dd83330c92 0x6c41594025868e) (w 0x21140578789023e 0xd1c3dd823f01a6 0xe02019c3390b4a 0x61c4cf85d503e2)) (q (w 0xe4427684f50732 0x60427d84c704b6 0x17cc013889b0a46 0x672020c973040e) (w 0x5ec2a9822700ea 0x1b74035818b04aa 0x15f437c84910082 0x143c2ab86f70dbe))))) (q (q (q (q (w 0x10607583390cb6 0x128406e81cd0165 0x1a0c32d87310722 0x9c27d87390672) (w 0x143c2ab857d0dde 0x1d612a873080b3 0x1640204087839e 0x1bba020c0f101d6)) (q (w 0x10438e80250066 0x5c00886090cce 0x55a008c00d0002 0x1eec03b817111be) (w 0x102c0264017868e 0xecc4118171002e 0x1dc04483330c92 0x1bba00bc3470f76))) (q (q (w 0x5c39f400d801a 0x44006846d0e02 0x11f4000400d8002 0x6c40814001801a) (w 0x26dc5488642801b 0x461a387bb07d2 0xf7410188a101f1 0xd1c320801d087a)) (q (w 0x30c39c8259017a 0x5e3808011085e 0x5c38e80d30021 0x9600e817c802f) (w 0x64437a4033802e 0x5c00e80f70066 0x1aac450814c802f 0x5c37286df025a)))) (q (q (q (w 0xb4c35e4017803a 0xf7429785430ae2 0xce43418259087a 0x34c061871d017a) (w 0x4600b823f0022 0x168424988a10d59 0xd1c3dd81110102 0x42c04e80da8067)) (q (w 0x1ab422282d3087a 0x34c06182010e3a 0x1bd403b8033017a 0x5c1a387bb0022) (w 0x7f200bc0250023 0x64404085950786 0x1e1c20a80770222 0x4400b86ff0dea))) (q (q (w 0xccc1a386490f76 0x4600e86ef003a 0x1eec2bb8a1f02ad 0x1d1200bc6dd068e) (w 0xf3c32680258a8a 0xd4c29783c71422 0x18a421e844107ba 0xce19c8683068e)) (q (w 0x24c30e80250a5d 0x6e418883cf11be 0x54c0b28033088a 0x33c05e80170246) (w 0x5e19c8683047e 0xecc411840b090d 0xe340c281f70466 0x9441ce8519096e))))))) (q (q (q (q (q (q (w 0x48c31186450bd2 0x59417788df1422 0x179c00b806b01de 0xd1c08686490f76) (w 0x12b4197823f0956 0x33c06580d308da 0x44069871d0e02 0x18402d86dc802f)) (q (w 0xce419285530b4a 0x5e00b8701047e 0x5c008c47d0021 0x960b980e4802f) (w 0x1ef421e84a90215 0x1c7435e82d308c2 0x5c05e80d30186 0x47c006828c802f))) (q (q (w 0x1c04006c23f0efe 0xc941ab855300ca 0x1eec2568077002e 0x4419c85a5068e) (w 0xae442d4011835a 0xce021841c802f 0x1c2020c461114d 0x4e40c040438306)) (q (w 0xe2c16982d10596 0x166151838a809b 0x2438e80d302d6 0x7402dc6ef047e) (w 0x1c6380801100cb 0x44040c02508e1 0x246038847c8113 0x1c7406983630605)))) (q (q (q (w 0x7437780910012 0x10a008c6dd0022 0x16940b5828d0546 0x10e08685ab0672) (w 0xa2c17582a31419 0x87c10e8183038e 0x34c0ae826b00c2 0x4342d583390b4a)) (q (w 0x7437780090e3a 0x10bc04480108123 0x62c398401180e2 0x1c611f80990ea6) (w 0xce42d281cf0dde 0x4400e810d0bce 0x89411b40898e72 0x22423e40938452))) (q (q (w 0x27bc14540898dba 0x108c17d87310316 0xce42d28087029e 0x34c00e86ef02ba) (w 0x24c1da40878dde 0xa14031873f039e 0xd5c2478157019e 0x6b41a387bb06c6)) (q (w 0x18e04486dd0e72 0x18c00480870e39 0x1ce4008801d0dba 0x99c26587e880c7) (w 0x14c42968147011e 0xce4341865b05d2 0x21e05e810d0b56 0xfaa044c0110e61))))) (q (q (q (q (w 0x266298852d0812 0x237c31880890942 0x1a0c044c0d3019e 0x8fc08f81270672) (w 0x13fc0e68390814b 0x34250852d13ee 0x1dfc14680150b3e 0x169410380a5064a)) (q (w 0x47c09183390d06 0x1ce423e873f047e 0x361b181ad00c6 0xc31785a70131) (w 0x11f411f857703a6 0x5619c868308da 0x167412c84cf0e89 0x14b45158267010e))) (q (q (w 0x15dc25081f303a6 0x1a0c32d8561047e 0xd5c06180cf0672 0xfb409d864c810f) (w 0x1d141bf8453089e 0x1c9c35e83b91142 0x21143208739010e 0x30c06583470f76)) (q (w 0x54398873f06ae 0xd5c38e80cb019e 0x1eec39c800d108a 0x3600881ad068e) (w 0x1c7406980590efd 0x11f400e86ef0012 0xd8c00683390b4a 0x36031800d0122)))) (q (q (q (w 0x1661b180158afa 0x32c01d81f303ad 0x1bbc00985610aee 0xd5c1a387bb02ae) (w 0x34275820700b2 0x4e006842f003a 0x244c07c82a31079 0x7409387e3051a)) (q (w 0x4419c85a50dba 0x1b7400a80ef047e 0x24c16b40158026 0x131c020403b85ca) (w 0x129415384b11502 0x8a432b82871472 0x153c46f82e50392 0x33c53280f904aa))) (q (q (w 0xce432d85a502a6 0x7400887e30eba 0x19c01d4041824e 0x1f8c0208325051a) (w 0x49c091875d0c16 0x179c19c85a5003a 0x11f40778011021a 0x1b7400684eb002a)) (q (w 0x15f421d40158026 0x10622981368077 0x7436e803b01dd 0x3600a800d0026) (w 0x5741ac80950085 0x1bbc004871d01a6 0x4e3988347003a 0x560c580c704a9)))))) (q (q (q (q (q (w 0x34c1a387bb08a1 0x34c0a780148077 0x3200ac0090e3a 0x312021c01d00b6) (w 0x1eec004871d095e 0x34c0098731068e 0x7437780090e3a 0x4c01d86dc8027)) (q (w 0x1c74008804300b2 0x3400e86ef0012 0x49c11f8088801b 0xce43418079023e) (w 0xcc07c4013847e 0x1f62019c01d08fa 0x264c1a0897d0ad6 0x134c28e82fb11e2))) (q (q (w 0x87410f81c7003e 0x34c0ab871d00c2 0x741a383570f76 0x71c24c40438022) (w 0x1eec0ab8061043a 0x4e11f801302aa 0x18410f81430439 0x1eec01286bf05de)) (q (w 0x7400986e7068e 0x3b436840138022 0x20f436d82ad031e 0xa2c15183411102) (w 0x18410f821d0306 0xcc19c83250b4a 0xce0218119024e 0x9400e847d0291)))) (q (q (q (w 0x1ce400680130066 0x16940e780708027 0x4408685e70672 0x11f412a871e804b) (w 0x94093855302a6 0x1b740778011039e 0x4e39c8013035a 0x961a281750d79)) (q (w 0x71c1518a950045 0x9417d82e70ab6 0x8fc2d58011003a 0x43411f80790186) (w 0x8e0d68013085e 0xfac20284070621 0x6cc0bc826508ca 0x9542a789130392))) (q (q (w 0x18c404c84a30316 0x54c46f859f0cae 0x48c093823f019e 0xce434185a5023e) (w 0x1b7427581ed01a6 0x244c1518340804b 0x169417d8157041a 0xce42bb85610f76)) (q (w 0x8c36e8025068e 0x1bbc009842f0026 0x8e0328013803a 0x169437780150e61) (w 0x1144008801d0672 0x20436e83470f76 0x1bbc004871d01a6 0xff2012c013003a))))) (q (q (q (q (w 0x60407082cf1306 0xe2c02680fd100a 0x2438e80d302ba 0x22f2019c01d0dde) (w 0x226c48e802709c2 0x100200bc2d3002e 0x237c330863107de 0x49c1ad83551422)) (q (w 0x112c1ef842d023e 0x540af80170e5e 0xce434686370b4a 0x34c2878333068e) (w 0x7437780090e3a 0x9400880330dba 0x36009800d0046 0x1bbc004803b0e39))) (q (q (w 0xcc36e800d003a 0x1c040098011004a 0x7c42cf81d8801b 0x54c12a854f007e) (w 0xcda008c0cb019e 0x1b72009c7450896 0x79436e4015832a 0x8e0d186dc802f)) (q (w 0x1b72012c21b0db9 0x68436e402783c6 0xee10b86dc8067 0x1b7201fc1990db9) (w 0x23cc36e40438db6 0x16e40a86dc80b3 0x1b72031c9590db9 0xd7c36e406592f2)))) (q (q (q (w 0x1e61b586dc80e3 0x1b72027c04f0db9 0x78436e4081833e 0x22650386dc810f) (w 0x1b72048c2050db9 0x23ac36e409392c6 0x266004871c812b 0xcf406980690189)) (q (w 0xd1c31480990e16 0x340008710814b 0x1c42000c00d09ee 0x103c1a8400d8702) (w 0x252056c0f1113a 0x79a029c0530102 0xdb2040c3470c6e 0x2563988739135e))) (q (q (w 0x2057c2dd0001 0x160400040b38afe 0xf0408a84828177 0x106442386ef1046) (w 0x1dbc19986490942 0x1041a5865d021a 0x75205fc73f0e62 0x55c192808b0106)) (q (w 0x6c0f8803100c2 0x11442385930306 0xccc33b84a10992 0xd2c32e810d0ede) (w 0x1cfc05f8731015e 0xc602587108037 0x2025c3650001 0xc1400040c5849e))))))))) (q (q (q (q (q (q (q (w 0x3261858000818f 0x200bc0170001 0x4cc00040d7826a 0x36e17b800081b3) (w 0x206ec3090001 0xbe400040e18256 0x3962c5800081c7 0x2073c2f30001)) (q (w 0x9c00040b98172 0x3ae1838000804f 0x2076c2f50001 0x174c00040f1861a) (w 0x3de4a9800081e7 0x207dc9350001 0x23dc00040fd926e 0x18e03180008203))) (q (q (w 0x2081c79f0001 0x29440004105881a 0x1460288000820f 0x2085c29f0001) (w 0x118c00040f581ea 0x21e0438000821f 0x208ac11d0001 0x4fc00040918122)) (q (w 0x12605780488003 0x6da08cc0af03e9 0x2bc007411d815e 0x460578010801f) (w 0x23404784970a61 0x54028408d8196 0xf9c3974015858a 0x1c7403f86ed0896)))) (q (q (q (w 0x23e28f872e80ff 0xac051858f0ff1 0x1e00380210b36 0x8602287830dcd) (w 0xeb4316807b0e61 0x208c0208323089e 0xccc324873f0766 0x2fc3a2834b0cd6)) (q (w 0x2994040402b8e8a 0x26403f844b07c6 0x1d1401580418012 0x2cc1a386370e72) (w 0x11602487268057 0xae05d81c70055 0x1d1400d804b0da5 0xd1c31b87390082))) (q (q (w 0x9200dc7450166 0x8d401080418306 0xc439f82fb01c6 0x197408685ff0c22) (w 0x1ce41a587110e8a 0x6c38881670166 0x2a00dc0bb0056 0xaac234402180c6)) (q (w 0x6c072402b8e22 0x55c03080f48037 0x6c089810d0ede 0x1c9c09281bc8063) (w 0x1d141ab83470c82 0x44c05d80310dde 0xfe4391401b8036 0x1fc07283e30166))))) (q (q (q (q (w 0xd2c32e83470c6e 0x2ec00d80090132 0xc623b81188037 0x208c23b85950479) (w 0xa641d9811100ee 0x1924086876f0e72 0x1bbc39f87270666 0x6fa024c0bb0166)) (q (w 0x1340b38509014a 0x124377801b0176 0xa6425080308037 0xd2c33587310e72) (w 0xc6086876f0222 0x394086876f00ee 0x2cc05d86ef0e4e 0xd6424a83de8093))) (q (q (w 0x45428481bf0856 0x57404c86ef0e72 0x2ec00d80b30092 0xf6225803c8037) (w 0x1d12002c005000d 0x142003c01b00a6 0x2e401d81810576 0xd74018403b802a)) (q (w 0x1ce439383d1093a 0x2cc05d873f0e62 0x17414783ba8063 0x2b40c083d70a0e) (w 0x18c1d1800b016e 0x462002c005002a 0x1cc41ca84a10376 0x1200ac39508ee)))) (q (q (q (w 0x48406640058166 0x1ca438a819702da 0x44420a80150222 0x190433580050e4e) (w 0x1dbc32486290c6e 0x43419983470696 0x1c05d80310166 0xe5419340058036)) (q (w 0x14240df835907c6 0x2cc00280990e72 0x39400d801d0176 0x43c4ae8180800b) (w 0x37454540078172 0x20f200ac1630da6 0x12c4a1855f0f2a 0xd1c3cd80b90176))) (q (q (w 0x7a43a2401b802a 0x1bbc018c10d0c22 0x22403081ee8093 0x112028c0bb000a) (w 0x14401f818104b6 0x113c253876d06a6 0x1b4002832b088a 0xaac05d83470c52)) (q (w 0x1243a2873f063a 0x1c4400986ef0e3a 0x13dc00d80b30172 0x1b4a00dc0e50036) (w 0x1c44018810702c2 0xbec02c86ef0202 0x6e002801b01c6 0x24c416c403181da)))))) (q (q (q (q (q (w 0x8201fc18101e6 0x86036800501be 0x28421e8445066d 0x1c72010c0210152) (w 0x2cc00d80210026 0x13a40c180a68027 0x2cc036810d0bfe 0x26400d8235000a)) (q (w 0x1402c80130dde 0xdba009c0e50062 0x14841e5804b1286 0x6e00980bb003e) (w 0xbec3a2802b0ddd 0x148422d89728043 0x21c393800f0d7a 0x5c036800500e2))) (q (q (w 0x7c388813d0556 0x1d1400d80130176 0x5c05d81a70dde 0x1c4401e8726801f) (w 0x2ec00787450e3a 0x45427b400f8036 0x5c007801b82ba 0x404010400f8026)) (q (w 0x3c071800500b2 0x404516803e803f 0x86007800500b2 0x4342ff8041050d) (w 0x1c4437787450556 0x3c00f8021046a 0x39400980b30036 0x2a009c0db001f)))) (q (q (q (w 0x24a00dc0d701b2 0x1841ed401f8046 0x4c007811302ae 0x40a010c3470f76) (w 0x1b4238800501be 0xae00780b30042 0x16a018c0b30229 0xac01884cd01c2)) (q (w 0x4c007802102ba 0x70430d400f81ca 0x1400780010066 0xa403c893a8027) (w 0x130414080fd0216 0x2e4013806d1052 0x3c0098033002e 0x3c0198025000a))) (q (q (w 0xd02007c0e5000a 0x15440fd40138596 0x86062827d0156 0x110c2b2809d04f9) (w 0x15c2014c0c50882 0x2c413d83511332 0x13740148021016a 0x1b40328181097e)) (q (w 0x39c05d80b9002e 0x2aa010c005001e 0x15d413d889f0866 0x31401084bb0ade) (w 0x5c03680650302 0x8605c8005001e 0x5e40bb822d0019 0x1a42d0859f0cca))))) (q (q (q (q (w 0xa2c154823b0ed2 0xc942ff86770072 0x43419986ef06ae 0xd441f080e90e22) (w 0x12b425f84dd0aca 0x2ec042825b0aae 0x25c05e80e70026 0x1b403281810aa2)) (q (w 0x3c05c8005002e 0x12ec1c48574801b 0x8404b827d001a 0x1940c080e7018a) (w 0x3c05c800500da 0x1bba006c183002e 0x1102010c10d08e6 0xd3a014c4bf12ea))) (q (q (w 0xfd401484bb01fe 0x28a014c8770156 0x100a015c4bf12ea 0x1c74014802b0976) (w 0xa8c16a82730042 0x3140138183001a 0x60407380130176 0x1400b806d00ca)) (q (w 0x3e2006c00f0172 0xd1c1928629069a 0x9ec0398021802e 0x1b403281810ae2) (w 0x3c05d80b9002e 0x82014c061000a 0x27ec010402b88c2 0x18405d80270052)))) (q (q (q (w 0x9c16a8020804f 0x24ec1a980610056 0x2ec00684c50b36 0x3c00b806d010e) (w 0x7e2006c0b9000a 0xd4c37780d3005e 0x1c426280bb0e3a 0x5c03680050046)) (q (w 0x57400384f6802f 0x36c0078017001a 0x3608380fa800f 0x17c0a583b70121) (w 0x3c4007843d113a 0x8605386ee802f 0x24ec0c1810d0bfe 0x95c04d80170e3a))) (q (q (w 0x3c407180f7046a 0x1b402c800d0302 0x3600380050166 0x60402180610535) (w 0x10f422281de802f 0x5c07180f704ae 0x1402c800d1286 0x2cc1a3879b000e)) (q (w 0x5c071400d8176 0x1405980590176 0x8d40104017800e 0x24ec0c180170047) (w 0x43400685ff0e3a 0x3600280b300da 0x15c0a583b1009d 0x15bc26e800b113a))))))) (q (q (q (q (q (q (w 0x2e002800f0ae2 0x1c7449d81830041 0x9a408685ff0016 0x8d4062826d04de) (w 0x400280c901c6 0x5a2000c007001a 0x1c72005c4450f7a 0xf6c030800b0efa)) (q (w 0x1bbc13882790ae2 0xc42005c3470f76 0x9a42b884451286 0x400580e304de) (w 0x1c00780bb001a 0xd1c320806e8003 0x6c08180b30226 0x8c07140018002))) (q (q (w 0x4342ff8183020e 0x134266400b8132 0x16449d800b001b 0x400480b300da) (w 0x140078007003e 0x24081800c8013 0x3c003801f0002 0x16a000c0e5000a)) (q (w 0x219403e80f7013e 0x6041c18a57070a 0x394036851b020a 0x1f82003c0050166) (w 0x135c059800702fe 0x6002800f0002 0xcc2cd803b0049 0x60008005001e)))) (q (q (q (w 0x4377806b00e9 0x222c4274005838e 0x1bbc39f87310e72 0x2cc003c34b0cba) (w 0x46c35e40098002 0x11c37787270da6 0x2e07580dd0302 0xa8c377825f0e61)) (q (w 0x8d44d4818101e6 0xd1c3dd800b01c6 0x2405d83390b4a 0x55a002c001000a) (w 0x153a004c3250022 0xd4370400b80d6 0x71c04280fa801b 0x1cc40c582d7041e))) (q (q (w 0xc8417d82a500ce 0x8ac2468481005a 0xccc306810d0e22 0x1cfc006834b0f56) (w 0x1427b80050002 0x17c408e852c800b 0x1fac00180d50a8e 0xea42ca85488007)) (q (w 0x8541c88419031a 0x22006c34b0f56 0x1ac004c3470f76 0x1bbc39884eb0002) (w 0x8e41538286801f 0x167c26781788023 0x33c0e881cb0942 0xc9412a8009011a))))) (q (q (q (q (w 0x44341834b0cba 0x1ac19c85a50316 0x168452340118002 0x23406781b503a2) (w 0x1a0c192854f04aa 0x19740c584b10672 0x1cdc03580178696 0x42878011011e)) (q (w 0x3c37780118e62 0x128400b401b800a 0x155c287806b0012 0x2cc39880010013) (w 0x135200bc0050036 0x84c00c8371036a 0x1bba00cc36d09ea 0x7c420f4017802e))) (q (q (w 0x153c12a83350366 0xa3411c806b0a1e 0x1bbc069818b0516 0x419c85a50132) (w 0x1600b80050e62 0x1c009c0c70025 0x1cfc01a8710800f 0x14000800f000e)) (q (w 0xd2c3d58210800f 0x5e06584da801f 0x72c0e881850a15 0x1eac0078213064a) (w 0x96c000806b0696 0x1b240b78108801f 0x1c7435a811708c2 0x55c05e80c31456)))) (q (q (q (w 0xd1c3dd83250efa 0x82c00b8a3a8037 0x1c1c47388e10036 0x96c008800f0026) (w 0xce42d28007000a 0x3e05987290002 0x2cc00380090021 0x1e3778001001e)) (q (w 0x2012004c00b0a11 0x4004800b82ba 0x2600280070dde 0x62c3b183350e21) (w 0xce42d280990a12 0x14004800b0002 0x428180070dde 0xf140888248800b))) (q (q (w 0x1e14c872713d6 0x1df431484ad0176 0xc9406780cb0002 0x852004c3470f76) (w 0x1ac004400b8fd6 0x1bbc0598001000a 0xa2405e8884800b 0x1c2c1e885530766)) (q (w 0x3e11584848013 0x1c2c03580370e05 0x1400e800f0012 0x6a2004c73f0002) (w 0x135c48c88d30182 0x2400280b300da 0x341048018801f 0x179c04584a10106)))))) (q (q (q (w 0x88c39c8011821a 0x121407785530aae 0x2cc287873100d6 0x17440c9800a8027) (w 0x14ea005c22711c2 0x14000800f0026 0x8c4003400f8012 0x12b405d806b0532)) (q (w 0x22c1a386290f76 0x109c000855301de 0xac400540078166 0x1c7429a805501a2) (w 0x4342f387450e72 0x14ec242800700d6 0x2cc2a980ef0116 0x12b4007850f04fe))) (q (q (w 0x1e00080050012 0x42005c53b0009 0x1cdc39783210446 0x43403580ef0aa6) (w 0x2541ae80028023 0x20c006820906da 0xc842508223044e 0x22c00887310e72)) (q (w 0x9fc035855301de 0x1a0c08686110a1e 0x1405980010672 0x2c00780070012) (w 0x400a87108003 0x72800102ce 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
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
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),(R Z2115 u97 97),Z3591⟩,⟨(R (R u72 Z404 72) u88 88),Z1343,(R u48 Z2333 48),Z3835⟩,⟨Z605,Z1503,(R (R Z2779 u50 50) u62 62),(R (R Z4064 u62 62) u126 126)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R u127 (R u125 Z3166 125) 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3668⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2499,Z3883⟩,⟨(R u15 Z631 15),(R u63 (R u15 Z1563 15) 63),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4128⟩,⟨Z961,(R (R Z1901 u97 97) u103 103),Z3327,Z961⟩⟩,⟨⟨(R u1 Z212 1),Z1251,(R (R Z2221 u111 111) u123 123),Z3739⟩,⟨(R u15 Z517 15),Z1427,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z711,(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2962 u123 123),Z4165⟩,⟨(R u82 Z1011 82),(R u39 Z1971 39),Z3463,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2259,Z3793⟩,⟨Z554,Z1453,Z2690,Z4035⟩,⟨(R u15 Z780 15),(R Z1770 u33 33),(R Z3094 u59 59),(R u15 Z780 15)⟩,⟨Z1059,Z2067,Z3536,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1130,(R u34 Z2125 34),Z3602⟩,⟨(R u1 Z414 1),(R Z1364 u59 59),Z2362,Z3849⟩,⟨Z613,Z1529,(R (R Z2800 u114 114) u126 126),Z4074⟩,⟨Z934,(R u98 Z1839 98),(R u63 Z3269 63),Z934⟩⟩,⟨⟨(R u65 Z129 65),Z1189,Z2179,Z3686⟩,⟨(R u65 Z452 65),Z1399,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3918⟩,⟨Z643,(R u63 Z1571 63),Z2922,Z4153⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z3337,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1262,(R u48 Z2228 48),Z3758⟩,⟨Z522,Z1432,Z2652,Z3955⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2990 u50 50) u62 62),Z721⟩,⟨Z1025,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3488,Z1025⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1316 82),(R Z2271 u112 112),Z3805⟩,⟨(R Z561 u79 79),(R Z1470 u61 61),(R Z2699 u114 114),Z4045⟩,⟨(R u48 Z790 48),(R (R Z1794 u97 97) u103 103),Z3113,(R u48 Z790 48)⟩,⟨(R Z1071 u81 81),Z2083,Z3545,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1153 u55 55),(R u34 Z2135 34),Z3619⟩,⟨(R u1 Z423 1),Z1370,(R (R Z2379 u112 112) u126 126),Z3861⟩,⟨Z617,Z1540,Z2878,(R (R Z4078 u62 62) u126 126)⟩,⟨(R Z940 u17 17),(R u39 Z1854 39),(R u63 Z3273 63),(R Z940 u17 17)⟩⟩,⟨⟨(R u72 Z184 72),(R Z1205 u8 8),(R (R Z2196 u47 47) u59 59),Z3706⟩,⟨Z488,Z1407,(R (R Z2616 u55 55) u59 59),Z3929⟩,⟨Z653,Z1617,(R (R Z2938 u59 59) u61 61),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),Z3417,(R u18 Z972 18)⟩⟩,⟨⟨(R u72 Z275 72),Z1273,(R u48 Z2236 48),Z3764⟩,⟨(R u15 Z530 15),Z1438,(R Z2670 u50 50),Z3959⟩,⟨(R u15 Z729 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3007,(R u15 Z729 15)⟩,⟨Z1039,(R u48 (R u39 Z2019 39) 48),Z3495,Z1039⟩⟩,⟨⟨(R u72 Z381 72),(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z588,(R u125 Z1480 125),(R (R Z2724 u55 55) u61 61),Z4050⟩,⟨Z815,(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),Z815⟩,⟨(R u18 Z1077 18),Z2091,Z3559,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1176 u88 88) u95 95),(R u98 Z2151 98),Z3637⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3875⟩,⟨(R u15 Z621 15),(R Z1551 u126 126),(R Z2884 u55 55),Z4121⟩,⟨Z950,(R u39 Z1868 39),Z3319,Z950⟩⟩,⟨⟨(R u1 Z205 1),Z1239,Z2211,Z3733⟩,⟨Z498,Z1423,Z2624,Z3937⟩,⟨(R Z668 u79 79),Z1630,Z2946,(R (R Z4161 u62 62) u126 126)⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3439,(R u82 Z998 82)⟩⟩,⟨⟨(R u72 Z287 72),(R Z1286 u81 81),Z2252,Z3786⟩,⟨Z542,Z1444,Z2679,Z4023⟩,⟨(R (R u15 Z749 15) u47 47),(R u39 Z1763 39),Z3085,(R (R u15 Z749 15) u47 47)⟩,⟨(R Z1048 u17 17),(R u72 Z2056 72),Z3505,(R Z1048 u17 17)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R u82 Z1332 82),(R Z2324 u111 111),Z3829⟩,⟨Z598,(R Z1494 u95 95),(R Z2749 u119 119),Z4060⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),(R u127 (R u125 Z3162 125) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),Z2103,Z3575,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1121 82),(R Z2116 u97 97),Z3593⟩,⟨(R (R u72 Z405 72) u88 88),Z1344,(R u48 Z2342 48),Z3837⟩,⟨Z607,(R Z1525 u62 62),Z2782,Z4068⟩,⟨Z917,(R u98 Z1829 98),(R (R u125 Z3175 125) u126 126),Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1184,(R u98 Z2160 98),Z3670⟩,⟨(R u65 Z447 65),Z1394,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884⟩,⟨(R u15 Z632 15),(R u63 Z1566 63),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4129⟩,⟨Z962,(R (R Z1904 u97 97) u103 103),Z3328,Z962⟩⟩,⟨⟨(R u65 Z225 65),(R Z1256 u17 17),(R (R Z2222 u111 111) u123 123),Z3745⟩,⟨(R u15 Z518 15),Z1428,(R (R Z2645 u119 119) u123 123),Z3946⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z2965,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3464,(R u82 Z1012 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1299 18),Z2265,Z3794⟩,⟨Z558,Z1455,Z2691,Z4039⟩,⟨(R u48 (R u15 Z781 15) 48),Z1780,(R Z3096 u59 59),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1063,Z2076,Z3538,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1135,(R u34 Z2128 34),Z3613⟩,⟨(R u1 Z417 1),(R Z1366 u59 59),Z2364,Z3854⟩,⟨Z614,Z1532,(R (R Z2801 u114 114) u126 126),Z4075⟩,⟨Z935,(R u98 Z1840 98),(R u63 (R u48 Z3270 48) 63),Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R (R Z2191 u47 47) u59 59),Z3688⟩,⟨Z455,Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3923⟩,⟨Z650,(R u63 (R u15 Z1572 15) 63),(R (R Z2933 u59 59) u61 61),Z4154⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z3339,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R u48 Z2229 48),Z3760⟩,⟨(R u15 Z524 15),Z1433,Z2654,Z3956⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2991 u50 50) u62 62),Z722⟩,⟨Z1027,Z2011,Z3489,Z1027⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1319 82),(R Z2275 u112 112),Z3806⟩,⟨(R Z563 u79 79),(R Z1471 u61 61),Z2700,Z4046⟩,⟨(R u48 Z793 48),(R (R Z1795 u97 97) u103 103),Z3117,(R u48 Z793 48)⟩,⟨(R Z1072 u81 81),(R Z2086 u33 33),Z3546,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1154 u55 55),(R u34 Z2137 34),Z3620⟩,⟨(R u1 Z424 1),Z1375,(R u48 Z2446 48),Z3863⟩,⟨Z618,(R Z1548 u126 126),(R Z2880 u55 55),Z4114⟩,⟨(R Z941 u17 17),(R u39 Z1855 39),(R u63 (R u48 Z3274 48) 63),(R Z941 u17 17)⟩⟩,⟨⟨(R u72 Z185 72),(R Z1208 u8 8),Z2198,Z3716⟩,⟨Z491,Z1412,(R (R Z2619 u55 55) u59 59),Z3930⟩,⟨Z663,Z1620,(R u125 Z2943 125),Z4158⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3424,(R u18 Z981 18)⟩⟩,⟨⟨(R u72 Z276 72),Z1274,(R u48 Z2240 48),Z3765⟩,⟨(R u15 Z531 15),Z1439,(R Z2671 u50 50),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z735 15),Z1746,(R (R Z3016 u114 114) u126 126),(R u15 Z735 15)⟩,⟨Z1043,(R u48 Z2025 48),Z3496,Z1043⟩⟩,⟨⟨(R u72 Z384 72),(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3817⟩,⟨Z590,(R u125 Z1482 125),(R (R Z2726 u55 55) u61 61),Z4054⟩,⟨(R u72 Z817 72),(R u34 Z1810 34),(R Z3121 u123 123),(R u72 Z817 72)⟩,⟨(R u18 Z1081 18),Z2093,Z3560,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2152 98),Z3639⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),(R u48 (R Z2459 u47 47) 48),Z3880⟩,⟨(R u15 Z622 15),(R u63 Z1557 63),(R (R Z2906 u119 119) u128 128),Z4122⟩,⟨Z951,Z1872,Z3321,Z951⟩⟩,⟨⟨(R u1 Z206 1),Z1242,(R (R Z2217 u111 111) u123 123),Z3735⟩,⟨(R Z509 u66 66),Z1424,Z2630,Z3938⟩,⟨(R Z670 u79 79),Z1631,(R u125 Z2955 125),Z4162⟩,⟨(R u82 Z999 82),Z1955,Z3445,(R u82 Z999 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1288,Z2253,Z3787⟩,⟨Z546,Z1446,Z2680,Z4032⟩,⟨(R (R u15 Z750 15) u47 47),(R u39 Z1764 39),Z3091,(R (R u15 Z750 15) u47 47)⟩,⟨Z1051,(R (R Z2058 u103 103) u112 112),Z3517,Z1051⟩⟩,⟨⟨(R u72 Z401 72),(R u82 Z1334 82),Z2329,Z3830⟩,⟨Z599,Z1500,Z2753,Z4061⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),(R u127 (R u125 Z3163 125) 127),(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),Z2106,Z3577,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1126 u88 88),(R u34 Z2119 34),Z3595⟩,⟨Z406,Z1355,(R u48 Z2344 48),Z3847⟩,⟨Z611,Z1527,Z2783,Z4069⟩,⟨Z922,(R u98 Z1836 98),(R u63 Z3236 63),Z922⟩⟩,⟨⟨(R u65 Z127 65),Z1186,(R u98 Z2163 98),Z3680⟩,⟨(R u65 Z449 65),Z1395,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3885⟩,⟨(R u15 Z633 15),(R u63 Z1568 63),(R (R Z2911 u88 88) u128 128),Z4131⟩,⟨Z963,(R u34 Z1906 34),Z3333,Z963⟩⟩,⟨⟨(R u65 Z226 65),(R Z1259 u17 17),Z2223,Z3749⟩,⟨(R u15 Z519 15),Z1429,(R (R Z2646 u119 119) u123 123),Z3950⟩,⟨Z719,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2968,(R (R Z4167 u62 62) u126 126)⟩,⟨(R Z1021 u88 88),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3465,(R Z1021 u88 88)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1303 18),Z2269,Z3800⟩,⟨(R Z559 u79 79),Z1464,(R Z2696 u114 114),Z4040⟩,⟨(R u48 (R u15 Z784 15) 48),Z1781,Z3111,(R u48 (R u15 Z784 15) 48)⟩,⟨Z1064,Z2077,Z3540,Z1064⟩⟩⟩,⟨⟨⟨Z88,Z1141,(R u34 Z2131 34),Z3614⟩,⟨(R u1 Z420 1),(R Z1367 u59 59),(R (R Z2376 u112 112) u126 126),Z3858⟩,⟨Z615,Z1534,(R (R Z2804 u114 114) u126 126),Z4076⟩,⟨Z936,(R u98 Z1841 98),(R u63 Z3271 63),Z936⟩⟩,⟨⟨(R u72 Z172 72),Z1197,(R (R Z2193 u47 47) u59 59),Z3697⟩,⟨(R Z484 u2 2),Z1404,Z2594,Z3924⟩,⟨Z651,(R u63 (R u15 Z1573 15) 63),(R (R Z2934 u59 59) u61 61),Z4155⟩,⟨Z970,(R u34 Z1922 34),Z3341,Z970⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R u48 Z2230 48),Z3762⟩,⟨(R u15 Z525 15),Z1436,Z2655,Z3957⟩,⟨Z723,(R u98 Z1736 98),Z2994,Z723⟩,⟨Z1032,(R u48 (R u39 Z2013 39) 48),Z3491,Z1032⟩⟩,⟨⟨(R u72 Z329 72),(R u82 Z1322 82),Z2276,Z3809⟩,⟨(R Z564 u79 79),(R Z1473 u61 61),(R (R Z2721 u55 55) u61 61),Z4048⟩,⟨(R u48 Z796 48),(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),(R u48 Z796 48)⟩,⟨(R Z1074 u81 81),(R Z2088 u33 33),Z3547,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1155 u55 55),(R u98 Z2145 98),Z3632⟩,⟨(R u1 Z426 1),Z1381,(R u48 Z2453 48),Z3866⟩,⟨(R u15 Z619 15),(R Z1549 u126 126),(R Z2881 u55 55),Z4119⟩,⟨Z948,(R u39 Z1866 39),Z3317,Z948⟩⟩,⟨⟨(R Z191 u66 66),Z1235,Z2200,Z3719⟩,⟨Z495,Z1413,(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨Z664,Z1623,(R u125 Z2944 125),Z4159⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3432,(R u18 Z983 18)⟩⟩,⟨⟨Z281,Z1277,(R u48 Z2241 48),Z3773⟩,⟨Z536,Z1440,(R Z2673 u50 50),Z4018⟩,⟨(R (R u15 Z747 15) u47 47),(R u39 Z1751 39),(R (R Z3017 u114 114) u126 126),(R (R u15 Z747 15) u47 47)⟩,⟨(R Z1044 u17 17),(R u48 Z2028 48),Z3498,(R Z1044 u17 17)⟩⟩,⟨⟨(R u72 Z388 72),(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3823⟩,⟨Z594,(R u125 Z1491 125),(R u125 Z2735 125),Z4055⟩,⟨(R u72 Z820 72),(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),(R u72 Z820 72)⟩,⟨(R u18 Z1083 18),Z2094,Z3561,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2154 98),Z3641⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),(R u48 (R Z2460 u47 47) 48),Z3881⟩,⟨Z628,(R u63 Z1560 63),(R (R (R Z2907 u88 88) u119 119) u128 128),(R (R Z4123 u62 62) u126 126)⟩,⟨Z952,(R Z1877 u33 33),Z3323,Z952⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R (R Z2219 u111 111) u123 123),Z3737⟩,⟨Z512,Z1425,Z2636,(R (R Z3939 u62 62) u126 126)⟩,⟨Z671,Z1644,(R u125 Z2956 125),Z4163⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),Z3460,(R u82 Z1000 82)⟩⟩,⟨⟨(R u72 Z289 72),(R u18 Z1290 18),Z2257,Z3789⟩,⟨Z547,Z1447,Z2681,(R (R Z4033 u62 62) u126 126)⟩,⟨Z777,(R u39 Z1765 39),(R Z3092 u59 59),Z777⟩,⟨Z1052,Z2064,Z3521,Z1052⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z1337,(R u48 Z2330 48),Z3832⟩,⟨Z600,Z1501,Z2756,Z4062⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R u127 (R u125 Z3164 125) 127),(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R Z2111 u97 97),Z3578,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,(R u34 Z2122 34),Z3596⟩,⟨(R u1 Z411 1),(R Z1363 u59 59),(R Z2354 u62 62),Z3848⟩,⟨Z612,Z1528,Z2795,Z4073⟩,⟨Z926,(R u98 Z1837 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2170,Z3684⟩,⟨(R u65 Z450 65),Z1398,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u15 Z634 15),(R u63 (R u15 Z1569 15) 63),Z2912,(R (R Z4132 u62 62) u126 126)⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),Z3335,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1260 u17 17),(R u48 Z2224 48),Z3756⟩,⟨Z521,Z1430,Z2647,Z3951⟩,⟨Z720,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2969,Z720⟩,⟨Z1023,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3467,Z1023⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1306 18),(R Z2270 u112 112),Z3803⟩,⟨(R Z560 u79 79),(R Z1469 u61 61),(R Z2697 u114 114),Z4044⟩,⟨(R u48 (R u15 Z787 15) 48),Z1792,Z3112,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1065,Z2080,Z3543,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1151 u55 55),(R u34 Z2134 34),Z3616⟩,⟨(R u1 Z421 1),Z1369,(R (R Z2378 u112 112) u126 126),Z3860⟩,⟨Z616,Z1538,Z2859,Z4077⟩,⟨Z937,Z1852,(R u63 (R u48 Z3272 48) 63),Z937⟩⟩,⟨⟨Z175,Z1200,(R (R Z2195 u47 47) u59 59),Z3703⟩,⟨Z486,Z1406,(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z652,Z1606,(R (R Z2935 u59 59) u61 61),Z4156⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),Z3412,(R u18 Z971 18)⟩⟩,⟨⟨Z244,Z1267,(R u48 Z2235 48),Z3763⟩,⟨(R u15 Z529 15),Z1437,Z2656,Z3958⟩,⟨(R u15 Z726 15),(R u98 Z1739 98),Z2995,(R u15 Z726 15)⟩,⟨Z1038,(R u48 (R u39 Z2016 39) 48),Z3493,Z1038⟩⟩,⟨⟨(R u72 Z332 72),(R u82 Z1323 82),Z2285,Z3810⟩,⟨Z565,Z1478,(R (R Z2722 u55 55) u61 61),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u72 Z814 72),(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),(R u72 Z814 72)⟩,⟨Z1076,(R Z2089 u33 33),Z3553,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1167,(R u98 Z2148 98),Z3635⟩,⟨(R u65 Z434 65),(R Z1388 u95 95),(R u48 (R Z2456 u47 47) 48),Z3868⟩,⟨(R u15 Z620 15),(R Z1550 u126 126),(R Z2883 u55 55),Z4120⟩,⟨Z949,(R u39 Z1867 39),Z3318,Z949⟩⟩,⟨⟨Z194,Z1236,Z2205,Z3722⟩,⟨Z497,Z1421,Z2623,Z3936⟩,⟨(R Z667 u79 79),Z1629,(R u125 Z2945 125),Z4160⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3437,(R u18 Z985 18)⟩⟩,⟨⟨Z282,(R Z1285 u81 81),(R u48 Z2242 48),Z3774⟩,⟨Z541,Z1441,Z2678,Z4019⟩,⟨(R (R u15 Z748 15) u47 47),Z1754,Z3071,(R (R u15 Z748 15) u47 47)⟩,⟨(R Z1046 u17 17),(R u72 Z2053 72),Z3500,(R Z1046 u17 17)⟩⟩,⟨⟨(R u72 Z394 72),(R u82 Z1331 82),(R (R Z2302 u47 47) u61 61),Z3826⟩,⟨Z595,(R u125 Z1493 125),(R u125 Z2744 125),Z4059⟩,⟨(R u18 Z890 18),(R u34 Z1812 34),(R u127 (R u125 Z3161 125) 127),(R u18 Z890 18)⟩,⟨(R u18 Z1087 18),Z2102,Z3574,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3644⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2488,Z3882⟩,⟨(R u15 Z630 15),(R u63 Z1562 63),(R (R Z2908 u88 88) u119 119),Z4127⟩,⟨Z960,(R (R Z1900 u97 97) u103 103),Z3325,Z960⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R Z2220 u123 123),Z3738⟩,⟨(R u15 Z513 15),Z1426,(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z703,(R (R Z1653 u88 88) u95 95),(R u125 Z2957 125),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u82 Z1010 82),(R u39 Z1965 39),Z3462,(R u82 Z1010 82)⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2258,Z3792⟩,⟨Z548,Z1452,Z2682,Z4034⟩,⟨(R u15 Z778 15),Z1766,(R Z3093 u59 59),(R u15 Z778 15)⟩,⟨Z1053,Z2065,Z3524,Z1053⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z1341,(R u48 Z2331 48),Z3833⟩,⟨Z601,Z1502,Z2757,Z4063⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R u127 (R u125 Z3165 125) 127),(R u82 Z910 82)⟩,⟨(R u82 Z1119 82),(R Z2112 u97 97),Z3579,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
