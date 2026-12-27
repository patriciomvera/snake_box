import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1247097 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 6510338079) (lf 123155772080156) (lf 17314234378)) (node (lf 1302673) (lf 1135037413930401964) (lf 136355683172466) (lf 1302673)) (node (lf 12550840499) (lf 139105000128732) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 3490145) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 1433743) (lf 1013431976714764496) (lf 1425454) (lf 1433743)) (node (lf 11745435815) (lf 13651122102529593851954) (lf 11745435815) (lf 11745435815)) (node (lf 1531963) (lf 3293443) (lf 1531963) (lf 1531963)) (node (lf 5973385299) (lf 3424627) (lf 5973385299) (lf 5973385299))) (node (node (lf 1302679) (lf 66528037642343) (lf 1835104) (lf 1302679)) (node (lf 129205167038635) (lf 136905641074869) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745101) (lf 3522847) (lf 1745101) (lf 1745101)) (node (lf 66526963769369) (lf 3441023) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 119857371906203) (lf 138004481728683) (lf 131956428636256) (lf 119857371906203)) (node (lf 11745419407) (lf 16712007896) (lf 11745419407) (lf 11745419407)) (node (lf 15772377291) (lf 3522875) (lf 15772377291) (lf 15772377291)) (node (lf 68725987057755) (lf 138548129792016) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 1368215) (lf 1827035) (lf 136349911810076) (lf 1368215)) (node (lf 1843357) (lf 13577380161132188991568) (lf 1843357) (lf 1843357)) (node (lf 1482805) (lf 1056863) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 3359083) (lf 15101206733) (lf 15101206733))) (node (node (lf 1712273) (lf 16242262243) (lf 136351119769646) (lf 1712273)) (node (lf 1433767) (lf 1126034063570518194) (lf 1433767) (lf 1433767)) (node (lf 1414162721943142426) (lf 3514795) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564368595) (lf 3424633) (lf 14564368595) (lf 14564368595))) (node (node (lf 1269787) (lf 136905372803273) (lf 1982578) (lf 1269787)) (node (lf 128655344107691) (lf 1117027414004367540) (lf 128655344107691) (lf 128655344107691)) (node (lf 15503794375) (lf 3359023) (lf 15503794375) (lf 15503794375)) (node (lf 136904298930377) (lf 83572547584016) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 14832345243) (lf 1062978719843958954) (lf 128658296356966) (lf 14832345243)) (node (lf 1433745) (lf 16980598971) (lf 1433745) (lf 1433745)) (node (lf 5436448781) (lf 3293509) (lf 5436448781) (lf 5436448781)) (node (lf 68725987057693) (lf 119856968712216) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 15944059559947) (lf 12987084341976450695256) (lf 119857371365406) (lf 15944059559947)) (node (lf 1008893188419813520) (lf 16175177961) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 16443154611) (lf 2048222) (lf 16443154611) (lf 16443154611)) (node (lf 16175079633) (lf 3375473) (lf 16175079633) (lf 16175079633))) (node (node (lf 5570453523) (lf 13208400238163494748198) (lf 123157785346106) (lf 5570453523)) (node (lf 15637749927) (lf 2007157) (lf 15637749927) (lf 15637749927)) (node (lf 137451504222362) (lf 3391763) (lf 137451504222362) (lf 137451504222362)) (node (lf 16443449557) (lf 3375485) (lf 16443449557) (lf 16443449557))) (node (node (lf 50029859676187) (lf 1117020816129196200) (lf 126458467762266) (lf 50029859676187)) (node (lf 1941677) (lf 8121147495) (lf 1941677) (lf 1941677)) (node (lf 14564270279) (lf 3522863) (lf 14564270279) (lf 14564270279)) (node (lf 12765570287955625000986) (lf 1179664) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 1288081172555055118) (lf 68727060930667) (lf 138553901154406) (lf 1288081172555055118)) (node (lf 1384593) (lf 16846250203) (lf 1384593) (lf 1384593)) (node (lf 15906611405) (lf 3342675) (lf 15906611405) (lf 15906611405)) (node (lf 139103053766861) (lf 131951596797976) (lf 139103053766861) (lf 139103053766861)))) (node (node (node (lf 25840603766799) (lf 123710025212121) (lf 131951999451166) (lf 25840603766799)) (node (lf 1482925) (lf 65428794531891) (lf 1482925) (lf 1482925)) (node (lf 1458326) (lf 8658034801) (lf 1458326) (lf 1458326)) (node (lf 1522266157712302098) (lf 3482023) (lf 1522266157712302098) (lf 1522266157712302098))) (node (node (lf 1237015) (lf 127558852821158) (lf 133053390143546) (lf 1237015)) (node (lf 58827026571307) (lf 139104933028083) (lf 58827026571307) (lf 58827026571307)) (node (lf 68723570810909) (lf 3408159) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287332377) (lf 3539325) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 50029859659787) (lf 1630362445917274154) (lf 136354072559706) (lf 50029859659787)) (node (lf 166029410222094) (lf 113643749955258445950812216) (lf 166029410222094) (lf 166029410222094)) (node (lf 15638143177) (lf 3391803) (lf 15638143177) (lf 15638143177)) (node (lf 138003542139083) (lf 128652524994576) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 14966579351) (lf 139104127639725) (lf 138554169589866) (lf 14966579351)) (node (lf 1466419) (lf 14020102025498824900668) (lf 1466419) (lf 1466419)) (node (lf 122059750949006) (lf 3318163) (lf 122059750949006) (lf 122059750949006)) (node (lf 139103053717661) (lf 86871887822876) (lf 139103053717661) (lf 139103053717661))))) (node (node (node (node (lf 1237135) (lf 6376087583) (lf 128653330300956) (lf 1237135)) (node (lf 1843359) (lf 1135039063399170220) (lf 138554706460786) (lf 1843359)) (node (lf 16308936883) (lf 139105000063196) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 3514795) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 11745353871) (lf 63229100089443) (lf 123156980039726) (lf 11745353871)) (node (lf 1384615) (lf 138005152948403) (lf 1384615) (lf 1384615)) (node (lf 1414163272303001642) (lf 3326211) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 5704933397) (lf 3309941) (lf 5704933397) (lf 5704933397))) (node (node (lf 1253401) (lf 136905372803303) (lf 1884262) (lf 1253401)) (node (lf 129205167055019) (lf 139104664330421) (lf 129205167055019) (lf 129205167055019)) (node (lf 14228750536) (lf 3178789) (lf 14228750536) (lf 14228750536)) (node (lf 66526426767385) (lf 3473791) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 119859250954395) (lf 129207851638955) (lf 133055940280416) (lf 119859250954395)) (node (lf 96218677297294) (lf 16980599027) (lf 96218677297294) (lf 96218677297294)) (node (lf 128657491853515) (lf 3350935) (lf 128657491853515) (lf 128657491853515)) (node (lf 53332555816989) (lf 85772107743256) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 1630359) (lf 1826975) (lf 138548935098396) (lf 1630359)) (node (lf 1253521) (lf 1657395039200706664) (lf 1253521) (lf 1253521)) (node (lf 7852171315) (lf 974943) (lf 7852171315) (lf 7852171315)) (node (lf 16174948557) (lf 3391851) (lf 16174948557) (lf 16174948557))) (node (node (lf 1543675923) (lf 1892455) (lf 138550143057966) (lf 1543675923)) (node (lf 15503581351) (lf 1126034063570387122) (lf 15503581351) (lf 15503581351)) (node (lf 138001260109979) (lf 3547567) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832804051) (lf 3449251) (lf 14832804051) (lf 14832804051))) (node (node (lf 17044376608787) (lf 136905372803241) (lf 2031736) (lf 17044376608787)) (node (lf 7315365933) (lf 1135041812513849524) (lf 7315365933) (lf 7315365933)) (node (lf 1646791) (lf 3408175) (lf 1646791) (lf 1646791)) (node (lf 1008925627771322520) (lf 85771570872336) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1302559) (lf 1126029664986939562) (lf 131956831289446) (lf 1302559)) (node (lf 1974447) (lf 16846315755) (lf 1974447) (lf 1974447)) (node (lf 14027432139) (lf 3342661) (lf 14027432139) (lf 14027432139)) (node (lf 68725718491165) (lf 123155503644696) (lf 68725718491165) (lf 68725718491165)))) (node (node (node (lf 24740957921293) (lf 12987084341976450695248) (lf 123155906297886) (lf 24740957921293)) (node (lf 160532187676712) (lf 16175145169) (lf 160532187676712) (lf 160532187676712)) (node (lf 134152566751380) (lf 8658067577) (lf 134152566751380) (lf 134152566751380)) (node (lf 8855446076609772716176) (lf 3408241) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 82814444134824463330082835) (lf 128108608643239) (lf 126456320278586) (lf 82814444134824463330082835)) (node (lf 1908905) (lf 68727597867123) (lf 1908905) (lf 1908905)) (node (lf 33539064504349) (lf 3391773) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443482325) (lf 3391869) (lf 16443482325) (lf 16443482325))) (node (node (lf 32437539397651) (lf 1117024664621220008) (lf 128657491050586) (lf 32437539397651)) (node (lf 1433647) (lf 7986896999) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 3309875) (lf 15638012103) (lf 15638012103)) (node (lf 12765570287955624935450) (lf 119856431841296) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 1288081172555022350) (lf 62129722712109) (lf 131957099724906) (lf 1288081172555022350)) (node (lf 1974441) (lf 16846250171) (lf 1974441) (lf 1974441)) (node (lf 122059750981830) (lf 3359067) (lf 122059750981830) (lf 122059750981830)) (node (lf 139103053766813) (lf 133051108442136) (lf 139103053766813) (lf 139103053766813)))) (node (node (node (lf 25840603750411) (lf 123709890961617) (lf 133051511095326) (lf 25840603750411)) (node (lf 12081004712) (lf 64329148424243) (lf 12081004712) (lf 12081004712)) (node (lf 1360022) (lf 8658034785) (lf 1360022) (lf 1360022)) (node (lf 1522279351851835410) (lf 3506545) (lf 1522279351851835410) (lf 1522279351851835410))) (node (node (lf 17044108140563) (lf 127558852591782) (lf 136351925076026) (lf 17044108140563)) (node (lf 32438747488267) (lf 136905641320629) (lf 32438747488267) (lf 32438747488267)) (node (lf 178126521466952) (lf 3440927) (lf 178126521466952) (lf 178126521466952)) (node (lf 66526426865689) (lf 3359103) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 50031738740763) (lf 1630361895557480490) (lf 138553095848026) (lf 50031738740763)) (node (lf 1360112928808026126) (lf 113643749955258445145505848) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1663051) (lf 3440955) (lf 1663051) (lf 1663051)) (node (lf 9224371956933029675210) (lf 131951059927056) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 999886538786652302) (lf 139104396091597) (lf 133057014022256) (lf 999886538786652302)) (node (lf 63225878437907) (lf 14020102025498824769596) (lf 63225878437907) (lf 63225878437907)) (node (lf 122059348295822) (lf 3375457) (lf 122059348295822) (lf 122059348295822)) (node (lf 139103053652125) (lf 102265050841116) (lf 139103053652125) (lf 139103053652125))))) (node (node (node (node (lf 1368207) (lf 15101321435) (lf 131951865233436) (lf 1368207)) (node (lf 1286297) (lf 1974385) (lf 138555109113976) (lf 1286297)) (node (lf 16308986035) (lf 139104597410012) (lf 16308986035) (lf 16308986035)) (node (lf 62127843385361) (lf 3539297) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 1187857) (lf 15705358563) (lf 126455514972206) (lf 1187857)) (node (lf 15503532199) (lf 134706483716275) (lf 15503532199) (lf 15503532199)) (node (lf 1414163272303001626) (lf 3350935) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 5973385237) (lf 3342709) (lf 5973385237) (lf 5973385237))) (node (node (lf 31337759301641) (lf 136904835915977) (lf 1917034) (lf 31337759301641)) (node (lf 102266259734699) (lf 1135043461982863572) (lf 102266259734699) (lf 102266259734699)) (node (lf 1630279) (lf 3309861) (lf 1630279) (lf 1630279)) (node (lf 136904298930389) (lf 3506559) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 10478164998020038606868) (lf 1126029664987136202) (lf 136354475212896) (lf 10478164998020038606868)) (node (lf 1433773) (lf 16980599019) (lf 1433773) (lf 1433773)) (node (lf 5436448843) (lf 3178821) (lf 5436448843) (lf 5436448843)) (node (lf 68725718605853) (lf 102264782405656) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 1630375) (lf 1843297) (lf 102265185058846) (lf 1630375)) (node (lf 1843353) (lf 1657395039200706640) (lf 1843353) (lf 1843353)) (node (lf 7852204085) (lf 210015311806558) (lf 7852204085) (lf 7852204085)) (node (lf 15101206729) (lf 3457387) (lf 15101206729) (lf 15101206729))) (node (node (lf 3422724115) (lf 13208400238713586335814) (lf 1523770) (lf 3422724115)) (node (lf 1892519) (lf 1099011914909499570) (lf 1892519) (lf 1892519)) (node (lf 137451504287914) (lf 3383707) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443416787) (lf 3187075) (lf 16443416787) (lf 16443416787))) (node (node (lf 17044376608779) (lf 136904835670185) (lf 2064508) (lf 17044376608779)) (node (lf 1417387) (lf 1135043461982617780) (lf 1417387) (lf 1417387)) (node (lf 1892551) (lf 3457327) (lf 1892551) (lf 1892551)) (node (lf 1117012018828214424) (lf 86871082516496) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 10551960965571011592206) (lf 1126029114627145898) (lf 133056342933606) (lf 10551960965571011592206)) (node (lf 1417361) (lf 16846315739) (lf 1417361) (lf 1417361)) (node (lf 14832738507) (lf 3211591) (lf 14832738507) (lf 14832738507)) (node (lf 139103322218715) (lf 126454038577176) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1171471) (lf 12987084341976450662480) (lf 126454441230366) (lf 1171471)) (node (lf 1417385) (lf 132506990739664) (lf 1417385) (lf 1417385)) (node (lf 12013854871) (lf 8658067569) (lf 12013854871) (lf 12013854871)) (node (lf 1728595) (lf 3441009) (lf 1728595) (lf 1728595))) (node (node (lf 1220629) (lf 128108608413863) (lf 128655343566906) (lf 1220629)) (node (lf 1400875) (lf 66528306159701) (lf 1400875) (lf 1400875)) (node (lf 33539064438813) (lf 3490077) (lf 33539064438813) (lf 33539064438813)) (node (lf 1777753) (lf 3416479) (lf 1777753) (lf 1777753))) (node (node (lf 50031738724379) (lf 1925227) (lf 131956025983066) (lf 50031738724379)) (node (lf 166029410254886) (lf 2039929) (lf 166029410254886) (lf 166029410254886)) (node (lf 14564335817) (lf 3326259) (lf 14564335817) (lf 14564335817)) (node (lf 12765570287405265141786) (lf 123154966773776) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 14966579355) (lf 13429734148749316948012) (lf 133056611369066) (lf 14966579355)) (node (lf 1974417) (lf 16846119099) (lf 1974417) (lf 1974417)) (node (lf 114362766901390) (lf 3391835) (lf 114362766901390) (lf 114362766901390)) (node (lf 139103322218709) (lf 136349643374616) (lf 139103322218709) (lf 139103322218709)))) (node (node (node (lf 1187983) (lf 15101305049) (lf 136350046027806) (lf 1187983)) (node (lf 1368103) (lf 13651122103080490647602) (lf 1368103) (lf 1368103)) (node (lf 66524279119897) (lf 8657969249) (lf 66524279119897) (lf 66524279119897)) (node (lf 14631469267) (lf 3539313) (lf 14631469267) (lf 14631469267))) (node (node (lf 10671562903) (lf 127008761233574) (lf 138550948364346) (lf 10671562903)) (node (lf 58827831894059) (lf 139104664576181) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679561) (lf 3473695) (lf 1679561) (lf 1679561)) (node (lf 66526963769417) (lf 3383707) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 120409073901723) (lf 130307900334251) (lf 126458870415456) (lf 120409073901723)) (node (lf 11745452199) (lf 16712106216) (lf 11745452199) (lf 11745452199)) (node (lf 14698520779) (lf 3473723) (lf 14698520779) (lf 14698520779)) (node (lf 9224371956933029675162) (lf 133050571571216) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1302685) (lf 139104396091565) (lf 136355548954736) (lf 1302685)) (node (lf 1378133375302656018) (lf 14020102025498287898684) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1712209) (lf 3408225) (lf 1712209) (lf 1712209)) (node (lf 1826911) (lf 1277980) (lf 1826911) (lf 1826911))))) (node (node (node (node (lf 1630351) (lf 1843423) (lf 133051376877596) (lf 1630351)) (node (lf 1286289) (lf 62129722695761) (lf 1286289) (lf 1286289)) (node (lf 133053390684339) (lf 1056887) (lf 133053390684339) (lf 133053390684339)) (node (lf 62128917192721) (lf 3424615) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1224988445433233416) (lf 16242229475) (lf 131953073193006) (lf 1224988445433233416)) (node (lf 15503532199) (lf 1126034063570518226) (lf 15503532199) (lf 15503532199)) (node (lf 1414163272302936090) (lf 3482023) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 7852433429) (lf 3375481) (lf 7852433429) (lf 7852433429))) (node (node (lf 14563877015) (lf 136904835915945) (lf 1966192) (lf 14563877015)) (node (lf 128654538801323) (lf 1135043461982863540) (lf 128654538801323) (lf 128654538801323)) (node (lf 21878079559) (lf 3326245) (lf 21878079559) (lf 21878079559)) (node (lf 136903762026649) (lf 3539327) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 10478164998020038606860) (lf 1126029664987136170) (lf 138553498501216) (lf 10478164998020038606860)) (node (lf 1433769) (lf 16980599003) (lf 1433769) (lf 1433769)) (node (lf 7315529805) (lf 3195205) (lf 7315529805) (lf 7315529805)) (node (lf 53332555767837) (lf 1245208) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 1006739467) (lf 53332555800657) (lf 1294366) (lf 1006739467)) (node (lf 1843345) (lf 1657395039200673872) (lf 1843345) (lf 1843345)) (node (lf 7852171285) (lf 2056415) (lf 7852171285) (lf 7852171285)) (node (lf 16174948553) (lf 3309933) (lf 16174948553) (lf 16174948553))) (node (node (lf 5570256915) (lf 13208400238713586106406) (lf 119859250413626) (lf 5570256915)) (node (lf 1384615) (lf 1126033512673722546) (lf 1384615) (lf 1384615)) (node (lf 137451504287898) (lf 3490065) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832836821) (lf 3219847) (lf 14832836821) (lf 14832836821))) (node (node (lf 32437673631771) (lf 1080992019110232232) (lf 123159932829786) (lf 32437673631771)) (node (lf 15906218155) (lf 8121147507) (lf 15906218155) (lf 15906218155)) (node (lf 5973352521) (lf 3506479) (lf 5973352521) (lf 5973352521)) (node (lf 1794139) (lf 102264245534736) (lf 1794139) (lf 1794139))) (node (node (lf 1288081172555055126) (lf 1941613) (lf 136354877866086) (lf 1288081172555055126)) (node (lf 1974445) (lf 16846315707) (lf 1974445) (lf 1974445)) (node (lf 15906480331) (lf 3162451) (lf 15906480331) (lf 15906480331)) (node (lf 139103053766869) (lf 128653061865496) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 25839664226315) (lf 12987084341976316444752) (lf 128653464518686) (lf 25839664226315)) (node (lf 1482921) (lf 1990771) (lf 1482921) (lf 1482921)) (node (lf 1458342) (lf 8658067553) (lf 1458342) (lf 1458342)) (node (lf 63228026183699) (lf 3457393) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 15944596496403) (lf 127558852821190) (lf 131953878499386) (lf 15944596496403)) (node (lf 32438747504683) (lf 13724918087124272185396) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723570860061) (lf 3359007) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526963769429) (lf 3506557) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 50029859659795) (lf 1630362445917470762) (lf 133055537627226) (lf 50029859659795)) (node (lf 166029410254862) (lf 113643749955258445950943320) (lf 166029410254862) (lf 166029410254862)) (node (lf 15638077641) (lf 3359035) (lf 15638077641) (lf 15638077641)) (node (lf 122610379350227) (lf 126453501706256) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 10671546511) (lf 139104396091627) (lf 136355146301546) (lf 10671546511)) (node (lf 1080959579624636560) (lf 14020102025498824900700) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 122059750981774) (lf 3539291) (lf 122059750981774) (lf 122059750981774)) (node (lf 139103322218701) (lf 138548666662936) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 1302671) (lf 15101272273) (lf 138549069316126) (lf 1302671)) (node (lf 56628003282983) (lf 13651122103080490516530) (lf 56628003282983) (lf 56628003282983)) (node (lf 66524279021593) (lf 3162371) (lf 66524279021593) (lf 66524279021593)) (node (lf 16242082003) (lf 3391859) (lf 16242082003) (lf 16242082003))) (node (node (lf 1253527) (lf 1908841) (lf 1785946) (lf 1253527)) (node (lf 58827026554891) (lf 139104933028021) (lf 58827026554891) (lf 58827026554891)) (node (lf 1745097) (lf 3490079) (lf 1745097) (lf 1745097)) (node (lf 53332287234073) (lf 3408255) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 102265185861787) (lf 138004616011979) (lf 128657893703776) (lf 102265185861787)) (node (lf 11745452175) (lf 16712106200) (lf 11745452175) (lf 11745452175)) (node (lf 15772262603) (lf 3506491) (lf 15772262603) (lf 15772262603)) (node (lf 1810525) (lf 136349106503696) (lf 1810525) (lf 1810525))) (node (node (lf 1302681) (lf 1080994218401956012) (lf 138554572243056) (lf 1302681)) (node (lf 1378164161628233746) (lf 139105000128748) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 62128917192781) (lf 3473761) (lf 62128917192781) (lf 62128917192781)) (node (lf 6510338139) (lf 119857237147676) (lf 6510338139) (lf 6510338139))))))
set_option maxRecDepth 65536 in
private def p1247097 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b2243c1550285 0xef419b448985a2 0x11741208464866f 0x12360e083ec8917) (w 0x11f423081c107e1 0x11bc246845c891f 0x12461d583a8891b 0xe561d483ab0729)) (q (w 0xb5a1a4c3bd0691 0xdea1d4c24105a2 0xeec1864493866e 0xef41dd432d865a) (w 0x1256186837b0777 0xef41ab4497842a 0x11ac0c383d686af 0xeee1dd83a687af))) (q (q (w 0x121e0bc816b090d 0xcba24cc32b0681 0x41408c432f8706 0xfc054811a8937) (w 0x127e1a48390893b 0xf1a250c3c50619 0xd061a0830d0656 0x128e1a683990679)) (q (w 0x852252c0390231 0xb4422144a7830e 0x12ae0ff843e8953 0x1102256c4a90895) (w 0x16c03844ab8956 0x121e243817a895f 0x942258c0bd01ad 0x1c2259c153046a)))) (q (q (q (w 0x9dc14a44b58946 0xecc1da837c896f 0x12ee1c183808973 0x1b425ec4930425) (w 0xef41b9406d8402 0x12fe1da835886e7 0xc941b544c18672 0xc32192c3470276)) (q (w 0x7d40a143478782 0xc9c1a641f583ee 0xd361a483b083ef 0x50a1e0c0230845) (w 0xcac1ce44238312 0xcac1a844c3851e 0x7c60f88142898b 0xcfa263c3b50765))) (q (q (w 0xe0410944c98652 0x39404d44cb8652 0xd3a267c42b099b 0xca619f80d90652) (w 0x10ae26780e70855 0x4b2267c2b905bd 0xd241bd44d1819a 0x134e25c82168693)) (q (w 0xc4226ac2e70621 0xed41ba44d7840e 0x136e189841e89b3 0x137622382430885) (w 0x137e18b831308c9 0x1386209831b0839 0x138e18c831d08c9 0x13962078203087d))))) (q (q (q (q (w 0x38a273c0ab0475 0x80420744e98156 0x128c03944eb8882 0xa8c08344ed81b2) (w 0xb4c22444ef8222 0xcfc1c183c489e3 0xf161a08072867f 0x138c230831b08f9)) (q (w 0x13ce080812c89c7 0x5ec0aa816b0325 0xc9c1cb44f582f2 0x119c0f2844e864f) (w 0x5040c943978802 0xef41c44193827e 0xef60a681788713 0x13de09b80bd024d))) (q (q (w 0xec21d0c3ab0741 0xe9c16d43898712 0x13e60be817885b7 0xd0c18fc3ad063d) (w 0x2fc1a1c0930002 0xed41cf40bf8172 0x13ee00f84ea873f 0x5e21c9c4c70725)) (q (w 0xac417c44fd8016 0x140605480e289ff 0x322281c1f701a9 0xed41a540c9819a) (w 0x2f4214435986b2 0x63c0a145058876 0xcae19583608a0f 0xa3a1b0c3570761)))) (q (q (q (w 0x142e1208509830e 0xf520f7c1ef03e1 0xe320f8c4130032 0xed41c5438d8732) (w 0xe660d6819e8717 0x35a286c18f02f1 0x6cc181449f893e 0xd941d6836e8a1f)) (q (w 0xeb60c8822086df 0xc42288c27105f9 0x2403d451383fa 0x9c41464515803e) (w 0xe1e1d583868a2f 0x9421d5c1af0285 0x50a128c2950166 0x63421145198392))) (q (q (w 0x35c1a682fc831b 0xd3618480bd04e2 0xd921a8c4c306a1 0xc7e09d8001063e) (w 0xff2192c3250125 0x108e21f836580aa 0x8421cdc3830735 0x146e03784c38926)) (q (w 0xb6228ec3b50671 0xb3c159830d0776 0xeee24a821085b3 0xdd228fc05b00dd) (w 0x16c0e9851f0a3a 0x14660e2851886eb 0xc4228ec04f00dd 0x7840e9452185de)))))) (q (q (q (q (q (w 0x149600281788a47 0xcfe186833f00e1 0xeea1c0c39b0701 0xefc186439b83c6) (w 0xbdc1d983b5077f 0x28e051811a8767 0x4ea293c1e10775 0x3411c436b86d6)) (q (w 0xbac1884529846e 0x4a419583c68a57 0x1c0b9452d861a 0x4dc092400782ee) (w 0x14c60c880068a5f 0x462249c49300e1 0x1222299c1170012 0xe424d44898482))) (q (q (w 0x14d612382e08937 0xa26144839305ed 0x8f21c9c1030135 0x4a2053c0a7029a) (w 0x57c003453780b6 0x93a29cc143031a 0x40c155453b8162 0xac416e453d8576)) (q (w 0x150615c82fe8a7f 0x4ea1b4c3690275 0x81c1d6436f86de 0x150e0048116875b) (w 0x14521d4c3190751 0x80c28f45158416 0x14c610385308a3f 0x129a291c1ff0a45)))) (q (q (q (w 0x7fc29344a7863a 0xc8619080008a4f 0xca000c3230001 0xd1404940338662) (w 0x4ee1b3813a8127 0xc32191c3c70619 0xed4199430d8786 0xce1da80328663)) (q (w 0x4ea199c3830669 0xde4190413b875e 0xcd61bc83688643 0x21a2c36306a9) (w 0x2c4259400186c6 0xd8e101837486ab 0x8f21b3c3170a4d 0xa021b4c14d015a))) (q (q (w 0x154297428181a2 0xde6171831086eb 0x4ba1c1c2ed0621 0x57400343af80c2) (w 0xaa40d682ae82bb 0x5ce0b18172835b 0x46a157c2810529 0xf0e02083b5815a)) (q (w 0xaaa153c19d054d 0x8141884195832a 0x1284264806e878f 0xece13883b28967) (w 0xbec1ba829b03a1 0x149e06782828537 0xe3a297c26504da 0x9d60658275066a))))) (q (q (q (q (w 0xa6a1c7c1610a5d 0x74214dc1e500aa 0xc0a297c05103ca 0xdbc0cd427b84f6) (w 0x7e40fd81428337 0x7ee16784a083f3 0xdbe17d84b90421 0x151611e81530471)) (q (w 0x12da2a3c4bd00dd 0x4c22a4c15502b2 0x41408b454b8182 0x9b40b885268a9b) (w 0x132c250426584ca 0x84c25c82fc8997 0xb7a25cc1e9026e 0x91411b4527836a))) (q (q (w 0x46408882ca8a9f 0x154e12182e08aa3 0x76a2aac2cb05bd 0xafc16e419f833e) (w 0xb9413c830283b7 0x155e12582e084f3 0xc422acc2bf0135 0xaec16f455b85e6)) (q (w 0x157e082812e8abb 0x14ca2b0c27d05fd 0x4dc14d4563820a 0x9940a0819e8537) (w 0x2cc127419f871e 0xe3e178831084cb 0x45a2b2c2e50621 0x5840cf456781f2)))) (q (q (q (w 0x67e1c0828c82c3 0xdb2146c2b305f5 0x8fc145413b8276 0xe8c15b436d85ba) (w 0x5b41d543a3866a 0xeae0b7829482db 0xa020c5c18b0a0d 0xe408d428182de)) (q (w 0xeae1d582ae8a0f 0xaba128c28104a1 0xbb4175817302a6 0x99a0a9c18f027a) (w 0x9dc181418f818a 0x5260a4854e8503 0xa3a0a0c14104fd 0xabe0c384a70702))) (q (q (w 0x15920b0c2f102c1 0x15240b94381840e 0x135a0a8c13d02a2 0xa4416e454985c6) (w 0x15a615f82de8a9f 0x146211bc243046d 0x62428c456b82ba 0x17e02f81dc8adb)) (q (w 0xbfa0eec1ed0759 0x6c416541ed81a2 0x129a2b8c2dd0adf 0x45a0cfc187033e) (w 0x7a41b74573820e 0x6a60d4819c86df 0xc9c2bac23f051d 0x15e6169832c8aef))))))) (q (q (q (q (q (q (w 0x58a064c0c901c5 0x15427b40e382d6 0x144101807082d7 0x13dc1b085108af7) (w 0x27406c4361826e 0x61c26985108afb 0x15f6262857c89a7 0x127a1a8c35101b1)) (q (w 0xf0224fc517017a 0xc421e0c4eb01a6 0x10c4255857f85ea 0xe3c064458183fa) (w 0x160e054812103fa 0x5e21e0c5810782 0xf0425540e381c6 0x1606055811a8783))) (q (q (w 0x7f42c2c04100f5 0x162627580230b0f 0x162402e85830859 0x7fc21f84eb0046) (w 0x27c1a140238782 0xf060f4836083ff 0x35209dc13b028d 0x5f410b4147898a)) (q (w 0x160e09b8404842f 0x10822c4c0050235 0xe3c22240238046 0x4dc0f4834d0b17) (w 0x13ac0fe807d07fa 0xb721a6c0230956 0x7f426a458d8572 0x10b41a6844d0b1f)))) (q (q (q (w 0x1742c2434d8956 0x12ac27581fd069a 0x161a1a6c4eb003e 0x1741a6c34d002a) (w 0x13aa2c3c4ab09d6 0x27408d434d869a 0x16461ae81f701aa 0x7f41e084d50899)) (q (w 0xd34024858b0612 0x12ac0fe807d07fa 0x13ac0118587085a 0x161e020811a869b) (w 0x100409b84d508cd 0x12ac27581fd00fa 0xe3c22f458b869a 0x8c25581fd017a))) (q (q (w 0x13ec2c2434d869a 0xd2c25f81270092 0x162c01181fd01ae 0x13aa27dc34d09d6) (w 0x164409345858082 0x7f42c2807b0092 0xd34275858b0046 0x159a1a6c4fb002a)) (q (w 0x35409184fb813a 0x161a2c2c4c50656 0x10b4275805d0a2a 0x17622384ab069a) (w 0x72a1a6c14b0a19 0x52416e82e10362 0x3520a4c05d0486 0x462286c239013a))))) (q (q (q (q (w 0x71c2a845158082 0x52416e82e1007a 0xbb402e84eb0486 0xf6255851305ce) (w 0xb7c0da8217000d 0x96c14e815b0562 0xd6c1c684bb0742 0x3e4091835d06be)) (q (w 0xf422185150446 0x111405e822903fa 0x10b409b802305e2 0x1f41fe81e905ea) (w 0x1124173844d09d6 0x144c22084ab05da 0xee201ec3090616 0xf4225828d0b0a))) (q (q (w 0x2f417684490612 0x4dc01182f1088a 0xff40f482f5085a 0x110422684eb00fa) (w 0x8e255851305ce 0x4600880130685 0x9b2009c2230539 0x101201ec26702de)) (q (w 0x17621b8419009e 0x13320a4c2e90605 0x6ac0ce416f81ce 0xb1c28782c8833b) (w 0x7840f1840a8357 0x10240e083e2838f 0x10c40f183fa842f 0xffc0f4845a84b7)))) (q (q (q (w 0xacc23a426d838e 0xf8415983dc851b 0x5c60b8827e853b 0xe5a0cac2b10329) (w 0x5c4180427f84da 0x67a163c2ff02e3 0xb44196430b8382 0x9a417582268687)) (q (w 0x56429d426984d6 0xd6e16e82df04d7 0x6c409f853b05c1 0xa2a1cbc35b0596) (w 0x9dc17f44ab8482 0x143e05e825689d7 0x137c233831b0909 0x14ee0ab825289bf))) (q (q (w 0x154622081c107cd 0x44408b458b8896 0x164e05481168b23 0x3cc2cac0ef0135) (w 0x150617185408b2f 0x16660da82e10b15 0xd0e1d48343074d 0x44a2cdc16d000d)) (q (w 0xbec01a80f90562 0x12fc2638065024a 0x201ac1370662 0x50a00dc36b0036) (w 0xba418841138586 0x145e18a85168287 0x14421c7c209071d 0xb941404511862a)))))) (q (q (q (q (q (w 0x14be101852e8503 0x542257c203095d 0xc3c0a9415182aa 0xd8618a836082a7) (w 0xd0a1e0c31d0781 0xc4c16c43438632 0x14e6103853885b3 0x67a144c3150511)) (q (w 0xc5c1b7419f863a 0x134e18e84d286df 0x4c2185c31b0615 0x8240ae459d85d2) (w 0x12e618b84b882bb 0x127a0b0c20902c1 0xb34154449f862a 0x18c03d41ad835a))) (q (q (w 0xaa6001811a80c7 0x46c166c0ab06b5 0x8e42a282528b3f 0x104c04783cc8a8b) (w 0x168e12182dc8b43 0x13f22d2c01f0699 0x44408c40218042 0xf414144fd85ba)) (q (w 0x9c40cf403d84ce 0x1124159844c8507 0x7660ec83ac8b4f 0x31e04c80c709e5) (w 0x6b60d680a50449 0x158613e81ab0ac1 0x11ea2d4c1010135 0x5e22d5c47f0566)))) (q (q (q (w 0x12c00045ad801a 0x3c42d4404b809a 0xba417f45af81da 0x16c20d5c1ab0b63) (w 0xb220b8c2e902e2 0x5c417481ab0282 0x7e40f780608283 0x1600282a880c3)) (q (w 0x5560ab815505c1 0xb2a0abc14b02e9 0x99a0b8c1050202 0x45a0fcc03d01a2) (w 0x2942d442678156 0xbea154c1190236 0xb820cac1d1032a 0x16ce12582c98ae2))) (q (q (w 0x14d612385710a69 0x1c4257804f07fd 0x1a194c3290ae3 0x9240b68293061e) (w 0xc1417f82df05ba 0x3bc07985590a9e 0x92626284b082db 0x100a17fc23f0a7d)) (q (w 0x7041dd453f809e 0x8c21883e50636 0x156618d84968a9f 0x16d602a805b07f1) (w 0x16de06b84a3095d 0xca1a4c34901ad 0xdc01d80fb032e 0xce405b80bb03fe))))) (q (q (q (q (w 0x642bd85b70652 0x105c2da84030406 0x234041808907de 0x11d423483d90212) (w 0x56c12c40338136 0x64414a817704de 0x7dc1c684b1002a 0x2f42da812906ba)) (q (w 0xb8c172830f0066 0x3ac21080ef01ea 0x2fa019c2e701e6 0x36406b8197013e) (w 0xcf41cf81f70542 0x42400c857b0672 0x10341fd82cf0446 0x10ec1e784330136))) (q (q (w 0x22401984350872 0x5b429980f90106 0x3bc07a82e305ca 0xba407980eb0842) (w 0xf6400c84168067 0x14a40194037817a 0xce17182e50452 0x132404484e50ae1)) (q (w 0x104400c84b1069e 0x114c21783d30106 0xb9c17484210066 0xce07580f505ca) (w 0x110204fc0190b6d 0x2742c340338066 0x2f41ae81f701aa 0x3ee18d844a817f)))) (q (q (q (w 0x2fc09480f90a65 0xc8a05fc365017a 0x2fc2224147828e 0x1f4075842105ca) (w 0xb3c03f854e817f 0x2fc21c843b04b6 0xcc10682e302da 0x7fa05fc07d05d2)) (q (w 0x4d4099852d00a6 0x14cc228858501f2 0x35400b809d0472 0xc6c19184c50962) (w 0x11641ff80bd059e 0x114c22b842f07a6 0xb9c0b6807d017e 0x3d417182e50452))) (q (q (w 0xcc10680230842 0xc8a029c0eb05d2 0xb3c18d80190492 0x10bc1e984590822) (w 0x834011845308ae 0x14b401782a0817f 0x45c06580f903fe 0x1054111850f0b0a)) (q (w 0x2742cb82390212 0x12c406a8019002e 0xe2c1a383a1017a 0x5e19184c5077e) (w 0x105c017c019095d 0x8c25084c9002e 0x13ec0944017841a 0xf3405e805b01aa)))))))) (q (q (q (q (q (q (q (w 0x12fc262801707b2 0x8c07a83bf0646 0x5e18d82cf041a 0x106c065c0bd013d) (w 0x1072094c47507ba 0x5c23b83df0196 0x5e07a82290252 0x2740ff82390865)) (q (w 0x36402c80570172 0x1324262807101ae 0x42400c81fb0646 0x26c206831b059e) (w 0x10d421c843b079e 0x108402980bf002e 0x3ac019820d0046 0x8a407980f501de))) (q (q (w 0xb9417482e705c6 0xc54186401782da 0x14e08885328067 0x2e6162818b096d) (w 0x3fc15b83450749 0xac429340bf8216 0x73207fc2fb0422 0x64038410b8362)) (q (w 0x103a099c05b0253 0xe403741358032 0x7600e83bc8317 0x84a0e6c38d04ad) (w 0x13c1fe41fb83c2 0x9c40e680328407 0x95c1c482f8839b 0x926178843e8473)))) (q (q (q (w 0x65626384d90329 0x57212bc50b07a1 0x61c0fd415d8312 0x7a42654189862a) (w 0xc540118441030e 0xac0a7831e83f7 0xbec0b4800f034e 0x1c403782110426)) (q (w 0x12ec1d8806700ca 0xd7c1ab83330992 0x4dc02781e9024a 0x151a007c3170402) (w 0xc5c100805b03c2 0xb8c15c83008057 0x5a625180d680cf 0x6560f0805b0329))) (q (q (w 0x732091c0bd0245 0x641e841a78446 0xd6c0888396839b 0xaac0eb819c8403) (w 0x11220cec103057a 0x56413241d7859e 0xb7a12cc4cf0b1a 0x76c15f824f02b2)) (q (w 0x99600c84b084b7 0x141a150c0a10ae5 0x36c155c073013a 0x12c41ac8126856f) (w 0x130c0994127817a 0x4c2162c31703c2 0x126c03940cd819a 0xce426380fe8263))))) (q (q (q (q (w 0xf4a07fc33706f6 0xc7e00c82f98412 0x1fc042830f075d 0x33618780cc8653) (w 0x132a199c0510a35 0x82422c4345830e 0xd6618a846086af 0xb740d781590395)) (q (w 0x6c40b841af85be 0xd9612185a305c2 0x65c0d081650035 0x12640e881d30af6) (w 0xc8c1dd84d9029e 0x1440f183bf0996 0x74e0f183328037 0x152a199c2cf0035))) (q (q (w 0x78422a4389861e 0x7841e9438d88fe 0x77c109439f87c2 0xf362be811a874b) (w 0xf32208c0490abd 0xf361e283230072 0x106e07c84a50a39 0x10e61b984c70535)) (q (w 0x4ca229c0a50ae5 0x59c13a43418682 0xb8213ac2f705f6 0x115e0da820f0aea) (w 0x112223ac5a90a65 0x10fc22583fd0666 0x101e0f484068667 0x11da24dc1110135)))) (q (q (q (w 0x4442d844a38a0a 0x112a252c30f0356 0x13c422141d783ae 0x12de15d82dc8963) (w 0x26a261c0bd0a6d 0x13ee0a084cf81e6 0x78e0f184bd0af5 0x11fa25ec04f09ed)) (q (w 0x11ca282c31d062e 0x107a283c437017a 0xc0228dc43d095e 0x75c0cec2bd033a) (w 0x3da293c09b061e 0x14b604b85298132 0x34425d83a50605 0x80c21643a5869e))) (q (q (w 0x14de111850e8407 0x78e0c3801903c5 0xff4207843f088e 0x152e282808b07a2) (w 0xcca0cec30f0339 0x5b4207844b0636 0x26c0ce820b0842 0x676104808501de)) (q (w 0x111c1e8831d03c5 0x10841fe840f087e 0x82c0ce808b03c7 0x6760798209010a) (w 0x2bc17080470235 0x6740f1454f8166 0x21410582090116 0x82c207419d8882)))))) (q (q (q (q (q (w 0x4cc09b80fe83c7 0xff422683d1085a 0x3fc2b8455f8116 0xffc22d831f026e) (w 0x22c104855f085e 0x3bc2d4832881ff 0x3fe104808501fe 0x4cc07c81950671)) (q (w 0x10b4199800f026e 0xc3c1fe844d07a2 0x158c1994195887e 0x22c07f8195832a) (w 0x674042827f03c6 0x2142a540ff8412 0x3fc104819d0416 0x78c2a7819481ff))) (q (q (w 0x82407f808b010a 0xc5c22640ff833a 0x3fe0ce80ff032b 0xbec01681a3017d) (w 0x1941ba852f0536 0xcc425f84d9098e 0x4dc00c857b0672 0x108407f8440805b)) (q (w 0x3fe0d78300817f 0x68e187819d857e 0x19e15c81af00cd 0xdec10a84570425) (w 0x1cc19e8337064e 0xf442238019030e 0x3641d2809a835f 0x2740528019030e)))) (q (q (q (w 0xe408d83d1088e 0x19c18784b1035e 0x19e10680d3017e 0x6be1e880190789) (w 0xc7e1e880190799 0x5b40d1808700ce 0x19e10680d3017e 0xc0413e82bd099d)) (q (w 0x129c0ef84470606 0x10b20d1c30f0422 0x126425780710822 0xf4400c81a3070a) (w 0xc3c0eb843f010e 0x83406980bf0b16 0x68c043831e8347 0x19e207820900ce))) (q (q (w 0x294123858d0ae5 0x3b40ce809a8347 0x83413ec09101e2 0x74c21f431f861e) (w 0x3b4293432987fa 0x12b408d80a50122 0xc7c2c583290072 0x29610680d3017e)) (q (w 0x162c1fe839b087d 0x16bc1d7431f841a 0xc7a194c30f0122 0x2fc18780a504fa) (w 0x834104806701a6 0x3d40484067881e 0x126415580d8814b 0x1e4051427d898a))))) (q (q (q (q (w 0x10b421181248557 0x19e1058066863f 0x78c1cdc13307a1 0xe960f0844c83c7) (w 0x78c19b837b0422 0x70424241e3885a 0x2fc2c543af87ee 0x162a1ffc20d01a6)) (q (w 0x82421f4411841a 0x115e0f48408885f 0x34c05f858b03c5 0xe6c20741e3841a) (w 0xe6e1c28499085a 0x3bc24dc49b0a65 0x6240da844705be 0x103c22683d1058a))) (q (q (w 0x10bc0f1839b085a 0x7a420241e3810e 0x126c16f439b88fe 0x71c10881b507fe) (w 0x80c01a809a87ff 0x71c216844d07fa 0x26c2da80348937 0x126c20f840d07f2)) (q (w 0x10bc0e383ff06fa 0x2fc0f1809101da 0x10420e3c20d01a6 0x34c05f81b505c2) (w 0x129c1c641e3841a 0xe361088209073e 0x4f40aa816302ad 0x6c415281cb03f2)))) (q (q (q (w 0x8ec25682dd05c2 0xcb4002800b018a 0x78c1c6837b0412 0x2cc08d81170ae6) (w 0x25407880f3015e 0x2fc18781c7012e 0x11d2062c20d01a6 0x1bc207415581de)) (q (w 0x113429183770932 0x46c0ba803902b6 0x93c0568005029a 0xb7c165813f0326) (w 0x16642c581050092 0xe3426880cd036a 0xc3c0aa852d01ee 0x2fc0628209087e))) (q (q (w 0xca20a6c20d01a6 0x8240a68163810e 0x31410680d3017e 0x71e22b8484829b) (w 0x103a0f1c1010a65 0x124094c3d10252 0x78c2ca80f7019a 0x2fc104816301a6)) (q (w 0xe1424c820d01a6 0xe320a6c0c5029a 0xb242c581d7092a 0x3cc05780b30a9a) (w 0x2fc0a6809701e2 0x316062820d01a6 0x2bc059854d0591 0x134c23b414d812e))))))) (q (q (q (q (q (q (w 0x11120b1c3df08fa 0x113421683fd02d6 0x82c062416b887e 0x112c2d382fa818b) (w 0xce40c541e3889a 0x62e02780350232 0xb22033c0670189 0x14e2d1824300a6)) (q (w 0x63a062c0990ac1 0x19c188418f84ee 0xa0403480a484ef 0x16a4097809b018e) (w 0x316174816d018a 0xde2097c0670705 0x61c24f428180ce 0x56c1b142a58032))) (q (q (w 0xdde28d845a8653 0xc40dc81bf0335 0xdec26181d10422 0xcdc0b284bf09b2) (w 0x147c1b1802b0672 0xf42018c05b03c2 0x111c04384bb0312 0x130c2ca83fd06be)) (q (w 0x46407c8103001e 0x14ac22280310072 0x19c21f844d085a 0x16c22d4165852e) (w 0xb4423e4189887a 0x66e10a84a707ae 0x11120b2c12f02c9 0x10fc226842d0062)))) (q (q (q (w 0x14ac09782970072 0x16c1e7403180ce 0x1cc037801907a6 0x59401880a2825f) (w 0x25c0d681168063 0xc62b1803082cb 0x21c1fe82030781 0x14c22382a507a2)) (q (w 0x6b6226842d088a 0xd7e0f4804f06c1 0xf4416282490621 0x10b400783fd010e) (w 0x12c41e24249889a 0xf4429480190486 0x10b400783fd010e 0x44416e80d3089a))) (q (q (w 0xc429980f9020e 0xb4423643618072 0x101c2414363859e 0x6be0eb81ae871b) (w 0x75c04382030965 0xd8401c81ae8783 0xd8401c83c10062 0xb441ef43618062)) (q (w 0x128410a819b07ae 0x66e19b84c906f6 0x69a1e9c2d30901 0x6d412441a785a6) (w 0x14a408343f985be 0x4441fc43ff8232 0x464083811901f2 0x101e27e82c887f3))))) (q (q (q (q (w 0x19c00682930a49 0x340d68200801b 0x46408d83f9080e 0x162c12441ad80ce) (w 0x10c01881ad041a 0x19c1b0811901f2 0x75c05e81468493 0x46c04e842d088a)) (q (w 0xc41b081ad0492 0x12140078408828f 0xb141ef41ad8876 0x92621d848508b2) (w 0x6421b84af08a9 0x84410a839f030e 0xdec1b1832c842b 0x66e0cd8249042a))) (q (q (w 0x162c0eb8367087d 0x11e210ac20d089a 0x11f2124c43d017a 0x11bc23b84a3034e) (w 0x16b20d3c4850902 0x114a1b0c11b0b12 0x3cc0a34367812e 0xf3c1388536873f)) (q (w 0xf641ed83dd07c2 0x129c28380da87bb 0x13141c583dd0032 0xc8c1df83d70976) (w 0x69c1b185590942 0x3c41cb819b071e 0x2740698367073e 0x51c01880970ae6)))) (q (q (q (w 0x15cc058859881b7 0x8340a380db012e 0x11ba058c0310086 0x2c206dc36307a6) (w 0xabc223414782aa 0x46411f85af07a2 0x21c0e6419b880e 0xff41c2849900e6)) (q (w 0x10fc0f081d30422 0xe418882f5089a 0x8520d3c0670336 0x69c0e6c31105ea) (w 0x2c4018804300ce 0x5642aa41a7828e 0x404164824f027e 0xa741d442158a66))) (q (q (w 0xa761ef83d707b6 0x11f21cfc0970b65 0x7321e9c47b059e 0x73604b80670a6a) (w 0xf1400c80f10539 0xcb41d384970072 0x7340a680a301b6 0xc405881a701e6)) (q (w 0x16400040a38086 0x12641b5806f00ae 0xbdc14483b902fe 0x10fc223827103c2) (w 0xed2000c44d088a 0xac417a80010072 0xb7c2ad8311047e 0x162c000c06705c2)))))) (q (q (q (q (q (w 0x6d40588043041a 0x51c05181bf0372 0x15c10a858a80af 0xc4021820d028e) (w 0x162a018c0a30162 0x2c40518031029a 0xf7a018c043041a 0xcb416d4057813e)) (q (w 0xe41e081ae80b3 0x27e1da828102da 0x3d418082e7025d 0x14cc01c81070222) (w 0x36c25084c903be 0xa4400b40a382da 0x2c60888301060a 0x77c0518119020e))) (q (q (w 0x5b404f80db0776 0x31204fc0310502 0x34c140809f01e6 0x162c0188043041a) (w 0xc4021820d02da 0x28e1408030813f 0x162062c1ed058d 0x21c1e8412f8482)) (q (w 0x10fc0e983fd0196 0x135401c842d088a 0xc4033831105ca 0x2f4281835c828f) (w 0x10b4222843f0986 0x46407c84d50aca 0xc40a3811b013a 0x32c1e8414780ce)))) (q (q (q (w 0x111421f809b01da 0x159416f82bf085a 0x6d42c5836709aa 0x10c033820d028e) (w 0x14ca0a3c0a30062 0xb7c15f8107820e 0xff40f3813a834f 0xf441438087045a)) (q (w 0xe1c0c3817f0a1e 0xeec11181830716 0x11141df8347092e 0x12c42218447085a) (w 0x6be03385650892 0x6bc0da81a70b15 0x28c0a38043041a 0x16a2021c09f0062))) (q (q (w 0x27e08c811b015e 0x10c051c0670285 0x54c02940318062 0x168c17081b10396) (w 0x103a021c3110486 0x2c429940318062 0x2c61cf815480a7 0x3cc07782bb0135)) (q (w 0x4dc00c8126828f 0x17420283db024f 0x54e23f843708e6 0x13c00c8493094d) (w 0x69e21a840307b2 0x67c1e7835f0795 0xd24253419f84e2 0x10f41f080bd0032))))) (q (q (q (q (w 0x22c0a981a7033e 0xa8c1884153810a 0xb141f4419f85ba 0xc4407a82ed0792) (w 0x6be04383e2834f 0x6c6152835f0792 0x14ac1f781a707e2 0x6e61c183e8834f)) (q (w 0xc41f281a707ed 0xcac0b541a780ce 0xbb413f8211070a 0x214033852b041a) (w 0x69e0d380670622 0x4a20dfc0d101ed 0xcac21c41cd8406 0xe141bd837d07c6))) (q (q (w 0xb141e48211010e 0xfdc1f983e903c2 0x12640e641e787ca 0x21413f8211070a) (w 0xc4417881e7041a 0x22c01881a700ce 0xbc40d3803103ce 0x14320f3c0670622)) (q (w 0xe9c26282d7047e 0xacc167832d0646 0xfbc05e804307ea 0x8a41f283f707e6) (w 0xb8402384068087 0x3e40c541ed8486 0x26c0e38409035a 0xfea0c5c4850876)))) (q (q (q (w 0x7a41e5840304ca 0x75c19183bb098a 0x64167833e835b 0x102c1f08483009e) (w 0x3bc0c581ad087a 0x10c0f680850116 0xd9c0188067041a 0xfba021c1e7034e)) (q (w 0xf941fb83f10362 0x79c02181530317 0x32c21640438062 0x22c22283d1087e) (w 0x14ac176841102a7 0x6d42a980670622 0x9d410941a78086 0xce419b84c706f6))) (q (q (w 0xb2099c1e10266 0xf7c2048459009e 0x4ca0d6c4850876 0x113421f842d0b4e) (w 0x6b40db81bd07a2 0x1044045808504fe 0xa14106825505e2 0x6d42a980670622)) (q (w 0xada099c1a70086 0x12f410b41ad8032 0xcac0d683c9010e 0x128419184c9098a) (w 0xfd41f780bd059e 0xc41f283f707e6 0x69c02181b50aa6 0x12fc27b41a78266))))))))) (q (q (q (q (q (q (q (q (w 0x80c21681b18672 0x73422283fd089a 0x4cc0d3808b010a 0x69e033852a8267) (w 0xe400c818700d9 0xfc406983ff0792 0xfa40f0805b010e 0xfdc1f2831105e2)) (q (w 0x4cc03381a706ce 0xa641d1406d8062 0xbec2a881a5021e 0x60c19884c700ca) (w 0x1bc2a3833902fe 0x3e408c80390966 0x7a40278137001e 0xfdc1f8806d07c6))) (q (q (w 0x10c018820d07ca 0x64c29240658266 0x14b42b982cb046a 0xb7c17081a701a6) (w 0x4cc1068067036a 0x1b6032808b0086 0x43e04282f10665 0x11f40e3834507bd)) (q (w 0x19c087831082ff 0x19603681a700ca 0x1b622682a50859 0x8ac26e844507a2) (w 0x10c0da806505c2 0x194099818b0116 0x1b4223410f8062 0x1042036c44507a2)))) (q (q (q (w 0x10b2021c043021e 0x111c1fe844d06be 0x4cc0218085088a 0xb4c1a0404380ca) (w 0x14ac17883f307d2 0xf941e483ed0622 0xd82032c03100ce 0xb74023810f8526)) (q (w 0x3bc04d811105be 0x4ce295839f0a66 0x14b40c1c3970ae5 0x19409981a70317) (w 0x196021806701a6 0x14cc07c800f035d 0x19404583e507ee 0xc41f340658062))) (q (q (w 0x132404281cc8267 0x4cc0d380db0942 0x3a0d2c04300ca 0x21c007c3e30836) (w 0xfb416884a10992 0xc41f283f707ea 0x22c0d280650086 0x32c0dc4065834a)) (q (w 0xfbc1f280670792 0x696043803100ca 0xf8c007804f0361 0x6b404383c8801f) (w 0x128419184c9098a 0x3c0d283f305a6 0xfdc1f783ed017a 0x10c032803107ca))))) (q (q (q (q (w 0xf6c13884aa801f 0x3a0d2c3e107b2 0x165403641ad810a 0x6be299810300ca) (w 0x1b20d8c1030b29 0x1940d7806d81e6 0x4a0d7c00f0116 0x4e23d84730b56)) (q (w 0x46a0dbc2710519 0xb7402380f7001a 0x41c088809905be 0x194069806d0a66) (w 0x732006c1af001e 0x36c032c4a10992 0x6b40d78043001a 0x36207800f0116))) (q (q (w 0x19c2b284d502a5 0x36207800d0266 0x3e058814d0429 0xe400c81d70789) (w 0x7b404582a907be 0x74a021c52101de 0x742036c19b0072 0x53c1b980010342)) (q (w 0xac417b82890762 0x6d417082df047e 0x10fc138805100da 0x9fc2268447088a) (w 0x8341fe831105ea 0x19c00680850ab6 0x214045817e8003 0x1484021800103ae)))) (q (q (q (w 0x6033800d0266 0x32021c5630019 0x15fc22c400f801e 0x36c24084090036) (w 0x19c0428043001e 0x60008133001a 0x14841f982cf0799 0x3e04383c90032)) (q (w 0x31c26881650135 0xfc200dc2ef020a 0xacc16783b3014a 0xf8c0f4801b07e6) (w 0x34c2ad83ef001e 0xb540068067041a 0x3e01883f70002 0x416a85210665))) (q (q (w 0x3c04282f500ce 0x35a000c277001a 0x61c1cd400f896a 0xe9c1dd8497053a) (w 0x113200dc0db065a 0xf4422383fd03f6 0xc616a80db041a 0x145a021c0c103f1)) (q (w 0x28c000405187ae 0x1f4000c40f001a 0x40d88514801b 0xa6c21f406d81e6) (w 0x10b422483fd089a 0x2c61e18000814b 0x3060e382cf0719 0xa4c06bc04106c1)))))) (q (q (q (q (q (w 0x41c088806705ba 0x85a099c0010a2a 0x132c24b83af03d2 0x4cc06d80d702fa) (w 0x1b4000806700fa 0x9c4185406d8162 0xa3c17f836e8163 0x11e42398403026e)) (q (w 0x145c2c140d7886a 0x35a099c0bd0b0a 0x35e23983d9030e 0x5361e581870809) (w 0x111422384d307a1 0x54e0a681e9026e 0x111c1fe82710971 0x54e0a98165888a))) (q (q (w 0xf3c21a8283086d 0x11120a9c44d02a6 0xbec1dc832b0246 0x594107814d026e) (w 0x113421682df0562 0x3e40368153036a 0x69c000800d0a2a 0x8342c5815282cb)) (q (w 0x4ce099840282a7 0x10d421b80b10875 0x54a058c3e5079e 0x69c006806d02ca) (w 0xdcc26380a482a7 0xe141bd837d0656 0x296106827f0422 0x1dc08c80f9063d)))) (q (q (q (w 0xcac25d821309f2 0x4dc17d83b9076e 0x15cc11a83fd085a 0x166416f82b10a5a) (w 0x19c05281b5089a 0x34c03681530002 0x1de006820d04fe 0x8441bd81d70659)) (q (w 0xbc413f80770b16 0x54c033820d0622 0x142c1e44077801a 0x123424783270382) (w 0x36c00d830d02fe 0x83406980770316 0x6e006815300da 0x101203bc52d0591))) (q (q (w 0x11ea052c3cb055e 0xbec09185110532 0xcac19384c701ae 0x8441c2837f06fa) (w 0x35e0f481370776 0x5961f082af08fd 0x35c1e782af086d 0xf42052c0a502ca)) (q (w 0x12ec10980d7830e 0x7a409b82fb076e 0x10b4226844707fa 0x2940da82df0562) (w 0x6c0698077047e 0x2960a9806d001a 0xeec24b81e90299 0x4ce0a6813282cb))))) (q (q (q (q (w 0xbec0b181b705f9 0xc9c2638133026e 0x8441c2837f06fa 0x2c40b283d30182) (w 0x61c16785588163 0xf84242848308fe 0x834052858b0162 0x1b40a9800d0036)) (q (w 0x6e1598342801b 0x1fc00080810019 0x104000400d8002 0x2960fe80be80db) (w 0x12aa058c20b0b49 0x20c01140bf8632 0x4ce172818e8183 0x6aa0a6c16d073d))) (q (q (w 0x23c011415385d2 0x4e168801282c7 0x26a0b2c0970345 0x1403d417f89e6) (w 0x1b413b81190256 0x360008067001a 0x4e23e801308d5 0x32036c1870539)) (q (w 0x14b4083407b8146 0x77c02940a381a6 0x3bc079809b0776 0x2040eb807b0146) (w 0x834000807f0b16 0x9ec0894053801a 0x1fe17381ef0602 0x204296807b020d)))) (q (q (q (w 0x14c0b6800101a6 0x340338379001a 0x1ee138845e80a7 0x28e02980830881) (w 0x3f2089c0530881 0x4401340fd8272 0x47c01d8045065e 0xb641e284a1023a)) (q (w 0x4620783d10032 0x7ac14f80fd03c5 0xdc41b583530332 0x134027804b0642) (w 0x6ec0e181290af6 0xec26483b10742 0x128419683470022 0x11241e88019078a))) (q (q (w 0x11342d383fd081e 0x23422581d707ce 0x28c0898089011e 0xbbc176816a8023) (w 0x14ac19c84bf09ae 0x9c09881cc804f 0x23c20783d10032 0x28c00881130112)) (q (w 0x9e051840e8023 0x54c2ce80cf09f5 0x128426481288077 0xba4063803b0092) (w 0x44089808f01a6 0x22404780650146 0x156c01380a30226 0x44c044808f00ca))))))) (q (q (q (q (q (q (w 0x441bc80270146 0x11042a481d6804f 0x460298011004e 0x7342bd857f087d) (w 0xf4400c84a10992 0x23c04483fd081e 0xb2013c1130106 0xba426b402d83ca)) (q (w 0xa2c13e839c8077 0x1114223801904e2 0x1dc11f844d07a2 0xd94299404581a6) (w 0x103c047855b008a 0x9c25881130106 0x2c20340498022 0x8a40228243046e))) (q (q (w 0x103c2588011011e 0x9e0898083004e 0x10b4101802d087d 0xc44178844d07a2) (w 0x4416a8049004e 0x103c04483fd011e 0x3a008c1130106 0x10b41018019017a)) (q (w 0x159401d83d1088a 0x23c044840f0022 0x49a008c1130106 0x11341e8842d0406) (w 0x14ac2b1844507fa 0x440478089081e 0x441bc81130106 0x9e13880be8023)))) (q (q (q (w 0x12b42a8848b00b1 0x440738420805b 0x2fc1ca83a8808b 0x9c411182388093) (w 0x112422384450886 0x122025c5a7089a 0x117c22e82710566 0x136233846308c2)) (q (w 0x125c1d3806d088d 0x75c2c5804d065a 0xe44013404d81d2 0x119c230845f08ba) (w 0x1340428031065a 0x4421080e903ae 0x2ac2a240278896 0x1141148027009b))) (q (q (w 0x5fa013c0110842 0x115202cc2f30186 0x125c1d381e100da 0x75c19683bb089a) (w 0x6c22e40658b16 0x194233846308c2 0xc4220401b8b16 0x89c0b0801b010a)) (q (w 0x4421080e90896 0x14274401b804e 0x2ac188854504c2 0x1084013801b0063) (w 0xd0a00dc0450022 0x9c422640278b4e 0x111c2228443017e 0x112c0eb832d0722))))) (q (q (q (q (w 0xbcc02180f680cb 0x10c07280588087 0x111c01384428087 0xff409b81e2804f) (w 0x5f411081df089a 0xcb41c883b1051e 0x111c0da81d70482 0x112c21680270886)) (q (w 0x11411380650086 0x6e00d808f0112 0x9e114804d0841 0x6c01380310841) (w 0x108200dc0450022 0x4400d802781d6 0xc600880268037 0x164a021c0e70135))) (q (q (w 0x6c210816f0206 0x61419a401b8022 0xdec25383d0808b 0x6040224059865a) (w 0x25c15040458126 0x4dc027812480cb 0x1de0a1801a80db 0x112008c0110841)) (q (w 0x47c14782b504e6 0xf542458343017e 0x119422f83eb005a 0xc9c02c846308ba) (w 0x111c2c584ad061a 0x394032809b0212 0x4407480770022 0x1160c28324805b)))) (q (q (q (w 0x112c22382570885 0xc9c016808b0882 0x112016c4ad061a 0x11141e882b504e6) (w 0x434223811f0892 0x2fc14783e702ce 0x111c2218241011e 0x12441d4812f011a)) (q (w 0xc341938447068e 0x4ec24440458886 0x11241f382230376 0x59c0228445029e) (w 0x110c12080bf051e 0xb404684470896 0xc341938347070e 0xde400d8565095a))) (q (q (w 0x132016c0310036 0xde40a1822900ca 0x6c01685650022 0x132401740118062) (w 0x45c06e812c8037 0x4040b7402d8b52 0x90428481a4805f 0x11c402884688063)) (q (w 0x44418040318062 0x46c00180c8808b 0x13618882f505e2 0x132028c1fd0afd) (w 0x304272404d8152 0x1de0b1818a80b3 0x146403b81d90a61 0x7f4011804d02ba)))))) (q (q (q (q (q (w 0xda428982e705da 0x144c17682f10452 0x1de02c81fd0afe 0x6441a684d504a1) (w 0x22e01181fd0a62 0x12a049c1fd0705 0xff42c7844d026e 0x224216838f0612)) (q (w 0x112c045842d017a 0xe3c222842100ee 0x8a41b480930046 0x134002838f0126) (w 0x8e02c805103fa 0x12e18c831308fd 0x136189831508f9 0x14601180530825))) (q (q (w 0x1182025c04b0909 0xc64239405980f6 0xc6420c407788ee 0xc6c22f407b883a) (w 0x48421080bd0946 0x12e026804a8117 0x119a026c05908cd 0x1ba02cc50506b2)) (q (w 0x8c039406f8046 0x24e011821080e7 0x84a038c02300e1 0x8c0ea40a38046) (w 0x30601183c4817f 0xeea061c02309d9 0x8c28e40c78046 0x3de0118322819f)))) (q (q (q (w 0xc3207ec023068d 0x8c259410d8046 0x47601185788227 0x132a08fc023092d) (w 0x8c01941218046 0x19e01180668067 0x14a007c023001d 0x8c00640538046)) (q (w 0x60118000801b 0x1402008c0230021 0x14e411240238006 0x15aa093c5a30392) (w 0xa9c094c2050322 0x6a41564127824e 0xb7412580ef0726 0x49c175822505da))) (q (q (w 0x49e1d681470b46 0x112409381c50759 0x15742ab809a824f 0x166a095c0ef0892) (w 0x4ac10d82190392 0x4440834127824e 0xbd409482df0a66 0x49e0938297078e)) (q (w 0x10b41ba84c10af5 0x113421f83fd081e 0x4a400c80268253 0xf44207811901f2) (w 0x5b404780890106 0x7941944027824e 0xff4207842d000e 0xe41038191089a))))) (q (q (q (q (w 0x5b40448083004e 0x11d2003c127087e 0xf42013c0ef029a 0xc542234127826a) (w 0x4ae2c882de8253 0x1ca038c04f00e1 0x8a2039c01902d2 0x4b60ba823d04c6)) (q (w 0x4b207bc49901ed 0x5ea096c0df01ba 0x56c05f40e381c6 0x117c0658412817f) (w 0x39c01640cb87aa 0x28a016c0e5061e 0x136c20e40a3830e 0x138c01d804a825f))) (q (q (w 0x304028403b8022 0x25c0ac824e80a3 0x3a098c18305ba 0x7c402841358032) (w 0xc74223405180a6 0x1084028816d0882 0x19c22041398962 0x4ee078813880cf)) (q (w 0x6fc04880690291 0x16bc0a3c16d019a 0xb2409d81498136 0xe408281590476) (w 0xbc0058041022a 0x52209dc101007e 0xb7c1708171049a 0x4fc01780410276)))) (q (q (q (w 0x4ee1038101007e 0x4e209fc20700cd 0xe401380590b5e 0x414103802f0082) (w 0x9e0178421027e 0x18613c80610711 0x1102033c05900cd 0x19c210413980a6)) (q (w 0x8a404d824300c2 0x9c11e823b048e 0x414017813b040e 0x2c02081150202) (w 0x38a017c57f004f 0x9c00580050ab6 0x87c27a4027805e 0xc74029402f82f2))) (q (q (w 0x1174278811280c3 0x49c2bd40678826 0x38e20783fd087e 0x16cc08d82a90401) (w 0x9c08081050136 0x1d603a80cc8227 0x9c07783b50429 0x1102066c095020a)) (q (w 0x137c0728421001a 0x51c0a940cd819a 0x40408280d10b5e 0x1d407280a5012a) (w 0x1242124075819a 0x8ec0288429084e 0xac4005859903ae 0x1262718039014a)))))))) (q (q (q (q (q (q (q (w 0x29c06d80510841 0xc04034859d04ba 0x504271826f0092 0xe40138091094a) (w 0x27c05780b30b5e 0x39c15580f3014a 0x404082830f0136 0xe4060404980ea)) (q (w 0xf54209811b0032 0xb3c2d782ab015e 0x3423284630136 0x137c03a8101020a) (w 0xb4210400d8092 0x1d40248113001a 0x75c063400d8a66 0x46c18d803f0b16))) (q (q (w 0x45c02281df0206 0x39c04d80a9061e 0x1bc20e402d81ca 0x120201fc03900f2) (w 0x16041c9846f023a 0xdec24c803f0232 0x11f41ef80a3070a 0x39c07580e909c6)) (q (w 0x3da024c0e5005a 0x99c15e803f01b6 0x77c02283010232 0x3ac271830f0092) (w 0xb407280e70136 0x107403e8408807f 0x10ec01f805b00aa 0xb41ab802d001a)))) (q (q (q (w 0x40c1b180c6805b 0x147c01c81190b02 0x103c04983850932 0xb422584df0aa2) (w 0xd41be403f893a 0x154421183fd0126 0x112c26f803f00fa 0x113424e802d039e)) (q (w 0xe94210802d0086 0x342168421005a 0x107a01ac42101ca 0xfe21e840b00e2) (w 0xc9c1d080310025 0xf406d810d01fa 0x112c27180e901ba 0x40c2cf8227005a))) (q (q (w 0x160407c80eb0222 0x394187811b0232 0x61c17c40138882 0x1152016c241051e) (w 0x434193802d0412 0x824228402d8952 0xd4271802d0063 0x3ac22080d30896)) (q (w 0x15dc019402d81d2 0x16422684470b32 0x48408f826d010a 0x13c422380d700b2) (w 0x14f40d4855c8067 0x3ac220830f0066 0xce016820901d2 0x15a415f804701fd))))) (q (q (q (q (w 0xac0184035861e 0x10cc23883d7082a 0x3a401680350066 0xe4220800d01d6) (w 0x55a015c01300f2 0x4b2016c2530a76 0xb7c12281cb0326 0x139c11e8263005a)) (q (w 0x8c002800b0192 0x4440758097001a 0x4c24e82670206 0x5bc01580ab01d2) (w 0x16400084408027 0x4c21080f30556 0x9642b940018136 0x40b68165015e))) (q (q (w 0x3bc000c00d0136 0x115400d834e8057 0x640f9809d01b2 0xc0c1ed80910ae6) (w 0x10dc06880ed0a82 0xc3c035802b00b2 0x11040298061014a 0x400680130842)) (q (w 0x18410584188003 0x401580130842 0x138402940018882 0x138c09c401b8826) (w 0x165c00984210002 0x116425180568003 0x1084029831b0876 0x10c4065844e8057)))) (q (q (q (w 0x5b407a801b0056 0x654029401b8842 0x82c00d84410057 0xb600680130842) (w 0x89c08b82330171 0x13ac15e81110586 0x404c816d0266 0xc6006830f0026)) (q (w 0xb4018802b0841 0x10c2015c4410026 0xb6251808b0636 0x162015c2090055) (w 0x29418784e3033a 0x601580010026 0x46407280a10b51 0x444266402b8236))) (q (q (w 0x46c08c859f0142 0x2c01740318022 0x15cc0958003005f 0xce07480110012) (w 0x45c16682bb02dd 0x39c07280330726 0x19a018c0110062 0x3c407683bd0726)) (q (w 0x10c4200804f0052 0x20404780870b42 0xe402980250006 0xae40624003822e) (w 0x13fc1b6402585c6 0x4dc2c2839d0772 0x1f42008467009a 0x117c05e80730826)))))) (q (q (q (q (q (w 0x14c21883d508c2 0xf84039841e8067 0x2c24340358492 0x13bc16f81c5000a) (w 0x940198311000b 0xe429685730a56 0x240018011022e 0x1400840038842)) (q (w 0x26059819e800b 0x2e06a803701b1 0x48c092853f082d 0x96005834b097e) (w 0xff401281370899 0x23c0448083085a 0x3e408d809d0842 0x38a012c0030232))) (q (q (w 0x2c1a784c909aa 0xc08d809d0842 0x20c21680250112 0x2b4100400b811e) (w 0x2c1c081190a56 0x110400880030236 0xe018842100a6 0x93a005c08f09c5)) (q (w 0x15a40ac8029003a 0x2c047805903b6 0x3c4076809b0006 0x25c00485728017) (w 0x192004c0af022e 0x128c09a401d86f2 0x13c2b2801d0842 0x2240418409083a)))) (q (q (q (w 0x138c18c843b07be 0x17400740258096 0x20c03d80190112 0x7403b8421017a) (w 0x9421b83db0aca 0xc00484e30096 0xc6422540098016 0x8a00ec003088e)) (q (w 0x15a42cf802f01be 0x41a011c52d057e 0x96005852d06f2 0xde405580230ae5) (w 0x8c12d809a8047 0x24005802501ca 0x34c2154009803a 0x12dc13581168047))) (q (q (w 0x1462012c1030aba 0x8fc23c82e102be 0xe1c118822f0446 0x107c0a280cf0676) (w 0x384041817902ee 0xb0408c818d0072 0x11c404e835b0402 0x9424180890816)) (q (w 0x4ac08881308053 0x8c0128029022e 0x8e02c843d060e 0x10ac095856d0041) (w 0x34c01180ab0b02 0x14b42b9402180b2 0x14ac0fb80d9013a 0x3c01f8249067a))))) (q (q (q (q (w 0x102c20f804f0032 0x8421080890106 0x2402c843d07c2 0x2c00e8447062a) (w 0x65c05f40038006 0xce40ff826909b2 0x2dc05d845b0312 0xe3c1bb80c3016a)) (q (w 0x107c01a801900e6 0x10f41f084710906 0x2418b84408013 0x3d414880070b0e) (w 0x168c01c81090206 0xc4408d84ef05ba 0xc2ca8003022e 0x12fc2b3806c800f))) (q (q (w 0x102400c80710672 0x23c189843b07be 0x137c041812f0112 0x302003c007089a) (w 0xf5420984f10032 0x3d42c3800508ba 0x13bc2d185950206 0x14c08b811b0072)) (q (w 0xc18880070022 0x45408784fc800b 0x5dc12f83aa800f 0x165400385328013) (w 0x132403883fc800f 0x22005c0d9069e 0xa54216800b002a 0x20c097852506aa)))) (q (q (q (w 0x27418884210112 0x1c00884df0322 0x160018421000a 0x12003c4df0021) (w 0x6a002c00301e6 0x2603e856509aa 0x42005c04f0269 0xa007c16d01f6)) (q (w 0x1fc031401581e6 0x138400f80b10082 0x26c07a83d50016 0x3c2188401002a) (w 0x159401680090842 0xc002816d0022 0xc12004c00301de 0xc4400b82910216))) (q (q (w 0x2340fa83ad02da 0xc041cc805e8017 0x20c10e815105ce 0x7740a58172801f) (w 0x224005813d001e 0xde42b280090322 0xc0758003000a 0x1609c84208007)) (q (w 0xc10380130002 0x400681428003 0xc02c80048007 0xac0898542800b) (w 0xc003800501ca 0x164a001c001001a 0x401d802b004e 0xea002c003040e))))))) (q (q (w 0x1e0008003040e 0x40a181290899 0x111a004c003040e 0x8840be812706a2) (w 0xb242b781b3047e 0x23c210852d0596 0x1492005c09d0106 0xb7c16e8235043e)) (q (w 0x140a1800b06b6 0xc10380070012 0x9c08d40038002 0x40038003022e) (w 0x552001c0010ac6 0x1800101e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1247097 : (runProg 5 (evenMask 217) (s1247097,get4 s1247097 0) p1247097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h43 h55 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u96 := (R (R (R Z4068 u32 32) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s1247097 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u63 Z2392 63),Z3952,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z2804 u114 114),Z4165,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u91 Z1262 91),(R (R Z3226 u94 94) u128 128),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z2027,Z3762,Z2027,Z2027⟩⟩,⟨⟨(R u103 (R u67 Z345 67) 103),(R Z2482 u128 128),(R (R Z4023 u43 43) u107 107),(R u103 (R u67 Z345 67) 103)⟩,⟨(R u91 Z948 91),(R Z2938 u61 61),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1447,Z3325,Z1447,Z1447⟩,⟨(R u34 Z2119 34),Z3837,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩,⟨⟨(R u91 (R u67 Z555 67) 91),Z2652,(R (R Z4115 u43 43) u107 107),(R u91 (R u67 Z555 67) 91)⟩,⟨Z1058,Z3007,Z1058,Z1058⟩,⟨(R u98 Z1739 98),Z3467,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2242,Z3883,Z2242,Z2242⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2744,Z4137,(R (R Z666 u69 69) u73 73)⟩,⟨(R u88 Z1161 88),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u103 Z1892 103),Z3596,(R u103 Z1892 103),(R u103 Z1892 103)⟩,⟨Z2332,Z3917,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u127 (R u103 Z2422 103) 127),Z3959,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z2880 u55 55),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1288,(R u63 Z3235 63),Z1288,Z1288⟩,⟨(R u103 Z2039 103),Z3801,(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4032,(R u88 (R u80 Z399 80) 88)⟩,⟨(R u91 (R u67 Z960 67) 91),(R Z2960 u123 123),(R u91 (R u67 Z960 67) 91),(R u91 (R u67 Z960 67) 91)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3337,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u98 Z2145 98),Z3860,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z618,Z2690,(R (R Z4121 u43 43) u107 107),Z618⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z3015 u114 114),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u103 Z1778 103),Z3536,(R u103 Z1778 103),(R u103 Z1778 103)⟩,⟨Z2266,Z3895,Z2266,Z2266⟩⟩,⟨⟨(R u80 Z701 80),(R Z2749 u119 119),Z4153,(R u80 Z701 80)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u127 Z3154 127),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u34 Z1918 34),Z3639,(R u34 Z1918 34),(R u34 Z1918 34)⟩,⟨Z2345,Z3930,Z2345,Z2345⟩⟩⟩,⟨⟨⟨Z249,(R Z2458 u16 16),Z3971,Z249⟩,⟨(R u80 Z825 80),(R u88 Z2898 88),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u82 Z1323 82),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u103 Z2045 103),Z3826,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩,⟨⟨(R u1 Z426 1),(R Z2620 u55 55),Z4056,(R u1 Z426 1)⟩,⟨(R u82 Z1000 82),Z2965,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1497 u94 94) u95 95),Z3403,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u98 Z2157 98),Z3873,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z622,(R Z2697 u114 114),Z4127,Z622⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u63 Z3023 63),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u98 Z1827 98),Z3543,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2299 u61 61),(R (R Z3907 u43 43) u107 107),(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z2755,Z4157,(R (R Z748 u16 16) u31 31)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R u127 Z3164 127),(R u96 (R u88 Z1225 88) 96),(R u96 (R u88 Z1225 88) 96)⟩,⟨(R u98 Z1948 98),Z3706,(R u98 Z1948 98),(R u98 Z1948 98)⟩,⟨Z2363,Z3936,Z2363,Z2363⟩⟩⟩,⟨⟨⟨Z308,Z2462,Z3977,Z308⟩,⟨(R u82 Z910 82),Z2916,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u63 Z3269 63),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩,⟨(R (R Z2086 u33 33) u43 43),Z3830,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩⟩,⟨⟨Z512,(R (R Z2642 u119 119) u123 123),Z4062,Z512⟩,⟨Z1027,Z2992,Z1027,Z1027⟩,⟨Z1519,Z3462,Z1519,Z1519⟩,⟨Z2236,Z3879,Z2236,Z2236⟩⟩,⟨⟨Z633,(R (R Z2724 u55 55) u61 61),Z4131,Z633⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z3094,(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1839 98),Z3591,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2310,Z3913,Z2310,Z2310⟩⟩,⟨⟨(R u80 Z757 80),Z2788,Z4161,(R u80 Z757 80)⟩,⟨Z1235,(R Z3199 u61 61),Z1235,Z1235⟩,⟨(R (R u103 Z2009 103) u119 119),Z3756,(R (R u103 Z2009 103) u119 119),(R (R u103 Z2009 103) u119 119)⟩,⟨Z2374,Z3940,Z2374,Z2374⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u63 Z2398 63),Z3956,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z2805 u114 114),Z4166,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u91 Z1265 91),(R (R Z3227 u94 94) u128 128),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨Z2028,Z3763,Z2028,Z2028⟩⟩,⟨⟨(R u103 Z346 103),Z2499,Z4025,(R u103 Z346 103)⟩,⟨(R u91 (R u67 Z951 67) 91),Z2945,(R u91 (R u67 Z951 67) 91),(R u91 (R u67 Z951 67) 91)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3327,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u34 Z2126 34),Z3848,(R u34 Z2126 34),(R u34 Z2126 34)⟩⟩,⟨⟨Z565,Z2678,(R (R Z4118 u43 43) u107 107),Z565⟩,⟨Z1064,Z3010,Z1064,Z1064⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3488,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2243,Z3884,Z2243,Z2243⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2745,Z4138,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 Z3151 127),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3613,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩,⟨Z2333,Z3918,Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u127 (R u103 Z2428 103) 127),Z3960,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2881 u24 24) u55 55),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨(R u18 Z1297 18),(R u63 Z3242 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u103 Z2040 103),Z3803,(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩,⟨⟨(R u1 Z408 1),Z2594,Z4033,(R u1 Z408 1)⟩,⟨(R u91 Z961 91),(R Z2961 u123 123),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1492,Z3339,Z1492,Z1492⟩,⟨(R u98 Z2148 98),Z3861,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z619,Z2691,(R (R Z4122 u43 43) u107 107),Z619⟩,⟨(R u18 Z1094 18),(R Z3016 u114 114),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u103 (R u67 Z1779 67) 103),Z3538,(R u103 (R u67 Z1779 67) 103),(R u103 (R u67 Z1779 67) 103)⟩,⟨(R Z2271 u107 107),Z3896,(R Z2271 u107 107),(R Z2271 u107 107)⟩⟩,⟨⟨Z724,(R Z2750 u119 119),Z4154,Z724⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u127 Z3161 127),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u98 Z1932 98),Z3641,(R u98 Z1932 98),(R u98 Z1932 98)⟩,⟨Z2349,Z3931,Z2349,Z2349⟩⟩⟩,⟨⟨⟨Z261,(R Z2459 u16 16),Z3972,Z261⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u88 Z2904 88),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u63 Z3265 63),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2063,Z3827,Z2063,Z2063⟩⟩,⟨⟨Z429,Z2624,Z4059,Z429⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2966,(R u88 (R u82 Z1009 82) 88),(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1506,Z3452,Z1506,Z1506⟩,⟨(R u98 Z2160 98),Z3874,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z624,(R Z2699 u114 114),Z4128,Z624⟩,⟨Z1129,(R u63 Z3029 63),Z1129,Z1129⟩,⟨(R u98 Z1828 98),Z3560,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R Z2300 u61 61),Z3908,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z2757,Z4158,(R (R Z749 u16 16) u31 31)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R u127 Z3165 127),(R u96 (R u88 Z1226 88) 96),(R u96 (R u88 Z1226 88) 96)⟩,⟨(R (R u103 Z2005 103) u119 119),Z3733,(R (R u103 Z2005 103) u119 119),(R (R u103 Z2005 103) u119 119)⟩,⟨Z2365,Z3937,Z2365,Z2365⟩⟩⟩,⟨⟨⟨Z314,Z2472,Z3978,Z314⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2922,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u63 Z3270 63),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩,⟨(R (R Z2088 u33 33) u43 43),Z3831,(R (R Z2088 u33 33) u43 43),(R (R Z2088 u33 33) u43 43)⟩⟩,⟨⟨Z513,(R (R Z2645 u119 119) u123 123),Z4063,Z513⟩,⟨Z1037,Z2995,Z1037,Z1037⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3463,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2239,Z3880,Z2239,Z2239⟩⟩,⟨⟨Z634,(R (R Z2726 u55 55) u61 61),Z4132,Z634⟩,⟨(R (R Z1155 u31 31) u55 55),Z3096,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1852,Z3593,Z1852,Z1852⟩,⟨Z2323,Z3914,Z2323,Z2323⟩⟩,⟨⟨(R Z776 u95 95),Z2793,Z4162,(R Z776 u95 95)⟩,⟨Z1254,(R Z3200 u61 61),Z1254,Z1254⟩,⟨(R (R u103 Z2010 103) u119 119),Z3758,(R (R u103 Z2010 103) u119 119),(R (R u103 Z2010 103) u119 119)⟩,⟨Z2375,Z3945,Z2375,Z2375⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u127 Z2411 127),Z3957,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2859,Z4167,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u91 Z1274 91),(R (R Z3229 u94 94) u128 128),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2030,Z3764,Z2030,Z2030⟩⟩,⟨⟨Z353,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4028,Z353⟩,⟨(R u91 Z952 91),Z2947,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3328,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u34 Z2132 34),Z3849,(R u34 Z2132 34),(R u34 Z2132 34)⟩⟩,⟨⟨Z573,Z2681,(R (R Z4119 u43 43) u107 107),Z573⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z3012 u114 114),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1746,Z3495,Z1746,Z1746⟩,⟨Z2261,Z3885,Z2261,Z2261⟩⟩,⟨⟨(R Z694 u16 16),(R Z2747 u119 119),Z4139,(R Z694 u16 16)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R u127 Z3152 127),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u34 Z1906 34),Z3632,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2339,Z3924,Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z2435,Z3965,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z2883 u24 24) u55 55),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u18 Z1303 18),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u103 Z2042 103),Z3806,(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2615 u55 55),(R (R Z4054 u43 43) u107 107),(R u1 Z414 1)⟩,⟨(R u91 (R u67 Z963 67) 91),(R Z2962 u123 123),(R u91 (R u67 Z963 67) 91),(R u91 (R u67 Z963 67) 91)⟩,⟨(R (R Z1495 u94 94) u95 95),Z3341,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u98 Z2151 98),Z3866,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z620,Z2693,(R (R Z4123 u43 43) u107 107),Z620⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z3017 u114 114),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u103 (R u67 Z1791 67) 103),Z3540,(R u103 (R u67 Z1791 67) 103),(R u103 (R u67 Z1791 67) 103)⟩,⟨(R Z2273 u107 107),Z3897,(R Z2273 u107 107),(R Z2273 u107 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z2752 u119 119),Z4155,(R Z746 u16 16)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R u127 Z3162 127),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u98 Z1936 98),Z3644,(R u98 Z1936 98),(R u98 Z1936 98)⟩,⟨Z2358,Z3934,Z2358,Z2358⟩⟩⟩,⟨⟨⟨Z300,(R Z2460 u16 16),Z3975,Z300⟩,⟨(R u82 Z906 82),(R (R Z2906 u119 119) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u91 Z1381 91),(R u63 Z3266 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2064,Z3828,Z2064,Z2064⟩⟩,⟨⟨Z459,Z2630,Z4060,Z459⟩,⟨Z1023,Z2968,Z1023,Z1023⟩,⟨Z1508,Z3456,Z1508,Z1508⟩,⟨Z2223,Z3875,Z2223,Z2223⟩⟩,⟨⟨Z628,Z2700,Z4129,Z628⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z3071,(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1836 98),Z3561,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R Z2302 u61 61),Z3909,(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩,⟨⟨(R u80 Z754 80),(R Z2776 u50 50),Z4159,(R u80 Z754 80)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u127 Z3166 127),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R u103 Z2007 103) u119 119),Z3735,(R (R u103 Z2007 103) u119 119),(R (R u103 Z2007 103) u119 119)⟩,⟨Z2367,Z3938,Z2367,Z2367⟩⟩⟩,⟨⟨⟨(R u103 (R u67 Z333 67) 103),(R u80 Z2474 80),Z3979,(R u103 (R u67 Z333 67) 103)⟩,⟨Z917,(R Z2934 u61 61),Z917,Z917⟩,⟨Z1410,(R u63 Z3272 63),Z1410,Z1410⟩,⟨(R (R (R Z2112 u73 73) u97 97) u107 107),Z3832,(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R (R Z2112 u73 73) u97 97) u107 107)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2646 u119 119) u123 123),Z4064,(R u91 Z544 91)⟩,⟨Z1038,Z2998,Z1038,Z1038⟩,⟨(R u98 Z1735 98),Z3464,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2240,Z3881,Z2240,Z2240⟩⟩,⟨⟨Z660,Z2733,Z4135,Z660⟩,⟨(R u88 Z1156 88),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u103 Z1880 103),Z3594,(R u103 Z1880 103),(R u103 Z1880 103)⟩,⟨Z2325,Z3915,Z2325,Z2325⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z2794,Z4163,(R u96 (R u80 Z806 80) 96)⟩,⟨(R (R Z1256 u17 17) u27 27),(R Z3201 u61 61),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨Z2011,Z3759,Z2011,Z2011⟩,⟨Z2382,(R (R Z3950 u43 43) u107 107),Z2382,Z2382⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u127 (R u103 Z2416 103) 127),Z3958,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2871,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z3233 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z2031,Z3787,Z2031,Z2031⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4030,(R (R Z374 u16 16) u24 24)⟩,⟨(R u67 Z953 67),(R Z2959 u123 123),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3335,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z2137 34),Z3858,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩,⟨⟨(R u80 Z598 80),Z2682,(R (R Z4120 u43 43) u107 107),(R u80 Z598 80)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z3013 u114 114),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R (R Z1768 u3 3) u33 33) u39 39) u43 43),Z3496,(R (R (R (R Z1768 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1768 u3 3) u33 33) u39 39) u43 43)⟩,⟨Z2265,Z3886,Z2265,Z2265⟩⟩,⟨⟨(R Z695 u16 16),(R Z2748 u119 119),Z4140,(R Z695 u16 16)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u127 Z3153 127),(R u96 (R u88 Z1213 88) 96),(R u96 (R u88 Z1213 88) 96)⟩,⟨(R u34 Z1917 34),Z3633,(R u34 Z1917 34),(R u34 Z1917 34)⟩,⟨Z2342,(R (R Z3929 u43 43) u107 107),Z2342,Z2342⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2446,(R (R Z3970 u43 43) u107 107),(R u1 Z195 1)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2884 u24 24) u55 55),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u18 Z1308 18),(R u127 Z3255 127),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u103 Z2043 103),Z3816,(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩,⟨⟨(R u1 Z424 1),(R Z2619 u55 55),Z4055,(R u1 Z424 1)⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z2964 u123 123),(R u88 (R u82 Z997 82) 88),(R u88 (R u82 Z997 82) 88)⟩,⟨(R (R Z1496 u94 94) u95 95),Z3397,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u98 Z2154 98),Z3868,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨Z621,(R Z2696 u114 114),Z4124,Z621⟩,⟨(R u82 Z1109 82),(R u63 Z3019 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 Z1810 34),Z3542,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2276,Z3902,Z2276,Z2276⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z2753,Z4156,(R (R Z747 u16 16) u31 31)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R u127 Z3163 127),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u98 Z1937 98),Z3697,(R u98 Z1937 98),(R u98 Z1937 98)⟩,⟨Z2361,Z3935,Z2361,Z2361⟩⟩⟩,⟨⟨⟨Z303,(R Z2461 u16 16),Z3976,Z303⟩,⟨(R u82 Z907 82),Z2912,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u63 Z3267 63),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩,⟨Z2083,Z3829,Z2083,Z2083⟩⟩,⟨⟨Z460,(R (R Z2641 u119 119) u123 123),Z4061,Z460⟩,⟨Z1025,(R Z2989 u50 50),Z1025,Z1025⟩,⟨Z1510,Z3460,Z1510,Z1510⟩,⟨Z2235,Z3878,Z2235,Z2235⟩⟩,⟨⟨Z631,(R (R Z2722 u55 55) u61 61),Z4130,Z631⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z3092,(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R (R Z1153 u24 24) u31 31) u55 55)⟩,⟨(R u98 Z1837 98),Z3589,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2303,Z3912,Z2303,Z2303⟩⟩,⟨⟨(R u80 Z755 80),Z2781,Z4160,(R u80 Z755 80)⟩,⟨(R u88 Z1231 88),(R Z3198 u61 61),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 Z2008 103) u119 119),Z3741,(R (R u103 Z2008 103) u119 119),(R (R u103 Z2008 103) u119 119)⟩,⟨Z2369,Z3939,Z2369,Z2369⟩⟩⟩,⟨⟨⟨(R u103 (R u67 Z344 67) 103),(R u80 Z2479 80),Z3980,(R u103 (R u67 Z344 67) 103)⟩,⟨Z924,(R Z2935 u61 61),Z924,Z924⟩,⟨Z1414,Z3317,Z1414,Z1414⟩,⟨(R (R (R Z2114 u73 73) u97 97) u107 107),Z3835,(R (R (R Z2114 u73 73) u97 97) u107 107),(R (R (R Z2114 u73 73) u97 97) u107 107)⟩⟩,⟨⟨(R u91 (R u67 Z546 67) 91),Z2647,(R (R Z4114 u43 43) u107 107),(R u91 (R u67 Z546 67) 91)⟩,⟨Z1039,Z3004,Z1039,Z1039⟩,⟨(R u98 Z1736 98),Z3465,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2241,Z3882,Z2241,Z2241⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2734,Z4136,(R (R Z665 u69 69) u73 73)⟩,⟨(R u88 Z1158 88),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u103 Z1881 103),Z3595,(R u103 Z1881 103),(R u103 Z1881 103)⟩,⟨Z2329,Z3916,Z2329,Z2329⟩⟩,⟨⟨(R u96 (R u80 Z809 80) 96),(R Z2802 u114 114),Z4164,(R u96 (R u80 Z809 80) 96)⟩,⟨(R (R Z1259 u17 17) u27 27),(R (R Z3225 u94 94) u128 128),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨Z2025,Z3761,Z2025,Z2025⟩,⟨(R u63 Z2385 63),Z3951,(R u63 Z2385 63),(R u63 Z2385 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1247097 ok1247097)
