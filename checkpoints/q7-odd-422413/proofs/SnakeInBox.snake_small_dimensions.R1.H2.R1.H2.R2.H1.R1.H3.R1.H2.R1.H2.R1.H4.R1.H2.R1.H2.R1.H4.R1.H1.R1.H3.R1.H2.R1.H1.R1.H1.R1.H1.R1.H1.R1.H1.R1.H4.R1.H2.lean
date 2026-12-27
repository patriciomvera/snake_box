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
private def s2550354 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15638012103) (lf 141838208024582) (lf 141838208024582)) (node (lf 118207768879251) (lf 119311240331416) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400875) (lf 13651140117479000129586) (lf 1400875) (lf 1400875)) (node (lf 31339772698647) (lf 3195205) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 2885804043) (lf 15906480331) (lf 2885804043) (lf 2885804043)) (node (lf 120407060603027) (lf 120410617757850) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992683) (lf 2007229) (lf 12684992683) (lf 12684992683)) (node (lf 3825639449) (lf 3359067) (lf 3825639449) (lf 3825639449))) (node (node (lf 3154239495) (lf 133605361344659) (lf 3154239495) (lf 3154239495)) (node (lf 1482921) (lf 23757373539) (lf 1482921) (lf 1482921)) (node (lf 401453) (lf 3383707) (lf 401453) (lf 401453)) (node (lf 103366643761306) (lf 3244397) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 1540279456911376406) (lf 12013756563) (lf 12013756563)) (node (lf 819750800968704134) (lf 15638003880) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133603213631667) (lf 3522863) (lf 133603213631667) (lf 133603213631667)) (node (lf 1679561) (lf 3383707) (lf 1679561) (lf 1679561)))) (node (node (node (lf 9799024774) (lf 14564270217) (lf 9799024774) (lf 9799024774)) (node (lf 118209782145171) (lf 51133398278171) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745468587) (lf 134156727894226) (lf 11745468587) (lf 11745468587)) (node (lf 101717107957927) (lf 3162443) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 11476787339) (lf 183623408467982) (lf 11476787339) (lf 11476787339)) (node (lf 120409073868947) (lf 6241869853) (lf 120409073868947) (lf 120409073868947)) (node (lf 1433647) (lf 15906611389) (lf 1433647) (lf 1433647)) (node (lf 101716906541208) (lf 3375457) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 96216999387271) (lf 7852433491) (lf 96216999387271) (lf 96216999387271)) (node (lf 56628540203047) (lf 1892455) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318524493969) (lf 3490079) (lf 97318524493969) (lf 97318524493969)) (node (lf 4094124077) (lf 3482023) (lf 4094124077) (lf 4094124077))) (node (node (lf 117108525703317) (lf 118761685926038) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825606697) (lf 15839543466) (lf 3825606697) (lf 3825606697)) (node (lf 1089971177462849682) (lf 3506487) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1630279) (lf 3506559) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208351879) (lf 6107521035) (lf 11208351879) (lf 11208351879)) (node (lf 7969822190145161576584) (lf 67626072629275) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550791339) (lf 204517015191604) (lf 12550791339) (lf 12550791339)) (node (lf 101167352135830) (lf 3490127) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13624500363) (lf 63227757748243) (lf 13624500363) (lf 13624500363)) (node (lf 19193348118) (lf 14832853205) (lf 19193348118) (lf 19193348118)) (node (lf 97318524477583) (lf 3187075) (lf 97318524477583) (lf 97318524477583)) (node (lf 67623924883483) (lf 3539297) (lf 67623924883483) (lf 67623924883483))) (node (node (lf 7674638247921714299016) (lf 16443416787) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 127005338443943) (lf 127558852821190) (lf 127005338443943) (lf 127005338443943)) (node (lf 32439284424723) (lf 3227941) (lf 32439284424723) (lf 32439284424723)) (node (lf 12685107381) (lf 3252619) (lf 12685107381) (lf 12685107381))) (node (node (lf 3691192343) (lf 5973401685) (lf 3691192343) (lf 3691192343)) (node (lf 12416524455) (lf 200118431744044) (lf 12416524455) (lf 12416524455)) (node (lf 4094107701) (lf 3522875) (lf 4094107701) (lf 4094107701)) (node (lf 118210990497927) (lf 1277980) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13356032135) (lf 119860459298954) (lf 13356032135) (lf 13356032135)) (node (lf 3959644179) (lf 120410684874907) (lf 3959644179) (lf 3959644179)) (node (lf 4094009387) (lf 8255332443) (lf 4094009387) (lf 4094009387)) (node (lf 1515577) (lf 3473751) (lf 1515577) (lf 1515577))) (node (node (lf 139279) (lf 133605361361107) (lf 139279) (lf 139279)) (node (lf 10805805208) (lf 23623073880) (lf 10805805208) (lf 10805805208)) (node (lf 96768768655502) (lf 3449251) (lf 96768768655502) (lf 96768768655502)) (node (lf 11585104749883086422042) (lf 3424615) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 1812127763) (lf 1761367) (lf 1812127763) (lf 1812127763)) (node (lf 100617059360903) (lf 1908841) (lf 100617059360903) (lf 100617059360903)) (node (lf 133602945179827) (lf 3244331) (lf 133602945179827) (lf 133602945179827)) (node (lf 21475328056) (lf 3244411) (lf 21475328056) (lf 21475328056))) (node (node (lf 3691175943) (lf 12691760790363645214744) (lf 3691175943) (lf 3691175943)) (node (lf 15637815465) (lf 202317388120112) (lf 15637815465) (lf 15637815465)) (node (lf 12685090997) (lf 3506497) (lf 12685090997) (lf 12685090997)) (node (lf 7047028807) (lf 1753174) (lf 7047028807) (lf 7047028807))))) (node (node (node (node (lf 1138823) (lf 13490512009) (lf 1138823) (lf 1138823)) (node (lf 100615582834823) (lf 1794139) (lf 100615582834823) (lf 100615582834823)) (node (lf 1342097980676988938) (lf 13651140116928103333938) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1396146674501828630) (lf 3227973) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 5033287691) (lf 22414966854) (lf 5033287691) (lf 5033287691)) (node (lf 102814874558603) (lf 1810525) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685025453) (lf 1941725) (lf 12685025453) (lf 12685025453)) (node (lf 11511025036863824265240) (lf 3490139) (lf 11511025036863824265240) (lf 11511025036863824265240))) (node (node (lf 122887) (lf 1089988771796639890) (lf 122887) (lf 122887)) (node (lf 1482925) (lf 23757471843) (lf 1482925) (lf 1482925)) (node (lf 401449) (lf 3359007) (lf 401449) (lf 401449)) (node (lf 102816283967642) (lf 3309933) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 1540278906820018198) (lf 14161240211) (lf 14161240211)) (node (lf 1035923583082487942) (lf 15906463915) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133602945163411) (lf 3309875) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745097) (lf 3408255) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1543626759) (lf 15638012041) (lf 1543626759) (lf 1543626759)) (node (lf 118209782145159) (lf 67626206978123) (lf 118209782145159) (lf 118209782145159)) (node (lf 102815948431499) (lf 134156727894194) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617327796375) (lf 3342667) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624270987) (lf 14027423944) (lf 13624270987) (lf 13624270987)) (node (lf 120409073868939) (lf 6241820701) (lf 120409073868939) (lf 120409073868939)) (node (lf 1360113478899417126) (lf 134156258083004) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1531963) (lf 3473761) (lf 1531963) (lf 1531963))) (node (node (lf 79174434898054) (lf 6241853525) (lf 79174434898054) (lf 79174434898054)) (node (lf 56628003266567) (lf 1612345848116297766) (lf 56628003266567) (lf 56628003266567)) (node (lf 97318323159184) (lf 3522847) (lf 97318323159184) (lf 97318323159184)) (node (lf 4094124061) (lf 3539313) (lf 4094124061) (lf 4094124061))) (node (node (lf 1237015) (lf 118761685827734) (lf 1237015) (lf 1237015)) (node (lf 7046832169) (lf 15839346858) (lf 7046832169) (lf 7046832169)) (node (lf 1089973376486105234) (lf 3522871) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5839069255) (lf 3539327) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 13355835527) (lf 1486237360156401674) (lf 13355835527) (lf 13355835527)) (node (lf 1269787) (lf 12765696388745191374874) (lf 1269787) (lf 1269787)) (node (lf 11745452171) (lf 16443662549) (lf 11745452171) (lf 11745452171)) (node (lf 828762948696850582) (lf 3539279) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 86321394720907) (lf 120410953392339) (lf 86321394720907) (lf 86321394720907)) (node (lf 19193348110) (lf 14832853197) (lf 19193348110) (lf 19193348110)) (node (lf 792729753094504590) (lf 3293443) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 11585104750433446281258) (lf 3162467) (lf 11585104750433446281258) (lf 11585104750433446281258))) (node (node (lf 7674638256168252850316) (lf 14832836821) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100616656707719) (lf 127558852821158) (lf 100616656707719) (lf 100616656707719)) (node (lf 63225878470707) (lf 3309861) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107373) (lf 3449251) (lf 12685107373) (lf 12685107373))) (node (node (lf 5838675991) (lf 5973401673) (lf 5838675991) (lf 5838675991)) (node (lf 11342766217) (lf 1941709) (lf 11342766217) (lf 11342766217)) (node (lf 12416622771) (lf 3350935) (lf 12416622771) (lf 12416622771)) (node (lf 127008023044231) (lf 1425454) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 7305658333200028598407) (lf 6241755211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959644171) (lf 120960977617098) (lf 3959644171) (lf 3959644171)) (node (lf 7315234859) (lf 8255332411) (lf 7315234859) (lf 7315234859)) (node (lf 3825655861) (lf 3490135) (lf 3825655861) (lf 3825655861))) (node (node (lf 3154239499) (lf 133605361377491) (lf 3154239499) (lf 3154239499)) (node (lf 10805805200) (lf 2883676) (lf 10805805200) (lf 10805805200)) (node (lf 96218677297294) (lf 3482023) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816351084699) (lf 3211625) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403111059) (lf 48934106587159) (lf 10403111059) (lf 10403111059)) (node (lf 127005875364007) (lf 7047274569) (lf 127005875364007) (lf 127005875364007)) (node (lf 102816485367955) (lf 3359023) (lf 102816485367955) (lf 102816485367955)) (node (lf 21475328048) (lf 3342715) (lf 21475328048) (lf 21475328048))) (node (node (lf 5838659591) (lf 119311441764505) (lf 5838659591) (lf 5838659591)) (node (lf 12416524425) (lf 24696946736) (lf 12416524425) (lf 12416524425)) (node (lf 12416622741) (lf 3522881) (lf 12416622741) (lf 12416622741)) (node (lf 7047159881) (lf 1785946) (lf 7047159881) (lf 7047159881))))) (node (node (node (node (lf 1204359) (lf 14564335817) (lf 1204359) (lf 1204359)) (node (lf 118207768879239) (lf 51133398278219) (lf 118207768879239) (lf 118207768879239)) (node (lf 1342104577746755594) (lf 134706483585203) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1396146674501730326) (lf 3293509) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 2885902347) (lf 22414966798) (lf 2885902347) (lf 2885902347)) (node (lf 120407060603019) (lf 6241869909) (lf 120407060603019) (lf 120407060603019)) (node (lf 15906250925) (lf 1941693) (lf 15906250925) (lf 15906250925)) (node (lf 101717107974297) (lf 3244381) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 385039) (lf 1089990970819895442) (lf 385039) (lf 385039)) (node (lf 12081004712) (lf 16309346531) (lf 12081004712) (lf 12081004712)) (node (lf 401425) (lf 3440927) (lf 401425) (lf 401425)) (node (lf 1548349) (lf 3375473) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 119311441748167) (lf 14161436819) (lf 14161436819)) (node (lf 1035927981128999046) (lf 15235375275) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133603213598867) (lf 3359031) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745101) (lf 3441023) (lf 1745101) (lf 1745101)))) (node (node (node (lf 2617434119) (lf 1663051) (lf 2617434119) (lf 2617434119)) (node (lf 1253401) (lf 67626206978075) (lf 1253401) (lf 1253401)) (node (lf 12550774955) (lf 134156727763122) (lf 12550774955) (lf 12550774955)) (node (lf 828762948696850582) (lf 3359055) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11476885643) (lf 1728595) (lf 11476885643) (lf 11476885643)) (node (lf 981870491076804746) (lf 6241755165) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1360113478899417102) (lf 3129466) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 67624059232299) (lf 3490145) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 95667176464522) (lf 14564368595) (lf 95667176464522) (lf 95667176464522)) (node (lf 100617059377319) (lf 1612345298024710182) (lf 100617059377319) (lf 100617059377319)) (node (lf 1466419) (lf 3178789) (lf 1466419) (lf 1466419)) (node (lf 4094074909) (lf 3391859) (lf 4094074909) (lf 4094074909))) (node (node (lf 1677910035) (lf 118211594469526) (lf 1677910035) (lf 1677910035)) (node (lf 7046897705) (lf 15168258218) (lf 7046897705) (lf 7046897705)) (node (lf 1482805) (lf 3211577) (lf 1482805) (lf 1482805)) (node (lf 6912925767) (lf 1179664) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 11208417415) (lf 14698520779) (lf 11208417415) (lf 11208417415)) (node (lf 3959660571) (lf 12765696388194831515674) (lf 3959660571) (lf 3959660571)) (node (lf 12550758539) (lf 16443662517) (lf 12550758539) (lf 12550758539)) (node (lf 101167352037526) (lf 3359063) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 918828892453707914) (lf 133605092925651) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 19193315342) (lf 14832853149) (lf 19193315342) (lf 19193315342)) (node (lf 96768768688294) (lf 3326211) (lf 96768768688294) (lf 96768768688294)) (node (lf 11585104750433446281242) (lf 3228003) (lf 11585104750433446281242) (lf 11585104750433446281242))) (node (node (lf 7674638256168252833928) (lf 16443449557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005875314855) (lf 127558852591782) (lf 127005875314855) (lf 127005875314855)) (node (lf 11289920813158069854226) (lf 3326245) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12685107357) (lf 3187075) (lf 12685107357) (lf 12685107357))) (node (node (lf 3691175955) (lf 5973401625) (lf 3691175955) (lf 3691175955)) (node (lf 15637749927) (lf 1941677) (lf 15637749927) (lf 15637749927)) (node (lf 12685058227) (lf 3375425) (lf 12685058227) (lf 12685058227)) (node (lf 126457260597382) (lf 1490998) (lf 126457260597382) (lf 126457260597382)))) (node (node (node (lf 84122371432583) (lf 7315628109) (lf 84122371432583) (lf 84122371432583)) (node (lf 6107389979) (lf 120960977617050) (lf 6107389979) (lf 6107389979)) (node (lf 7315365933) (lf 8255135803) (lf 7315365933) (lf 7315365933)) (node (lf 3825655849) (lf 3539287) (lf 3825655849) (lf 3825655849))) (node (node (lf 122891) (lf 120410953375891) (lf 122891) (lf 122891)) (node (lf 160532187676712) (lf 2883672) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 3514795) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 3309929) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 1540279456911474758) (lf 12013723795) (lf 12013723795)) (node (lf 127005338427527) (lf 7047274537) (lf 127005338427527) (lf 127005338427527)) (node (lf 133603213615283) (lf 3457327) (lf 133603213615283) (lf 133603213615283)) (node (lf 21475295280) (lf 3416479) (lf 21475295280) (lf 21475295280))) (node (node (lf 5838921751) (lf 119311441666201) (lf 5838921751) (lf 5838921751)) (node (lf 15637881001) (lf 24696913968) (lf 15637881001) (lf 15637881001)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191)) (node (lf 14027399367) (lf 1884262) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204363) (lf 15638143177) (lf 1204363) (lf 1204363)) (node (lf 118209782161559) (lf 67626206978131) (lf 118209782161559) (lf 118209782161559)) (node (lf 102816082665643) (lf 133605898215603) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 3342661) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403045515) (lf 22414934030) (lf 10403045515) (lf 10403045515)) (node (lf 120409073885339) (lf 6241869901) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906349229) (lf 1810621) (lf 15906349229) (lf 15906349229)) (node (lf 101717107875993) (lf 3318163) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 96216999387275) (lf 5973385299) (lf 96216999387275) (lf 96216999387275)) (node (lf 1368103) (lf 16242229475) (lf 1368103) (lf 1368103)) (node (lf 97318524526737) (lf 3473695) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124085) (lf 3457393) (lf 4094124085) (lf 4094124085))) (node (node (lf 7748434236364146507923) (lf 118761685926086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541159) (lf 15839543498) (lf 3825541159) (lf 3825541159)) (node (lf 837769598330101906) (lf 3424567) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14228750536) (lf 3473791) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 10134610055) (lf 6107537483) (lf 10134610055) (lf 10134610055)) (node (lf 119309428007061) (lf 67626072694811) (lf 119309428007061) (lf 119309428007061)) (node (lf 102816082649227) (lf 133605831098546) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135846) (lf 3457359) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13624369291) (lf 63228026216531) (lf 13624369291) (lf 13624369291)) (node (lf 1812127759) (lf 12839352759550854397980) (lf 1812127759) (lf 1812127759)) (node (lf 1360113478899384334) (lf 3162371) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 67624059232283) (lf 3514795) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 95667176464518) (lf 14832804051) (lf 95667176464518) (lf 95667176464518)) (node (lf 96218610196615) (lf 127008828350631) (lf 96218610196615) (lf 96218610196615)) (node (lf 32439284441139) (lf 3195173) (lf 32439284441139) (lf 32439284441139)) (node (lf 4094009373) (lf 3342709) (lf 4094009373) (lf 4094009373))) (node (node (lf 1677910023) (lf 1777753) (lf 1677910023) (lf 1677910023)) (node (lf 11879653543) (lf 1941613) (lf 11879653543) (lf 11879653543)) (node (lf 3825639475) (lf 3359035) (lf 3825639475) (lf 3825639475)) (node (lf 127008023060679) (lf 1245208) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13355901063) (lf 14698504331) (lf 13355901063) (lf 13355901063)) (node (lf 6107144219) (lf 121510733439179) (lf 6107144219) (lf 6107144219)) (node (lf 3288703019) (lf 134706416484532) (lf 3288703019) (lf 3288703019)) (node (lf 100617260679318) (lf 3424599) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1171471) (lf 118211795902611) (lf 1171471) (lf 1171471)) (node (lf 88521223381137) (lf 14832803997) (lf 88521223381137) (lf 88521223381137)) (node (lf 96768768688270) (lf 3350935) (lf 96768768688270) (lf 96768768688270)) (node (lf 11585104750433446215706) (lf 3359079) (lf 11585104750433446215706) (lf 11585104750433446215706))) (node (node (lf 1204243) (lf 9003002018649834406036) (lf 1204243) (lf 1204243)) (node (lf 127004935774343) (lf 127008761233574) (lf 127004935774343) (lf 127004935774343)) (node (lf 102816619602099) (lf 3162411) (lf 102816619602099) (lf 102816619602099)) (node (lf 4094107697) (lf 3219847) (lf 4094107697) (lf 4094107697))) (node (node (lf 5838659603) (lf 5973286937) (lf 5838659603) (lf 5838659603)) (node (lf 12416589993) (lf 24696946792) (lf 12416589993) (lf 12416589993)) (node (lf 16443154611) (lf 3473729) (lf 16443154611) (lf 16443154611)) (node (lf 1646665) (lf 1523770) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1138699) (lf 14832738507) (lf 1138699) (lf 1138699)) (node (lf 102814874558611) (lf 120960977551514) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879686315) (lf 1702428286762303546) (lf 11879686315) (lf 11879686315)) (node (lf 3825655833) (lf 3211609) (lf 3825655833) (lf 3825655833))) (node (node (lf 3154239499) (lf 133605092909203) (lf 3154239499) (lf 3154239499)) (node (lf 1417385) (lf 1859683) (lf 1417385) (lf 1417385)) (node (lf 401455) (lf 3547567) (lf 401455) (lf 401455)) (node (lf 103366643826842) (lf 3342697) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 1540279456911474710) (lf 14161207443) (lf 14161207443)) (node (lf 127005875298439) (lf 1621353597059530792) (lf 127005875298439) (lf 127005875298439)) (node (lf 102816619585683) (lf 3506479) (lf 102816619585683) (lf 102816619585683)) (node (lf 178126521466952) (lf 3359103) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 100615582834835) (lf 119311374647496) (lf 100615582834835) (lf 100615582834835)) (node (lf 15637749897) (lf 1990771) (lf 15637749897) (lf 15637749897)) (node (lf 31339772796951) (lf 3178821) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564270279) (lf 1982578) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def p2550354 : Prog := (q (q (q (q (q (q (q (q (q (w 0xede1ba83e1076d 0xf841a14401859a 0xdd2201c3750687 0x274058440587c2) (w 0x10261fd83f7080f 0xd121bdc33f06f5 0xde2205c3b907a6 0x10361a481dd067a)) (q (w 0xb42207c2050501 0x9f40f34411858a 0x104e1f0835a84fb 0x2d420ac3430751) (w 0xd041ef832c882f 0xea41f083de8683 0x106e15e8419865a 0xd6a1b7c3e106dd))) (q (q (w 0x3d4170435b880a 0x107619f834a81eb 0xbc41c183d10781 0x44409d43c183be) (w 0x108620983c4883f 0xcb2211c13f03b9 0xcfc1f543e987d2 0xd1a1a5c34b065a)) (q (w 0x65a212c35d0792 0x9aa213c2cd018e 0x2740594085810a 0x10ae0b280088853) (w 0x8160fe820504d5 0x2ca0fec1fd03e9 0x36c169442d884a 0x76c20180b4885f)))) (q (q (q (w 0xeb61d783ac8863 0x10d615d843386f2 0xe4221bc3c9071d 0xce41b34391875e) (w 0xd9e20a82ba8673 0x76a1d0c3e10741 0xcdc1c34435886a 0xcb221cc35503be)) (q (w 0x9ec13e43e587ca 0x10ce21981da84fb 0x4bc1aec33b06b9 0xf841b2443b86ee) (w 0x6160c2836586ea 0xe5a1b4c33d06d1 0x10f61a2839787a6 0xf841ca443f84c2))) (q (q (w 0xd241b48186872b 0xd8619f836086d3 0x79a220c0db032d 0xe541d444438566) (w 0xcf619e8348888b 0x2f41b683d7069d 0xdb61bf81de8693 0xcde05e833706a9)) (q (w 0x62400480270275 0x41c0e081bd00c2 0xd5608881348313 0xba2223c11105d5) (w 0x10ec0ed4449858a 0xe361f0838c8877 0x10141ef43e18752 0x2d21efc32d03b6))))) (q (q (q (q (w 0xd240d14405881a 0xd2608781368347 0x112e09784250169 0x642226c34b0169) (w 0xf1a227c07f02be 0xf5419744518676 0x2f4000834d08a7 0xf361ee83cc88ab)) (q (w 0x76a1eec0c70599 0x222bc12d06b6 0xfba197c331065e 0xcfc1b84331833e) (w 0xdc601782ec867f 0xbbc1744459805a 0xa401582ec88b7 0xf1c19d837688bb))) (q (q (w 0xf1e15884428677 0x8f415044438536 0xd940c1445f8152 0x2a414e436583b2) (w 0x484091813688c3 0x118e12882428243 0xe22210c4210259 0x8ec150438987aa)) (q (w 0xee61e983b888cb 0xf4e00a801904d9 0x52a129c25303cd 0x108417d44678186) (w 0x38e07880e28843 0x11ae0cb84698322 0x77c000845306fd 0x53c0a8845486ff)))) (q (q (q (w 0x114e0b0819682a3 0x2f2236c1610385 0x10cc15c44398872 0x11be11d82688867) (w 0x11c61598215053d 0x9a2239c27d0109 0x97a23ac26d03fe 0xa7223bc0b1087a)) (q (w 0x2c210fc2a1043e 0xb3c163447980e6 0x11ee20c82b8859f 0x846107821106fd) (w 0xc160bb8305062d 0x98613084450579 0x2cc18bc4150579 0x11f604a80b0882b))) (q (q (w 0x11e40398275087d 0x79c119821888ff 0x120e17982e68903 0x121615e83e10445) (w 0x2c218bc3170161 0x11b221fc07d087e 0xf8c1964487822a 0xc741a5840687c7)) (q (w 0x34c0d38194880f 0xe1e1c381de834f 0xfaa1cdc3af0735 0xcb40dc8489867e) (w 0xdae1be836a8373 0x60e196818307d6 0xdf6133801704d1 0x2c21f3c3e70659)))))) (q (q (q (q (q (w 0x3dc0ca448b80fa 0x123e06a82d2891b 0xb5a1c1c38303bd 0x77a07ac2d101ea) (w 0x85414d4385870a 0x106620c82ba8923 0xe3c1e483470165 0xe8e1d783a2871f)) (q (w 0xcb21d7c0ab0541 0x1a412b43c98912 0x95e1e481b480d3 0x2ca1e4c1ed0445) (w 0x20c0d344898072 0xcce1998000834f 0x2f2000c3350001 0xd3c05e4335869a))) (q (q (w 0xd3e1a880bc869b 0x77a05ec3530179 0xf6418f41df8702 0xc7e1ed831e86a3) (w 0xeca196c3eb0659 0xf541ab435387aa 0xd361eb834c86af 0xed20efc3d703bd)) (q (w 0xf441a7438187a2 0xe0e1e88382869f 0xe12199c3a70665 0xdcc0004385874e) (w 0x94612883048003 0xdd2182c1cb03b1 0xcec17d43738682 0x114417d43a783b6)))) (q (q (q (w 0xe3e1c782248767 0x8b414e43b58072 0x2c21e8c25f0126 0x7621eac3e9067a) (w 0x1ac135437386e6 0xf66008800887af 0x8421dec3850779 0x8b413443db80ee)) (q (w 0x77419d82fc87d7 0x124e009826c8677 0x1a6189823500d1 0x9ac133805f0489) (w 0x12561168292848b 0xb9a042c1f30109 0x8d41844497858a 0x86c11142358626))) (q (q (w 0xe0c1d282ae8437 0x88c0118212855f 0xcdc1df4313844e 0xe9610b829e8707) (w 0xc8c17543bf8156 0x8041694499877e 0x29c0df420185ae 0x12760f9826a8937)) (q (w 0x70424fc17502d1 0xd9c05844a18386 0x129610b84648947 0x57618a815d0615) (w 0xd02185c37503b9 0x5840c743158636 0x12a60cc81d8894f 0x40e1a783590205))))) (q (q (q (q (w 0xd3e189838906d9 0x3821acc3bd05bd 0x38616982d10032 0x65c0ca817302d5) (w 0x8c403b826285a3 0xdb6045849c8463 0xa72109c38b0425 0x85424143898142)) (q (w 0x7040308168877b 0x1cc1304483837a 0x10c000838a8957 0x8c41138313007a) (w 0x57c0cb423183da 0xe2e120830e8627 0xcaa256c161037d 0x50c19b425184a2))) (q (q (w 0x1f405a44af8282 0x97c14780b08963 0x8fc0448268851f 0x7840f2827e8967) (w 0x9fe120838883cb 0x3d21c4c33f036d 0x17c00440f5858a 0x4540e0405f802a)) (q (w 0x12de08881c2896b 0x4da25cc2c505d9 0x4b225dc0470226 0x6840ec44bd86b6) (w 0x5d40e141a1838e 0x29c0e041758382 0x9541268308897f 0x9560248138849b)))) (q (q (q (w 0x932260c1110381 0xbfc167424d858a 0xa7c031829a859f 0x131606882d28987) (w 0xbb417482210431 0x131e1f082248433 0x6f2264c0d10269 0x2ca265c1c100c2)) (q (w 0xf1c14e4097812e 0x99c02f826a878f 0x6160c281dc80bf 0x7d2133c05d0011) (w 0x1336136826903fe 0xc3a267c23b061d 0x5de11d830902ee 0xc3a184c11908a9))) (q (q (w 0x59e11d817702ce 0x6520bbc10f0941 0x67c0c2445581b6 0x67e1168302830b) (w 0x4aa1abc3570669 0x4c16b435b86b6 0x7bc13544d18022 0x5e00b82d689a7)) (q (w 0xebc121824f053d 0x93e127824285af 0x8e60f38239078d 0x886174822105d9) (w 0x11321d7c1ed044d 0x131c15e44d5808a 0x135e013804a898f 0x4dc09a802707b1))))))) (q (q (q (q (q (q (w 0x13660e084cb07b3 0x65a0c4c1230311 0xa8226dc0d90106 0xb1416944dd80ca) (w 0x5e60bc81bc89bf 0x138607b80f10269 0x4ea271c1d30905 0xbd417441098212)) (q (w 0x41c09081c085eb 0x5e60b981788243 0x3c607b80f10265 0x862272c0d9032d) (w 0x44417642198222 0x33c024813289cf 0x5409c40cf8292 0x75425f44e9801e))) (q (q (w 0x3f410382e0897f 0x81c0ff841089d7 0x13b613a83ee8823 0xa409a44ef87f2) (w 0x63c02e816a8053 0xa409c44f1832a 0xd660f583588053 0x139221ac1cb0869)) (q (w 0x9ec03444e58116 0x9ee13a84aa80d3 0x13a1acc1ed06b1 0x1a2026c04d0006) (w 0x1c0bb404f856e 0x5de0e583de80d3 0xb4215bc00f0925 0x3c0ca42d181b2)))) (q (q (q (w 0xb4c10082e08927 0xe0e1c182de8957 0x642279c05b037d 0x55c06244f5810e) (w 0x2a426e81be89ef 0x13e6177844689bb 0x1be1c3806f0001 0x4ea27dc0a7053d)) (q (w 0x5840de44fd8092 0x129c00a819089ff 0x12bc1c3450182c2 0x9b40ff8252895f) (w 0x7fc140425384d2 0x124e008849283ff 0x642281c45d083d 0x36c0c745058112))) (q (q (w 0x65406a84f68a0f 0x22c0ca45098322 0x143605483d88a17 0x5e60bc84e10189) (w 0x1192287c1d1037d 0x132a288c02d0062 0x3241fe4513820e 0x94c14e451587ea)) (q (w 0x105a10fc23b043e 0xbe220bc2bb008a 0xc8c14d42f185e2 0x8ec288821705d6) (w 0xc8c01682ea85f3 0x144610b829b0542 0x76a086c10d05e9 0x85417542f5827e))))) (q (q (q (q (w 0x1466022844a8a2f 0xbb20b2c1650715 0x20c0ca451b842e 0xa4004451d81be) (w 0xa622a80db09d2 0xa422a805d031d 0x12ac07c80fd0053 0xbea0c7c42f01b6)) (q (w 0x8741e0442f85de 0xd2602383488783 0xcb204dc09b065d 0x31c0c343898712) (w 0xdc063813289d3 0x1e4197451f830e 0x9261248310865f 0xc74188c2a90831))) (q (q (w 0x26604c809a8a43 0x1d4197409b866a 0xc04124830280eb 0xcdc1a983cf0582) (w 0xec1994249866a 0x1094096403b8082 0x77c1cf82788083 0x47c09282ea83bf)) (q (w 0xa606d8028824b 0x10a213cc0fd091d 0x7a416a42c1808a 0xa1e14384768603) (w 0x13f2181c19b0669 0x9cc130432f8222 0xce427441eb83d6 0xcc41fa4261868a)))) (q (q (q (w 0xcde02280b48667 0xa4a1a9c13f07bd 0xfa41ea83a304b6 0xa2412f425b88f6) (w 0xfa423d83d50736 0xa26154843284bf 0xbea1cfc3b3068d 0x9c05643b3827e)) (q (w 0x27418e825a879f 0x73c07381a2884b 0x76c0ee812f039a 0x13c20e6c35f06f2) (w 0x6640ca40d581aa 0x73e09781dd018e 0xa3a143c28d050d 0xec41d4841d072a))) (q (q (w 0xa3414382b8851b 0xa361538418850f 0x2b600180050159 0xa3e06284f70a1d) (w 0x13d215cc1f305a9 0x68a0d2c1a502b2 0x9cc20d416f82de 0x47e08f80c486bf)) (q (w 0x25e1548367012d 0xd9e08082ef0841 0x1cc12f8275050d 0x11404b425f84ea) (w 0xf541cb83d0812f 0x11ec151807307ca 0xa8c251427584ea 0xa1e150829b0126)))))) (q (q (q (q (q (w 0x3521cac045098d 0x25c1f840d58182 0x7fc136409787f6 0x10b409641ff84d2) (w 0xf4602e84f2872f 0xd5220cc07308f9 0x57c0044355819a 0x10b606d84aa8843)) (q (w 0xfbc1fb841907e1 0x7a41eb441987f2 0xb7416d843887af 0x10ce11d829a85b7) (w 0xfda1f5c26f07d5 0x11de1ff84398636 0xfea20cc34b0831 0x57c282447d843e))) (q (q (w 0x8ec10b8286891f 0x131e0b18504850f 0xb5a095c13f0255 0x11a422942d7842e) (w 0x224235445382c2 0x38c189446982be 0xa3a071c07f089e 0x129a189c1c103a6)) (q (w 0x9c06280cd01e2 0x13fc0e181d103a6 0xa3a078c161021e 0xcaa085c3130216) (w 0x71425a428f85de 0x4040e284568627 0x6fa195c1c3037e 0xb1c1b8444f8842)))) (q (q (q (w 0xd6c0ed4371805a 0x11ae15a83a486b7 0xe92274c0cd0a05 0x44c28d43a58546) (w 0x3c416382ec89e3 0x70a078c02d005e 0x632279c11102be 0x74c06280cd09c2)) (q (w 0x18408884cb03a2 0xad414e44cb80b6 0x13f60ea844e89eb 0xd4a200c1ed0801) (w 0x113a189c3f30626 0xfcc1898353038a 0xfdc16083f28627 0x11ac1f4833d07f6))) (q (q (w 0xfcc09f817707e2 0xbc2235c31307ee 0xec1e180bd05ba 0xf1402b8429051a) (w 0x7241f4833d0682 0x4fc1fb8353038e 0xf241fc403b87e6 0x130c14e820d047a)) (q (w 0xfc401d83fb056a 0x4fc1f481770722 0x11ac00483f707e6 0x42a01dc3fd0626) (w 0xfb40238133019a 0x7141ef813d028a 0x2f601d810f0382 0x43e18884fd07e1))))) (q (q (q (q (w 0x5b40c680cd0189 0x9d41f781a300fe 0x50c0cc848f07f2 0x41c1ef81d90282) (w 0xfec22781c3038a 0x5f41a08375021e 0xec05e800902be 0xa9c15282da80ff)) (q (w 0x7240e382bb05fa 0xd041e283a907be 0xfec03f83f707fa 0xd7c1ed83c8817b) (w 0xaec15283e90722 0x142083c3410752 0x9ac0fa82050406 0x106c137810707f2))) (q (q (w 0x1024214806b0016 0x5141f680470066 0x14841f880bd027a 0xfa419e803b07f6) (w 0x11e1fe807f07ee 0x7b403fc21b069d 0xfa41c8835f017b 0xd041d482bb0496)) (q (w 0xe9415d41078836 0x11e1a083a9008e 0xbf40e481c705b5 0xdec087c45103b6) (w 0x4ce15e83b10756 0x1ac1d084950999 0x5b615d84a30752 0xd0c1ba810f068d)))) (q (q (q (w 0x9dc0d084ae821f 0x9ac0fe8052831b 0x6341f78087016e 0x4f40a283ed0066) (w 0xff41a18375021e 0xad41f8403384de 0x8440058262810f 0xf2415d8271050a)) (q (w 0x106c1af81ed075e 0x11c004805707f6 0xe441a083a907f2 0x2de1fe83e90736) (w 0x41a0c6c1630715 0xff41fc80b70506 0x11ec1f58292816f 0x6a2083c3e90746))) (q (q (w 0x19c066817b011e 0x8fc26384b3032e 0x842033c08902c6 0x89c11181f70086) (w 0xfec12281e903ea 0x8f411b826f0496 0xe44266841b0576 0x19c1a083e90752)) (q (w 0x2402b80b70112 0xffa01dc03b008e 0xc7418c83f7090e 0x1c24382d6808f) (w 0xfca033c04707f6 0x51409f83ed0976 0xad41f88435027a 0xfdc10b829f0546)))))))) (q (q (q (q (q (q (q (w 0x19e02383fb00ce 0xfc409f84ef0511 0x13f40e283f301c6 0xc741fb844f09e6) (w 0x84a047c00907f6 0xaec1e480010436 0xe341d6803f03da 0x76c065837506f2)) (q (w 0xfcc09f832b06b6 0x2402b83f907fa 0x13cc0e181010506 0x24227815f038a) (w 0xfe01d8067011e 0x83415d83e10791 0x90414e82a10546 0x24047803f08ee))) (q (q (w 0xec1fe83f900ce 0x11e02383fa807f 0x4fc1f6834907e5 0xdec0ed813d028a) (w 0xefc15182bb0762 0x19e02384b5038a 0x11c03384a508ed 0x19e2798468808f)) (q (w 0xfdc23b831d08f9 0x11c004808900ce 0x41a01dc03b007e 0xfea01fc3d500d6) (w 0x28c05583f10622 0xa941bf40478076 0x1024212807b00ee 0xcf400f83fb051a)))) (q (q (q (w 0x19e1fb835f07d2 0x2260a0814302dd 0x72c0bb825706e6 0x19c05283f108f2) (w 0x24c1fc83e9067a 0x24c0b6406787ee 0x5f401d804700ce 0xdc401d408f87f6)) (q (w 0x10240198316816f 0x43c160403387ee 0x32e1fd83f7027e 0x4cc13b806d00dd) (w 0x31401981a507de 0x4ec09e8125019a 0x2dc06583f3026e 0xa9415482a707e2))) (q (q (w 0x24c1fe83fb011e 0xb4013802f003e 0xec023806707ee 0xbe4163403382fa) (w 0x11c033803305da 0xec0be802f005a 0x11e12d83f88067 0xfc41fd82a9007e)) (q (w 0x24049809f0152 0x55201fc03b0066 0xe240dc822f038e 0x40118021052a) (w 0xa941c2838706c6 0x1024023842900f6 0xa341af833d0746 0x15c04983f907d2))))) (q (q (q (q (w 0x5f426683fb07ee 0xcc004806300b6 0x222011c03f0076 0x5dc1b98257011a) (w 0xfdc1f881cb0832 0xfc01180a1099a 0xcc004805b00c6 0x8e01d809302fa)) (q (w 0x3c4051809707e5 0x2426580e28067 0xfe412f83ef0066 0x11a201fc3fb0076) (w 0xfc01980090996 0x2ac00440338076 0xce01d80330152 0x1141d783910399))) (q (q (w 0xedc0ed403f827e 0xafc063813d059a 0xfcc176813b026e 0xfe40f6827b007e) (w 0xa1a01fc3fd02fa 0xa6c0f0825300d6 0x72c01f823b0886 0x9c01680a507e2)) (q (w 0x10040ec403f805e 0x6440cb8199018e 0x72c26683fd07f2 0x28418783f1057e) (w 0x24030805b00c6 0x11dc18e83fb007e 0xec011803307ee 0xce27980088047)))) (q (q (q (w 0xee0308063061d 0x2fc0c9850902d5 0xfe17084eb0182 0x352023c23d08c1) (w 0x3c135405784f2 0x7c423940678026 0x1be06e825480db 0x76409e81c509b1)) (q (w 0xb427f407b83ba 0x100c17a402d895a 0x24007813a8113 0x98a047c15f0316) (w 0x7b41314097887a 0x29601c80b48143 0xc0205bc3d7044d 0xfca05fc227018e))) (q (q (w 0x7640cc813d0052 0x89a014c1db05ea 0x100c05940cb8602 0xaec10e82fa81ab) (w 0x2d2071c3a9078a 0x39c18440418082 0x4b402c8025001a 0xd8405a80b3025e)) (q (w 0x2073c171083a 0x4b402c800d004a 0x104c19b80b3025e 0xaea006c0450686) (w 0x3b41c1405987c2 0x77407381da81db 0xd840e740e786f6 0x71414740f186f6)))))) (q (q (q (q (q (w 0xdec22881db0766 0x4fc15e83b10756 0x3e007841e820f 0x43e08e811b036d) (w 0xc2a092c41f07e5 0xa8c15d41338682 0x5ae038818482ab 0x2ca0b6c13f0675)) (q (w 0x11425e416f881a 0x5a20bbc13f0846 0x44403d406580ca 0x9c4139838680f7) (w 0x4ec013808e82f7 0x714218408f8316 0x72404d80b2830b 0x107403c819b033a))) (q (q (w 0xcb4226813307be 0x6d40e383348137 0xc0a057c0af00ea 0x2bc1ea81830132) (w 0x2be196833f02a2 0x674021c03d0086 0x76c0ee809b0392 0x115a04dc34106ea)) (q (w 0x76a0a8c397035e 0x6b40d880d581aa 0x54609f804502a2 0x892036c1e100d9) (w 0x62e15d81838516 0x4fc15d80e70761 0x83427c4193808a 0x4dc077841e832f)))) (q (q (q (w 0x74c06241a18222 0xfea0d2c1d10347 0x6b61ff81a98632 0xe5a0d8c061079d) (w 0xcac0de80930202 0x71404480b2836f 0x4fc19581b70126 0x6de02283f28113)) (q (w 0x10a20e6c11105d1 0x51c1f941cf8696 0x7461e88008828f 0x802061c0c309c5) (w 0x11404441d981ba 0x7d602280e683e3 0x78e0f18233078d 0x14c028801d0171))) (q (q (w 0x5141cf8488803b 0x14e0ea849a80a3 0x23a016c02d03a1 0x44409b408f8376) (w 0xfe103803e83a3 0x682050c07d0141 0x13220fbc21908ba 0x12320fec4c501f2)) (q (w 0x1c025420381de 0xc740e74007800a 0x81619e80b2839f 0x3341aa80f7094d) (w 0x81e0f6825c819b 0x84614f824f0541 0x9a414e805b0011 0x10cc11d837d042e))))) (q (q (q (q (w 0xaf4222820680b7 0xfdc18e83fa840f 0x9408b81028427 0x114a012c1b50366) (w 0x6c40de41038a02 0x6841f941178382 0x104402f82008363 0xada02fc2c503de)) (q (w 0xd9c17641b38476 0x10440f341b585ce 0x141684227849a 0x8de0608466845f) (w 0x12e4192802f0381 0x5400b402f8892 0xb4c07e84aa802f 0x82c07f82e081fb))) (q (q (w 0xdc09880ca81ff 0x4c615a84fa8197 0x83415180590449 0xa6a02cc2a1053a) (w 0xd0c10683a902aa 0x16404980b3071e 0x3e00a800e80b3 0x4d40a682610169)) (q (w 0x74408884b7006e 0x5560b98440802b 0x5ce07c80ef05a9 0x5e2105c0dd065d) (w 0x4d428381bd0246 0xb64065424181b6 0x133c1ff40cb85fa 0xe601c83ec848b)))) (q (q (q (w 0x80c22a81890189 0x114421b80ca8313 0x62403580b5068e 0x4f401b800302ae) (w 0x4f427c83a68197 0x71409d81350056 0xc1c0fb41898382 0x7de001806b099a)) (q (w 0x7da052c3690149 0x29403e83f908ca 0x31c1fa81c3029a 0xd241f681370056) (w 0x11b400180e501de 0x147c22640a58312 0x4d2077c32d06d6 0x9bc20d4137827a))) (q (q (w 0xfe409b801904d6 0x4f4077806b00fa 0x440e8401987be 0xa441fd4011826a) (w 0x1ac1fc8225043e 0xe405a84b10166 0xdd40678343071a 0x4f409181db018a)) (q (w 0xfd40e280190022 0x5d40e081c3029a 0x70c052842b08da 0x4dc22d83a68023) (w 0xb1c0e2849f01b2 0x6626080050022 0x7b41fc8329008d 0x3140d080370452))))))) (q (q (q (q (q (q (w 0x8640e6820d024e 0xff41f4839109ce 0x240ad8011058e 0x5201cc4c10032) (w 0x12c1fc807d0292 0xca406280470342 0xe40d682e90186 0xfd40ad8011058e)) (q (w 0x130400c800902be 0xb1c274810a802b 0x12dc00a801100d2 0x5d40d181c08023) (w 0x68409080c4802b 0x5200cc11102ea 0x115424f40158222 0x70c0258007001e))) (q (q (w 0x137c27080190382 0x13240a480d101f2 0xe608880150022 0x137c01c80cb00d1) (w 0x5426480d101f2 0x44400881c30032 0xe610283e8802b 0x24c1da819700a1)) (q (w 0x2402483ed002a 0x12e00a802700c2 0x1c1ec813d01a9 0x71400a8093006e) (w 0x146088804b037a 0xe40d683210619 0x12400480630152 0x9c049803700a2)))) (q (q (q (w 0x54088804b037a 0x9e20582cc802b 0x9201cc0450071 0x9607481530336) (w 0xffa024c23b07fd 0xb141ff404b82b2 0x18621583fe80a3 0x5a2031c30707fd)) (q (w 0xbfc121406985fe 0x2d611f83fe814b 0xffa065c16107fd 0xbfc23140cf82c6) (w 0x35617f82c681a3 0xffa074c23507fd 0x125c1ff404f809e 0x3d607a83fe81df))) (q (q (w 0xffa085c27f07fd 0x8e41ff412182ce 0x4de28083fe824f 0xffa0acc4ff07fd) (w 0x87c1ff415b88de 0x5760ae83fe82c3 0x120a0b1c16507fd 0x6341ff416585fe)) (q (w 0xfe17f803e82cf 0xffa02bc2ff00ad 0x10cc1ff403b8076 0x62623683fe82d3) (w 0xffa0c6c4df07fd 0xbfc250402d805a 0x30e17f80c2832f 0xffa0d1c2ff0421))))) (q (q (q (q (w 0x40c1ff405b80b6 0x33606683fe8207 0xffa017c02f07fd 0x89c1ff405f80be) (w 0x70e17f822e835b 0xffa032c2ff00c9 0x82400d41b38366 0x6e0ff828104ca)) (q (w 0x145a03dc07b07e5 0x1740b041f785e6 0xee09082450076 0x17613681e90909) (w 0x412090c06b01e1 0x22c0e141058236 0x60409941618046 0x4340fe80c48267))) (q (q (w 0x606028811102ba 0x13c401980a90011 0x1b4240403381b2 0x7f614b825283d3) (w 0x3920ffc299032d 0xf4a072c41f0342 0x44420f80d903fe 0x11c004804507e6)) (q (w 0xdc0d4821503fa 0x37406a41a18872 0x6dc20f800909ce 0x10e40d081a908be) (w 0xc9c1e841a1806e 0x6840d48009008e 0x3c0db40478872 0x6a2007c0470342)))) (q (q (q (w 0x3c21c404783ee 0x10e408a8498801f 0x3e0d4800f042e 0x134a0d0c0b50011) (w 0x6820dbc1e7035a 0x1720d0c269093a 0x684137820d016a 0xbcc07782210062)) (q (w 0x17602880e9036e 0x17400481f301e9 0xbcc11080ef0062 0x14407481b703c2) (w 0x7cc02f80f48063 0x7d419640038006 0x24c00c405d827e 0x17e258848b006e))) (q (q (w 0x110a040c08104d1 0xba05ac27d042a 0x25c245402f822a 0x12414e409780fa) (w 0x4dc016819081d3 0xafc213402d8196 0x4ea065c167019e 0x13c408982bf07ba)) (q (w 0x32e01b80cb0012 0x33e12b817f07a9 0xaf40b881fb01d9 0xdd41d481db03ba) (w 0x3be08883f281db 0x61207ac15508a9 0xf0417b411180d6 0x44e0a1814105be)))))) (q (q (q (q (q (w 0xbf417d811d01d9 0x4de01c83f2823b 0x47a0aac1ef03cd 0x3de09c813b01ee) (w 0x76a08fc47503cd 0x17c1f941398392 0x6600c83f280bf 0x920b3c18107e5)) (q (w 0x15c216402583ae 0x7b410d823080af 0x3dc22a41718576 0x60603e83f482ff) (w 0xdc06d80f502fd 0xcf41ea80b300d6 0xc41fc40f587d2 0x3d2018c06b00fa))) (q (q (w 0x4de04e8137013a 0x5fe0d483f707f6 0x840a180750669 0x73c20381c9038e) (w 0x54c12b81b90136 0x6a4010c09d07ea 0x5fe1fd817f07ee 0x63a076c0ed05f9)) (q (w 0x84c09b418580a2 0xfd209bc3fb07ee 0x4dc1fb84070062 0x3b2018c3fb02fe) (w 0x72418a80ed878a 0x25408741378592 0x92c10e83c1055e 0xbf415d82bd03f6)))) (q (q (q (w 0xde41b78451075a 0xa41d3837506ee 0xa618d8283026e 0xb941f882b50985) (w 0x12ec09a80950012 0x15c06d80f500de 0x4fc0a283f307da 0xc418d8029027a)) (q (w 0x71c1b9402987ee 0xcfc1e680250492 0xf8c09f81410286 0xfd40a9809b065a) (w 0xfdc16480290636 0x8341c982248053 0x11409f81b501ce 0x1440c283f300af))) (q (q (w 0x10a07ac02900df 0x26c22681410286 0xad408580088087 0x25409383f103b2) (w 0x4e4076410f8126 0x66c1b2412786ea 0xeec1a681c7029e 0x49c08981410286)) (q (w 0xd1c1a1827108a2 0x43c24583170946 0xef402b83f309e2 0x7ac02882c907ea) (w 0xc4028803b07f2 0x3d401d83f90302 0xfdc01480510062 0x72c06783048053))))) (q (q (q (q (w 0xc61a08375012a 0x24c04a8087053d 0x1ac0e180228077 0x17420483f507e6) (w 0xa40d483e9067a 0x6a401083fa80af 0x861fb805702fa 0x1d404c803d0165)) (q (w 0x1e41b981c7066a 0x10c01281410286 0xfe40b083f50136 0xff402e817107e6) (w 0xcf41a083a907ee 0xcfc1f4839b0722 0x841418439065a 0x2741fd40218052))) (q (q (w 0x8341e4402587ee 0x3a41fc83e90722 0xff401d83f1056a 0x941fb80950126) (w 0x652021c0290042 0xe4c041837b0952 0x36410383c909da 0x8b41f983f90012)) (q (w 0x13d40a880e90216 0xfc41068217056a 0x25404983fd0076 0x10c0108029035e) (w 0xf2201dc3f7004a 0x7b41318399086e 0x8341fe83f500fa 0xa7c074822d07f2)))) (q (q (q (w 0xec1f882b509ea 0x24c01283f7012a 0x1052012c0210052 0xee01b806704de) (w 0x13940ca804b01ed 0xfcc021c08b01b2 0xee011803b00ba 0x420d820f02f5)) (q (w 0xfec0f6803d0446 0x42402580c48003 0x12e06c84db034e 0xe4400580770001) (w 0xfe41f483d5039e 0x61fd83fd0076 0xf40a18141015d 0xf540e780790136))) (q (q (w 0xa41fd800107ea 0x84c1fb80250042 0x7b402580ca8003 0xff402e83ef07e6) (w 0xdc03583e50772 0x1cc1f4833d0166 0xa401d83f907aa 0x2e00080250042)) (q (w 0x1240b48215023d 0xfe41f782b5009e 0xc403e807107e2 0x41fb806b07ea) (w 0x9400583d50042 0x8c0d980428017 0xc40a883f28063 0x10dc1d783fc8063))))))))) (q (q (q (q (q (q (q (w 0xc41fc80b3068e 0x7b423f83ee8077 0xfcc01183fd0096 0xfe401d8037008a) (w 0x9401483f70062 0x2e00080210016 0xaec13782a300b5 0x2d41f74031857a)) (q (w 0x1ac038815b08ea 0xc41d8841d0162 0xf61fa803b8092 0x91c15d81eb00fd) (w 0xfd40f68097087e 0x4141802907fa 0xea41a384370016 0x60401280b10686))) (q (q (w 0x2c012803d07f2 0xae2000c0210002 0x4741ef400b81be 0x552010c341078a) (w 0x9f4134826b0466 0xa60f281ac804b 0x9cc13880bd0575 0x10e11e8080807b)) (q (w 0xfca025c0dd07e5 0x4ec1f9404f826a 0x19e06d83f280af 0x382039c14907e5) (w 0x111c1f940758252 0x1e626483f280ef 0xfca03fc3d907e5 0x4a402640818432)))) (q (q (q (w 0x20e28983f2809b 0xfca043c17907e5 0x7341f940958a1a 0x23e04783f2812f) (w 0x40a04cc1d107e5 0x3341f9409b8252 0x2be10583f2813b 0xfca058c24107e5)) (q (w 0x541f940118022 0xce01983f2802b 0x1d205ac0e507e5 0x14407f818d01e6) (w 0x2f605f812e80eb 0x2010c13f0041 0xd640ef40bf8356 0xaac17d81f901d6))) (q (q (w 0x106c15d808d055a 0xccc1f882f70446 0xea41e2843700f6 0x41a083e706ea) (w 0xfe420e805e80f7 0x16417d800f0796 0x4404a8299027a 0xbb4106807b07ea)) (q (w 0x35425f809705de 0xfe203dc00101de 0xa0c20d8031007a 0xf9c21b83410752) (w 0x17a018c07b07fa 0x31c1fc81ed004e 0x5404980570076 0x407783f50022))))) (q (q (q (q (w 0xd441c082c307fa 0x2fc018807b0506 0xcc00a8124804f 0xc6000802701aa) (w 0xc40ac809d0349 0x9e00080ef004e 0xad427a82e304a1 0x29c0ea813100a6)) (q (w 0x55c00040318002 0xee08a80008067 0x201ec0ef0001 0x2ac000405380c2) (w 0x1ee054800080c3 0x2046c1bb0001 0x27c00040978146 0x28e0de8000813f))) (q (q (w 0x2053c1c10001 0x75400040a9837e 0x32e0af80008157 0x2066c1d30001) (w 0x2fc18f40cf877e 0x1de03b800081b3 0x206dc4610001 0x49400040818102)) (q (w 0x38625f800081bb 0x2072c4f70001 0x137400040e982b2 0x20e041800081d7) (w 0x2077c15d0001 0x58c0004087810e 0x25604a800081e7 0x207ac1890001)))) (q (q (q (w 0x6c400040f782ca 0x23e047800081ff 0x2081c1a50001 0x2640004109821a) (w 0x42e0cb80008133 0x2044c0890001 0x30c000410d83e2 0x43e08b80008187)) (q (w 0x204dc09b0001 0xbc000409d813a 0x2be0578000805f 0x2058c0b10001) (w 0x5d400040118022 0x5600a80008227 0x205fc0bf0209 0x1084000410582ce))) (q (q (w 0x2d605a8000822b 0x200cc0190001 0xb4000405f80be 0xfd405083fc8003) (w 0xf4008402d87f2 0x20622c80808023 0x286008802701aa 0xf4c08180630145)) (q (w 0xfe406e80b501fe 0xf4059805f006e 0x7ec15281de806f 0xb2c15d82bd00fa) (w 0xee41d4814d030e 0x5ac05180e30672 0x40c09e83450686 0x3fc04c8037018e)))))) (q (q (q (q (q (w 0xff41fa83fb01ba 0xafc01e8093002a 0x28400880270102 0x27408180e88023) (w 0x46008803d0142 0x5606280cd0105 0x9e039814701c9 0x5403c8073000d)) (q (w 0x42c08980190022 0x44c0624007807a 0x1c08240158186 0x25c00440078022) (w 0x1ec0044019813e 0x52a01bc00700c2 0x1c04a80c302e6 0x12c02b8013015e))) (q (q (w 0xde01b8011007a 0x1e403984d701fd 0xf340cf826c8097 0x15e1ea83e300d6) (w 0x15c1fc805f07e9 0x37416783e9067a 0x40c051810f029a 0x20415f81a90126)) (q (w 0xf40258019006e 0x3da00cc011000e 0x2b403f80ab046e 0xdc00c8005015e) (w 0x1601e80070022 0x1600281050021 0x99c015832500ed 0x31404382030926)))) (q (q (q (w 0x9c11b80a70246 0x37401e80b1009e 0x1e008800500ce 0x66416a82d90675) (w 0x23c26b81950026 0x2c409e8027000e 0x19c01e80dd009e 0xd4c002c011000a)) (q (w 0x4609f8456800f 0x4e0d1806d0011 0xb41ce837b05e9 0x8f40f480088033) (w 0x640078010804f 0x714193829d045a 0x140e280070202 0x4602e8004800f))) (q (q (w 0xec41b085150255 0x19406d82a30576 0x40400280a900d2 0x6a402e4007800e) (w 0x4b2003c005000e 0x3da00cc13f008a 0x4fc28a843b038a 0x140038045000a)) (q (w 0x4fc05b8404800f 0x46c1ab80be8057 0x560608014805b 0x16411e80270025) (w 0x79c1f780150076 0x1c403e83f903c6 0x1406484710896 0xff400280450352))))) (q (q (q (q (w 0x12003c0070022 0x1e1fa8007027e 0x1c04980390009 0x40421782e88023) (w 0x11440028019027e 0x354009c34706ba 0x1c04983f90916 0x3c00980b2802b)) (q (w 0x1c0088093002a 0x4ba003c3f501aa 0xe3405e40118266 0x5b41ba82d90826) (w 0xbaa009c13f0846 0x4200ac2170076 0xcb42268361027e 0x4c0024011800a))) (q (q (w 0x11c046810c8033 0xbea013c1a908e2 0x24020801f005a 0x94042804300d6) (w 0x39c1e5802704fa 0x6740cd8331027e 0x440d480050032 0x4640764011800e)) (q (w 0xdd409f82f50082 0xfe403e84b10686 0x1400382c90022 0x1e1fa8005008a) (w 0x4606783230029 0x22c1b6803f0015 0x224065811501be 0x4400283f9001e)))) (q (q (q (w 0x68c19380ea8017 0x10541068093053e 0x45200ac045072a 0x4c08681990a3a) (w 0x14022801509de 0xc4070401384b2 0x2c0088012802b 0x84002400b800e)) (q (w 0x82005c00b0592 0x2c00281a90592 0xcb409084d48017 0x1540264013808a) (w 0xac0f1840f0036 0x66407d816f0126 0x80c28580b90726 0x22c06981a701e2))) (q (q (w 0x4fc00a8023006a 0x42404480e5000a 0x6a40078011077a 0x1c002800b01aa) (w 0x3c09f8012801f 0x41a007c007000a 0x16406880a50562 0x3140d3804509de)) (q (w 0x43401980cb022a 0x6a400880d50212 0x3c0058007000a 0x62a003c00500ba) (w 0x362005c3fb008a 0x4fc0038283001a 0xe341d6800b000a 0x174211837506f2))))))) (q (q (q (w 0x1ba005c333000a 0x24c07a400d800e 0x1140bb816f0202 0x3e002813f000e) (w 0x26c00080450221 0x1409f800f0332 0x2c000c00d000e 0xc28880528017)) (q (w 0x1c0288049048a 0x1ac15184168007 0x1c002815b00b6 0x4fc28a8518801b) (w 0x3e1fc800500fa 0x8ac048801d0175 0x63410080fd01f2 0x31400b84d101ae))) (q (q (w 0xef40778009006a 0xa401780f30212 0x14028800300ea 0xe00a800b000e) (w 0x3413e82b30921 0x1e00580070092 0xc003800f07e9 0xe4c0c140018002)) (w 0xfec02281f50326 0x4002805d027e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2550354 : (runProg 5 (evenMask 217) (s2550354,get4 s2550354 0) p2550354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h56 h59 h60 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3979 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u32 := (R (R (R Z4077 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u39 := (R (R (R Z4112 u60 60) u103 103) u124 124)
  have u48 := (R (R (R Z4139 u60 60) u112 112) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2550354 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1828 98),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z542,(R (R Z2275 u112 112) u124 124),Z542,Z542⟩,⟨Z1023,(R Z2934 u59 59),Z1023,Z1023⟩,⟨Z1349,Z3633,Z1349,Z1349⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1937 98),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z651,(R (R Z2328 u111 111) u125 125),Z651,Z651⟩,⟨(R u82 Z1107 82),(R u128 (R u126 Z3216 126) 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1406 32),Z3733,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u15 Z317 15),Z2109,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u82 Z907 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3341,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3813,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2195 u47 47) u59 59),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z964 u81 81),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1274,Z3543,Z1274,Z1274⟩,⟨(R u98 Z1735 98),Z3881,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1840 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z554,Z2283,Z554,Z554⟩,⟨(R u117 Z1053 117),(R (R Z2959 u123 123) u125 125),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1369,Z3661,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z663,(R u48 Z2333 48),Z663,Z663⟩,⟨Z1129,(R u126 Z3223 126),Z1129,Z1129⟩,⟨(R (R Z1446 u96 96) u124 124),Z3758,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z332,(R u34 Z2125 34),Z332,Z332⟩,⟨Z935,Z2594,Z935,Z935⟩,⟨Z1214,Z3465,Z1214,Z1214⟩,⟨(R u32 Z1502 32),Z3830,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨Z498,(R (R Z2219 u111 111) u123 123),Z498,Z498⟩,⟨(R u18 Z981 18),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1285 u81 81),Z3578,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1746,Z3885,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z1867 39),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z616,Z2296,Z616,Z616⟩,⟨(R u117 Z1064 117),(R (R (R Z2991 u50 50) u60 60) u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3686,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z2080,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u126 Z2361 126),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1161,Z3318,Z1161,Z1161⟩,⟨Z1467,Z3764,Z1467,Z1467⟩⟩,⟨⟨Z402,(R u98 Z2151 98),Z402,Z402⟩,⟨Z950,(R (R Z2641 u119 119) u123 123),Z950,Z950⟩,⟨Z1247,Z3491,Z1247,Z1247⟩,⟨(R u126 Z1533 126),Z3854,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R u15 Z518 15),(R u48 Z2224 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z998 82),(R (R (R Z2778 u50 50) u53 53) u62 62),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u18 Z1299 18),Z3596,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1781,(R (R Z3959 u60 60) u124 124),Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1900 u97 97) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z630 15),Z2320,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u18 Z1081 18),(R u63 Z3136 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1394,Z3721,Z1394,Z1394⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z2096,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R (R Z826 u79 79) u96 96) u112 112),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3333,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1473 u31 31),Z3787,(R Z1473 u31 31),(R Z1473 u31 31)⟩⟩,⟨⟨(R u1 Z417 1),Z2170,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z960,Z2647,Z960,Z960⟩,⟨Z1265,Z3521,Z1265,Z1265⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3869,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u15 Z529 15),(R Z2247 u60 60),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u82 Z1009 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z3618,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 Z1802 34),(R (R Z4122 u60 60) u124 124),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1829 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z546,Z2276,Z546,Z546⟩,⟨(R (R Z1046 u17 17) u53 53),(R Z2938 u59 59),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3635,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z652,Z2329,Z652,Z652⟩,⟨(R u82 Z1113 82),(R u128 (R u126 Z3217 126) 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1418 u60 60),Z3739,(R Z1418 u60 60),(R Z1418 u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z2114 u97 97),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u82 Z910 82),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3460,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3816,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2196 u47 47) u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z966 u81 81),(R u117 Z2736 117),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1277,Z3560,Z1277,Z1277⟩,⟨(R u98 Z1736 98),Z3882,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1841 98),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z558,Z2284,Z558,Z558⟩,⟨Z1057,(R (R Z2960 u123 123) u125 125),Z1057,Z1057⟩,⟨Z1381,Z3670,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z2058 u103 103) u112 112) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z664,(R u48 Z2342 48),Z664,Z664⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 (R Z3228 u125 125) 126),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,Z3761,Z1447,Z1447⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 Z2128 34),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z936,(R (R Z2616 u55 55) u59 59),Z936,Z936⟩,⟨(R (R Z1234 u96 96) u120 120),Z3467,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u32 Z1503 32),Z3832,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z512,(R (R Z2221 u111 111) u123 123),Z512,Z512⟩,⟨(R u18 Z983 18),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R Z1286 u81 81),Z3579,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u39 Z1751 39),Z3886,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1877 u33 33) u53 53),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z618,(R Z2299 u47 47),Z618,Z618⟩,⟨(R u117 Z1065 117),(R u126 Z2997 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1391 u123 123),Z3688,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z275,Z2091,Z275,Z275⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u126 Z2363 126),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),Z3325,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1469 u31 31),Z3765,(R Z1469 u31 31),(R Z1469 u31 31)⟩⟩,⟨⟨Z403,(R u98 Z2154 98),Z403,Z403⟩,⟨Z951,(R (R Z2642 u119 119) u123 123),Z951,Z951⟩,⟨Z1248,Z3495,Z1248,Z1248⟩,⟨(R u126 Z1535 126),Z3861,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u15 Z519 15),(R u48 Z2228 48),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z999 82),(R u126 (R u117 Z2787 117) 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),Z3613,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1792,(R (R Z4032 u60 60) u124 124),Z1792,Z1792⟩⟩⟩,⟨⟨⟨Z139,(R u34 Z1910 34),Z139,Z139⟩,⟨(R u15 Z632 15),(R (R Z2323 u111 111) u125 125),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u18 Z1083 18),(R u63 Z3137 63),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u32 Z1395 32),Z3722,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u15 Z314 15),Z2102,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3335,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1490,Z3794,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z443 65),Z2174,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z961,(R u56 Z2653 56),Z961,Z961⟩,⟨Z1267,Z3536,Z1267,Z1267⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3872,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u15 Z530 15),Z2253,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u82 Z1010 82),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1328 82),Z3619,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u34 Z1813 34),(R (R Z4131 u60 60) u124 124),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1836 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z547,Z2281,Z547,Z547⟩,⟨(R (R Z1048 u17 17) u53 53),Z2948,(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3639,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z653,(R u48 Z2330 48),Z653,Z653⟩,⟨(R u82 Z1115 82),(R u128 (R u126 Z3218 126) 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1423,Z3745,Z1423,Z1423⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z2115 u97 97),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u117 Z2525 117),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3463,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1500,Z3826,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),Z2198,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z967 u81 81),(R u117 Z2745 117),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1280,Z3572,Z1280,Z1280⟩,⟨(R u98 Z1739 98),Z3883,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1852,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z565,Z2286,Z565,Z565⟩,⟨(R u117 Z1058 117),(R (R Z2961 u123 123) u125 125),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1388 u95 95),Z3680,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z2064,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z666 u79 79),(R u48 Z2344 48),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1456,Z3762,Z1456,Z1456⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z2145 98),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z948,(R (R Z2620 u55 55) u59 59),Z948,Z948⟩,⟨Z1235,Z3488,Z1235,Z1235⟩,⟨(R u32 Z1512 32),Z3835,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z2222 u111 111) u123 123),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u18 Z985 18),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1288,Z3582,Z1288,Z1288⟩,⟨(R u39 Z1763 39),(R (R Z3916 u60 60) u124 124),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u117 Z1886 117),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z621 15),(R Z2302 u47 47),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u117 Z1069 117),(R u126 Z2998 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3716,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z298 u66 66),Z2093,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u126 Z2365 126),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3327,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1470 u31 31),Z3769,(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩,⟨⟨Z405,(R u98 Z2157 98),Z405,Z405⟩,⟨Z952,(R (R Z2645 u119 119) u123 123),Z952,Z952⟩,⟨(R Z1259 u17 17),Z3496,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u126 Z1536 126),Z3866,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R u15 Z524 15),(R u48 Z2230 48),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u82 Z1000 82),(R u126 (R u117 Z2788 117) 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z3614,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1795 u97 97) u103 103),(R (R Z4048 u60 60) u124 124),(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨Z172,(R u34 Z1922 34),Z172,Z172⟩,⟨(R u15 Z634 15),(R (R Z2325 u111 111) u125 125),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u18 Z1094 18),(R u63 Z3140 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u32 Z1399 32),Z3724,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z2103,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z3337,Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3799,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2191 u47 47) u59 59),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z962,(R u56 Z2654 56),Z962,Z962⟩,⟨Z1268,Z3540,Z1268,Z1268⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3875,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),Z2258,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z1011 82),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1341,Z3620,Z1341,Z1341⟩,⟨(R u98 Z1826 98),(R (R Z4156 u60 60) u124 124),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z548,Z2282,Z548,Z548⟩,⟨Z1051,Z2958,Z1051,Z1051⟩,⟨(R (R Z1367 u31 31) u59 59),Z3641,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z654,(R u48 Z2331 48),Z654,Z654⟩,⟨(R u82 Z1120 82),(R u128 (R u126 Z3219 126) 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1428,Z3756,Z1428,Z1428⟩⟩,⟨⟨Z329,(R u34 Z2119 34),Z329,Z329⟩,⟨Z917,(R (R (R Z2538 u81 81) u97 97) u114 114),Z917,Z917⟩,⟨Z1211,Z3464,Z1211,Z1211⟩,⟨(R u32 Z1501 32),Z3829,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z455,(R (R Z2217 u111 111) u123 123),Z455,Z455⟩,⟨(R u18 Z972 18),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1282 u81 81),Z3575,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3884,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u39 Z1854 39),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z607,Z2295,Z607,Z607⟩,⟨Z1063,(R (R Z2964 u123 123) u125 125),Z1063,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),Z3684,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z2076,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u15 Z735 15),(R Z2354 u62 62),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3317,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1457,Z3763,Z1457,Z1457⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z2148 98),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z949,Z2636,Z949,Z949⟩,⟨Z1236,Z3489,Z1236,Z1236⟩,⟨(R u32 Z1514 32),Z3849,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨(R u15 Z517 15),Z2223,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u82 Z997 82),Z2753,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1290 18),Z3589,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1780,(R (R Z3938 u60 60) u124 124),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u117 Z1898 117),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z622 15),Z2307,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u18 Z1077 18),(R (R Z3015 u114 114) u124 124),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3719,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z300,Z2094,Z300,Z300⟩,⟨Z814,(R u126 Z2374 126),Z814,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),Z3328,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1471 u31 31),Z3784,(R Z1471 u31 31),(R Z1471 u31 31)⟩⟩,⟨⟨Z406,Z2166,Z406,Z406⟩,⟨Z953,(R (R Z2646 u119 119) u123 123),Z953,Z953⟩,⟨Z1262,Z3517,Z1262,Z1262⟩,⟨(R u32 Z1617 32),Z3868,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨(R u15 Z525 15),(R u48 Z2241 48),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u82 Z1007 82),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z3617,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1799,(R (R Z4063 u60 60) u124 124),Z1799,Z1799⟩⟩⟩,⟨⟨⟨Z194,(R u98 Z1936 98),Z194,Z194⟩,⟨Z650,(R (R Z2326 u111 111) u125 125),Z650,Z650⟩,⟨(R u82 Z1103 82),(R (R Z3149 u53 53) u62 62),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1400 32),Z3726,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u39 Z316 39),Z2106,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u82 Z906 82),Z2488,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3339,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3800,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2193 u47 47) u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z963,(R (R Z2671 u50 50) u60 60),Z963,Z963⟩,⟨Z1273,Z3542,Z1273,Z1273⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3880,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z541,(R (R Z2270 u112 112) u124 124),Z541,Z541⟩,⟨(R u82 Z1012 82),Z2912,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1344,Z3632,Z1344,Z1344⟩,⟨(R u98 Z1827 98),(R (R Z4165 u60 60) u124 124),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2550354 ok2550354)
