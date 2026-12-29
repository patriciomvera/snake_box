import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2563735 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539307) (lf 155655) (lf 155655)) (lf 1876149) (lf 1876181) (lf 68726792478765)) (node (node (lf 112711552835723) (lf 95667712540696) (lf 112711552835723) (lf 112711552835723)) (lf 12684992683) (lf 61028331806735) (lf 13724936101521842143284)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 14832804051) (lf 8657838145)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 833265998702641304) (lf 106390194929469984315408416) (lf 3473723))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 5973352521) (lf 9298240007368016167084)) (node (node (lf 5301723143) (lf 95667980976156) (lf 5301723143) (lf 5301723143)) (lf 61026049810447) (lf 53331750412361) (lf 16376463544)) (node (node (lf 3691175955) (lf 12482797626) (lf 3691175955) (lf 3691175955)) (lf 7852236853) (lf 51133398212635) (lf 3326217)) (node (lf 1288081172622163982) (lf 35738222026797) (lf 1876195) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 99739700883462732043010058) (lf 111225898279995991998988336)) (node (node (lf 79724190736521) (lf 12214255651) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622097) (lf 132506252353743) (lf 68727329366109)) (node (node (lf 101715094462613) (lf 15704342592) (lf 101715094462613) (lf 101715094462613)) (lf 65424767508519) (lf 68725718605853) (lf 3473695)) (node (lf 53330676293661) (lf 139100906021037) (lf 16175145161) (lf 3162451))) (node (node (node (lf 5033385995) (lf 100065222246416) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 5436448781) (lf 111830139851395719213367378)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 63228026183699) (lf 1139544861982818492)) (node (node (lf 6107127827) (lf 128656685744206) (lf 6107127827) (lf 6107127827)) (lf 12282388631) (lf 1135030266232471708) (lf 3309867)) (node (lf 811043) (lf 11806492703664571285536) (lf 109412288176133265261609002) (lf 3490145)))) (node (node (node (node (lf 9518817198302440800262) (lf 3309933) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 13893181639) (lf 110016824881924623227781164)) (node (node (lf 918820095555379338) (lf 10201096216) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 100949364644900102929432590) (lf 139104664576213)) (node (node (lf 29138736029715) (lf 12214337590) (lf 29138736029715) (lf 29138736029715)) (lf 8929043885775664726162) (lf 14832803989) (lf 3227907)) (node (node (lf 121508719730829) (lf 16108003440) (lf 121508719730829) (lf 121508719730829)) (lf 33539064422427) (lf 123709823778976) (lf 3309885))) (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (lf 3825541129) (lf 7047028745) (lf 7584211051)) (node (node (lf 96216999387271) (lf 10469531676) (lf 96216999387271) (lf 96216999387271)) (lf 11142328842871013425166) (lf 62128917192781) (lf 8389615723)) (node (node (lf 10268893319) (lf 12483076154) (lf 10268893319) (lf 10268893319)) (lf 16443154611) (lf 104576584825608357357961290) (lf 3522833)) (node (lf 2214830105) (lf 68723570860077) (lf 15638225095) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 113813212455051) (lf 132506990739632)) (node (node (lf 114909770817679) (lf 524323) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446957) (lf 123709085556881) (lf 114852675792889672658419772)) (node (node (lf 720660063086346376) (lf 13825065027) (lf 720660063086346376) (lf 720660063086346376)) (lf 65424633258007) (lf 53332555702301) (lf 3195173)) (node (lf 53330676293649) (lf 851282596235411612) (lf 15638012073) (lf 3178841))) (node (node (node (lf 11476770955) (lf 113259361976336) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 14832738507) (lf 134706483716307)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 14295916691) (lf 1056863)) (node (node (lf 85232590957988797898440714) (lf 15033172058) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558581) (lf 6510338127) (lf 3457327)) (node (lf 1859747) (lf 680003) (lf 130307900334251) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (lf 12282306727) (lf 1695943) (lf 139104127639757)) (node (node (lf 1140973575) (lf 10201374744) (lf 1140973575) (lf 1140973575)) (lf 8707709976289488486540) (lf 114363102478534) (lf 16443416757)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 1720518) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 16913309820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11585104750433446215706) (lf 13060772240729089523746) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3277175) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 14027399305) (lf 7449960495)) (node (node (lf 783705509597364358) (lf 10469810204) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879702671) (lf 62128917192721) (lf 8255332443)) (node (node (lf 819738705199775878) (lf 133053390143546) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443220149) (lf 104576584825607806998102042) (lf 3424537)) (node (lf 2214797329) (lf 35738221912093) (lf 15571108038) (lf 3195211))) (node (node (node (lf 900812294115631238) (lf 3441023) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 113263389532298) (lf 1990771)) (node (node (lf 114910844559501) (lf 13825064995) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 132505178546321) (lf 139104664527069)) (node (node (lf 828750302635262088) (lf 15704342595) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437512781245968597014) (lf 123709890928797) (lf 3326245)) (node (lf 123705863905425) (lf 1532079) (lf 15638012073) (lf 3473755))) (node (node (node (lf 13624270987) (lf 15369109520) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 15906513101) (lf 134156727894226)) (node (node (lf 5570256915) (lf 11677466670) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 1744981) (lf 974943)) (node (node (lf 102265051635858) (lf 16107044954) (lf 102265051635858) (lf 102265051635858)) (lf 35737953443865) (lf 778319) (lf 3359031)) (node (lf 10773348927599370633250) (lf 696393) (lf 129758144512170) (lf 3178857)))) (node (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 12282290311) (lf 1646665) (lf 139104396091565)) (node (node (lf 43433863553039) (lf 133051108442136) (lf 43433863553039) (lf 43433863553039)) (lf 61026184060971) (lf 113813011087502) (lf 16443580601)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 53332287332377) (lf 3514795)) (node (node (lf 2214813711) (lf 133057014022256) (lf 2214813711) (lf 2214813711)) (lf 12550824107) (lf 827491) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 50033081294923) (lf 62129856716849)) (node (node (lf 927837190347636870) (lf 133051376877596) (lf 927837190347636870) (lf 927837190347636870)) (lf 1450033) (lf 114912858316945) (lf 8255135803)) (node (node (lf 84626873552489231146975240) (lf 737344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772796967) (lf 68725987057755) (lf 3522845)) (node (lf 6509830161) (lf 95509714830349899516968988) (lf 15168225446) (lf 3457359))) (node (node (node (lf 1812062219) (lf 83572547584016) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 6241755211) (lf 64329148555347)) (node (node (lf 7674566190327676371080) (lf 15033172003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 8855378520966094717072) (lf 139104597410012)) (node (node (lf 3959660571) (lf 13825163342) (lf 3959660571) (lf 3959660571)) (lf 12416639143) (lf 139103053717661) (lf 3326247)) (node (lf 123156108083344) (lf 35738222010401) (lf 59930564976683) (lf 3318163))) (node (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 10403094675) (lf 123156980039726) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 6241853525) (lf 8658067553)) (node (node (lf 85837127537679366701088780) (lf 15369764960) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12416639145) (lf 106390194929471084095537232) (lf 3522871)) (node (lf 1482921) (lf 1745097) (lf 1941613) (lf 3359083))))) (node (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (lf 1026919682631073954) (lf 125358554317000) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 61028197556239) (lf 16980549875)) (node (node (lf 14161240211) (lf 133052584837166) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 16443416787) (lf 3162371)) (node (node (lf 121508719763613) (lf 15704342629) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 123709890896033) (lf 3506491))) (node (node (node (lf 2617434119) (lf 3539315) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 7047094345) (lf 8855504637150434525356)) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (lf 61026049777679) (lf 62128917192783) (lf 1900728)) (node (node (lf 3691175943) (lf 113262180548666) (lf 3691175943) (lf 3691175943)) (lf 12416622771) (lf 67626206978075) (lf 3375377)) (node (lf 1288081172622131214) (lf 35738222026781) (lf 1908965) (lf 3260741))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827026571307) (lf 99740291179273090748661770) (lf 111225898279995991730552880)) (node (node (lf 88520417992845) (lf 12215148598) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446959) (lf 123709085573265) (lf 68727329366077)) (node (node (lf 101715631349911) (lf 16107044928) (lf 101715631349911) (lf 101715631349911)) (lf 65424767508503) (lf 68725987057749) (lf 3490079)) (node (lf 35736342700049) (lf 139100906021021) (lf 16175145129) (lf 3277139))) (node (node (node (lf 5033517067) (lf 102264245534736) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 7315628109) (lf 111830139851395719213367346)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 12470404363979179180050) (lf 1056891)) (node (node (lf 3959644171) (lf 131955220676686) (lf 3959644171) (lf 3959644171)) (lf 12282290327) (lf 1135030266232406172) (lf 3326251)) (node (lf 1368227) (lf 11806492703664302850080) (lf 109412288176133265261412394) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (lf 10846892702916925472774) (lf 13893181639) (lf 139104396091627)) (node (node (lf 918828891648401546) (lf 113259898847256) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 100949364644899552838074382) (lf 139104664576181)) (node (node (lf 10182981059645284720658) (lf 12214362166) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061900174174208146) (lf 16443416725) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 16241279077) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 67623924883483) (lf 15101198496) (lf 3326269))) (node (node (node (lf 10134560903) (lf 3162487) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 14027399367) (lf 7584211023)) (node (node (lf 113809185431687) (lf 113260167282716) (lf 113809185431687) (lf 113809185431687)) (lf 11142328842320922066958) (lf 53331750395921) (lf 8389615707)) (node (node (lf 12282175639) (lf 15369453626) (lf 12282175639) (lf 12282175639)) (lf 12685090997) (lf 104575551798932480008470554) (lf 3424531)) (node (lf 2214830097) (lf 68723570860061) (lf 15638225063) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 58827026554891) (lf 129206375243915) (lf 132506990543024)) (node (node (lf 97316510998665) (lf 1335360) (lf 97316510998665) (lf 97316510998665)) (lf 62125695672337) (lf 132505178579089) (lf 114852675792889672658288700)) (node (node (lf 828750302635278484) (lf 737347) (lf 828750302635278484) (lf 828750302635278484)) (lf 65424633159703) (lf 68725987057693) (lf 3227941)) (node (lf 88521223381137) (lf 1135011022429913260) (lf 16175145161) (lf 3211609))) (node (node (node (lf 13624254603) (lf 9664413712) (lf 13624254603) (lf 13624254603)) (lf 8633913990596238000266) (lf 15906480331) (lf 134706483716275)) (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 133604958691475) (lf 1007735)) (node (node (lf 102814874558611) (lf 827482) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 794719) (lf 3506479)) (node (lf 368675) (lf 811075) (lf 130307900137643) (lf 3260771)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (lf 11342766215) (lf 13893165191) (lf 139104127639725)) (node (node (lf 43431850270727) (lf 15369175064) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 936862535504150670) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 12214640694) (lf 117108525703317) (lf 117108525703317)) (lf 4094074931) (lf 1720470) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11585104749883086422042) (lf 13060808269526108487714) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3309943) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 15638012041) (lf 7449731119)) (node (node (lf 927820697673220230) (lf 15369207836) (lf 927820697673220230) (lf 927820697673220230)) (lf 11745452199) (lf 101553901283135817486237712) (lf 8255332411)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 16443154581) (lf 1810525) (lf 3522841)) (node (lf 4362346521) (lf 68723839311917) (lf 15571108006) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 3473791) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 128656552321162) (lf 65428794531939)) (node (node (lf 114910844559497) (lf 13825761358) (lf 114910844559497) (lf 114910844559497)) (lf 97318524526737) (lf 132506252353681) (lf 139104664527037)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3162407)) (node (lf 88521156264080) (lf 1499311) (lf 1925227) (lf 3490139))) (node (node (node (lf 11476885643) (lf 128652524994576) (lf 11476885643) (lf 11476885643)) (lf 3020251149) (lf 14027432077) (lf 134156727894194)) (node (node (lf 5570453523) (lf 11677491246) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 5973385299) (lf 909407)) (node (node (lf 102265051635850) (lf 16241279066) (lf 102265051635850) (lf 102265051635850)) (lf 11511025036863824265240) (lf 1843297) (lf 3424567)) (node (lf 1384611) (lf 696397) (lf 1062978719843958954) (lf 3211625)))) (node (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 5436416071) (lf 132507057627309)) (node (node (lf 3154239499) (lf 138548666662936) (lf 3154239499) (lf 3154239499)) (lf 61026184060967) (lf 1712209) (lf 1999080)) (node (node (lf 1677910035) (lf 133053121708086) (lf 1677910035) (lf 1677910035)) (lf 3825639445) (lf 53332287234073) (lf 3547567)) (node (node (lf 2214780943) (lf 138554572243056) (lf 2214780943) (lf 2214780943)) (lf 846779546229620890) (lf 860261) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 58829979639883) (lf 62129722499121)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 123709085573321) (lf 114248065300118170422165562)) (node (node (lf 84628054252200188107210772) (lf 15033172032) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772796951) (lf 53332555816989) (lf 3359007)) (node (lf 6510092321) (lf 103916399665309) (lf 1908841) (lf 3490127))) (node (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 7315497035) (lf 64329148424243)) (node (node (lf 7674638247921714299016) (lf 15033720928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 8855446076609772716176) (lf 139104597409980)) (node (node (lf 6107144219) (lf 123159127523406) (lf 6107144219) (lf 6107144219)) (lf 12416639127) (lf 139103053652125) (lf 3162411)) (node (lf 319523) (lf 35738221944865) (lf 58830516477995) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 1695823) (lf 68727329415253)) (node (node (lf 12013707411) (lf 11677769774) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 7852466261) (lf 8658067521)) (node (node (lf 85837127663781805736280084) (lf 128657893703776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416639129) (lf 106390194929471084095537184) (lf 3211577)) (node (lf 1876137) (lf 1876169) (lf 68727060930667) (lf 3391851))))) (node (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (lf 1368103) (lf 1630279) (lf 110016382146554406048989228)) (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 100949364644900102929465414) (lf 16443662549)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 14295916693) (lf 3187075)) (node (node (lf 121506572181645) (lf 15705350250) (lf 121506572181645) (lf 121506572181645)) (lf 33539064487979) (lf 15101296848) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 7047159881) (lf 9298226494919463764140)) (node (node (lf 96216999387275) (lf 102265050841116) (lf 96216999387275) (lf 96216999387275)) (lf 11142328842871013457958) (lf 53331750412305) (lf 16376463544)) (node (node (lf 10256632912558071889926) (lf 12482986042) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12685058227) (lf 50033349713947) (lf 3457297)) (node (lf 1288081172219478030) (lf 68723839311931) (lf 1941733) (lf 3293509))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 99740291233316286277107722) (lf 132507057856721)) (node (node (lf 114908697059469) (lf 12482723875) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688721) (lf 132505178595473) (lf 68726792364093)) (node (node (lf 101715094462601) (lf 16241279040) (lf 101715094462601) (lf 101715094462601)) (lf 30239992635415) (lf 53332555767837) (lf 3522847)) (node (lf 53328528744465) (lf 139100905971869) (lf 1908937) (lf 3293523))) (node (node (node (lf 9597722763) (lf 9664200720) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 7315496973) (lf 111830139851395719213236274)) (node (node (lf 1543675923) (lf 16241279011) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328720) (lf 12470512450370236071954) (lf 1056887)) (node (node (lf 6107127819) (lf 133054732320846) (lf 6107127819) (lf 6107127819)) (lf 828762948696850582) (lf 1135028616360984732) (lf 3359023)) (node (lf 1400995) (lf 581699) (lf 109412288176132714901618730) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 10846928731713944436742) (lf 113812943986823) (lf 132507057873101)) (node (node (lf 1171471) (lf 10201284632) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 114912858300615) (lf 16980549845)) (node (node (lf 86321931657363) (lf 113261912113206) (lf 86321931657363) (lf 86321931657363)) (lf 8929061901273685835922) (lf 1098999269653364884) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 16242221170) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104750433446281258) (lf 123709823778976) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3211639) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 15638012103) (lf 7584210991)) (node (node (lf 113811198713999) (lf 10469720092) (lf 113811198713999) (lf 113811198713999)) (lf 11879702699) (lf 62128917192777) (lf 8389615675)) (node (node (lf 12282159251) (lf 128655343566906) (lf 12282159251) (lf 12282159251)) (lf 12416622741) (lf 104576584825608357357961242) (lf 3293461)) (node (lf 4362346525) (lf 35738221977629) (lf 15637995687) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 58827831861259) (lf 129206509461643) (lf 132506722107568)) (node (node (lf 114908697043081) (lf 548899) (lf 114908697043081) (lf 114908697043081)) (lf 35737416572945) (lf 132506252353737) (lf 114852675792889672121417788)) (node (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437512781245968695334) (lf 105181121517887267174711324) (lf 3260709)) (node (lf 123705863938201) (lf 1135011022027194524) (lf 16175145129) (lf 3359067))) (node (node (node (lf 10403045515) (lf 123154966773776) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 13758980237) (lf 134706483585203)) (node (node (lf 5570224147) (lf 100067235512366) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 16309182611) (lf 1007727)) (node (node (lf 102814874558603) (lf 1876058) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558553) (lf 6376087631) (lf 3522863)) (node (lf 434211) (lf 696387) (lf 129207851638955) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 12282355879) (lf 13893165191) (lf 130307900154029)) (node (node (lf 3154255887) (lf 128653061865496) (lf 3154255887) (lf 3154255887)) (lf 26941189349415) (lf 114363102478478) (lf 7986896951)) (node (node (lf 954862087250813074) (lf 15369420854) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187605) (lf 1622166) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 133056611369066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107379) (lf 16309379299) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 1044949476249747592) (lf 1974385)) (node (node (lf 927837190414786698) (lf 128653330300956) (lf 927837190414786698) (lf 927837190414786698)) (lf 11745452175) (lf 123709085573325) (lf 8255266907)) (node (node (lf 48932092846103) (lf 548928) (lf 48932092846103) (lf 48932092846103)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3244315)) (node (lf 6509830169) (lf 68723839311901) (lf 127558517047462) (lf 3359055))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 1679437) (lf 65428794531923)) (node (node (lf 114910844690577) (lf 737315) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849709) (lf 8855446076609906966728) (lf 139104664395965)) (node (node (lf 1946378259) (lf 16241279043) (lf 1946378259) (lf 1946378259)) (lf 12416639155) (lf 123709890863261) (lf 3211559)) (node (lf 123156108116120) (lf 12483739822) (lf 67627280851019) (lf 3539291))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 7315234859) (lf 15906611405) (lf 134156727763122)) (node (node (lf 82814444134824463330082835) (lf 113261375242286) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878437907) (lf 7852433491) (lf 14093889000144529899614)) (node (node (lf 102264984453258) (lf 16912449626) (lf 102264984453258) (lf 102264984453258)) (lf 12416639157) (lf 53332555800657) (lf 3473719)) (node (lf 1417379) (lf 11953940565911115726914) (lf 129758144315562) (lf 3309929)))) (node (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 5973286983) (lf 139104127393965)) (node (node (lf 5301723147) (lf 10469269532) (lf 5301723147) (lf 5301723147)) (lf 61026184060943) (lf 53331750412365) (lf 16376463544)) (node (node (lf 1677910023) (lf 138550679928886) (lf 1677910023) (lf 1677910023)) (lf 7852204085) (lf 1549287205720621080) (lf 3383707)) (node (node (lf 1812127759) (lf 138554706460786) (lf 1812127759) (lf 1812127759)) (lf 1548349) (lf 893029) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 3342715) (lf 13745036271623) (lf 13745036271623)) (lf 15637749897) (lf 50033081278475) (lf 111225898279995991999184976)) (node (node (lf 26940249612303) (lf 11677319203) (lf 26940249612303) (lf 26940249612303)) (lf 35737416622121) (lf 132505178595529) (lf 2072701)) (node (node (lf 88520954929301) (lf 827456) (lf 88520954929301) (lf 88520954929301)) (lf 65424767508531) (lf 51133398294557) (lf 3408159)) (node (lf 35736342732825) (lf 139100906021045) (lf 1621353596925313064) (lf 3539279))) (node (node (node (lf 5033287691) (lf 9663963152) (lf 5033287691) (lf 5033287691)) (lf 129204227498123) (lf 6241787981) (lf 65428660183123)) (node (node (lf 7674638256168252850316) (lf 1876131) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 1728595) (lf 139104597278908)) (node (node (lf 50031738724379) (lf 13825253454) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 1135030266232471756) (lf 3195179)) (node (lf 352291) (lf 11806492703664571351088) (lf 67627146371115) (lf 3408225))) (node (node (node (lf 95118293049483) (lf 10200834072) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 61028331806795) (lf 68727329415221)) (node (node (lf 14161191059) (lf 15369355310) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 5973385237) (lf 8657969249)) (node (node (lf 85837127663781805736280076) (lf 131956428636256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12416622745) (lf 106390194929471084095471648) (lf 3359035)) (node (lf 1482925) (lf 1745101) (lf 62129722712141) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3260781) (lf 155659) (lf 155659)) (lf 30239724216359) (lf 1468213065706651654) (lf 110016824868412175078228012)) (node (node (lf 112711552966797) (lf 10201071640) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 100949364644900102929465358) (lf 16443662517)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 16443482325) (lf 3195139)) (node (node (lf 121508719730837) (lf 16107044965) (lf 121508719730837) (lf 121508719730837)) (lf 33539064487963) (lf 15101296800) (lf 3277117))) (node (node (node (lf 79187223900077411688054791) (lf 3309941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7046832169) (lf 5973286921) (lf 9298240007367613317292)) (node (node (lf 113809185431691) (lf 10469507100) (lf 113809185431691) (lf 113809185431691)) (lf 11142328842871013457934) (lf 62127843434513) (lf 8389615731)) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (lf 12148170901) (lf 67626072629275) (lf 3490065)) (node (lf 1318945) (lf 68723570860085) (lf 2007269) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (lf 32438747488267) (lf 129206509478091) (lf 132506990739664)) (node (node (lf 88520417992841) (lf 12483584058) (lf 88520417992841) (lf 88520417992841)) (lf 35737416605713) (lf 132506252353741) (lf 114852675792889672658419804)) (node (node (lf 101715631349897) (lf 16912449600) (lf 101715631349897) (lf 101715631349897)) (lf 65424633258023) (lf 68725987057741) (lf 3178789)) (node (lf 53330676293657) (lf 139100905906333) (lf 1908905) (lf 3342675))) (node (node (node (lf 10403029131) (lf 9664225296) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 14027432139) (lf 111830139851395168316571698)) (node (node (lf 1812111379) (lf 16241680498) (lf 1812111379) (lf 1812111379)) (lf 1080961229026295952) (lf 16309199059) (lf 1056879)) (node (node (lf 6107389979) (lf 138552290541646) (lf 6107389979) (lf 6107389979)) (lf 1515577) (lf 6510338139) (lf 3408175)) (node (lf 1466531) (lf 614467) (lf 130307900334283) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 1646791) (lf 132507057873069)) (node (node (lf 1140973579) (lf 123155503644696) (lf 1140973579) (lf 1140973579)) (lf 15906218125) (lf 114912858300559) (lf 16980549813)) (node (node (lf 117108257235091) (lf 12214550582) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 14161600663) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 16912449637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11585104750433446281242) (lf 1859683) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 15638077641) (lf 7449960527)) (node (node (lf 113811198697611) (lf 123155772080156) (lf 113811198697611) (lf 113811198697611)) (lf 11879702695) (lf 53331750363153) (lf 8255332459)) (node (node (lf 12282159239) (lf 131953878499386) (lf 12282159239) (lf 12282159239)) (lf 16443187381) (lf 104576584825608357357895706) (lf 3211543)) (node (lf 6509830173) (lf 68723839311925) (lf 15235342503) (lf 3162443))) (node (node (node (lf 756688309946753158) (lf 3408255) (lf 756688309946753158) (lf 756688309946753158)) (lf 90067113590792198824411146) (lf 128656686547147) (lf 1085497268139327664)) (node (node (lf 114909770817677) (lf 1335363) (lf 114909770817677) (lf 114909770817677)) (lf 62126769446953) (lf 123709085524113) (lf 114852675792886373586534460)) (node (node (lf 828750302635278472) (lf 827459) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437512781245968695318) (lf 139103322218709) (lf 3309861)) (node (lf 123705863938193) (lf 1532087) (lf 132506789159081) (lf 3391835))) (node (node (node (lf 11476787339) (lf 9664503824) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 14832771277) (lf 133605898215603)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 133055135768722) (lf 974959)) (node (node (lf 85772310036618) (lf 15704342618) (lf 85772310036618) (lf 85772310036618)) (lf 35737953542169) (lf 778331) (lf 3162419)) (node (lf 368681) (lf 630857) (lf 129758144512202) (lf 3342691)))) (node (node (node (node (lf 89070240874630) (lf 3506545) (lf 89070240874630) (lf 89070240874630)) (lf 11745419399) (lf 1630343) (lf 139104396091597)) (node (node (lf 5301739535) (lf 131951596797976) (lf 5301739535) (lf 5301739535)) (lf 26941189349391) (lf 114363102445710) (lf 205616661282870)) (node (node (lf 954862087519248530) (lf 128655075131446) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 14094483606) (lf 3482023)) (node (node (lf 2214813719) (lf 138554169589866) (lf 2214813719) (lf 2214813719)) (lf 12685107371) (lf 1089999767986790562) (lf 3506497))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 1663051) (lf 62129856946225)) (node (node (lf 927837190414786694) (lf 131951865233436) (lf 927837190414786694) (lf 927837190414786694)) (lf 792729753094504590) (lf 132505178595533) (lf 8255266875)) (node (node (lf 48932092846089) (lf 13825065024) (lf 48932092846089) (lf 48932092846089)) (lf 1499191) (lf 53332555817037) (lf 3391773)) (node (lf 4362346513) (lf 95509714816837451367415836) (lf 15570878630) (lf 3408207))) (node (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 5436448843) (lf 65428794531891)) (node (node (lf 6493974569610265067656) (lf 1335386) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 8265082710607389065360) (lf 139104127525053)) (node (node (lf 1946378251) (lf 16912449603) (lf 1946378251) (lf 1946378251)) (lf 101717107957911) (lf 139103322218653) (lf 3309863)) (node (lf 123156108116112) (lf 35738222010417) (lf 67627280850987) (lf 3342685))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 14832738445) (lf 133605831098546)) (node (node (lf 10134659219) (lf 11677679662) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 5704933397) (lf 8658067569)) (node (node (lf 1286173) (lf 15033213024) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 53332287299617) (lf 3506487)) (node (lf 1417385) (lf 1679561) (lf 129207784521898) (lf 3342697)))) (node (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 7047028807) (lf 9298240007368016167116)) (node (node (lf 3154239495) (lf 10940022812) (lf 3154239495) (lf 3154239495)) (lf 25841409253391) (lf 62127843434573) (lf 1999032)) (node (node (lf 3691192343) (lf 12482773050) (lf 3691192343) (lf 3691192343)) (lf 4094074901) (lf 67626206978123) (lf 3424519)) (node (lf 1288081172622163990) (lf 35738222026805) (lf 958565) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 58829174300683) (lf 111225898279995991999184944)) (node (node (lf 82209907429036952849072136) (lf 11678277678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 114912858284177) (lf 68727732084845)) (node (node (lf 84122774184073) (lf 1876032) (lf 84122774184073) (lf 84122774184073)) (lf 31339772698647) (lf 51133398229021) (lf 3440927)) (node (lf 35736342732817) (lf 103916399599773) (lf 1974505) (lf 3244369))) (node (node (node (lf 2885902347) (lf 95667175669776) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 7315529805) (lf 65428660052019)) (node (node (lf 7674638256168252850312) (lf 15704342563) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 63228026200147) (lf 139104060407996)) (node (node (lf 3959644179) (lf 15369617486) (lf 3959644179) (lf 3959644179)) (lf 12282388647) (lf 1008927826794610844) (lf 3244331)) (node (lf 417827) (lf 11806492703664571351072) (lf 109412288176133265261609034) (lf 3473761))) (node (node (node (lf 112710479093899) (lf 10939990040) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 44535523139599) (lf 13724904574675183108148)) (node (node (lf 12013723795) (lf 128654538260526) (lf 12013723795) (lf 12013723795)) (lf 133602810945683) (lf 7852499029) (lf 8657969217)) (node (node (lf 121506840682651) (lf 133055940280416) (lf 121506840682651) (lf 121506840682651)) (lf 12416524441) (lf 106390194929471083827036192) (lf 3391803)) (node (lf 1876141) (lf 1876173) (lf 68726792478797) (lf 3506539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23c24cfc59d0c0d 0x21924d0c2c505a2 0x268e4d0885f0586 0x128c31585690909) (w 0x12642158494934b 0x26a62028510934f 0x1cea4d5c095054d 0x26be3c789ad909a)) (q (w 0x21343c749b1833e 0x26d64d783e09367 0x1e624dbc06f0161 0x26e61f187998e36) (w 0x1d0c1f187190f2d 0x26f60b389269377 0x1d924dfc5950b61 0x15ac2bf49c1909a))) (q (q (w 0x1f6a4e2c1bb1387 0x27260d189c7935a 0x272e38e884b0de9 0x212a4e6c84d0fb5) (w 0x1bd44e7c7db109a 0x1df24e9c57f13a3 0x26cc3b2477d909a 0x275e017849693ab)) (q (w 0x100a4ecc84d1019 0x100a4edc4b9097e 0x1c6c3a249dd88f2 0x20124f0c1a113bf) (w 0xfd430387a1105e 0x1c9e3f187268c0f 0x22da4f1c2c307c5 0x1bd24f2c9710a76)))) (q (q (q (w 0x1c6c42b485590aa 0x1d023a2c7450dea 0x22da4f3c769102a 0x1adc49249e98746) (w 0x59c0d049eb8d6a 0x25a24f7c1bb13db 0xa9a4f8c56b0ade 0x6dc43649f38492)) (q (w 0xc1400b49f58376 0x130c24b49f783ce 0x1d1c41c876e93f3 0xf7217bc1f105ee) (w 0x10ac28a476f874a 0x27f64f381a093f7 0x27fe0da811f0345 0x1b6a500c323060d))) (q (q (w 0x1e3a501c2810506 0xf7c1c68a058efa 0x281e37c81bb074a 0x16ca504c60b0c8d) (w 0x1a0c33a4215842a 0xf844d781a29417 0x251c1e1891e941b 0x210442187dc941f)) (q (w 0x284e2e5869a9423 0x1f8250ac71d107d 0x28663cb8a178fc6 0x20543dc4a1b8afa) (w 0x287e266858a943b 0x28864438701111d 0x1dac3ddc7e30f75 0x1c5638a87729447))))) (q (q (q (q (w 0x15f23b9ca150e75 0x210c3c84a25938e 0x21343e64a279082 0x24ca515c7db1453) (w 0x1e0a516c9250d56 0x210c3bf4a2f8e32 0x1f4a518c73d0eff 0x1c044934a2f945e)) (q (w 0x1bec4c04a33923e 0x25a43808938946b 0x235e46b8016946f 0x28e6492816b02da) (w 0x5a51dca29107d 0x232c00b48eb91d6 0x236e46d80169197 0x1e9a463c8c7002d))) (q (q (w 0x28f63a883f50e22 0x154c2a784bb0805 0x124251fc5870b16 0x214437a4a418822) (w 0x154c2a7840290a3 0x291650c83e09487 0xaa43b4c7170ed1 0x1d941544a478f2a)) (q (w 0x440b847658e3a 0x12d4201417182e6 0x100c46e801682e7 0x2926426877091bb) (w 0x29361a88a4b8f1e 0x1b62527c2eb071d 0x1cea528c5a50b4e 0x1c5439f473b93b2)))) (q (q (q (w 0x230e461801694a7 0x21023b6c71b0ed9 0x1c643a14a559086 0x1dec41d87488e87) (w 0x1f842be477b83e2 0x1a9c36547198e32 0x29663ce83f494af 0x296e2d285a70db5)) (q (w 0x29764a1862b126d 0x1c460f887110ea1 0xc6e1fa831b0f4e 0x19ca3a8c6830d3d) (w 0x19ca52fc5a10b4e 0x28543da4a618d06 0x29962ca85f094c7 0x1c4e38987cf0a59))) (q (q (w 0x1ed2533ca4707c1 0x29ae3ed8a69909a 0x125a536c8430f9d 0x1a0c34d4a6f8822) (w 0x29ce50e874094e3 0x16fc4804a758912 0x124403880b094ef 0x1ae44b74a79892e)) (q (w 0x22ea4f5c9eb125a 0x212a53dc3a50746 0x29f637a83e11366 0x29fe45c83a31261) (w 0x2a0645083b51209 0x23c4541c633126d 0x26ee4dd81a2950b 0x5a1b9c77b06e5)))))) (q (q (q (q (q (w 0x234c00b477b917e 0x2a1e193811691a7 0x2a26457815b12d1 0x2a2e2d085a70ce1) (w 0x2a3615489e70345 0x2a3e2ad83c70325 0x1932548c4e90a25 0x68a549c22d0462)) (q (w 0x1c5c4094a958e8a 0x264c3188900952f 0x18b431488fe9533 0x17d42cb4a999532) (w 0x18c44bd4a9b80ea 0x15044b44a9d91f2 0x17d254fc8af1302 0x136a550c281051a))) (q (q (w 0x1fe2551c3f907fa 0x105424b47f9909a 0xeac1248390954b 0x2aa616083e2954f) (w 0x207a523ca4707c5 0x1bc06b481f906e 0x213440d4aab80d2 0x1922556c6630f1e)) (q (w 0x8cc1704aaf8bf2 0x2ace51383de9563 0x206a55ac7f9107d 0x1694312481b942a) (w 0x2ade524883e942b 0x2ae61ef8a05071d 0x1d1c55dc8390e05 0x92c55ec1f10012)))) (q (q (q (w 0x210c40e4abf8486 0xa9c4ea83e0903b 0x1c1438180089583 0x1c1652a880e8e07) (w 0xe42561c037092d 0x12f42014ac5940a 0x1c6e38d8784958f 0x20fa3c2c3a5126d)) (q (w 0x1d42fb4ac98efa 0x27643da4acb80e6 0x204c38b87948f6b 0x204e30586d88e2f) (w 0x1ff24ecc2f30ccd 0x1e063c08acd902a 0x2b3e36f83310db1 0xe42568c2f3071d))) (q (q (w 0x1fea3c0c5e30f02 0x17e436f47fb9086 0x2b5638d838c95a7 0x191a56bc5c10c8d) (w 0x20e43e04ad98bf2 0x20e43d747c18f3a 0x11061fa84410f3a 0x21d23d7c4c10b09)) (q (w 0xb0c56dc9010582 0x268c56d4add8526 0x2b7e2fd86cc95b7 0x24e2570c40b092d) (w 0x104428b4ae38ade 0x2b9e204851495cb 0x1262574c5fb0c81 0xeac4534aeb8822))))) (q (q (q (q (w 0x2bbe33c869a95db 0x100a578c1fd05d1 0x161428a84670856 0x2bd6124891e95e7) (w 0x1a4a57bc5010805 0x2be634d86a3065e 0xb9617381f705c9 0x1a8a173c5bb15dd)) (q (w 0x2bf61b38afb8b76 0x5ca57fcacd0bc5 0x130424841738976 0x21fe43f80169603) (w 0x1c7638e883f0d99 0xfd40048abb0f39 0xbb41788abc8f3b 0x144c28085869577))) (q (q (w 0x7ce0f980169607 0x2be2582c4cd0805 0x161a583c69b0b4e 0x7c2584c58b08de) (w 0xe7436f4a3d947a 0x1b5419883cc9617 0x7ec0268402879b 0x1be43808946809b)) (q (w 0x2c3e522857a961b 0x15862b083fd0ac5 0x205a2b1c0750931 0x141c3384b118fc6) (w 0x2c562e8869a9627 0x8ee34d823b0d3d 0x2c5e237847701b5 0x15ea58cc8430e79)))) (q (q (q (w 0x29b442749d193a2 0x2c7637a85291637 0x2c7e21c843d0f39 0x2c86217842b0b6d) (w 0x2c8e1a78a530345 0x1b64195828d0405 0xf7a592c69f0476 0x1362593c6fb076a)) (q (w 0xfe42c28587039e 0x11d43124b2987fa 0x1c7638e87cc8c4b 0x143c2864b2b8a52) (w 0x18a42fd85de965b 0x16fc3264b2f8d52 0x2cce0b3819e9663 0x1f3a59ac3a51239))) (q (q (w 0x14bc59987cf9632 0x131c5824b1982ce 0x10ec0ad852e960b 0xa243124b378d6a) (w 0x1f42312c64d0c8e 0x179429487fd102a 0x271c2bf47fd8876 0x2cee0ac819e9673)) (q (w 0x2cf634c83590b65 0x38406e802900a5 0x1aac29c852e967f 0x125c0188a789683) (w 0x2d0e4d183e28063 0x110c387878d0f65 0x2c443f04b458012 0x2c4635588f68fc3))))))) (q (q (q (q (q (q (w 0x18f259ccb39033d 0x1ec03c4b478946 0x2d2e0da88809693 0x15041ce81931141) (w 0x1bd25a6c6c70d92 0x1a143384b4f909e 0x2d4e1e188a096a3 0x213a5aac53913a1)) (q (w 0x1b1c37a88411086 0x1e9e3d383f49083 0x2d42427c83f0d91 0x1aac5aa4b578b2a) (w 0x1dc64e6877096ab 0x15f25acca270d99 0x191434d4b5b8936 0x212c4e6857896bb))) (q (q (w 0x273613289f69097 0x2d7e183801104cd 0xe4c5b0c71b10ad 0x1aac5a64b638dea) (w 0x1de63cd8778969b 0x2d9637a834f10ae 0x2d9e28880370a25 0xe3a5b4c49b0921)) (q (w 0x1f842bc4b6b8756 0x1ed431e4b6d8c7a 0x2dc625189a516df 0x217a5b9c77906a5) (w 0x2f40d382b901ba 0x271c0d040bd811a 0x128c32049c78afa 0x8444e68b5e96eb)))) (q (q (q (w 0x171c2d885b30072 0x19dc2fb83290406 0x11ac30a85950ce2 0x23f445f8b570806) (w 0x2d5e515857c939b 0x23c40b381bb0a5a 0x2d7e2b383cf11de 0x11d45bbc4710b09)) (q (w 0x2dee273840316f3 0x1a8a5becb5d0b09 0x2dfe2e385b3045e 0x19cc34f83991401) (w 0x2d7c5bf82030d0e 0x23d425188fd117e 0x11c430a85f71482 0x80a5afc40308d6))) (q (q (w 0x140c34384030c2a 0xd561aa86729703 0x16ca5bdcb7b11f1 0x19ca108c5c70422) (w 0x1b725c1c68705f2 0x1a0c2018501164a 0x139c2014b258c22 0x1e863d083f4970b)) (q (w 0x27342ca8b7f1701 0x2d7a5c0c8bf11fa 0x14e4355859509ba 0x22fc47e8b25120a) (w 0x19cc27389cd020a 0x273448085951702 0x23dc47e89cd16f6 0x18f438286c696bf))))) (q (q (q (q (w 0x2e0620a85b896f7 0x2e125c3c5bf0d35 0x273447e8b5f0c1a 0x100c281869a96bf) (w 0x1bdc480860d0b7e 0x22fc5af8b25120a 0x1b624e6c9cd11fa 0x49c5a54b258d06)) (q (w 0xe4a45fc8bf002e 0x2e164778b5f82ce 0x241447c8a431649 0x2e2647e86f70dfa) (w 0x14ba5c5c1cf10bd 0x2e2c2c64b8d82ce 0xfd25c5c49b094e 0x15bc37a47a58f4a))) (q (q (w 0x163c3384b8f8d56 0x212e42586f49723 0x25c2438a6b0af9 0x56c5a988ee94d7) (w 0x1f041fa4b5382ce 0x2e4e3f187d28f83 0x1f325b0cb610de9 0xe645c249b39366)) (q (w 0x2e1635582eb047e 0x11425cac1130a19 0x2e5e2f885ef00ee 0x1b625b0cb61071d) (w 0x10dc2f74b998a9e 0x2e3c4e7857c9737 0x2c6c29649cf8a72 0x119c2c24b1b8dea)))) (q (q (q (w 0x100c5cec469171f 0x16542f788fd16a2 0x59c5a04b9f939a 0x23bc3c187e30fa6) (w 0x1f4e2b38399170a 0x24123f1c4110a21 0x19dc33886830fa6 0x10dc5cf88f911ee)) (q (w 0x273453285950bde 0x2e162df86468fa7 0x20fc3658a8111e1 0x56c29687cd109a) (w 0x241435588a10ada 0x213604b81a08f9b 0x14543dc84050911 0x2a544298119102a))) (q (q (w 0xdb41f147b98dea 0x1ee604b87b8973f 0x29d604b8a750341 0x2a1a5d0c09710bd) (w 0x79c1854a8781f6 0x86e0f1821a8617 0x165a349c5a70d25 0x79c184459783d2)) (q (w 0x99e0f282668613 0x9a2135c1e504d5 0x79c186426983ca 0xc1e0f38306861b) (w 0x189a311c5a50c45 0x169430f46278b4a 0x18862d286208c3f 0x942500c1e71401)))))) (q (q (q (q (q (w 0x1c044e2425183ba 0x101e1f28406938b 0x110a222c3e70889 0x774129444387ce) (w 0x16f62cd85bc84a7 0x19fa340c59f0d01 0x1674304467f8b3e 0x18162ce86048c13)) (q (w 0x1392271c3e909c5 0x77412744e587d2 0x8360ed820c849f 0x164a105c1db0415) (w 0x7842c8459383c2 0x27fe2b589fe8b23 0x2a3a5d1c1271521 0x15bc5994a8f810e))) (q (q (w 0x2d062b38b409667 0xbda4f7c56b13dd 0x1ab455342f783be 0x2ca62a88b28954f) (w 0x2c625b8c6fd16e1 0xf9c5a24b198d72 0x2a6e0f48a9a968b 0x2c7a55fc1dd157d)) (q (w 0x1aac5954b1f87ce 0x2c3e3808b0e9657 0x2ce25aac56716a9 0x1bf45b64b398ad6) (w 0x29d62b88a7496db 0x224e7c56b139d 0x1c3c004470d8e1a 0x1c1e38380088e1f)))) (q (q (q (w 0x22384c7090011 0x1c7c01340098e16 0x3d639580f4804f 0x7c2385c74703e1) (w 0x1d2c0f8471f8e92 0x1d1e3a681f08e57 0xfd20f8c74f03e1 0x1e8c1fa47498f3e)) (q (w 0x1d2e418869687eb 0x1a5a3a6c82d0d2d 0x20d434b474f9066 0x1a5e41586968f3f) (w 0x1bd235dc83d0d75 0x214c37a47a390ae 0x1cde42187368deb 0x9a398c8370e61))) (q (q (w 0x20dc07a4027906e 0x1c9640a872481eb 0x1cca394c79b0e51 0x1e6c39c47338f36) (w 0x1e6e41c87e68e73 0x1d4a3d4c8390f51 0x20e43ad47539072 0x1a5e41c86968eb7)) (q (w 0x1d723f3c83b0fd1 0x20ec3d8475d9076 0x1c1e41d87068f63 0x1d2238fc83b0e3d) (w 0x20bc38447499076 0x1cae417872a8e13 0x1faa3d0c82f0f41 0x202c40347e99016))))) (q (q (q (q (w 0x2640580088fd7 0xfd23a3c80b0e8d 0x1f6439643f59016 0x1f163ec87c48e5b) (w 0x1e92386c7d90e19 0x1e3439047a58fb2 0x1d663c687588e43 0x1e2a3b1c78d0ec5)) (q (w 0x1e34387478b8f1a 0x78e0f180168e1f 0x5a0f4c1e9002d 0x79c00b41e583ca) (w 0x7d60fa801683cf 0x5a3c6c8cf002d 0x238c00b47d991ce 0x5e44f8016900f))) (q (q (w 0x80a007c00f0405 0x5410140138026 0x80e1f58592802b 0x80a2c8c3eb0b21) (w 0x16642c842038b32 0x164e2d085968b23 0x2dc22cbc6fb0edd 0x15bc58c476f8c56)) (q (w 0x20563568a069017 0x2d52415c0731535 0x1be44e7482d8df2 0x20c62348584905f) (w 0x1a7c10c83991401 0x79433984150b72 0x100c275850308a2 0x1f4c5328b9d00ee)))) (q (q (q (w 0x27342ca85ef11fa 0x20d653687b69067 0x280241bc15d16d5 0x3c0f3435786ae) (w 0xe8c1ef48398026 0x20f623a864a9077 0xf82421c9cb0f1d 0xe242f148538f32)) (q (w 0x227e38b864090af 0x2402467c7cf0341 0x238e23884c71712 0x19da473c5011625) (w 0x6824e7c6730a06 0x2a6e2458a0794e6 0x125c248807108a5 0x14442d4869a9627))) (q (q (w 0x15b43f188f49633 0x141c58c88e696ab 0xd840984b6b8a02 0x161c2898b67027a) (w 0x1a1433a850d01f6 0x4f647e840316d6 0x191c32682891429 0x2cbc56686f496e3)) (q (w 0x2e9647f89011532 0x1b745d3c28d0c45 0x4f25cccb991753 0x4f647e840309ce) (w 0x126c26189a30c81 0x2eb61d987109757 0x5743668a3b0a5d 0x2e1a5d7c3ab0a82)))))))) (q (q (q (q (q (q (q (w 0x1dcc3664bb18d0a 0xe9438b83e09767 0x23c44d18bab176b 0x139c3f14bab8986) (w 0x134c5d08486976f 0x150459b4ba18936 0x2e4626e8b909773 0x23c25ddca970c81)) (q (w 0x28a441f86cd076a 0x14cc35a85fb166e 0x1f525dec5551142 0x23c42978a8110a6) (w 0x240432582b902b6 0x155423788a1177a 0x1af435a853308ea 0x214e58481a70876))) (q (q (w 0x29a440689a10c81 0x24042fd8097090e 0x126c26484c710be 0x10ec31788530b0a) (w 0x1fe42c785de90a7 0x150438e8b369343 0x1af435a88a11502 0x23fc429813c8e3b)) (q (w 0x11a452048539066 0x2f0625a8585177f 0xf825e1c4dd15c9 0x2f0447a4b5996b2) (w 0x2282429c13d10a6 0x1c3c3f74b8b9716 0x73c2c44bc18406 0x227e44f83e08b13)))) (q (q (q (w 0xf8a38ec71d11e1 0x290447a4bc59086 0x1dea5e3c4370876 0x2f260098015001e) (w 0xbac5e5c4dd0ce9 0x129c5038486979b 0x2ddc5924a07812e 0x4f442989050aa6)) (q (w 0x2dde2df862490a7 0x19342fc82b916b1 0x1dea5acc5bf0c8e 0x23da5e7c12d025e) (w 0x15bc47b485390a6 0x2402429c85317a3 0x11d45218b8916ee 0x4f4471883311fa))) (q (q (w 0x4f4471858510a6 0x1d0c0cf413d90a6 0x2954365483390aa 0x238e0d58a7490a7) (w 0x12125c4c4e1163d 0x17e43634bd3880a 0x2f5e3cc83de97ab 0x12125ecca3b0a59)) (q (w 0x17ec21d86c714c6 0x18ac4e54a638c56 0x1b2c41f87e311ea 0x241429988f11502) (w 0x2d5447b4bdb8d62 0x17ec21d8b2a96ab 0x2d3c32d87129657 0x23b434a8b6517b6))))) (q (q (q (q (w 0x464315815b06b6 0x14cc3f1851311ea 0x1a7c1b386b11142 0x154428385010a9e) (w 0x240c47e840311ee 0x14045aa8901027a 0x141c5c388fd0806 0x295a389c8fd0806)) (q (w 0x1ac41d5815d17b2 0x2f6650e848a96ab 0x1b2c41b865b0a59 0x20fc3bf8a6d17b7) (w 0xeac35889cb169e 0x1ed42424bdd82ba 0x1b2a5efc62b0c7a 0xf3c4774be18cb6))) (q (q (w 0x2f961e186dc97c7 0x1fd25f3c1190a29 0x47c4764be98f4a 0x1c43bd4beb879e) (w 0x21543dd8ba097db 0x23bc1e788ec97df 0x2e84539884c97e3 0x2d125d0c4d310be)) (q (w 0x15045aa4bf388b6 0x2fd62fd863c96ab 0x23ba5fbc7130b0d 0x1ac45ee883317d6) (w 0x295a5eec15b0a82 0x197c32a88371592 0x20da564c5410d62 0x14b432b87d50e36)))) (q (q (q (w 0xf3c4778ac90f9a 0x56c5ee869511da 0x23c444083b50a82 0x2ca431581d11142) (w 0x2fdc0d3890109b2 0x23d409e89030d62 0x23f420187130b0a 0x17e45a647cd8d7a)) (q (w 0x7dc045864914aa 0x440b582b90e7a 0x68c1ea838103a6 0x50c09888f11376) (w 0x2d9c1b3811906b6 0x142c34886a30a26 0x2e1c2df86790a06 0x23d45fb81a7012e))) (q (q (w 0x23dc3e684d310be 0x23f420187130b0a 0x184c1958bc88f9b 0x8ec34f86d90dba) (w 0x24125a6c8fd0d1a 0x100c3898b4d0f9a 0x17ec38e47cd91fa 0x100c47a89011652)) (q (w 0x59c5f8471d91fa 0x1c745f78ba10d2a 0x240c3588bf7034e 0x23d421d862f027a) (w 0x2e9a38ec7130b0a 0x1a3436c86dd16ba 0x1c4c2c2871d120a 0x1f3447f88fd0806)))))) (q (q (q (q (q (w 0x2bf4321471d91ee 0x203447889a307c6 0x1ac40d389cb0f1e 0x23c2708bf28f9b) (w 0x14b429786cd0122 0x26b45148a550342 0x56c1f0878f0f22 0x22f44508a810a82)) (q (w 0x1f8a540c9050d62 0x54c0cf4b5d89ba 0x1e3c04589ad0326 0xf8c0fe83bb0016) (w 0xd9c1c083d50262 0x8ec34f811906b6 0x140c28284e90a2a 0x2a040e687e30822))) (q (q (w 0x174c47889011346 0x69c23d84c310be 0x1ebc2c28b4d1206 0x23b45d58be28117) (w 0x69c2fd87cd0d2a 0x130c24d89011206 0x22c54c88ff0b0a 0x1ebc09e8bf711ee)) (q (w 0x23f420187130e3a 0x2a065d486d88f9b 0x1f344828ba18d1a 0x23dc5fb813d0116) (w 0x100c389871d0f5e 0x1374289408b91fa 0x1c7633c869e8e27 0x5745ed47cd86ce)))) (q (q (q (w 0x1c5c3214ba78a82 0x2f440454ba987c6 0x56c2a0852c8117 0x2f4619886de9757) (w 0x6540c880f90229 0x2f7623485ee97b7 0x18262ef82750c11 0x13925e4c8fd1791)) (q (w 0x10ec58e47c18f82 0x842034b1d8c5e 0x18ac24389a517d7 0x128c4254bef8946) (w 0xf7c478484b8c56 0x8438787ac97e3 0x121c5f784e100b2 0x1ac4294852f134a))) (q (q (w 0x156c2014bef8946 0x2fde36f8bf38ab2 0x22825fcc1bb11e1 0x23f40ad8b5317ee) (w 0x2fee5fc857c96a7 0x14a25fec855142e 0x165426e85ef086e 0x139c5ca4bff8fa6)) (q (w 0xb745e44c018d12 0x30160e383de9807 0x1442603c5fb0d8d 0x302e2028c0989ba) (w 0x13ba606c9a50a52 0x303e28a85110202 0x16c2302c8050c09 0x1c3a608c40f0b82))))) (q (q (q (q (w 0x103c2d84c138142 0x305e1fb8b96982b 0x139260cc5951821 0x10ac3234c1b81e2) (w 0x10bc3244c1d885a 0x30644e64c1f8c96 0x13943e287ec9843 0x14a42ef80f10406)) (q (w 0x20fc51487f91682 0x8642dc47c58d8e 0x112c276877b082e 0x30642f78b970fa6) (w 0xf8c4784c238b2a 0x306c2944c258572 0x2fac2424c1b9682 0x30943254beb890e))) (q (q (w 0x28745f5849b0aee 0x306c3ea87d10f32 0x1d241fa87ab0f86 0x23cc47d87c50bfe) (w 0x305c5ff45778876 0x30846114c178b2a 0x840788bc09837 0x14bc29485df00b2)) (q (w 0xfc45f54bc1890e 0x1c1c3e187ab09ca 0x16401080f10012 0x1214243852f0a52) (w 0x15e43ed8a691452 0x308e2ca85ee9843 0x23fa613c4e70ce1 0x1a246134c299832)))) (q (q (q (w 0x30ae0958514984f 0x1212345c68b0ce5 0x1c3a22ec45d08b2 0x1224242805d003a) (w 0x30be1e28bc8985b 0x1224242805d0889 0x22fc0948b4a9863 0x2d2e38887f6917f)) (q (w 0x189a619c40f0a21 0x17dc4e6828307ee 0x16ca61ac5951846 0x2e5a61bc5b9085a) (w 0x30e62ca8c2308d2 0x67a61dc4170a29 0x1e3c1f14c3d944a 0x4a4093877a987f))) (q (q (w 0x310e1d28a7c9883 0x161426684c70115 0xfe42158c0e988b 0xfe42078c0e988f) (w 0x30a63178c289893 0x312e1fb85c116e1 0x2822626c1190e25 0x47458f4c4f8b82)) (q (w 0x14bc0cf84df09c2 0x744440815b0a5a 0x1ac40d388bd11f6 0x314e35a88f698a3) (w 0x20a262acc4d0a59 0xae45574c578e22 0xd9c33c869c955f 0x1e6452a83df0d96))))))) (q (q (q (q (q (q (w 0x126c2be87e50fba 0x1d7c1284b5996b2 0x16fc5ac475f8e56 0x316638c885496b3) (w 0x86a5f4cbe90b79 0xe62d985b10072 0xf8a62dc40f0a29 0xd6401c4c5d86ce)) (q (w 0xd662d98b7f0d46 0x191c1198c0309ad 0x18342f74c038c92 0x31862e5840298bf) (w 0x3052631c5c50b61 0x4bc61d4c158b8a 0x31763cc8c5c98cb 0x2e1c633c50715f1))) (q (q (w 0x172c57c4c698b7e 0x18343234c6b87f2 0x31be2e28af898db 0xe9452b87cd07bd) (w 0x1f361e788f111de 0xa1452bc2331791 0x1b7c324868f0d46 0x31c630588130b7e)) (q (w 0x1b7a639c32b1791 0x31d63098aa19542 0x30961b38c25183d 0x16f263bc3a507bd) (w 0x89c5f44c798fea 0x31ee1d283e097d3 0x86a63ecb0b07bd 0x16d401a822f06ba)))) (q (q (q (w 0xdd434e4c7f8a2a 0xf0436f4c818d1e 0xef436e4c838c26 0x10bc57c4c858d1e) (w 0x18ec3664c8787f2 0x214440f86609913 0x323604b89ba9917 0x2f22647c5bb0b61)) (q (w 0x1a44601837f0c1e 0x2e1c6358af90d46 0x23f431589010b7e 0x16fc57c4c9188f6) (w 0x18ac648890107fa 0x2d6c3264c9191fa 0x2f244238233142e 0x300c2fc860f0d8e))) (q (q (w 0x1a8c33c869107fa 0x16fc5c381b515f2 0x324448088811892 0x23e423d88fd0c56) (w 0x2f546014b5b920a 0x1a8c33c869107fa 0x23f42df8b8715f2 0x128c5fd4bd5920a)) (q (w 0x11ec6248bd51202 0x2d6c4e5883f0fb6 0x1ac447c89050a72 0x1f325adc8f71206) (w 0x1f943ee879914aa 0x2d6448084a30afa 0xf3c47788f1074a 0x2d6c34a88ed17f2))))) (q (q (q (q (w 0x241429c89030d62 0x67a3e6c8f911ee 0xb9c31e4b5b98aa 0x29543ef8a970d8e) (w 0xdd434f42e78fba 0x3156198869297ab 0x2d6a648cb7f1791 0x1f943ed89df1452)) (q (w 0xf1c36f4b5b8afa 0x309264ac6131927 0x23c40e4857d1432 0x11bc60184d110be) (w 0x14cc351868f0936 0x31c42df8b870c8e 0x309647c847b0c16 0x30be36e823b185d))) (q (q (w 0x100c3c7861118f9 0x1a540e3840f1396 0x23c447688810b6e 0xd9c1bc837f045e) (w 0x1a3c5e485c70d46 0x2d344508c95185e 0x1ac447e85330a76 0x31c6346869a985f)) (q (w 0x1ac45fe4c7d8b76 0x23dc3158c2f17fb 0x309448084a31206 0x2d6a64bc8f90f9a) (w 0xf3c4778bf902ce 0x2d6e1bc86a291df 0x23bc4764bf98b8e 0x128c6178c970d2a)))) (q (q (q (w 0x1ac461289010c56 0x1f3447c890311ee 0x192411986a28f9b 0x53a477c60b0b9a) (w 0xff40454c258092 0x18ac53b4c2f87f2 0x2ed65da8642992f 0x32665ce85a90bdd)) (q (w 0x303c216808b16f2 0x1f3461788fd15f2 0x22c3088c989937 0x30bc6078c9b085a) (w 0x2c145044c998f9a 0x69c1ce8bf0993b 0x290c3088b090dbe 0x2fc61b388fd0116))) (q (q (w 0x1ee25a1cb4311e1 0x2284628885f094e 0x162c2998557034e 0x2fc420c8c470b0a) (w 0x21543c787431726 0x240c47b86b11396 0x3274480862b0d46 0x1f346178c9b1932)) (q (w 0x184455047b991fa 0x22c5218bc915e6 0x23b46248bf906b6 0x1a8c34787b90d2a) (w 0x30bc64d8c990d36 0x1ee648188fd0f9a 0x128c2fd865916f5 0x10ec3178901174a)))))) (q (q (q (q (q (w 0x23dc3588539163a 0x16ec2df88ff1206 0x194c3fc8b2e8cb3 0x17ec31e8b7b101a) (w 0x19642df89010946 0x18bc48186b10b76 0x23dc29c88ff0876 0x17ec60189008ca7)) (q (w 0x19e434886c70bf2 0x1a6c35183f907fa 0x23f44e5883f15f2 0x18bc48186b108f6) (w 0x194c47b853911fe 0x19663dc88f9120a 0x1934423849b0e31 0x17e430f82890d8e))) (q (q (w 0x17ec173857c8e33 0x1c6460189010946 0x2f2444088f1038e 0x19e43488bf906f6) (w 0x1a8c47683f907fa 0x196434a8af90d36 0x240c358847b11fa 0x23dc29c88ff0c5e)) (q (w 0x1ee447c89050ca6 0xf141e38bc88ca7 0x14ec45086df0cb3 0x10745f747198a66) (w 0x18f42fc87191096 0x171c48084a3134a 0x10ec45e88f30b7e 0x20342dd865311f2)))) (q (q (q (w 0x21545c987bb1396 0x1ac43dc88ff0c5e 0x188a3e6c90311ee 0xff43bd819300fa) (w 0x303c632850509d2 0x197429881530a22 0x203451487f90bbe 0x17e43b7863d080a)) (q (w 0x23fc21d862f0d62 0x128c481869511da 0x228432c86df1202 0x16fc2dd85330a76) (w 0x28a45f7465d8b8e 0x2db4406841d14d2 0x10ec317876f0c7a 0x1f7c5fd476f8946))) (q (q (w 0x13c46074aa1943a 0x10745f587ab0e92 0x303453687dd0af2 0x17f455089a5080a) (w 0x2404251865d0ede 0x23ec2dd87cd0b7e 0x240c35888bd11e6 0x1ee447f843b0c5e)) (q (w 0x17f632988f911ee 0x2fa232ec6191921 0x2694320863d083e 0x17e432e89010946) (w 0x2f4a32ec8f311f6 0x1dbe32385b10936 0x101438c822f0b69 0x19743b78901134a))))) (q (q (q (q (w 0x14dc34d86a30d1e 0x215440687bb0a6a 0x164c48186b11396 0x1ee447f843b0c5e) (w 0x17f432988f911ee 0x1f3630e86de8e33 0x19645e48c490806 0x23b4346868f17f2)) (q (w 0x228438c86950d36 0x240c47e85330a76 0x17f432988f911ee 0x30343b789008e33) (w 0x312420184550cba 0x20343dd8b9309be 0x23f44e58855163a 0x18bc2c989030d62))) (q (q (w 0x23dc3dc88ff0876 0x1a3c346871911f2 0x197632985fd0d36 0x191c3b7849b1541) (w 0x1a3c5fc8bc90c3a 0x23f434d868d0806 0x2bce5148c0c8edf 0x128c2be8aa10fb6)) (q (w 0x23c40e3876f1202 0x23b4624837b1102 0x1ac4351865d0d2a 0x10ec31785931206) (w 0x23e447b87b911fe 0x17f638c85fd0ca6 0x194e29985411715 0x1614202849b17bd)))) (q (q (q (w 0x24042fd8bbd181e 0x2be404585bb0b7e 0x23fc21d88fd18de 0x17f461788f70f72) (w 0x268c321465d920a 0x10142428a69101a 0x1614607849b0992 0x1714480808b1486)) (q (w 0x18bc47e85bb0b7e 0x23dc3dc88ff0876 0x1c6632e85fd185e 0x12144d189b90f79) (w 0x69c24d84c91202 0x10145848585188a 0x31fc0458a4311e2 0x1c6435183671892))) (q (q (w 0x10ec317859311fa 0x17f447b87b911fe 0x137c5c445fd8cba 0x19761d28be289bf) (w 0x1b7238cc3a5161d 0x14cc29d88a10cb2 0x1ee61d0870a8edf 0x15f24dccb0518d9)) (q (w 0x1f742438643017a 0x11b42338a1d152e 0x10dc5cb87d114da 0x30d44e68bff0946) (w 0x16542df85c51202 0x14e437586ef08f6 0x192a05ec5bb120a 0x1a1c5ea4aa18936))))))))) (q (q (q (q (q (q (q (q (w 0x2f605e85fc96db 0x1974559cab30d95 0xdec4788881038e 0x2dfc01c465d86ce) (w 0x19e432e85951713 0x1976375869b0d46 0x19725c5c9cd182d 0x24142fe8539017a)) (q (w 0x2c9205ec8f911ee 0x19762e289cd1872 0x2f4341847b0d36 0x317434e40bd8bfa) (w 0x2f242bd86870fca 0xae416e82df038e 0x240442f864d11e2 0x308424d84a3094a))) (q (q (w 0x17f432888bd11e6 0x193a5d2c6eb0dde 0x2d625dec61b05ba 0xa3436e4bd3874a) (w 0x121c0cc852e97ab 0x15f44068a691452 0x128c2fd82e70c7a 0x1bbc53b85390876)) (q (w 0x2f7e2dd88ff0dd6 0x1f1451484f30a51 0xb9c3638579107e 0x1bac37784a30bf6) (w 0x2f225f1c5390876 0x2dc4323837f0c36 0x30845d2849b1102 0x17f432888bd11e6)))) (q (q (q (w 0x23fc21d86eb0dde 0x15da5d2c9050a72 0x146c28c87c50bf2 0x14e421d85fd0ca2) (w 0xf8c55785de8aef 0x1f943ed87990ff2 0x2dc45de885e8f8b 0x1f142be849b094a)) (q (w 0x2f24478858f0376 0x22041bd837f0072 0x1bac3778ba50aee 0xd9c34385390876) (w 0x19e45f189010d46 0x23fc4828bdf0d36 0x2bca2bbc5fd0ca2 0x17e436d47c594d2))) (q (q (w 0x1bac3e287da955f 0x22840e088f095e7 0x268447346598cb2 0x11d431e8403101a) (w 0x196436e86db0bf2 0x128c2e28af30afa 0x10ec37586ef11fa 0x1a0c34d85bb0476)) (q (w 0x1a6c47f8a770bfa 0x1dbc2fe85770d06 0x17f42bb86830476 0x16f205ec0bd11f2) (w 0x67a1f8c67f07e2 0x2f447b4577823e 0x26862518bf4817b 0x2bce34382fd0ce9))))) (q (q (q (q (w 0x15e4363849b15b1 0x14e435587db107e 0x30a45c588fe95b3 0x2b6451489cb0c5e) (w 0x24042df8b870cf2 0x2f42fe847b1096 0x212e47c85390d56 0x18f447f85f9182d)) (q (w 0x20345c984a31342 0x16fc4e588551202 0x17f423d85bb192e 0x23e429c86ab017a) (w 0x128420e848495b3 0x2d0427980f10f82 0x23fc21d8b1d0bfe 0x19e436385f9182e))) (q (q (w 0x20fc3dd8b930d36 0x23cc47d89cb10aa 0x2f42fe865108f6 0x212c47c85390d56) (w 0x306c5c4484b95b2 0x18bc48088ff0b2a 0x11ec56c884b0c56 0x295a425c9050bfa)) (q (w 0x295e323864d0c1e 0x2aba425c84b11ed 0x20342be863d0cb2 0x197447f46598fb6) (w 0x1a0c34d88f70d6a 0x11ec25186591396 0x16ec11d80bd11f2 0x17f4341869b192e)))) (q (q (q (w 0x1a0c34d8a771096 0x31ca05ec5fd1096 0x14cc59286dd051a 0x1a0c11d869f017a) (w 0x159205ec5fd1096 0x19662c2858b039e 0x2f42fe85c50279 0x212e2ca8c148cbb)) (q (w 0x29de05e85fd027a 0x29a451487f91781 0x10ec53186c7107e 0x23cc53b88ff0bf6) (w 0x18ac4828651117a 0x17f432e869b0cf2 0x30bc32c4a6391ee 0x17f405e813d07ee))) (q (q (w 0x298c253885f0936 0x298e2ca83588cb3 0x1962557c1a71685 0x312a32cc9051622) (w 0x1a6c351868714ae 0x19644808b050b96 0x17f409e8c2f11fa 0x133c5574659817a)) (q (w 0x2eea52bc5850b0e 0x295c26787951346 0x29dc47f85fb0b0a 0x194c32e86a306ce) (w 0x2f409e85330c56 0x196448288f70bfa 0x19642998c451202 0x171434d4653817a)))))) (q (q (q (q (q (w 0x194c32ec6830cb3 0x2f62fe80bd027a 0x2e9a2fec4471481 0x16fc54c46538756) (w 0x29de306840294af 0x2a8a557c4110b61 0x11342488499014e 0x2e1c1ae85b90b26)) (q (w 0x14542818bcf0d3e 0x23b43f18411181e 0x14a256cc9030d2a 0x2d0e520843716ba) (w 0xbc6208bcf0261 0x100c28a849709d2 0x23f43f18c490822 0x104c4eb851496bb))) (q (q (w 0x2d762268b5c93af 0x2d0a5a6c5591699 0x2e4c05e88f50d62 0x2d0e48186b110aa) (w 0x17f62fe8b5d1481 0x295e2c98a57155d 0x2f447a8b430bfa 0x2d0e05384988bfb)) (q (w 0x240a5aec5030805 0x2b642fe849b17fa 0x2e2605e88f511f2 0x2e2e05580a70ef5) (w 0x113429488bf16ad 0x2a8c5c58499086e 0x145428184e9170e 0x1f8c20884dd181e)))) (q (q (q (w 0x126c48186b111f2 0x2b642fe8b8914ae 0x1a022fec0bd11ea 0xc5e3308667062e) (w 0x23da330cba10805 0x2fb424b45fd8bfa 0x22fe2088a4113ae 0x19f633e82ef0cc5)) (q (w 0x104445f81010a29 0x4640d148bf8fc6 0x10246074a57811a 0x1bc24a4ad987f2) (w 0x2e862238c5e9713 0x157a087c10f020d 0xb3c3884ba587f2 0x27345ff4ba78592))) (q (q (w 0xc4417b4bbd9096 0x2ef65de88f69783 0x100a5e4c4370929 0x102c3bd87d309d6) (w 0x14a220ac8fd082a 0x13ae3548b2f1722 0x1c443fb882907e1 0x18f4320822704ee)) (q (w 0x13ac47b43f18642 0xfc424d8a41086e 0x28a432888bd11f6 0x1f7c54b87db0ff2) (w 0x295436386790d9a 0xfc635485fb0fba 0x13ae3d288270cfd 0x273420184471845))))) (q (q (q (q (w 0x165447e884b184e 0x14a2413c0bd11ea 0x125c5e38a571786 0x1f6c51487e513be) (w 0x11c45a948bd8822 0x295c5c589fb09b6 0x14a429684370932 0x28a43f289df117a)) (q (w 0x13b447b84110fb6 0x100a45ec7e309ba 0x217c25c84bf176e 0x12e647e81b9117e) (w 0x23e425c8c531179 0x23fc5888bbc90bf 0xfc63ed8a2907e2 0x240245ecb111209))) (q (q (w 0x2f447a890507e2 0x13742e287d287e3 0x23dc20a8529137e 0x30d421b8447089a) (w 0x1f6c51483f11532 0xfc605e88f5117a 0x22fc24d84b90af9 0x12e60468494882b)) (q (w 0x2f447a83f10829 0x1f4e62b867e87e3 0x22f619084fb09d5 0x1dec45fc44d0929) (w 0x4b4289477b9716 0x139c5a848fb89da 0x1b3445e86c6939b 0x17f41f888f8917b)))) (q (q (q (w 0x209e2fe882707e3 0x2f447a885f0829 0x23fc2fe83f111f2 0x11ac32343f1904e) (w 0x105625b85bf1482 0x2aba25bc4b7158d 0x16fc5c387e30cd2 0x2f447a83f10bfa)) (q (w 0x17f62df8a6287e3 0x2c4a413c2330c99 0x1024589485f8822 0x295e192830691ff) (w 0x15fa531c46915ed 0x2c4631e8ac78fc2 0x23da5a8c5bf155d 0xfc447c89050a72))) (q (q (w 0x145408087e296a7 0x8b42db4b918822 0x1dec5c58aa4977b 0x10445a68c0e8ef7) (w 0x23e447b853b1142 0x228605e88f507e2 0x86c5a6c35d0d3d 0x14542818231006a)) (q (w 0x1f8c2dc85b1181e 0x23d445085930822 0x1a8a450cb53017a 0x318a5e1c5c706fe) (w 0x8ec3b74bc78816 0x23dc4508b530d06 0x190a1f8c8f907e2 0x103424b476f8fc2))))))) (q (q (q (q (q (q (w 0x30bc0b9858a9143 0x73c47e80bd11ea 0x13b42884b5387e2 0x5cc2c24bcf8812) (w 0x23d41f88c2f17bf 0x29e25f1c8fd017a 0x22c5f4c40913ae 0x30bc0b98be30aaa)) (q (w 0x23f405e88f507e2 0x2efc2b2408b96a6 0x30bc0b985850116 0xfc405e88f511fa) (w 0x2d4e51783908117 0x16145dfcad91485 0x23d447e8c2f02e6 0x22e04583f1017a))) (q (q (w 0x4f45e7877b17d1 0x23f461781730116 0x23fc1f880bd11ea 0x5cc045813d07ee) (w 0x2f447a88fd185e 0x1a3c34f408b87e2 0xfc62838402817b 0x1dee47c870111e1)) (q (w 0x241404586fb11e1 0x24162e28a4291f3 0x23c25f1c11f1645 0x240604589010dfe) (w 0x172c32386d1170d 0x2fb62c28be99486 0x23e4045877b11fa 0x1a345c34bef9202)))) (q (q (q (w 0x23f45facb0517e3 0x1dec47c890117de 0x233c5dc408b8116 0x233e38d83908ef7) (w 0x295438ec71d0d95 0x57429648f98fba 0xd408081e291fb 0x2fbe20985149203)) (q (w 0x1c625fdc6b5122d 0x13f418d47198a72 0x5ec112827908c2 0x286c63d427982fa) (w 0x16542fb431b8a72 0x2ba63148ae89437 0x2ba256fc6a915bd 0x10ec4874bfd8e2e))) (q (q (w 0x27564ea82a697ff 0x300e0af81630e1d 0xebc1ef831d0d95 0xaec15e870a981b) (w 0x1ab45628c7a982f 0x1ae45c64c1b874a 0x5840b2870c971b 0x15542a884029843)) (q (w 0xf7a617c5851853 0x7c261ac39f06de 0x230a620c2bb057a 0x3c48a80150026) (w 0x31462c78c8e988b 0x1262629c2af0b6d 0xc9436e4c57815e 0x317610785b2864b))))) (q (q (q (q (w 0x114a550c5f91541 0x28ac2944c5f88ce 0x1ab46214c638af6 0x311648a8c449887) (w 0x31b61e1816b031d 0x3e60c880f90329 0x38411e8433167d 0xa1414486de967f)) (q (w 0xbf4343867298df 0x56c2b781a098e7 0x324615c82b698ff 0x325e20980ab092d) (w 0x1242633cc670d35 0xca41844c99897a 0x144448085149937 0x328623384d6993f))) (q (q (w 0xf8a562cac507c1 0x3fc0f34a4d949a 0x329619483069947 0x125a653c6770ce2) (w 0x9c455e4c5f98be 0xb445fe8c7a9953 0x29361b68a4c97fb 0x16c42dc82310435)) (q (w 0x32b60e3888c9957 0x6fe1d181bf07c1 0xb044be84c510d9 0x11d43134caf8586) (w 0x32ce20885b89963 0x32aa65ac40f0805 0x1f842c04cb78822 0x11d42af458195d2)))) (q (q (q (w 0x218a65cc6dd0db6 0x1d6c3854cbb858a 0x199640e8664997b 0xd3240ec76d0549) (w 0x168c5574cbf85e6 0xb0c5cf4cc18b42 0x330e2088514973f 0x1452662c4110b6d)) (q (w 0xcac1c04cc7885a 0x3152664c69f0476 0x27ec47f46d58daa 0xb0463d4c5587ee) (w 0x33362df85b29997 0x333e2c5855102e5 0x1b6a668c40b1485 0x168c41c86130782))) (q (q (w 0x8ec34d8a010646 0x19cc33881050d3e 0x11ac2fb4cd38d06 0x2544344cd58be2) (w 0x129c3214cd78146 0x1bf42518b1099b3 0x336e0518a949623 0x22ba66ec2c31375)) (q (w 0x6e44324cdf876a 0x5644554ce19276 0x2c463158b1099c7 0x33964978159116d) (w 0x96c66a89cd0805 0x1a7c19188391402 0x41434d85a30476 0x3382673c6730ce2)))))) (q (q (q (q (q (w 0x69c07089f593ea 0x33a637f899a99c3 0x339e34d85c519cd 0x121a675c6f70c79) (w 0xb0c49b4ced8946 0x18f431f84a319df 0x2d1e37e8b4699e3 0xe9456acad50f45)) (q (w 0x28c49b4cf38d5a 0x4c00787d899eb 0x3c4634cf7931a 0x121a67cc92b0026) (w 0x5467c4cfb906a 0x33f628084ee99f3 0x232a67fc7b5090d 0x24fc0078013002a))) (q (q (w 0x28562388a149a03 0x24e2681c6490c9a 0x16542dc4d058876 0x34262ca85b29a0f) (w 0x342e12b86130be1 0x343625284b112c5 0x343e29c853b1175 0x2292688cb050c99)) (q (w 0x121a689c9270a76 0x182c3244d1594d2 0x346621d84849a2f 0x14a42028bd90fa1) (w 0x346e274840297b3 0x343c456854b12e9 0x161c58485649a1f 0x347e34186da9a3b)))) (q (q (q (w 0x2f2a311c4750c45 0xfe42b24bcb8cf2 0x343c54f4d2187ee 0x1b6c31186dc953f) (w 0x144c5b381308c47 0x132426784029a1f 0x10bc32284d49a47 0x290c2af464588e2)) (q (w 0x34962838bf308de 0x135a693c62d0c85 0x128c2be4d2987fa 0x34b602581489a57) (w 0x312a697c5c506b1 0x204a625c3f9160a 0x1b7a5e8c60b17a2 0x1922692c6db1a4a))) (q (q (w 0x34ce1428d318b7e 0x23f269ac5a90a21 0xef436d48fd8d72 0x2c142c24d378d1e) (w 0x8bc2c985b29a73 0x1a0c2e688ef0d46 0x1a3411d4d3b8476 0x34fe30586da9a7b)) (q (w 0x1a726a0c68f170d 0x1b8634786e10656 0x100a6a1c43b0a5d 0x27c438c4d4589a2) (w 0xd5467347198ae6 0x1641c843558b2a 0x1adc4e0877d054e 0x17826a3c2490c62))))) (q (q (q (q (w 0x171c2d94d498492 0x353635686f49a97 0x27c26a7ca0314c9 0x14cc36f4d518b0a) (w 0x35562e284029aa7 0x14526abc07502e9 0x28d449d4d5986c6 0xdb45e24a35961a)) (q (w 0xc2a586c1c70e02 0xc2e194866d020a 0x2f161fc83fd09b1 0x2be66338af90b0a) (w 0x1b226adc43b132d 0x126c2c2481b9036 0x13042698cd69abb 0x3fc1b08ca49abf))) (q (q (w 0x273c27385130ce2 0xfdc22989a6994b 0x358e2e68d029ac3 0x1eca2bbc1a90aed) (w 0x141064d658ec6 0x1fc43f987530e92 0x162cd82230b7a 0x24326b3c6110dbd)) (q (w 0x17d26b4c9190946 0x4440a84d6b88e2 0x35be051890c9adb 0x35b24f9c63113e5) (w 0x141c36a4d7186fa 0x2e2e0568b8a8dab 0x2e3263dc6fb18f5 0x1bdc5744b8d8ade)))) (q (q (q (w 0x2d1e3158b4695d3 0x2b5a41cc0151071 0x1bdc56f4d73897a 0x20ae2d0882a95bf) (w 0x2eaa59bc56d166d 0x1aac41b4bab8ade 0x21362b8884c906f 0x27b25dcc56d1771)) (q (w 0xfec63549ed8ade 0x33b63158cec98d7 0x34aa588c5691621 0x18ac66c4d2b8dfa) (w 0x352635b8d4899b3 0x1f02602c7011809 0x1ab45d747c187d2 0x13ae2cf84ea975f))) (q (q (w 0x2ff24d0c6fd1341 0x7dc6b14bfd8dfe 0x1ff62b687fc9ac7 0x2c725bdc6f716f5) (w 0x15c45034b1d8d6a 0x2b263728ac8940f 0x2ed2559c6fb1565 0x159c18d4bb58dee)) (q (w 0x303637d8c0c8637 0x1602678c6fd19e1 0x1ac432945818dee 0xb9e37b82e68ca7) (w 0x2d605a800b016d 0x2eaa05bc5591801 0x15a46764bab8d56 0x33b62b48d2a9803)))))))) (q (q (q (q (q (q (q (w 0x2682695c6311a91 0x1bec60d49a18c5e 0x332e37d8cca9837 0x1ff25cfc6ff173d) (w 0x15b458e47fd8c5e 0x281e3158a06963b 0xc6a564c3ab1591 0x18b4678431b8e02)) (q (w 0x310e37d8c4299e3 0x2f4a679c6fb19e5 0x1c045ac4bd38e02 0x1adc1d18a7c96b3) (w 0x33e64958cf89a93 0x11425d7c43b175d 0x16945cb4d7588ce 0x168c2d286489aef))) (q (q (w 0x35ee2df86a29af3 0xa426bec5bf0d39 0x1dc1334d7f84ae 0x2fa6c0c5f10bde) (w 0x2d2c2de40938126 0x21b4253895a9697 0x17c466a86269b07 0x361e21d85309b0b)) (q (w 0x14a6c4c43b0bc9 0x173432640538866 0x362e2f486488867 0x3c009801503d1) (w 0x540f14d8d8b42 0x364628186929b1f 0x364e43b84a712c9 0xcd23c3c7470f0d)))) (q (q (q (w 0x1c3a19ac5050a06 0x1c3a6cac15702aa 0x2a5c6934d97823a 0x17d26cdc7df1b33) (w 0x1c145744cb19962 0x171c34e470595be 0xb9e1738cec8d3b 0x1a8a6cec5bb19b1)) (q (w 0x2f2c3654d9f885e 0x2e4c41f8bcb8a5a 0x368635588551396 0x198a6d1c2f3069d) (w 0x363240dc6a71036 0x1a7a6d2c37506f2 0x5443f4da78702 0x224c00788930026))) (q (q (w 0x5400781e49b53 0x4c00788d29b57 0x1a8a6d6c95f002a 0x5644564daf8b9a) (w 0x36ce0d089ed1b63 0xa4c6dac5bf0071 0x9240ac88b49b6f 0x1cf43bf838d071e)) (q (w 0x18c43c04db99b66 0x25a23c0c6b70492 0xe426ddc95b0876 0x59c6d84dbd8d6e) (w 0x36fe14980389b63 0x259257bcaf716cd 0x1abc4964dc18132 0x3c46d4dc38d66))))) (q (q (q (q (w 0x34626e2c013002a 0x56c4524d198c5e 0xa9c4f389ec9b8f 0x37164bc8dc49b93) (w 0x121a67bc01519ed 0x3722511c2a71446 0x20743d14dcb812a 0x3736262864c903b)) (q (w 0x272667680a31391 0x353254dc5711535 0x16c6544d4d8dee 0x15da6e7c2a9054a) (w 0xbf43454dd182b2 0x375616183e09ba7 0x375e1b681b307bd 0x7c2111c2230b79))) (q (q (w 0x37662cf8221063a 0x2c1be83750261 0x1a3c51a4ddb8022 0x377e051895a9bbb) (w 0x378631980a31519 0x63c0c580850ab9 0xb0404a89ba9bc7 0x169c2d1869a9bcb)) (q (w 0x2b744d189429bcf 0x18cc318896095bb 0x37ae11982e29bd3 0xb8a6f6c011060d) (w 0x37be06e80d9046a 0x14ba6f8c0ff0a25 0x3726f9c6b916a6 0x642147c28f0512)))) (q (q (q (w 0x2540d04df58a66 0x9246e54df782ce 0xebc5d64dcb8c62 0x37e65d38828975b) (w 0x31626fdc05b04a5 0x150c3d34c899912 0x37e433f4dfd8a8e 0x37ec154431d863a)) (q (w 0x85c5c04df9854a 0xa9c00f820c9703 0x10942bf4dfb854a 0x1bc437784ad0c7a) (w 0x37fe011820a8aff 0x151c2a184a30881 0x2b7c574857f0a72 0x1e5c52a8a97142e))) (q (q (w 0x17ec1f087910f2a 0x1c2c3a98dfa8883 0x2f260468bc89c03 0x181a701c16d03d1) (w 0x14e42be460788c6 0x381e11680389c0b 0x352a704c1630e05 0x382e2ca8d4b841e)) (q (w 0x1e8a302c72b0c09 0x59c5a048cf919e 0x383e261858a9c1b 0x162c2c385511a45) (w 0x384e414867e9c23 0x2c1270ac2d119b1 0x29b45e54e179762 0x12c47024bcb94aa)))))) (q (q (q (q (q (w 0x48c3814e058dee 0x59c29c8c3c9c33 0x345a70dc6f90ad6 0x17e46a94e1d8b86) (w 0x2a5c50b86410afa 0x2cda70fc7950f2e 0x13d43404e218f9e 0x1d4e3a9870a8d03)) (q (w 0x3442711c60b1a61 0x348c2c64e258b96 0x1acc5684e278d1a 0x38a634186dc95a3) (w 0x38ae1ef833d071d 0x38b63c7877d15a1 0x2132717c6d10d35 0x2e123a2c62b0e8a))) (q (q (w 0x38ce2fc8e318936 0x382271ac4750805 0x38de3858e0982be 0x2b5270cc1211c31) (w 0x162a56ac6310492 0x185c2014e3989a6 0x198c34086669c77 0x1c443cd88290b22)) (q (w 0x165466946818e16 0x334e5908ad68f37 0x38f604f809b0e19 0x190431f84230b79) (w 0x192a71fc27704fa 0x290c2c34e418c16 0x39164f382a69c87 0x1ab429c81671795)))) (q (q (q (w 0x391e3568167149e 0x1d2a724c43b1719 0x1f2c28e43f587ea 0xa242fa474b8e92) (w 0x11042f147cb84fe 0x1ab412485fb1a8e 0xb0c1f0878f0ff2 0x3182220c701074a)) (q (w 0x3186325864d0c36 0x31846a2c4cb1a89 0xe340778bc098c3 0xcac36d40ef8722) (w 0xbe43454bc1865e 0x134456b42f98b2a 0x3be07783de8d17 0x351e2e084d10c99))) (q (q (w 0x2fda725c1cb0321 0x1714351468b8d16 0x29dc3254bf786f6 0x18b41618c4294ef) (w 0x393e05189ec9c9b 0x161a5e4cbc90bc5 0x18bc4b24e5183a2 0x1aac4b74e53932a)) (q (w 0x1a9c4b94e558d52 0x396620285b69caf 0x5a22e1c5c31b99 0x19fa0b4c7090e6a) (w 0x117c36686cf0d4e 0x310438887a51052 0x117e15d836b06d2 0x1cf433fc6ab1795))))) (q (q (q (q (w 0xdac16683e28d9f 0x1c263c383b6859b 0x1cd629c86ab0d95 0x395a3c3c0951419) (w 0xed445548298d56 0x395e1b4870a9797 0x34ca429c67910a5 0x33d454a4d33851a)) (q (w 0x1e1a72dc08b150a 0x18cc66d47878582 0x3976314897099b7 0x397e317862912c5) (w 0x21d2730c5bf1231 0x343668688690946 0x20a44ba86b11339 0x39962e385b69cc7))) (q (q (w 0x2472733c09f1841 0x81472c4e698d52 0x39ae05181a29cb3 0x36aa736c2c314f9) (w 0xdf434f4dab8026 0x1ad44ca4e6f8d1e 0xef46e24e718d62 0x1c1c3974e738782)) (q (w 0x1ad44bd4e75824a 0x33de4c68cf69cef 0x39e616080991581 0x39ee319862d12c5) (w 0x2dd25ddcbbb0e81 0x1f846764b758586 0x1dbc6764e7d96ea 0x10ec5a0476f8946)))) (q (q (q (w 0x21e429c886a9cff 0x3a0e29c89389d03 0x3a1645b83b51335 0x3a1e45b815b12e1) (w 0x3a266768a1913c5 0x1e9a401c7031005 0x31fa2a2c5490a8a 0x1ae44194e8b93be)) (q (w 0xa641f04e8d82ce 0x26b43bf878f0722 0x2d8214cc6ed0e7a 0x1ab44ba4e8f85d6) (w 0xa741508c1a9d23 0xe940b3829913da 0x1d0c14b89ec8543 0xa8442a8c43119e))) (q (q (w 0xa8635c8167074a 0x1c2a60dc74318fd 0x14ba114c7030452 0x2d3c62c8a6d08ae) (w 0x1abc4b94e938a6e 0x642357ce7112de 0x2eb46fe4e718106 0x3a5e1ce82909d2b)) (q (w 0x63274cc167120d 0x1a3434f4e9b810a 0x39c61e38e709d3b 0x355e23c80f91aad) (w 0x3782748c6b91d21 0x1d926f0c3410686 0x36ba3b2c78f0696 0xddc6124daf86fe))))))) (q (q (q (q (q (q (w 0x496397812486ef 0x26b43bf878f1c55 0xf1c68f472f8e7a 0xb7c2e14c258c26) (w 0x5b40b588da8b87 0xa8637d82a09c57 0x2fca736c6ff1cd9 0x355c0c84e9f8b8a)) (q (w 0x1a541798b609aaf 0x14bc26f852c9d43 0xdf4343869e89bf 0x25d435a89969d47) (w 0x1ad44b84e559caa 0x1aac4b84ea59326 0x17ec4b14ea79336 0x28646764ea992c2))) (q (q (w 0x3ab608981509d57 0x4c0078015002d 0x3abe1bf869c802f 0x3ac61e383c519f1) (w 0x4c0078015100d 0x261c4a98a3c9d67 0xa2c0c64a3d91c2 0x1a1c6be428b8796)) (q (w 0x10146478b469afb 0x283e50788a6991f 0x229a75ac6b11271 0x9245af4eb7835e) (w 0x3ae630b8b8496bf 0x2cda75dc37b1af5 0x5b44654ebd8a76 0x3b0613f8daa9d7f)))) (q (q (q (w 0x1a543ec4ec3846e 0x31140078013002a 0x24c435b89949d8b 0x3a2c3ea4ec79b86) (w 0x10ec0ad8a069d17 0x3b2e6fb88689d93 0x289629d8a2518fd 0x24ca766c6ad1259)) (q (w 0x2582767c6b70d52 0x264a768c92313e6 0x24ca769c92f0492 0x3a2c5dc4ed593da) (w 0x3b5e05189229d17 0x3a8265dccbb125d 0x3a445164ea18d66 0x225c0e38942945b))) (q (q (w 0x1ac435c89309d23 0x6ec0da88869db3 0x249435989729db7 0x1ac444c4ed99db2) (w 0x3c46b4edd911a 0x3aca76fc0150026 0x1ad46a14eb39312 0x3b7e4b68ede9a87)) (q (w 0x31fa770c3750179 0x3b8e45d89670146 0x1b32772cea912cd 0x3b32773c9671d52) (w 0x20e45304ecd9d9e 0x3bae3058d809dd3 0x3b367678ecd132d 0x1e2767c4a313a5))))) (q (q (q (q (w 0x3b544ba4eed88d2 0x24cc0b389749dab 0x3bc60a981929ddf 0x254435816710c5) (w 0x21da779c1a3033e 0x256277ac965094a 0x25c2765c9231d96 0x265a77bc92f13da)) (q (w 0x2d0a77cc9330492 0x129468a4b43889a 0x140c6074d158fb6 0x17da77dc4110fc6) (w 0x3c6c74efd84ca 0x59c4ac4d8f8026 0x68c0cf80a31dae 0x3c060b389309dff))) (q (q (w 0x2492781cd131249 0x3c1e4528f0582b6 0x3c2659d8b331159 0xa9a785c5030fc5) (w 0x22cc00b49fd93fa 0x3c3656f8970802f 0x188430f8471051d 0x187e6e08876851f)) (q (w 0x2b72029c23d00a5 0x76c6ec423d8526 0x37061e18eb095bb 0x32fa625c3fb1895) (w 0x15b468c4cbf8d2a 0x376637f8e149a33 0x26e23fec6b50ff9 0x1a546d149b987fe)))) (q (q (q (w 0x278e37f89e29b47 0x2e62702c5671c09 0xfec6434b998a9e 0x2d2e2cd8b4a87f7) (w 0x2b522bfc6fd0afd 0x16743024ad58d6e 0x321e1fc8e248c0b 0x3842303c59d0c0d)) (q (w 0x18ac3b74e158396 0x2dd63198b748edf 0x39e2378c6f11bc1 0x6dc3c34de18c66) (w 0x37960db8de48f0f 0x3b225afc6b516bd 0x15ac61e4e258356 0x288e3198a228ad7))) (q (q (w 0x38fa2b4c5691391 0x77c55d49c983de 0x30f60ff8c609577 0x3a22630c62b1cf9) (w 0x15c466d4e3f8e02 0xa66373829899b7 0x1d12512c5671449 0x1ab45e947458ae2)) (q (w 0x1106318844097a7 0x391a26fc6b109bd 0x1bf470f45678ace 0x391e2ca86709c3f) (w 0x350a39ac6f90e69 0x1a245cc4d438ada 0x37de2b78df69733 0x2dd23b7c6fd0edd)))))) (q (q (q (q (q (w 0xb7461e4b758dfe 0x318637f8c60987b 0x137a512c1af1449 0x1be42b344df8ada) (w 0x117e37d845e8acf 0x14522b6c3f91a51 0x14ec42d4d298066 0xa0c6d54e7990d6)) (q (w 0x3a262fd897a9cfb 0x3ac644c86b31109 0x92476982c510e5 0x3c3e0ae88ba9d93) (w 0x3c4649285411149 0x22e404a81ab18fd 0x22ea789c87712e6 0x6a445b4f158352))) (q (q (w 0x10145f34f17912e 0xe3c5e688fc9e33 0xe3a5e6c77d1452 0x348a78dc3ab02b2) (w 0x30cc2014b039606 0x1d54000820c9867 0x60ef871f05ee 0x42cc859d1a55)) (q (w 0xaac13b8313043e 0x9244f98b5f1b7a 0x1d043bf87fb0ed2 0x60b386310e7a) (w 0x24ba040c08108f1 0x1adc4bd420d8d66 0x4727471f924e 0x7946c247558146)))) (q (q (q (w 0x392e03d8e4a9b0b 0x346278ec53915bd 0x1ad449c4f1f8946 0x229c0b58ebe9e43) (w 0x1ac44ac41af835e 0x2b1c6934ebf92ca 0x22fe05388be958f 0x39c40c783c50029)) (q (w 0x434024804b17e6 0x3c8e27386749ce3 0x3c9648f86b91271 0x24da75bc1bb1d6d) (w 0x361c49b4f278376 0x6ba6c3c9411272 0x6ec46541af8376 0x3c960dd8f249e53))) (q (q (w 0x3cae49786b912e1 0x3222796c04b01b1 0x20fc62183a50a72 0xc9c0c94c899396) (w 0x2e4c389852c864f 0x3cbe419811910aa 0x2aa241ac8351a31 0x78433348439086)) (q (w 0x1dc5c441df83be 0x2da621b8b6883c3 0x10d2192c3290649 0x1242194c5cf009a) (w 0xcac1e445cf896e 0x3cc624784509713 0x22fa799c1bb1a01 0x239c2ae4f35898a))))) (q (q (q (q (w 0x3ce60dd893e9e6f 0x3cee3bf83a50acd 0x15c62b7857112b1 0x25b279ec56f12e9) (w 0x15bc4b84f3f8ade 0x3c8e3448f229e83 0x16127a1c071092d 0x15bc4924f459486)) (q (w 0xc0c27686768adf 0x2b9c68d85129e8f 0x3d261fd84d89a37 0xb822b7c3cf0add) (w 0x16943234f4b84c2 0x2a1c1b24f4d8b46 0x327c0f48cb2950f 0x1c47a7c4111722))) (q (q (w 0x29042088f51892e 0x248a7a9c57118ca 0x16da7aac8ab1e36 0x35662e0840f1ab2) (w 0x3d4c4f884c10ae1 0x16dc2dd8bb49eaf 0xd8c4d181a715c6 0x14541e985870ade)) (q (w 0x1bcc2088f411e7a 0x15c42618f570936 0x1f8a2b7c9f11ea6 0x33f62b88b9119fa) (w 0x17e41ce889f15c5 0xf4c36c86dd1346 0x3d0451f8efb034e 0x126c37986e91982)))) (q (q (q (w 0x3d4c2b884c31eae 0x15be4f88cfd0ade 0x33044d1cbb702e5 0x15bc4f88f530ae2) (w 0xd40a181308adf 0x2e4465985150d3e 0x15c42b784111df6 0x2b6a79ec59319fb)) (q (w 0x17b45718ba91922 0x16ac098802f15d6 0x1a6c1b381430b76 0x2e4467e85150d3e) (w 0x1bcc37484111df6 0x15c47a081a70ade 0x1ebc24d84c31e7a 0x15c44f885850b0e))) (q (q (w 0x12d45cc81728adf 0x11247a746e98982 0x3542379ca4110be 0x3cfc2b889f11346) (w 0x11347a7456f8ade 0x86a42fc9d71482 0x10d454982af005a 0xb62e0864d0b6e)) (q (w 0x217c2b889d70de5 0x14043f146f38ae2 0x1bcc5ccc17315c7 0x27c42b785711e7e) (w 0x7a40fa8d848adf 0x10d411a804e8ae3 0xed456f42358c9a 0xd9c33c8ab28de7)))))))))) (q (q (q (q (q (q (w 0x24624f8c6a30d36 0x324648688611bb2 0x191c11b827f1e95 0x24ca13fc64b0be2) (w 0x2294496892f0de6 0x16cc1168d6299fb 0x1a8a6a8cdb50b7e 0x2dfc2df86910702)) (q (w 0x33247144d63970e 0x30a42c34d858d06 0x3cfe4c484029e7b 0x4527a0c71707b9) (w 0x9940f2411581fa 0x3d4e3058b969e97 0x6f644281bd1149 0x25d241ac8351a85))) (q (q (w 0x3d5e4cb89671a86 0x113a787cf0f12e9 0x18ac4c94f5988d2 0x3c344b74f5b9cbe) (w 0x29b47ab852d1e1b 0x2dda7aec56f14aa 0x8943a34f5f9e9a 0x3034137859f0f86)) (q (w 0x1b2c27a84e518f6 0xbc28a4f6187be 0x1bdc5d74f638066 0x250449b89470bf6) (w 0x15bc4a188a71272 0x3ce0798f609ecb 0x3d860db81ad10b5 0x222c44685fb175d)))) (q (q (q (w 0x15bc0d48f17112a 0x18942e58c28975f 0x59c29646259e9a 0x312c6144f4d8ade) (w 0x47c1b68c8c9ecf 0x247c442886305a2 0x15bc0d381cd039e 0x2ccc3e78f4c991b)) (q (w 0x25c67d8d429ed3 0x21c40b3862f0876 0x134c4b6895f130a 0x33ee2b7849b160a) (w 0x18962a885330c4a 0x33fe2538cff15d1 0x256a797c1671e5d 0x6ec4a04f279e4e))) (q (q (w 0x6ec49c4f6b92f6 0x20d60b388349edb 0x256c49b81c910d1 0xbde07582f69edf) (w 0x89416483110686 0x31ec1ef8b33071e 0x21243cc89df0e36 0x32240b383a51dce)) (q (w 0x258c4ac89371cbe 0x28d44ad895d12c2 0x28ec56f4c898ade 0x25ec6dd83a5171a) (w 0x3dc649d897d12d2 0x30a27b9ca291a85 0x37ca7bacf65127e 0x3dde2b7843b02ce))))) (q (q (q (q (w 0x221a7bcc1ad1159 0x21ea0d4c8a70352 0x2ebe5d78f7b8366 0x178c6a1838915bd) (w 0x272c5668b93107e 0x17ec37b8d4d10aa 0x32b449c4d4d8ade 0x250c2518580995b)) (q (w 0x18043e945818e32 0x894470898709ea 0x31dc56f87350d9a 0x215a38cc3a5181a) (w 0x1c644a18adf0bf6 0x350c21d85290b02 0x1fe451487e50f32 0x15ec3ee8a550fb6))) (q (q (w 0xe9478645818ade 0x3c9c64447199272 0x39244b84c8992ce 0x10ec42b8d429c93) (w 0x2ee242bc7f91452 0x24b44528cfd1476 0x3a3c6d04cfd9266 0x239c2b24da18ade)) (q (w 0x159661c859508ea 0x1b3a747c2491eed 0x6b46dc8e4f05d6 0x59c74788b50146) (w 0x1b3e2b786fb074a 0x379c5d88cfb16ed 0x28c46d94cfb8a66 0x15bc6d880a3154e)))) (q (q (q (w 0x33ee2b28cfa954f 0x15bc6eb811f1361 0x35de2d08d769363 0x30a233fca4f0cfd) (w 0x15543128d771832 0x34542be462599f6 0x293e2b784a50132 0x329a67dc687170d)) (q (w 0x144428985a9024e 0x24dc31789409a2b 0x25bc31789589aef 0x3a3e3e78d429b73) (w 0x3c362378bb10ab9 0x3df63128f779ebe 0x3cda7bfcf6d12d1 0x3cde61c859508ea))) (q (q (w 0x1e3c3c8877d0cfd 0x1e3c4d68e4e8cff 0x1c761b3871c9f03 0x3e0e16f82dd1dbd) (w 0x3df241ec46f1079 0x3d32312c6251e6e 0x2dda5a9c16716a6 0x1f2c41e4f0d9e1a)) (q (w 0x140468a483d88d2 0x2d6e2e68b5a9a2b 0x3df649b83a51dcd 0x36846a183a51281) (w 0x3e162b78b4f14da 0x30ca6a6c43b1a99 0x15bc5954a8b9516 0x36847c287849657)))))) (q (q (q (w 0x397c7ad89608f0b 0x29a42028d189867 0x2b7c26e883f0a22 0x19fa6d0c4a31656) (w 0x89417b467f8ade 0x397e63b8c7b1666 0x15546f38d550d35 0x59c3c24d558aa2)) (q (w 0xe0c51685331866 0x169461447858c4a 0x30e442585651e6e 0x397a3c2c7851f0b) (w 0x36f41a1831504e6 0x2c9c0bd817d1eaa 0x277c39c871b1e12 0x3df44558849035a))) (q (q (w 0xe0c516895d12c2 0x9ce2b783a502ce 0x69c5d78d151a39 0x1a7c34d836718ee) (w 0xd0c48b43158706 0x28a47848ab31a86 0x212441f81a713be 0x19e428386cb1a3a)) (q (w 0x1b3c04583d3062a 0x3dd41d2867f04e6 0x14cc690856502ce 0x18941c18a2d0ca2) (w 0x139c56f0f0a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,710612040883680386502728474638),(2,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202245148),(19,127242025229758921382625287),(22,1085481872896082102),(24,7674777888649368625296),(28,1044959370579132584),(38,954875282531164297),(41,128103306305670),(64,71334740861516989502693515),(69,11677712430),(73,673463562802440916150167601159),(90,113261375783055),(91,1139544310682984601),(94,16980050101),(119,239481111657341522532806111181291490526930353097343008),(121,2329632686237818421137675905112393290081912146628438147104),(122,127242468005662085500534803),(124,8117414157133615882380),(135,64383048328715367900954771),(138,954879131560116373),(146,14462490561363849658374),(158,1094498417932353582),(180,1825580289944514897476308764278790),(184,12483526811),(185,1026944424327389391),(212,85772108038177),(215,842258351462817825),(222,6862891440529069260833),(223,96718788228419618215272465),(239,13651140118578511626275),(240,114363102224523),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(257,23757471843),(261,1324083581899038726),(262,1080966173405634672),(264,15168102569),(266,127558516924591),(269,819750800968704134),(273,197919140020263),(276,16616688727486171559200521059907477510),(282,596757224307841808043638653062),(285,1999017),(286,131951059410991),(295,10994520702001000833034),(296,10994736874783114616842),(297,10994736881380184383498),(307,837765199746654346),(308,1053937981860438154),(309,1053944578930204810),(313,41875611049898355783098963834740367419),(316,212523165492200682788326650029407069528578917757329434),(319,72846488553454369890590864),(325,5111711970866114490478215791067284),(327,76171182140358783877128334),(332,710611132639649561750326738970),(336,309520676601421449447009017888),(358,96718788228417418722279441),(370,131953275027600),(371,20771662167918654341382670979066093600),(379,282280554095039643588122443799),(380,1139544312159592629),(387,837769598330101906),(388,1089971177462849682),(389,134704335896755),(390,1089973376620322962),(395,7545972485668694524207276902482002),(397,309514329630138468605683433504),(398,2373324208112046637570628149190690),(402,139102986346675),(403,66497856869826268782346380),(404,596751179678757247349001887889),(410,7859263338288086687922),(426,134156727967929),(427,837771247530205330),(428,15571108014),(441,247605237042488134778759692312),(443,6752269527285920612497),(486,1103503417425625244),(504,1103507267864068296),(506,294664187425506681254354370614),(509,138554707157193),(515,179225227747334),(522,16174932173),(537,132505111232681),(544,170160958019083766963067033120116098588704),(545,12175328513094859710474),(546,12175328519691929477130),(558,100949364644907249755070534),(559,2329486767356351424437063343924869841002446768916767563810),(603,1085492868750647503),(604,114363102478351),(623,57491443542417847953778846112267059206),(625,1522266157712302098),(626,1522279351851835410),(629,35365286459720864111280180),(674,123314123386407213708361757),(688,138553499295900),(689,932353984919879819),(690,9298253517066514055324),(691,1032536902406527520764768780347),(692,34155733486838173420224534),(693,38689205310393581574504470),(694,1008923428546789520),(695,95),(696,9298240006262598221958),(699,10551960978765352484889),(703,911230258777000025374033780768),(704,179601014602282649459166055978932232002131440349700128),(708,1013430876397346961),(712,23757406307),(713,16242262243),(715,11806479192865622130736),(734,197919140020264),(737,132505044066449),(743,8892357580805170086086),(766,133606837936302),(770,277331515939561726010775109666),(771,307042076882487431396084695084),(772,495511276319016552322296805891541039661099),(783,8929151952371149299727),(784,1135039063399415980),(785,9335151511563211866284),(786,9298253520365048938555),(787,1135039063399170220),(802,1067481219825541326),(809,63145348290971402350547985950191345693),(812,1999049),(814,16980533449),(816,76473413581748347780825288),(818,126035018231867612016033842),(830,916113412504581402556717522997),(831,53340202273353870246518520194351456282),(832,4125806662055278611473432932578596793771950114),(837,76473450484243692306800785),(841,1135041812513849524),(843,213862998491190),(846,16376070313),(855,16242262139),(861,123315008947227889232461882),(874,134706416558269),(880,1139540463667871925),(884,76473524262212790373720271),(888,35968457975834282608156704),(889,114852565058373786924490781),(890,15643415502336132235358),(897,14351864145614343323654),(898,37783101309053563100954672),(899,14499438098204019736582),(900,2515266397298923014271456770277404),(901,14315123789751604543522),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,1228883),(906,3449143),(907,3023169),(908,114856808354456190638047291),(909,3547451),(910,114852675792889671047413817),(911,1053965470590263392),(912,3350793),(914,3481873),(915,3514641),(916,3547409),(917,14647165183078376472610),(918,3318037),(919,47688650799306461881351643828224000026),(920,3449113),(921,3547417),(922,14020088509750865256508),(923,3416349),(925,3023135),(929,3514655),(930,316949526648496148150208380945),(931,14794739135668052885538),(932,14499591248083033849922),(933,30226429389155004641198104),(934,215512265932854),(935,222109335699510),(936,16980533432),(937,10884029392041627942946),(938,282282671080404632232341659680),(940,3350823),(941,3186987),(942,3219755),(943,2150183021712667094620374800023562),(945,3350827),(946,794793474822879092290225365006),(948,3481903),(950,3547439),(951,34155991763780352463994912),(952,2892087),(953,3121439),(956,3547447),(957,2535566148037980298539400262008846),(958,3383611),(959,3416379),(960,32644945066126123295170586),(962,5111768925780065810444418235981883),(963,38689094508320955268513809),(965,3350845),(966,80273610948675),(972,3547457),(973,139104530292918),(974,2028448957264014187361744988487686),(975,224308358955062),(976,14647165200672710262850),(977,15938563407515485061214),(978,14942313105852063088706),(979,15052993570294320398402),(980,3187015),(983,132506252443855),(984,3219787),(986,3023183),(988,960671696029296940649682370594),(989,3514703),(992,34458075586179676921987090),(994,8376937257833459013729812621156426),(997,129206173704365),(998,1139531665762648237),(999,2842911),(1001,289712427268365146958739079202),(1004,1089951383434608754),(1008,3023201),(1009,1720527),(1011,3219811),(1012,3285347),(1013,3285357),(1020,3383659),(1021,3416427),(1022,32342381650910976496230442),(1025,13466420430076284846086),(1027,1080944184179867760),(1029,3394610777814538125334),(1033,1139544862318485724),(1034,37782510824073876493189162),(1037,2596457949944827000563971568140338),(1038,2596450522304369832744856712462374),(1039,3449203),(1043,1085495067505270953),(1044,16241369211),(1045,1090000867430719627),(1046,37783285790007848596078624),(1047,37783285790007848596013088),(1048,123709018448075),(1049,316949526648482645597663477782),(1050,32342160285472444838887483),(1051,11585118278274758623261),(1052,1026919683100868776),(1053,96718788228419618752167965),(1054,1085496717645291693),(1056,2596457951153826611659595391418460),(1057,21270122678717397669922432330294886417),(1061,16309379273),(1062,1288072926284955665),(1063,124524082349806706056069180),(1064,15495841549746455822430),(1065,126039556175950689111605308),(1066,15790989454925808648286),(1067,68623870008747381030381629489797374011),(1071,15772287183),(1087,684627416971264024),(1103,2596428236965737206653307278721056),(1104,936862535436583047),(1118,4237315833064344087779009381475393138711920706),(1119,1058460275534078091),(1121,819735405792378934),(1123,837749804301860922),(1125,80273610948672),(1127,2596450522304369832751454587535386),(1129,927821796849270862),(1131,80273610948698),(1133,1008886590141939808),(1134,7822338331537795268742),(1137,33248411874276951248289809),(1139,133605831188693),(1141,1134987379708313724),(1143,139104396075177),(1148,106694492559339629751009340),(1149,16308953235),(1150,104575551798932480008347677),(1151,1053956675907190985),(1152,116009685147786),(1154,1139538814132035805),(1231,13429788191944845393964),(1232,111225787599529900205940815),(1233,1094500068877803727),(1234,12322934001327489499206),(1235,113813011112078),(1236,1720391),(1237,11142328842871013457937),(1238,3383583),(1239,2629919),(1240,38688024574643932191997977),(1241,2842945),(1242,10589007594799740878880),(1243,783720353071489158),(1244,8892389116998885998797),(1245,316941062212147251711582584846),(1246,1008908577555570715),(1247,133606435258566),(1248,3383599),(1249,12987084341976047943712),(1250,1585320401054597185),(1251,316941969976585266137389023246),(1252,111234457636801837042999341),(1253,15237587132714522099806),(1254,16309305557),(1255,133605831123122),(1256,2596450522304369846280947382288416),(1257,2596450522304369846280947113787424),(1258,11843305117671976419342),(1259,13960339591),(1260,916112505662629218849355423799),(1261,1026937277300465809),(1262,584376615431939793531317059724),(1263,3547423),(1264,1950110317845626894),(1265,11806425149669892284448),(1266,1080949679992873053),(1267,2482463),(1268,8855139778499468304443),(1269,15704998011),(1270,1288079525166710798),(1271,10551974509357860085774),(1272,70122309773156655957508128),(1273,11142315338119512449038),(1274,15033565217),(1275,1094477525801844870),(1276,1013423728900579470),(1277,14027399318),(1278,272375220170643727613908172814),(1279,1288082823433101326),(1280,837771247731761298),(1281,139104596893867),(1282,2629947),(1283,4169319985712998858769),(1284,1139543212648366288),(1285,139104530088114),(1286,316941062212165266110092066830),(1287,851248503589388316),(1288,3121505),(1289,16376537289),(1290,1135037413930442924),(1291,3514721),(1292,2892097),(1293,133606435012778),(1294,3481935),(1295,132506252288160),(1296,123155503915032),(1297,232756908816962640674497576974),(1298,4722803382066648162318),(1299,3121473),(1300,3383643),(1301,2892123),(1302,16912957563),(1303,2842939),(1304,2580767),(1305,123157785616442),(1306,16913268865),(1307,15033442394),(1308,707150362641645626),(1309,3121499),(1310,594245071879327059109264850984),(1311,1139536065151492256),(1312,13960339658),(1313,1139536065151606984),(1314,13023977812529401692192),(1315,2596420795723167418198328718131214),(1316,3383607),(1317,2629943),(1318,2596440602763759090789631479980054),(1319,2596420805395902280315101662937105),(1320,16980418780),(1321,2547999),(1322,3416445),(1323,851282596369686674),(1324,14315123807345938333762),(1325,16980418748),(1326,131955220668480),(1327,16309330098),(1328,139104530219186),(1329,1026942225236975816),(1330,133606502391978),(1331,2596420795723314992150918394544142),(1332,3383631),(1333,21269879237803836422893505246585421841),(1334,3416411),(1335,13960339598),(1336,16980533480),(1337,2744607),(1338,33248411874276951449616401),(1339,72846451628433328498606256),(1340,7674777888649368436870),(1341,1134992872366907451),(1342,2596450522304369832754203433762848),(1343,8929061886975671803965),(1344,9335151511563212128460),(1345,113257147269167),(1346,113261375512640),(1347,64079857665644473118539925),(1348,123155772080155),(1349,133604891574476),(1350,272375220170643725414884884494),(1351,9334975834338937225364),(1352,14295416979),(1353,132505111175335),(1354,316949526648482645597663445006),(1355,3481969),(1356,131957100232815),(1357,33248374958270805893660686),(1358,1053965469784858720),(1359,138553498763357),(1360,132502963200081),(1361,1080987070167130256),(1362,114363101986951),(1363,386275075136860651513390039069),(1364,96718788228417968880746513),(1365,6494024117452704669832),(1366,97020798561116511823216690),(1367,15571108047),(1368,833263249520951440),(1369,309521886338902306919098548256),(1370,3121515),(1371,3121463),(1372,2596450506284257890822060482232346),(1373,2028404386284037923462673126735878),(1374,2028404384168011861222355525255174),(1375,2170465435547780508135207559380998),(1376,2596420795723314992150918662979598),(1377,936862532081139847),(1378,2596450506284257890817661898850330),(1379,21269940102364714696087817548676325408),(1380,37783322706010695080042525),(1381,129207784136843),(1382,3481963),(1383,139104060407989),(1384,11585073225236054728730),(1385,139102986403949),(1386,316948317316762585062955171887),(1387,132506990543049),(1388,16242041033),(1389,1080959577744744497),(1390,1819518574713471015),(1391,14020088508102268911676),(1392,114363102470286),(1393,14832804047),(1394,14094557334),(1395,13893181590),(1396,13577366650333239574576),(1397,13893189774),(1398,702630265642000443),(1399,1900661),(1400,1080963428250878096),(1401,133604757168309),(1402,837728358858350635),(1403,1026942224767189127),(1404,623994928667400459467789811856),(1405,1507433),(1406,860217),(1407,128452869835063674763034666),(1408,1085491219147604166),(1409,8412728722437417648273),(1410,1085492869623087313),(1411,138554707345620),(1412,15101173920),(1413,139104060407869),(1414,2474746158743814272593145599754265),(1415,240188780772721979183956623392),(1416,34156139369260888915304480),(1417,1053956675907190982),(1418,16376209577),(1419,8154384215269987958920),(1420,16376422610),(1421,2596450522304369832769048921391130),(1422,38689980141205272815878223),(1423,2028466290842674116885172300431366),(1424,14027399334),(1425,292182261094393750386712428558),(1426,139104530301148),(1427,11806479192865420607517),(1428,1080987619922919581),(1429,2596457948433337581060219975884860),(1430,9003002016999626956948),(1431,13356005721448725102666),(1432,16174940336),(1433,1288079525166710806),(1434,9297978704020017471542),(1435,12765628834750780792861),(1436,38689205292379183065022486),(1437,10551960980964577091606),(1438,134705342521527),(1439,70427603630808318149271692),(1440,12765709902292852490266),(1441,1058459725174284427),(1442,262466865186225991416331452422),(1443,13577312604388730871887),(1444,61057026490673648194666635),(1445,3874140543242431954978),(1446,134152700878999),(1447,15348267597156779409502),(1448,16175087823),(1449,36875632109028402480504874),(1450,2596457949340327102683570464317469),(1451,104879037654952797627088928),(1452,4888370236365690507225448692809760),(1453,16174735529),(1454,1103507267192979656),(1455,11585037213481465954351),(1456,2596450522304369832751454587600922),(1457,2596450522304369832750904227741722),(1458,2596450522304369832749255295909910),(1459,1720455),(1460,113812741693515),(1461,16309264597),(1462,16308953269),(1463,101252260268175301307859024),(1464,9298244509318241714380),(1465,15975411822828426936342),(1466,111225344855148633803726895),(1467,9298244509317973385424),(1468,15906644173),(1469,2535603292889062664220725840937040),(1470,1099010816136192220),(1471,1851561),(1472,124258706907271),(1473,133605830877365),(1474,16175169744),(1475,1999089),(1476,851282596570955932),(1477,932325396946477102),(1478,1558296054712582203),(1479,123709823754443),(1480,1695891),(1481,3514715),(1482,9003002017000365203609),(1483,1062978719843991756),(1484,1026944424931369167),(1485,129758144512075),(1486,15101173963),(1487,96718234826095207838384153),(1488,1085496717980852429),(1489,14295441555),(1490,1008927826257715356),(1491,123616834470152191827386402),(1492,2596428236965589632700717333872672),(1493,1558314196654506013),(1494,123617277192009961460531234),(1496,16309428437),(1497,86745150486849543809499196),(1498,2535581008154634621428875781341216),(1499,16309199055),(1500,12765709907790410670109),(1501,86745150432799751211188272),(1502,127556637827241),(1503,9335142497766283649231),(1504,139104060121269),(1505,1384601),(1506,1080981022584717456),(1507,15168299209),(1508,7342747322144660077729647742500879),(1509,7600761188634916823101),(1510,562187016536189401045711335112780646948890),(1511,133604555956371),(1512,1139543212648267957),(1513,596724881446507988909610721312),(1514,1139544862049927341),(1515,15975456864322930016288),(1516,33067021121496649636429308666470547470),(1517,544757697290793403921059741836),(1518,1062978719844114637),(1519,1026944424864284879),(1520,7707632599821125204926016757661747),(1521,292182261094393750386712453134),(1522,1139544860908806301),(1523,1622039),(1524,9335137994166656278736),(1525,827042477755639694477195034696),(1526,1139543212178546896),(1527,13892763783),(1528,16980517077),(1529,1139536064882999453),(1530,1139543212178546897),(1531,13490380953),(1532,1499305),(1533,1053942376617959478),(1534,309519165923712737481087778833),(1535,819713961355730998),(1536,12322934001327489499150),(1537,15089733922307694616582),(1538,11806353092076122865689),(1539,940873120095352198418110701660),(1540,1622099),(1541,680007),(1542,940931148534693687421135396896),(1543,16242081990),(1544,16175087817),(1545,123615579938415747535069194),(1546,1851593),(1547,117269494144196338226946082),(1548,133606837936329),(1549,1932094270068727822),(1550,132506990485703),(1551,132506990485680),(1552,14942272563556993163270),(1553,133606502392010),(1554,1139544312159510685),(1555,139104530219221),(1556,1026944424931295389),(1557,13289054361),(1558,556757449782777159774275282973507859963922),(1559,1026944424058880157),(1560,55501962291568291390370549320192196678),(1561,131957100494959),(1562,96718788228419618550841369),(1563,15168250022),(1564,1094504467595501774),(1565,1228935),(1566,132505379643537),(1567,15200693613226860347424),(1568,122105197422654854925770786),(1569,309520677191730770604596789280),(1570,819754099772031030),(1571,16242057417),(1572,1982665),(1573,1135039612953829577),(1574,679959),(1575,1139543212648169673),(1576,13288415331),(1577,127556637827247),(1578,128656753631382),(1579,932356186829086859),(1580,2596450522304369846280947382222880),(1581,1646742),(1582,127558516859049),(1583,8634008583232654786698),(1584,279807093454708262015361998880),(1585,21270122626719080242988137157841469472),(1586,1499271),(1587,1135040162575450333),(1588,1135040163179430109),(1589,138554707419337),(1590,76472675500278829288685715),(1591,139102986313901),(1592,16980443349),(1593,133605830910133),(1594,1139539913106604205),(1595,96718788498638895130804256),(1596,222108395831336),(1597,11806479192865622065184),(1598,16980287593),(1599,1288079523354746894),(1600,139103791669429),(1601,1139539913106481325),(1602,139102986395829),(1603,1085492869622997168),(1604,41875550224953372229436117826925084731),(1605,2596450522304591288283421685301330),(1606,4564002723181297100501243107164215),(1607,111229513841833338821271623),(1608,911196412064095052748571549750),(1609,1139540462862180509),(1610,1139539913106366621),(1611,114363102011527),(1612,1085481323207401670),(1613,1103514961828012178),(1614,76473450479742294387597524),(1615,13288923274),(1616,8265082710607321956496),(1617,98416425255046),(1618,133605831123130),(1619,8966135548799832473746),(1620,16616688737389691836617105506075492358),(1621,1017922379652120710),(1622,83569394008097),(1623,67707557569739948162424879),(1624,76171182131344440615600298),(1625,15168299174),(1626,125358554316999),(1627,1017927327454445702),(1628,9335151502765642449052),(1629,8855274904080005603375),(1630,11031603344631304355874),(1631,11437499272096421175334),(1632,1876175),(1633,1695894),(1634,15570952358),(1635,15638012054),(1636,134153103655064),(1637,96718677547955175890878481),(1638,16175087782),(1639,8412728729037641613469),(1640,9335079445721964470471),(1641,132506990485670),(1642,129207784546474),(1643,113259361722383),(1644,111225898279992691517685777),(1645,38690127764690308614586390),(1646,2596428232128447400108163017654286),(1647,8264843975289668640829),(1648,8265078190510791786529),(1649,927827290380263451),(1650,1080966175620202523),(1651,1099011915513610422),(1652,1135039056150757441),(1653,111225787599531549741875280),(1654,12987016787981905813536),(1655,927803650880184367),(1656,111228775972070390909116463),(1657,309520677191730770604596805674),(1658,113253993013263),(1659,1089970077414260850),(1660,837768498281513018),(1661,16309428405),(1662,41875550224941885589340250844732858426),(1663,20771479618803674029681954077615988750),(1664,98967590600768),(1665,9298244509318241452204),(1666,58829174300736),(1667,133606434980006),(1668,133606435258534),(1669,1139539913509036205),(1670,1080977169931051089),(1671,115460935975058),(1672,8892375604000980631728),(1673,8264979100320718872634),(1675,1139543212648366256),(1676,12322906976431257542726),(1677,1026934528185385107),(1678,1135030815383879836),(1679,139104530301116),(1680,138553297805468),(1681,1026944424327389329),(1682,9335115476167445512380),(1683,111225898279992691584794671),(1684,10067501191),(1685,13355929156955920621615),(1686,7416311777694326096017),(1687,15168250030),(1688,16175169712),(1689,16174784685),(1690,15638225106),(1691,139104060137653),(1692,1085492869623152852),(1693,16980517033),(1694,16980287657),(1695,1139544862318485692),(1696,16980517045),(1697,12765628834750780792858),(1698,1085492868750647441),(1699,132504641470609),(1700,21270041529271035740309942820357275677),(1701,15168037033),(1702,20771662180298961502433196991788474427),(1703,9335151513212613910701),(1704,9298244509317838848174),(1705,139104060145757),(1706,134155519893661),(1707,4787193422950786419182440184782988),(1708,16174882999),(1709,9298212923638247186507),(1710,15101296721),(1711,1085491219280551951),(1712,1053956125748215946),(1713,1085491769305907352),(1714,2711851),(1715,1139539913106628796),(1716,8855364996965891448886),(1717,1058460825156141226),(1718,6789217058629136621704),(1719,927841582420713487),(1720,815239504021627016),(1721,132506990534857),(1722,114912791191690),(1723,128656685785152),(1724,16175112368),(1725,1974456),(1726,133606837518517),(1727,71335294173751263511289996),(1728,8707921672960638042284),(1729,8265069165717538734161),(1730,1139544311152951448),(1731,856725236946538655242338697242),(1732,896305464738879200475201789994),(1733,8892389116999019921579),(1734,124806650757288),(1735,1026919682631073959),(1736,1135041812513841332),(1737,8929151952371149840465),(1738,15089733908563463725062),(1739,123615100178949695544115210),(1740,128453091209501157324357679),(1741,106692426456437832179646511),(1742,111229772163807112736407569),(1743,14027399352),(1744,2596457948433337603578768472531004),(1745,11437499272096421175318),(1746,124806986391724),(1747,1098978376717500568),(1748,810742502202212376),(1749,1026919682631098536),(1750,927840490828922958),(1751,16174620825),(1752,10469466139),(1753,10552240223384739512334),(1754,1085491767225467048),(1755,1085491767225417775),(1756,128656685785178),(1757,1008919573410086987),(1758,11585037196439035658266),(1759,1044959370579083311),(1760,1139514620849135674),(1761,128655343706227),(1762,1008905284121591904),(1763,837755298705260571),(1764,272374313882111892612714856462),(1765,32342123247851515010088977),(1766,1085495067438088337),(1767,27587070081730625902063692719007721929571882385414),(1768,10551960980966120595481),(1769,1139544311555645621),(1770,96718788444595699669393440),(1771,11806492703664571342873),(1772,13577312602188029632529),(1773,101716973510795),(1774,134705208270977),(1775,1008919572671488015),(1776,316936528740341710701602275345),(1777,5111721881337825933207185560600721),(1778,38689094508318756245258257),(1779,229),(1780,128656685785135),(1781,1080965627274182828),(1782,837769598330101899),(1783,594274089419844137426158207116),(1784,14094327955),(1785,232760536037143348928926007322),(1786,6936696433977169379421),(1787,10551947470166701637649),(1788,6126025545815589565057008316809254),(1789,747804643834638278270824824872),(1790,123315045737123898500644930),(1791,1324083581899038743),(1792,411079378153810380064225570703699037454370),(1793,8375664068916520566918),(1794,106390084321065885076029457),(1795,8560307163784455504039),(1796,14351864159359312551942),(1797,133606434791593),(1798,12765709902292852490299),(1799,123708950970513),(1800,1026944420837302417),(1801,1837532977048485940),(1802,1026944420635943057),(1803,1094507215904841937),(1804,14351864157160289263626),(1805,37782510941179011878092822),(1806,1139543212647907497),(1807,53340405245999084257310210646952247328),(1808,10588913034053053702173),(1809,139104396075184),(1810,4169446095851568209937),(1811,76473598022165837844316305),(1812,139104530170044),(1813,8264983604474263158880),(1814,11843327642267988451354),(1815,139104127615197),(1816,16175169617),(1817,16174129233),(1818,1067478470845169864),(1819,2028404386283927211470834052063238),(1820,132506251952273),(1821,9335137999114659856584),(1822,14942159963120948363279),(1823,279803768724178326555694850080),(1824,1139543212648169648),(1825,1139536065151434912),(1826,10588926520659726909454),(1827,134156727967954),(1828,104580938338282792509104187),(1829,66497856761726133561598091),(1830,309520677302411235046854090784),(1831,10551947481162623344672),(1832,123709823328401),(1833,1089999766509469807),(1834,16913350779),(1835,960671696029278924051612762146),(1836,15569838119),(1837,4178607220176043184367354752794646),(1838,131948845293658),(1840,128105319366710),(1841,16913416315),(1842,13288939686),(1843,122407096840666035289022479),(1844,1135007169910759478),(1845,10551960991960700026902),(1846,2474746159650988252650034264662048),(1847,16980025497),(1848,5132014178744612506526785484234889),(1849,9335061411529963667552),(1850,163424406938721689829441093638),(1851,1053965466362183771),(1852,702640713217318928),(1853,131955220668463),(1854,1067478468093370536),(1855,104576695564622343550132250),(1856,1134986277444886544),(1857,68725987057728),(1858,9298239962829606625341),(1859,131951865233435),(1860,8634085101539662078048),(1861,37782879876059934501347342),(1862,316948317427443066547642564630),(1863,10588913034053053702170),(1864,1080947480969617441),(1865,21270122678717397780733520405212692506),(1866,20771215915288153484462613428554760226),(1867,8707655931444491026493),(1868,837769592356388891),(1869,66498483964537087903039633),(1870,16980287672),(1871,1139538814132002973),(1872,316947410733078338533331492890),(1873,16308936857),(1874,131957099815024),(1875,138554572234864),(1876,8855491110951476633678),(1877,11843318655411913613344),(1878,7859141725703172726920),(1879,16375947417),(1880,1089973374606598168),(1881,1080962878159519856),(1882,8255332416),(1883,10469777441),(1884,139104395854029),(1885,16174735513),(1886,12765628837499559862301),(1887,133054732394574),(1888,1026919682966642856),(1889,1049464069583937707),(1890,73148424621736776397291639),(1891,133056611958907),(1892,594281947880267333963476230187),(1893,708163969013785036093372358688),(1894,138554170097787),(1895,21270122678718304954727089742430199840),(1896,747786513489713412628992614414),(1897,8855491099955487432747),(1898,10552672619530864033806),(1899,927843781712404495),(1900,16241868923),(1901,10201341985),(1902,133051108515864),(1903,98967590600794),(1904,16980041909),(1905,708177872398634426966338822176),(1906,9298240005716868702286),(1907,63143441561285572801942744025963020348),(1908,76473524235190090077667496),(1909,76473450479738993033724076),(1910,66800715464475091397607563),(1911,138550948364315),(1912,8117414155483744403483),(1913,86445058939811432486928406),(1914,8929151952371149709393),(1915,10552618576334530281486),(1916,9298212957725321977899),(1917,16443654351),(1918,1058470170803527819),(1919,86445796998725565218553878),(1920,1089973372056199195),(1921,1008908581582118970),(1922,102258473934875),(1923,102265050841115),(1924,10552240223384739512342),(1925,16443416783),(1926,76171292838837629207970013),(1927,1134992876326314011),(1928,837755300987248698),(1929,10552627567043258761263),(1930,1134992876326101017),(1931,1080949682677350433),(1932,581655),(1933,11585118295317188853789),(1934,114852565058373787260248124),(1935,100949475383920686996774982),(1936,8255266880),(1937,139104530112690),(1938,102262836568097),(1939,123159127375905),(1940,657601420891791393),(1941,131953878589552),(1942,62871558931738411075223692),(1943,2596450522304369832769048921202720),(1944,941364485930737802),(1945,810742502201761825),(1946,1085496716705276043),(1947,9298253517066715504846),(1948,15368724513),(1949,126039482375448200147902523),(1950,1026944423521681565),(1951,1080980472493310064),(1952,13614273622888107409456),(1953,936862535571259531),(1954,1139536065151500488),(1955,133605830877331),(1956,76171255940832136789590160),(1957,1058448728246075526),(1958,12765696388745191374907),(1959,13892665478),(1960,936862535571259526),(1961,9335137998015013961932),(1963,104581381609634144050708506),(1964,128657693196491),(1965,1080992567254704207),(1966,69291121041790808714095813588649738266),(1967,1135039612953796816),(1968,85771571175457),(1969,1171591),(1970,76171182126832591563128891),(1971,76171219020332838241935517),(1972,36875632109028402413174806),(1973,128657893703713),(1974,6510297121),(1975,1008919575892967457),(1976,594281949282499143029337325627),(1977,15237492540627860709402),(1979,9298253520365921501405),(1980,85767947296801),(1981,702645109115854876),(1983,15033122849),(1984,11843219566322291957792),(1985,1085466478122246234),(1986,1135040712532533454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563735,get4 s2563735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171420786690b61 0x15546aa8c291516 0x9cc367c551062b 0x10945a542739bce) (w 0xe44079838e8e73 0x1f943ee871b1eba 0x28441c18a2d19da 0x12843e040f399da)) (q (w 0x285c294857d175f 0x15bc3c787971452 0x303411287d29a2b 0x13ec68a8c7718f6) (w 0x17fc300843b0b02 0x2eba2ffc6cd0d96 0x14a42be84f3093a 0x20fc4238a29142e))) (q (q (w 0x15bc21d85810bfe 0x268411387388b03 0x1f6c4068ae90af2 0x24ec2fd88570946) (w 0x232449b89431282 0x15bc1d283a70752 0x1c6c075838e8753 0x1f5439e8b330b02)) (q (w 0x39240b38f3b0376 0x250c32888e1130e 0x19fc07945819b42 0x264c4a081670376) (w 0xe0c516865111be 0x26842028c5081e7 0x1fe454b8d190bbe 0x128c41f884514d2)))) (q (q (q (w 0x17fe21d8adf0bf6 0x3dc4644858101e5 0x14cc1398f370752 0x18941c18a2d0ca2) (w 0xd5a079c7850dde 0x2d403c427381fe 0x2b7c51d8d4286af 0x1bdc37d89428753)) (q (w 0x3ce31280f30b03 0x1cf42b3c77f0acd 0x11bc23b8b3e8cff 0x1a6c2d486708e73) (w 0x6d408f85688f0b 0x243c6e8888c8ad3 0x22c43583d303a2 0x69c63d82c305a2))) (q (q (w 0x1e1428847d38ade 0x1e644ef87d2908b 0x159468e87191092 0x24e44b88533115a) (w 0x25b43128b6b062a 0x3db4676431581e6 0x3cdc38c8847142e 0x2564299831512d2)) (q (w 0x3ce079862512e2 0x2dac1ef81a71a39 0x22c1e9891d067a 0x1c6c5a78ef9071e) (w 0x1f545368df30f32 0x29ec4cb8f570876 0x28b429985651e1e 0x259c31589750706))))) (q (q (q (q (w 0x1894079899b0dfe 0x3cc4c886cf0ade 0x6ec5ab8b8c862b 0x15bc3e247d38ade) (w 0x265c21d87d28f8b 0xc544c08f370946 0x1bfc4ba89670a66 0x1894079899b128e)) (q (w 0xc560d68f7a81e7 0x25c2312ce8912f9 0x2cba3e9c9590946 0x393c4b448478876) (w 0x133c0e8858a90af 0x7ec2d1803891bf 0x6b445745a38b42 0x19da51dceb71276))) (q (q (w 0x2cfe2898ca701fe 0x2d5e4ad862f12f5 0x5225d7c2db1a8d 0x307a628c10d024e) (w 0x309c2af4c1f8c16 0x322661c859508ea 0x3cba5d2c3f71749 0x3d3268ac56f0d72)) (q (w 0x2947944da18d72 0x28ec37f83de9be7 0x2f343c785bf12fa 0x24ec457815d0746) (w 0xe0c4f5868312d2 0x379c482415d8ade 0x1a0c5e6c69b115f 0x1ce41ab81f49c93)))) (q (q (q (w 0x7541c08c6507a6 0x36c42b5435788ee 0x3846868f69146e 0x145408c81450286) (w 0xdec5008a610b52 0xf241428a0306ae 0x32e423784770656 0x137427685010abe)) (q (w 0x27ac11d85bf108a 0x1d441b3815d1eb2 0x5c429986830d36 0x28ec1c180f31c92) (w 0x379c74f80f31c92 0x57607986830d36 0x250a1abc68306a9 0x3da239cc6fd0e02))) (q (q (w 0xd5c0ae4a018d72 0x33c2079c0f30ea2 0x250a0aec9e30e2e 0x3884771471793d2) (w 0x27a64b388bb132e 0x259a0d4c3150351 0x1bec49c43159796 0x2eac4554a0392ea)) (q (w 0x10ec5d588b49797 0x2eae2b785291796 0x2dda5e5cc7f1155 0x15846f38bb1160a) (w 0x248c67e891e96ef 0x1a6a710c3d119fb 0x19e443989931b3a 0x2a5c29486cb0876)))))) (q (q (q (q (q (w 0x1e443ca8a2914aa 0x15bc1da83e10f1e 0xc545d98bca9b3b 0x2ece2c089371d52) (w 0xf8442288530f21 0x214e6ce83b509ba 0x22dc42d843b19fd 0x21925e5c56f116a)) (q (w 0x214c4a089431c4a 0x8f466b8bb31796 0x214e4f485811866 0x243418a815b1361) (w 0x2ece49b88ab1116 0x2c9c44b836d1231 0x21125e5c3b51baa 0x2eac36584dd0cf2))) (q (q (w 0x1e3c3c88a2914aa 0x33725d5c3b51796 0x21ec051811f06da 0x15bc5d588a3116e) (w 0x250467a8e8a9757 0x16045d98bab114e 0x214c0e883cf13d2 0x14cc710813d19fa)) (q (w 0x2ddc72a8d2101e6 0x3752429c561034e 0x1bcc09e89e9944e 0x25c450183d1076a) (w 0x2494456893912de 0x3cc299885312ea 0x69c5bb85611a42 0x264c743877a827b)))) (q (q (q (w 0x1bdc36346f38ade 0x34723bdcea912c6 0x15942b08b6b027a 0x158621d8a4e827b) (w 0x343a2b2c4a514d5 0x4a461d48539be2 0x100c1e8892a9407 0x293e2a885551896)) (q (w 0x3c322b2c56f0ac9 0x3cc09e8a4f1256 0xf3c2d14a4f87a2 0x15442aa8c4b0806) (w 0x25042b088648b47 0x6822b0cde9126e 0x3dda535c56f1d1e 0x4f4079892b1ece))) (q (q (w 0x145426e8bd896d7 0x3dda5bbc56f0a26 0x293c09e8b6b0b46 0x1f4456688468b47) (w 0x2dae0b581e8949f 0x264a0d7c1af1c55 0x30546144bab8946 0x35545458de70cd2)) (q (w 0x2ba22aac5510aaa 0x285c4068ced07b6 0xf6e25187ff0ff2 0x2ba402f8f731019) (w 0x1fbc3b18ba7049e 0xf6c59785e30406 0x17ec25183b3075e 0x24bc493843b0bfe))))) (q (q (q (q (w 0x24b44948933123e 0xa4c61988c51246 0x211c55a8ade8bc7 0x17fe4c0897b12fa) (w 0x259c4b08ea90bc1 0x83c73247ef9866 0x19dc5b389f68fff 0x105c10b85b89517)) (q (w 0x14cc1e885e2956b 0x168c72a80f30ca2 0x1c122f1c13d0aaa 0x211c16184a307b6) (w 0x247c49789270116 0x15bc491892d1266 0x5ac134839a87b7 0x36345e18d0f0022))) (q (q (w 0x49c701818a8e0b 0x7dc1c081430282 0x19ac2ae84770e0a 0x16a442286a30a0e) (w 0x144c5b38511079e 0x178c2c783db15e6 0x3cc2d1813d0aaa 0x5b45b5466b8a66)) (q (w 0x122421d8baa8e0b 0x14525b5c56f0916 0x1a7c2d48d8d1bb6 0xe6c12c869b0476) (w 0x2782382c70503d2 0x3643ea89f519ae 0x14cc0a9817f0a5a 0x7f41c0417f8ade)))) (q (q (q (w 0xe6c134823b0d3e 0x3d8c094802b02fe 0x15bc045800b1876 0x5fe31289808057) (w 0x11dc38283cf0055 0x19bc334855d08de 0x19ac26e84ed0a02 0x178c2c783db1caa)) (q (w 0x3cc2d1813d0aaa 0x3c9c6ea402b8a66 0x23d477388490f32 0x189651a893712c6) (w 0x8f466b89bb0ac1 0x144c237811901c2 0xd9c6f582390aba 0x8ec35185070cd2))) (q (q (w 0x163c2ff8a351db6 0x2f0c2b7808b0a66 0x14cc72a86250b8e 0x36340c18189073a) (w 0xf6c01583bf0776 0x168c09e85550b1e 0xae2f1853301e6 0x128c57487c51019)) (q (w 0x249c045843b0586 0x24b4499891f125e 0x234a0c4c56f1246 0x1dea1edc16d02d6) (w 0x203c34f8a550cf2 0x16ec0ae8cf106ce 0x258c754893706b2 0x27a456f415d91ea))))))) (q (q (q (q (q (q (w 0x256c793815c8ac3 0x5762aa853312ce 0x101431f87b50915 0x28c1ac8cab0b76) (w 0x25f40bf843b0586 0x28d4619897b1276 0x1dba2ffc56f0116 0x6bc40388cb0586)) (q (w 0xe6a0d7c16d02d6 0x2a2c4fb84ed03ca 0x24641a083e28c4b 0x250a335c76f1286) (w 0x6ec7b589471342 0x203437a82a90cd6 0x29a450e87990eda 0xae40468b6b0f7a))) (q (q (w 0x4c12c829100f2 0x16ec20281af0c4a 0x17fc1ac8cab16fe 0x11dc23a8a351866) (w 0x15540c4815d18e6 0x15bc04583ff0a66 0x105c64f85b8835f 0x6241e781af0016)) (q (w 0x21fa0d7c5330aaa 0x311434c814b0ad2 0x37140098eb3002a 0x2dfc33b86730a1e) (w 0x22c1ac83951956 0xf3c2b783bf18e6 0x327c2e385b48ad3 0x15a40058417001e)))) (q (q (q (w 0x6bc0c383bf0306 0x62463983ff02ba 0x39aa0aec5330aaa 0x15bc48c8897023e) (w 0x239c0ae855c8307 0x3cc2aa85e30056 0x168c7ac8e55027a 0x23dc7b68c608057)) (q (w 0x17ec2aa896907a2 0x249449c896f12e2 0x14cc015895912ea 0xae2d1813d01e6) (w 0x251a09ec1b90ac9 0x38fa0aec58119d2 0x369a0c4c1c706da 0x14042838af30476))) (q (q (w 0xb0c76b82a6835f 0xae7c2802a8373 0x2e1c49743ff9c92 0x3af451487db19da) (w 0x249429988a50382 0x1556341891f124e 0x1a0c2aa865917e5 0xffc491892b0056)) (q (w 0x1e6c1ffc0f3125a 0xb444dd45558056 0x24422b2c56f012e 0x1ad444645698376) (w 0x2fec4874581912a 0x16d62b78b1a8b47 0x8ea2f1c3d10aa9 0x6246d445ff8d06))))) (q (q (q (q (w 0x39cc6228eb31b5a 0x17fc1e083bd1a02 0x157c36b846f170a 0x155429981af1972) (w 0x22c0158e490d06 0x3ba20c4c56f0bc6 0x32e41e081af9b1a 0x8ec1be88450a02)) (q (w 0x39240c48de70ea2 0x62601586830aaa 0x2fca2f1c16d0315 0x6241e18a5b0cba) (w 0x26ea0c4c02b0aaa 0x46437f82c31dae 0x172c66381bd125e 0x1d4434d836706f6))) (q (q (w 0x247c49586831486 0x22c0798c890ade 0xac0c483ff07a6 0x2db467c41bd8ade) (w 0x1a0c6128bf3162a 0x3cc1ff81bd1256 0x6241e7802b0312 0x162c2698f6081e7)) (q (w 0x18bc4cb4189834e 0x134c43b41bd92ce 0x15566248c2887ff 0x15bc241847d138d) (w 0x684240857c88fb 0x1f5451489df0fb6 0x11f62b7847d0a5e 0x68a0cfc56f033d)))) (q (q (q (w 0x15bc2bd41a38ade 0x6862b781a08903 0x14ba0d2c56f0349 0x15bc296452f8ade) (w 0x14ae2b7852a8a5b 0x15f2294c56f0a51 0x15bc2bc457b8ade 0x14c62b785308af3)) (q (w 0x1222243c56f090d 0x15bc24244898ade 0x122e2b7848a890b 0x2a522bec56f1419) (w 0x15bc54646258ade 0x19ae2b789ba8cb3 0x274234cc56f1645 0x15bc58747058ade))) (q (q (w 0x1f162b78b3a8ef7 0x272a407c56f16c9 0x15bc5aa48458ade 0x1e8e2b787a29093) (w 0x2d3a428c56f10a1 0x15bc42a487f8ade 0x1bd62b786f490ab 0x2faa465c56f1861)) (q (w 0x15bc61648f78ade 0x26ee2b78b629343 0x194a419c56f1065 0x15bc22e46538ade) (w 0x271e2b78bd288bb 0x22a4e5c56f16b1 0x15bc621408b8ade 0x274e2b789d293a3)))))) (q (q (q (q (q (w 0x23f24f0c56f19e5 0x15bc64548fd8ade 0x28362b78b0c93d3 0x316252dc56f1a91) (w 0x15bc2bb4a8b8ade 0x288e2b78a228aef 0x36ca420c56f1081 0x15bc5b04a8d8ade)) (q (w 0x2bce2b78dd0952b 0x393256ac56f15a9 0x15bc53e4b0d8ade 0x2c3e2b78e1e94fb) (w 0x396a40ec56f1039 0x15bc7494b158ade 0x233e2b788ce9637 0x37923c3c56f0f0d))) (q (q (w 0x15bc1504b238ade 0x2cee2b78be28543 0x3a825a7c56f1cd9 0x15bc4fe4b558ade) (w 0x2d662b78eca93fb 0x3bca5b0c56f1e11 0x15bc77f4b638ade 0x2b1e2b78ac696cb)) (q (w 0x361a421c56f1085 0x15bc7674bab8ade 0x2f2e2b78e8c9767 0x318a5e9c56f1cd5) (w 0x306c42a456f8ade 0x1a3c1198cf697b3 0x172c144869b0d46 0x3d144c68c8715ae)))) (q (q (q (w 0x31a42c24ad7931a 0x2b5e56b898d17c7 0x2fd25f5cbf11339 0x34c256bcad7131a) (w 0x1bec4a24bfb8c1e 0x2c1256bcad7133a 0x1bec49f45a18b42 0x379c69c49919322)) (q (w 0x259c37d89369837 0x30b60d88864984b 0x30c656b8bb11835 0x1a6c32386851c69) (w 0x172c20482349887 0x8d661481cf039a 0x8d469085bf1885 0x2b5c015858b13ae))) (q (q (w 0x2b5c70b89911862 0x1bec43c402b9322 0x1a6c2e58a42846b 0x23f256bc6831bce) (w 0x29b429648fd945e 0x2ccc6e34a2f8e7a 0x25c0d14c31833e 0x190413e8b4a9887)) (q (w 0x2540d14c4b8c86 0x318e0ad897298b3 0x321e57580a71e9d 0xb0c644c2b70115) (w 0x16fc4cc8ba90572 0x126c2c985ed0b76 0x16e42db81b306da 0xd44a28899092e))))) (q (q (q (q (w 0x1b945f78129005e 0x2672645c4110dde 0x1984405897f0a72 0xf4443b89310986) (w 0x331e4cc898d05a2 0x2ea466ec3670d3d 0x10dc37786e5198e 0x16ec65585150232)) (q (w 0x298c4b98593155e 0x266456c898d0fc6 0x2c4c24d8efb170e 0xff46458f4f089a) (w 0x2abe19b8411181e 0x69c0d6818d1171 0x3d3c0358075155e 0x2b644c68a631916))) (q (q (w 0x1f8c2088c0f0a0a 0x33745914aaf928a 0x251477d85150232 0x315c053890310ee) (w 0x2abc57584110dca 0x331e7b18f4e9917 0x2abe5578aeb1916 0xb0c4f187650cd5)) (q (w 0x22e2645c6ef0dca 0x1bc46454ce99c2a 0x25fa645c0a30586 0xed43654cf18b16) (w 0x1cba679c6eb0dca 0x2ae2397c6eb0dca 0x1cbc3e283490686 0x1b9445c8a7f02b2)))) (q (q (q (w 0x25ca55cc9310dd6 0xf444984cfd93da 0x259404b8cfd19ff 0x13e43a54d1d955e) (w 0x27142bd841d08b2 0x28743ed8489090e 0x25c68e8741135a 0x72c4bf88771dea)) (q (w 0x1b944aa898b039a 0x4cc55789650dde 0x2ae268ec1a7128a 0x35264a28d2187a2) (w 0xf8a68ec1a71a3a 0x34c415c866b0eca 0xd9c2c98ec50c1e 0x2e1c6bd8db5065e))) (q (q (w 0x240c0518c8b1332 0x1b944c68bc31a3a 0x2abc4b283370dde 0x12223b2c1a7128a) (w 0x29142bd4d1d9e32 0x35ec1978d90948b 0x31dc67f4d55970e 0x361e37287e50f32)) (q (w 0x15ec6cec53912e5 0x1b941b38d871b67 0x2664645808b0946 0x2abc4b289451aaa) (w 0x144c6c8869f0d7a 0xccc34f4d878d7a 0x1d946c3837d0296 0xf7c75589988667)))))))) (q (q (q (q (q (q (q (w 0x259437586e51396 0x1f42f14d87955e 0xed41d288b91262 0x3b146ce8d87073a) (w 0xd9c1be837f0282 0x1d944a28337131a 0xccc09481270fb2 0x178e1d28cfe8667)) (q (w 0x33b26c3c07b0319 0x178c37586e511f2 0x35ec4cc8c8b0116 0x25141998aaf12ca) (w 0xf4404543339b3a 0x30a46458ab90bc7 0x162c63483fb1332 0x1af4199897f0b0e))) (q (q (w 0x25145578965131a 0x311c52143338eca 0xfee4c685870b16 0x26746248bf31a91) (w 0x38c247cc98d0666 0x266451289950c16 0x56c64580a314d6 0x25cc45c88f91206)) (q (w 0x26342998c4917e6 0x251455789650dca 0xccc4ce83fb12fe 0x34cc36f47658eca) (w 0x1a3476284030c3a 0xcdc4c68b870d1e 0x3526626853091f3 0x3b141e383c11571)))) (q (q (q (w 0x263436f86d90662 0x1d944a28d9d866e 0x371e199899d1786 0x371c30e86130cc1) (w 0x39bc762876511f2 0xcdc199899d1786 0x184c6ce461d931a 0x251430e8c150b26)) (q (w 0x2f0c7378ec50eca 0x263419b8333133a 0x25fc67488768667 0xccc0dd81b7035a) (w 0x1552199c98d128a 0x26a4244461d931a 0x2e1c69c8a1d0a06 0x159462189990e82))) (q (q (w 0x73c24d8877012e 0x263430e85870b0a 0x2abc4b286ef0dca 0x22640d9836d023e) (w 0x22640d98d210666 0x2c8c1ff47658666 0x19ac2df82b90c9a 0x240c64580a31332)) (q (w 0x2abc4b286e50eca 0x22640d9836d023e 0x3a544ce43ff8666 0x27145c3868d0a36) (w 0x11c424d84030af6 0x351c698864d1bae 0xae415e878f0fb6 0x19ac43b89ad0b7e))))) (q (q (q (q (w 0x28c5918bd31332 0x25544c5898d1916 0x2abc4b286e511ca 0x22640d9836d023e) (w 0x1d961ff897f0666 0x32406280f91a1d 0xf4415b8ab90796 0xe0430785e9041e)) (q (w 0x1a3434885030b26 0x2e1c6bd85071ac6 0x34c432684710806 0x26342df8baf05b6) (w 0x22c19988990366 0x4e2062c3370eca 0x2e9c38780430212 0x146428d87a70e42))) (q (q (w 0x27fc4e2809d0142 0x1e5c4d68731142e 0xdb408f878f0f26 0x32616784a30366) (w 0x3e628c851b0f4d 0x28418f80e71579 0x1ccc4ff813b013a 0x2ce44e187e513be)) (q (w 0x33fa18fc11f0dca 0x23e65d38733873e 0xe043d2821d18f1 0xcbc23185190a36) (w 0x1a6c3208ced138a 0x16ec54b8a170d46 0xf8c5d487950f2e 0x128c0d986ef0dca)))) (q (q (q (w 0x3e447c8dd6843b 0x22c37288e50192 0xffc4bf821d0eca 0x2594199889906da) (w 0x262c4aa8337155e 0x23dc22d8b468193 0x1f6c3ef8a69152e 0x2dbc47b48f98946)) (q (w 0x23e4676845908c6 0x1b943d687f70b7a 0x375a3fbc4a30dde 0x1d9404586e50e66) (w 0x6cc16787f7174e 0x25fc4cc821d11ca 0xccc44c836d07fe 0x255419b8aaf12ca))) (q (q (w 0x39c09c47339316 0x274050870f0086 0x26b439889ff033e 0x1c84399878f0f26) (w 0x239428d80c90fee 0x87416781b3023e 0x22641b683ff12fe 0xcdc55789650666)) (q (w 0x10e4cc898b12aa 0xc7c3f287991bad 0xb2416780431386 0x3144cc84a3043a) (w 0x23944aa898b0176 0xdb455789650dca 0x25fc19988990366 0xe02021c33707fe)))))) (q (q (q (q (q (w 0x35ec3ff80bb865e 0x28742448405170e 0x159462189990e82 0x10c43b8ef5012e) (w 0xffc4bf87650116 0x1bbc372836d0366 0xcdc08f8aaf12ca 0x10e4a283331132)) (q (w 0x31621d82491445 0x3262d9835d0a25 0x29a41548e590911 0x70c1f1878f1382) (w 0x126c48188770c3e 0x2e1415c82d505ba 0x3242c9860f1a62 0x33dc3d7889912ca))) (q (q (w 0x25141b3832f06f6 0x2e1c5ad8d5518d2 0x1bbc372898d0d46 0x3262df80431236) (w 0x33dc58286191709 0x32045c38b5b0d1a 0x246c4c685bf0192 0x26bc63b40c98086)) (q (w 0x4ac0e9413993da 0x10446638515014e 0x74a10ec0431236 0x330c24b812b0986) (w 0x874021891b0822 0x263456c8c2e843b 0xd9c2dd8ba8863f 0x1f8c281869f0d36)))) (q (q (q (w 0xb4418f849b02e6 0x8740e7894510ee 0x1bbc372898d034e 0x162a10ec0c91332) (w 0x263410e85871732 0xc7e1e9808a843b 0xc641b943339baa 0xf841f1827d0442)) (q (w 0x1da43c7863f0552 0xb0c3a089ad152e 0x161c30e88b886e7 0x15f21ffc1a7035a) (w 0x187408c88b9076a 0x2c244ce8f491606 0x26341fd858b0b0e 0x8744b280a30dca))) (q (q (w 0xffc06489990586 0xec41b8871087f7 0x15962be866b0632 0x101454d806313f9) (w 0x46c28a8d950e1e 0x1b942b28119023a 0x3c4a2b2c0a30dde 0x74435185bb06e6)) (q (w 0x22e42b2889906f6 0x23944aa898b0c3a 0x28c48d86ef0dca 0x2664161821d12ca) (w 0xffc021879f0192 0x2a1c0a6437387f6 0x14540288bc50b5a 0x4ac1bd81d10d46))))) (q (q (q (q (w 0x22e42b2889917ee 0x259447289551316 0x3244cc82c3043a 0x246c5fc8c650f3e) (w 0x16141fd83ff0086 0x9c41f0456586e6 0x1e643b687111bf6 0x2ea440c836f06e2)) (q (w 0x18763ac82c31bb2 0x29a428a84051341 0x2c8c3c781190236 0x16ec351836707c6) (w 0x73c44c88770c3a 0x161424d8565039a 0x1e7c1ff83fb06e6 0x23944aa898b0586))) (q (q (w 0x266402186ef0dca 0xc7c10e89650192 0x3264a280431236 0x5640df89af0341) (w 0x1bbc3728a46837f 0xdce0538496843b 0x29a41fdcd1d0345 0x25921ffc6ef135a)) (q (w 0x159604680a314de 0x251230ec12d1521 0x20c0ea47218586 0x2bec32140db81b6) (w 0x1b940cf8741152e 0x118c32047338dde 0x12a43ed880d0af6 0x147434b87c88eb3)))) (q (q (q (w 0x2fba28ec0430266 0x330c4b24765825e 0x25ca3fbc0a30f93 0x25140dd81191666) (w 0x246a47bc0c912fe 0x24c402188f9879e 0x1fde4d687f711ee 0x7c413e8afb0c7d)) (q (w 0x1e941b3836f06e2 0x20343ac89e31baa 0x23944aa898b0f1e 0x25fc37289450dde) (w 0x12a46cc48f78192 0x1fc452c87950446 0x4d402f870307c6 0x684153811b023a))) (q (q (w 0x27043fb81a30552 0x147444c88f7135a 0x1bbc47289551316 0x25fc37289450376) (w 0x172c5ae42238192 0x15ea28ec6a30d3e 0x25cc29b852908ae 0x1e3c3cb8a29142e)) (q (w 0x115428e836707c6 0x25140dd86eb131a 0x1374064897f0dca 0x28c24447f78a26) (w 0x20630d808091ef 0x1a7c1b283cf0615 0x26643fb83f48617 0x262c4aa80430446))))))) (q (q (q (q (q (q (w 0x25942628b3086cb 0x33dc43b80a305ba 0xd9c1ba8b230cd6 0x246c37289450376) (w 0x464064897f0086 0x26645ad83651af6 0x88e021891b0446 0xd9624e85370af5)) (q (w 0x186e097812d0fb1 0x1fde02183d31235 0x26864ce83b51171 0xf8a4d4ca730911) (w 0x5640d049ff961e 0x2a1e08d870e948f 0x254548ce450345 0x3240dd897e955f))) (q (q (w 0x1f6c4e14ab9928a 0x8841524afb935a 0x1d3c6108732961f 0x25cc2c98cb306ba) (w 0x23944aa8aeb089a 0x246c30d8ab90232 0x259404f808d0086 0x240c4cc87210146)) (q (w 0x259424d84c50fee 0xd763fb89030146 0x25fc28d85190445 0x1cce3fb89030192) (w 0x1fdc481835d0ac9 0x2664390873286bb 0x125c24d84c51386 0x25fc37280a70822)))) (q (q (q (w 0x186c3fb89030192 0x10c48d812b1132 0xd740d189ad0fb6 0xfd22b2cab90232) (w 0x116428d83f58a32 0x1b9424389c30af6 0x10c3a7461b8dde 0x2d7629a89728e9f)) (q (w 0xfd4240874f0f4a 0x259430d84a1093a 0x1b944aa898b0aca 0x4ac44c80c912fe) (w 0x1d0450e80431236 0xd740d189ad0fb6 0x1e9a1aecab90232 0x270c24084af16ba))) (q (q (w 0x255409588990e66 0x3244bf80431236 0x196411083190e22 0x2abc13888e51646) (w 0x25143c386ef0582 0x26b43ed898b0dca 0xd7443b80950346 0x2ae408c87f71206)) (q (w 0x12ac11189c287eb 0x1f6c1fa83ef07e6 0xb0404a81a3135a 0x46455c835d10ee) (w 0x2514064897f0dca 0x8a2111c7f71206 0x88465442298036 0xa9c074805f0046))))) (q (q (q (q (w 0x1db40d181a10552 0x24c21aec31913be 0x330a1f7c3a1079e 0xae459843f38446) (w 0x1c3a255c49b07eb 0xa9c074802300be 0x27045e981a10552 0x35ea257c0a3135a)) (q (w 0x186e1f1856586ce 0x33da399c61919ed 0x186464085930422 0x1d3e5c285bf0c16) (w 0x355206dc0db01bd 0x144c021891b0e9e 0xd743de474f8446 0x1e3c47b83e307c2))) (q (q (w 0x262c28a83ff080a 0x1bbc37288e512aa 0x240c0518223128a 0x2eb44e543ff8fee) (w 0x262c4b985390f3e 0x25fc02186eb11ca 0x126c1ff82bd0192 0x1fdc48183f312ca)) (q (w 0x35145f5874f128a 0x126c1ff82c110ee 0x1fdc48183f312ca 0xfce4c6874f128a) (w 0x1d3e5c282891661 0x267a557c2dd17f5 0x2d2a55cc24918f6 0x2c3c7004b4b8456)))) (q (q (q (w 0x25fc25183fe961f 0xfcc4cc87210192 0x88c3e487f71206 0xf8c1ae83e08447) (w 0x1d0c0cf435d8f32 0x39c0cf43f39c12 0x88a073c11b0276 0x3244bf89450376)) (q (w 0x2fcc6a28f2c8193 0x6ec4a2413b8ab2 0x34606881948447 0x6941ffc9df0f45) (w 0x1f260d3858a8e43 0x161a3fbc16712e5 0x6dc43b4b5d8aae 0x6b46744b6f928a))) (q (q (w 0x2514111897f131a 0x295443f422396de 0x88c0d9889896df 0x18442fa4223928a) (w 0xf3c64d86dc9733 0x398c1e182650736 0x2fae0088ed902da 0x25ca5f7c2491375)) (q (w 0x17d411f89fd0a4e 0x10dc11185d5132a 0x200c4cf45d58bf2 0x18c13a85d901d2) (w 0x1da43a182a70342 0x336c37a8855004a 0x23944aa845b0baa 0x1aea012c2230192)))))) (q (q (q (q (q (w 0x6842ee85270716 0x277c42284af054e 0x190440c880d0eda 0x3244728955004a) (w 0x18ac24384890446 0xe2e1da8dd4804b 0x33da22dc4671e61 0x34941de83c11c3a)) (q (w 0x26643058e41183e 0x398c4c682b90586 0x22e22eaced90d5e 0x349429d85dd8786) (w 0x263424d84d10af6 0xb7469b8cf68d77 0x1aee35d8e4105be 0x171404180310b6d))) (q (q (w 0x1a34201855f0816 0x184c1e086db1906 0x11b4228898d0ae6 0x3b6412d85f500d6) (w 0xc63578e630c26 0x22420580c3092d 0x1b7c2ab8a430b16 0x11441e8803112fe)) (q (w 0x17d4148806b08da 0x263412d83c10c26 0xc673186af1db2 0x2d3a044c4471731) (w 0xb144d540c38c5a 0x81461b48038c5a 0x18b44a282c3054a 0x240c11f87e50eda)))) (q (q (q (w 0x182c6b949ab84c2 0x2fde0468ae09733 0x26ac2bd849b10bd 0x14cc5cc89990dfa) (w 0x26345f9855712fe 0x1db440149ab8446 0x1bf42bd88770fca 0x12444cc849b097e)) (q (w 0x26ac2f6840b1932 0x2fcc11f85330446 0x240c2ab897f131a 0x317c24c426184c2) (w 0x26ae5278bb8897f 0x283a3dac7b5090d 0x1b72507c16702b6 0x1a3c34f8a4f8656))) (q (q (w 0x1b9c25388e29733 0x317e3e7853091c7 0x68263cc46908a1 0x219264cc7bd13be) (w 0x26a46214235846a 0x10144d4c6e7012e 0x355428985110232 0x126c0158651034e)) (q (w 0x130461284d3046a 0x161a11aca3502ba 0x19444c8823518d2 0x2f8c0ae8a350056) (w 0x5744c8802b0ca2 0x1c046e2402b946a 0x2b5c5df415d9a02 0x57211acde70f5e))))) (q (q (q (q (w 0x172c30c869b1bba 0x100a3d7c02b1ae6 0x8d411987af082a 0x8d66bd8de70056) (w 0x193432585cb1c75 0xac6f384b7046a 0x25f437f893a846b 0x392460744158e72)) (q (w 0x10546f381730b0a 0x5cc2c28cd10056 0xac11a8de7082a 0xd6c66486dc846b) (w 0x28fc661869f0286 0xac20a868d15c6 0xac11a8bf10802 0x7ec0ff815c846b))) (q (q (w 0x334458941fb8402 0xdfc1be8daa8403 0x25ec38089408c9b 0x244438089088e73) (w 0x3acc37f8d008f5f 0x31d436e832b1323 0xdf43524a358056 0x2512571cddd15af)) (q (w 0x100a5dfc97f0e02 0x2f8e79f86ff127e 0x309649786ff123d 0x32a645b86ff114d) (w 0x332649c86ff12e1 0x334644b86ff110d 0x256a674cb931a85 0x33fe11a89370e02)))) (q (q (q (w 0x572690c701114d 0xab46984d9985ba 0x258a6cec5930bea 0x371e11a89370dfe) (w 0x155c6e8c1cf0b0d 0x1a7c11d8a349bcb 0x37c60798c48946b 0x105411a802b1486)) (q (w 0x10dc51a4dfb927e 0x3464242868d1282 0x1d044328a1d1a46 0x464202819f11c6) (w 0xac37385130a22 0x161424d8943127e 0x10546fd8587034e 0x2f0c0e94e0182b6))) (q (q (w 0x1a3c3468d011a46 0x24fc0158c75146a 0x28d620a85870b0a 0x303c28a81430ea1) (w 0x74c4718e03880a 0x24fc0158d2310ca 0x37ec2c385851286 0x238e0ad8177082a)) (q (w 0x2eac29884371469 0x242251ac2350dc6 0x15dc0518e1f863e 0x28d43ea89df0342) (w 0x238c5e281d119a2 0x5dc0ad8e0109ba 0x161c0d38585046a 0x1d42471c4151bf6))))))))) (q (q (q (q (q (q (q (q (w 0x10144a08c0f06ae 0x1b9c5038a750876 0x161424d89430056 0x219411a8b29034e) (w 0x161c4718ca9039e 0x2f8a1abc4151bf6 0x38a462386df16f2 0x32a45948357141e)) (q (w 0x1af46fd858511c6 0x332420a82350056 0x3a1c7018a7486af 0x39440e68875178a) (w 0x1bfc11a802b0dce 0x69c2c2849b06ae 0x3092471c4150b0e 0x29d40c981670786))) (q (q (w 0x13bc07e810303a6 0x13645bc8473164a 0xac37389fb0a26 0x33242c381a70936) (w 0xd5c37f887511c6 0x10542c28235178a 0x3f408c89a881fb 0x69c2c2849b10ea)) (q (w 0xd5c37f84150b0e 0xcac309899081fb 0xac36e86d90cc2 0x348c346869f0476) (w 0x262401584cf0992 0x2642330c4150b0a 0x36145b68379051a 0x303c3a88b251c52)))) (q (q (q (w 0x19845e280fd080a 0x1bfc11a802b11c6 0x3f620a858506ae 0x105452182351be1) (w 0x3f41ab86ff1312 0x1a3435240fd8056 0x105650f8e4286af 0x19865c285a71609)) (q (w 0x238e5218583189d 0x26262438a731099 0x21924c8cc99090d 0x3512380c86d0e02) (w 0x3f40fd802b17e2 0x26a459880fc9353 0x25c045870105b6 0x290a380c0fd0146))) (q (q (w 0x1334269809710e2 0x26a46f38be89353 0x25c4388bf49353 0x1c044d4858509a6) (w 0x193a380c0fd0056 0x1864649464f9c5e 0x3b6c0d9893a90e3 0x3f2507ca211353)) (q (w 0x24fa51ac02b1a76 0x161c20a85570312 0x2db60d380fd0056 0x13445718d990c9d) (w 0x3f40158bf30b96 0x28ec4fa81fb146a 0x572327cb6d141e 0x39bc0ae4bc590e2))))) (q (q (q (q (w 0x28ec507864f10e2 0x28d407e802b16da 0x21c62df80fc8c9f 0x21c45e28ddd0d35) (w 0x283e51a80fd0056 0x28dc0ad8d211511 0x2a6c2028c0e9513 0xac4388a710dce)) (q (w 0x193c3808a0f1512 0x10ec63a8738941f 0x1a6c3468a0f086e 0x283e4388a370056) (w 0x28cc1b382f31675 0x32143528a210f5e 0x5746ee8ae31902 0x21c45388bbf141e))) (q (q (w 0x28d4380802b0dca 0x2e1c07e46a58c9e 0x20f453587388f5f 0x3f45f984031512) (w 0x28dc0fd864f0e02 0x574352868d0a66 0x28d401587af0d1e 0x1a3460e8c0e82bb)) (q (w 0x1ebc34186a50da2 0x57607e815d0056 0x34e43688a130805 0x2df20fdc6170b4a) (w 0x3f40ae868d0a9e 0x3f40ae81fb0056 0x317c4f641fb8056 0x2fc4330464f82ce)))) (q (q (q (w 0x126c2434661970e 0x1d042998a1d0b0a 0x1a9621d81a114d6 0x57401581fb0cc1) (w 0x2fc469c40fd81fa 0x33fc11a895f02bb 0x7ee01580fd1b8e 0x10540fd858317d9)) (q (w 0x3f44af8cff1b8e 0x15ea015c02b046a 0x2aa43cb8a171aa6 0x256c7b782d511ea) (w 0x1984698849b10d2 0x18643a78c3d1a66 0x2fc401589371b5a 0xd9c5c3868f1a76))) (q (q (w 0x2f1c46e40fd9af6 0x54009800f0c2e 0x12dc3a78b851b1a 0x34ec2d3868f01fa) (w 0x30fa007cb8717e2 0x28c41c840fd908a 0x2d84618892483f7 0x10563058d24846b)) (q (w 0x169e2f78467172d 0x1c0608f81b31499 0x6b404d8e19033d 0x1ebe0d989b08e73) (w 0x21c673d82c31751 0x190246eca970de9 0x359412848f585a2 0x9c403184590886)))))) (q (q (q (q (q (w 0xe4c1c78f4d0a62 0x208c410871b1726 0x259a221c1670cce 0x6b445549b18dee) (w 0x1996332887e941f 0x15da509c0a30349 0x1314325457782b6 0x28c65eb87a29443)) (q (w 0x542519caff0de9 0x287c79e4a359bd6 0x293629c8480946f 0x37c0c0802f0291) (w 0x4f20c0c04501c2 0x1e8a535c43b0c5e 0x132c0704a8986ba 0x4340c64a9b810a))) (q (q (w 0x45e284811695c7 0x14261a1834b0439 0x2ee34d80bb0d45 0x213a57fcacd0de9) (w 0x1aa42fd86f7108a 0x278c05189d4909f 0xb0c38049d58586 0x2db629c8cec96c3)) (q (w 0x15ea5bec1050611 0x237c5214bbf8962 0x128c4e148df9ca2 0x7f43478622978b) (w 0x28de0e68a368c47 0x28ca5ebc7bb10a9 0x28ce31786b50876 0x6840d181231b29)))) (q (q (q (w 0x2fa621b848697c7 0x14c25f6cc911211 0x2dbc3664bf58876 0xaac7648cba96df) (w 0x3ad44a24c258552 0x741228abc9863 0x20cc0d08dbd00b6 0x21fc3bf88550e86)) (q (w 0x262604b8988957b 0x2eca61fc6b31089 0x1ab45b74bb38c56 0x1ac45ec4b6f874a) (w 0x324678c848a97b3 0x31c0148147009d 0x10d42db8497045e 0x1714205858b0d46))) (q (q (w 0x30cc21d89888053 0x21d44c989631a1a 0x51e0d6883a809f 0x20ee1de83c11d65) (w 0x201a649c1ad116d 0x201a64cc16b02da 0x24e2097c12d025e 0x2bfc2f24ca99ef2)) (q (w 0x22d40d6894095ff 0x7d40f982e29977 0x25c40b3892e83eb 0x334623186049993) (w 0x26ea5b9cb730f45 0xa924ddc69505e6 0x292c63b4cff8586 0x177c4a84a4b9b46))))) (q (q (q (q (w 0x14c2690c3e707d6 0x1cf43f18a6d09ba 0x25cc76c8b3302ce 0x2bac66184370232) (w 0xf4449880ad0446 0x2ccc0b38d489aa7 0xa0c2f5826a9a93 0x29da0f0c2b703c2)) (q (w 0x86c2db426b9a8a 0x29a45f485f48507 0x29de6f0878f047e 0x18b436f839d1baa) (w 0x1b7c14085f097d3 0x3b1c124881c9acb 0x207649880c9132a 0x345611180c91a29))) (q (q (w 0x59c4058b690ad5 0x18ac4b2840b17ce 0x2fcc4bf89731a2a 0x29fc1d2899d0aae) (w 0xac4988223131a 0x464661480b8a66 0x2f9e1118b3316d3 0x259468ac9ad12e6)) (q (w 0x29f41f0862b0f1e 0x24c411180c91016 0x18b4544480b8056 0x16244bf4a898056) (w 0x190424d84a31b26 0xe7453f86df0bf2 0x211453e899d101a 0x3244b2862b13a2)))) (q (q (q (w 0x202c01589310446 0xf4c70c891a8b13 0x18940d0890302c6 0x29bc385808d1512) (w 0x190431f849b0456 0xe841cf86df0bf2 0x267440689df073a 0x21143d180fd14fa)) (q (w 0x23944c5895513a2 0xac49882230192 0x33da544c5891016 0x226464a8e6f1786) (w 0xf844ce836d14fe 0x26b43c78c7b07c6 0x26541e9891b17ce 0x88c31686291206))) (q (q (w 0x25cc544802b1262 0x7c22c4c80b0b12 0x2aec386838f073e 0x6840908123013a) (w 0x1e8c38d89df1066 0x354c4b287f70056 0x324472898b12aa 0x202e1e9891b0446)) (q (w 0x202c3158d5312c9 0xb44164890310ee 0x24c42c482cf0586 0x125c2d681e08b13) (w 0x2b46e68a21092a 0x29ba056c4c505b6 0x16240f0c999098a 0x29fc305868a9017))))))) (q (q (q (q (q (q (w 0x18c414c8995073a 0x2344f6874310aa 0x59c150899d1016 0x24c4111898d0192) (w 0x2664056808b0056 0xe7c07740ad8b12 0xaf40118e09182e 0x189415581a10576)) (q (w 0x21143c7824913e6 0x1e8c38d89df0eda 0x25ca077c02b0c62 0xcdc07740ad815a) (w 0x3be04583d5012a 0xdac1d08e370341 0x29f44ef812306d2 0xac3d1862501fa))) (q (q (w 0xd441028ccc8533 0x68c39f87150aca 0x266411180c916d2 0xe7c385468b8b26) (w 0x202e0ce8e19071e 0x20cc4078e091cad 0x1e8c38d8abb1016 0x88c30d480b8056)) (q (w 0xfcc385461b8056 0xf7c1a7839f0eee 0x186c16385651576 0x2da468a878f059a) (w 0x25543458091011e 0x88c06488e51316 0xf4c48d89990056 0x262c4aa899501de)))) (q (q (q (w 0x24c411180c911ca 0x3be05688770b12 0x1fdc163cb69033d 0xfce111878f135a) (w 0x1a2e22682630bed 0x1ee2163c223058d 0x1c0c44c87af186a 0x104c3ec80e31746)) (q (w 0x88c472898b12aa 0x2e84201868b0056 0x1fdc1e9891b131a 0xae46c582b68827) (w 0x186e2d785a90c36 0x104e30d84090825 0x25cc21b8c090a61 0x29b4209861b8932))) (q (q (w 0x246c16682c70e7a 0x254047890307a6 0xfcc01582230122 0x1fdc30d42c78fee) (w 0x68439e8a6d0822 0x26640568877058e 0x24c407787f70b12 0x35cc5f942c78446)) (q (w 0x22e41ce860b0dbe 0x332c0df83e1133a 0x88c4c6808b0582 0x17d2166c02b1262) (w 0x104e3058e41091e 0x104c4ce856518ed 0x23416682b1056a 0x21dc07783f3058e))))) (q (q (q (q (w 0xac4988223015a 0x25ca056c5891332 0x88c4ce85650272 0xac4711808d0056) (w 0x100c2338b8481df 0x182c2fa898d17e2 0x307c2e08c528563 0xac6158860b183a)) (q (w 0xab615882ad1c45 0x8fc3be87f70721 0x1b2c13d8cd08563 0xda434f86790d92) (w 0x31ec63b8367044a 0x88c472878f107e 0x33f215ac3a50056 0x25fa163c223012e))) (q (q (w 0x39444b984371c1a 0x144c2d785010bee 0x46408f88990a2a 0x9ac15b820506a2) (w 0x1594163887705b6 0xf4c48d898d0562 0xab44ce83a501de 0x3245148a49135a)) (q (w 0x103c01640ef92ca 0x21dc621811913f6 0xad44d680ef175e 0xf4c48d82ad133a) (w 0x174c4b289990446 0x277c7278972805b 0xb404586330f46 0x259401582230192)))) (q (q (q (w 0x274050880a805b 0xf8c14c83a106d6 0xac422878f07c2 0x9ae08c851281df) (w 0xa66111843b1a91 0x8941a6838507bd 0x25ca156c02b043e 0x21544ef8b930532)) (q (w 0xb44ca8e530f46 0xac2c480ad12ca 0x287a016c9310192 0x2b64c68a4311c6) (w 0x251214ccb691065 0x682016ced9005a 0xac604a84b11776 0x128c0d08a730049))) (q (q (w 0x190215ac2230146 0x47c5e542c78f6a 0xfce64d839a859b 0x29c590840b14f1) (w 0x31844b2844d134e 0x86c2fc860b1332 0xc2464d81f90db6 0x2fcc2ab839b12fe)) (q (w 0x1abc5f582650a66 0xf4448183cf128a 0x88c4c683c302da 0x104e76c80110016) (w 0x2822247c1cb1a59 0x3b7a2c4ce41046e 0x121a2e0ccf70d62 0x1bb4371857b0a3e)))))) (q (q (q (q (q (w 0x1ac475f8ef50a3f 0xd743de87e50d76 0x3b6437686e30baa 0x1ac44c5895511ca) (w 0x1abc3058ebf0146 0x300230dcc311cc6 0x277c53481a10a4e 0x266467687e50fb6)) (q (w 0x3afc05186b10c36 0x186e5cf88f88a4f 0x14ac0bc84f70216 0x94c003806300ae) (w 0x1c2c0f8875b0e5a 0xf8c1d682710442 0x1f5439b878f07c2 0xd74154873d135a))) (q (q (w 0xe0c37686e318fe 0x239435785d31db2 0x56c2ea898b12aa 0x1e35888b9035a) (w 0x21dc75f8d2315c1 0x153c04680950146 0x15e4c68e631486 0x15c63f89e7000d)) (q (w 0x22e40d685331332 0x1e3588e630aae 0x15e3768bf7054d 0x47c5b0829f0345) (w 0x1bac371817300ae 0x1e3c4e089ad0baa 0x32744cc891b173e 0x398c35783f9131a)))) (q (q (q (w 0xdb408f866a80af 0x22e40ad89fc8217 0x13de04a89fc82f3 0x13da295c3d11205) (w 0x27f227bc6ed000e 0x1e376815b000e 0x15a30dc2230c35 0x125c76e842d079e)) (q (w 0x28c43b8ebf11be 0x56c00384f7011a 0x175411189731db2 0x155c45c898d1486) (w 0x1e6188e630b0a 0x28c1ae87bd0049 0x255447286ed0dc6 0x20a475f82231316))) (q (q (w 0x9624d89990baa 0xd7440c8c7d0c85 0x5cc2618877012a 0x2664003849b004a) (w 0x255447286ed0dc6 0x88c731898d1316 0xf82003cc310baa 0x21dc30f839d14ee)) (q (w 0x130426984151d7e 0x1bb4371849b099a 0x1abc30585d5131a 0x2b42c240259cc6) (w 0x1abc6188007004a 0x23e2003c2231cc6 0x1c295402586da 0xf4476c40079db2))))) (q (q (q (q (w 0x14ec0e08a4480af 0xf0c2c488b90936 0x320c36f8cf7073a 0x398c76c86e30c16) (w 0x1c4bf89730d5e 0x2b602b808b0baa 0x17e430586411331 0xf841ce86df0383)) (q (w 0x1f943ef8799152e 0x17543578e630af6 0x1b8c02b808b0a76 0x25fc0dd86ed12e6) (w 0x217c293442d800e 0x25fc4b981bb0a76 0x1abc02b808b000e 0x1e72216c42d0936))) (q (q (w 0x27c23084fd01ca 0x67c0be817b0136 0x10844d6873718fe 0xf843bd878f0f22) (w 0x56c29d81bb0dc6 0x1bb437181c081cb 0x17020bdc6af1cc6 0x53c0a580490222)) (q (w 0x46409a88990396 0xd9c43b819f1386 0x27fc15889df142e 0x5ec4cc8819102e) (w 0x320c36f85f90c16 0x175435786ed0dc6 0x25fc0dd80570116 0x10b445c83c3000e)))) (q (q (q (w 0x10d20e0ced91cc6 0x1f642e8804b081a 0x444086840319ee 0x28d2158c98d0226) (w 0x6543ec81810196 0x72c1588c6d031e 0x27c38140cb8786 0x1cc40d080e70136)) (q (w 0x186c3c78793135a 0x29640658edd004a 0x12b42098ebf10ee 0x182c4cc82b50962) (w 0x1b8c64186df0c22 0x255447286af1052 0x15c04585d51316 0xf0c003897f0376))) (q (q (w 0x15d424d8ed91cc6 0x148c29b85350382 0x22e4003897f12e6 0x2b642014025885a) (w 0x149c04486dd0d1a 0x10b445c83c3004a 0x26343578e631db2 0x6ec02b808b12e6)) (q (w 0x1aba012c00712fe 0x128c75f849b10be 0x32e003897f1332 0x1abc7318bd10159) (w 0x1b7a065c0cb015b 0x15ec0bd853b0bba 0x3b6437187e51032 0x22c2ea89731cc6)))))))) (q (q (q (q (q (q (w 0x1c4bf81bb00ae 0x1a344ed40cb8196 0x1b7c36e85eb092a 0x28c1ce88771d7e) (w 0xd741f08803011a 0x266406587990eda 0x6ec012823f015a 0x1b8c02b808b0baa)) (q (w 0x23943578e630dda 0x25fc4c6898b12aa 0x14aa012cc31000e 0x2b676c8c310baa) (w 0x15ec3ef8a9702f5 0x14cc003897f0dc6 0x5e2065c0ad004a 0x126c24a808d04c2))) (q (q (w 0x26646308ebf0196 0x1bb42fc860b0bd6 0x25cc3578e631db2 0x94299800712fe) (w 0x39e11f808b015a 0x349423484b913f9 0x22e45d2855f02b6 0x3b64376852704c2)) (q (w 0x25fc4b9898d0d5e 0x22c0568533000e 0x398c36d8507047e 0xf4461880e7004a) (w 0x3942bd40e79db2 0x30c41f08797142e 0x39c1ce83c31172 0x262c4aa88e50dc6)))) (q (q (q (w 0x14cc003897f12e6 0x941e8808b015a 0x33da072ced91cc6 0xf0c1e083cd0476) (w 0x39e0128e631db2 0x13420585c90869 0x263411d85070806 0x1abc7318089004a)) (q (w 0x12c425188771d7e 0x3904018899919ee 0x1abc003897f0936 0x1c22018c0e51cc6) (w 0x1904321827d0456 0xc640bb8c1f1332 0xf841f1855f0806 0x1e6454b84690a0e))) (q (q (w 0x1f943ef85f50db6 0x39c018857b0196 0x398c41486ed0dc6 0x239476c83830d5e) (w 0x1c4bf898d1316 0x39405680250a66 0xd9c368869e8063 0x2b437183e31a6e)) (q (w 0x398c0188ed9004a 0x18fc2dd869a809b 0x2a5c3478d370bf2 0x1bb4371804d0f2a) (w 0x3b647318031015a 0x390460f8414809b 0xc41de804d1332 0x26343578e631db2))))) (q (q (q (q (w 0x11ec00740319862 0x1c4bf89730a4e 0x398c012808b0a66 0x102c64b8282809b) (w 0x149c4ed83cf0b8a 0x17d428384690806 0xf0412d86130db6 0x1abc7318ed903ee)) (q (w 0x1c4bf8973131a 0xb9404580250a66 0x1a8a003c031009a 0x9617182371bd6) (w 0xf44018804d000e 0x1702003c2231db2 0x398c76c83bd0782 0x1360d98b3a8063))) (q (q (w 0x3fc02b8ae50171 0xc240068011020a 0xf3c76c40ad8646 0x132056c0ad0197) (w 0x2b434f404d86da 0x52a072c0cb1936 0x2c4063c14d018e 0x3400880ff01f6)) (q (w 0x1bac0268edd01ca 0xbac618808d00ae 0x1ac4065890f015a 0x389c36e40ad800e) (w 0xf0c43589690aae 0x69c65481b71eda 0x1ac44b68e631db2 0x3d2a072cc31000e)))) (q (q (q (w 0x54c08c839b1a52 0x1abc37689fd1522 0x15c045808d015a 0x3d8c51c40e79db2) (w 0x8fc1cd806d02de 0x3b641c180e781ce 0xb0c05680070d62 0x39402b808b1862)) (q (w 0x41624f844481f7 0x29042038ebf0916 0x18fc038849b0846 0x34a413a88d70c82) (w 0x1eb43d9876104a6 0x3a402f8d950e1a 0x46401189ad0342 0x299c56088ad0f1e))) (q (q (w 0xe741e18dd50afa 0xd743de881901f6 0x1bb437182c301ca 0x174c76c83831cc6) (w 0x23544a5896b0d5e 0x15c04580070d62 0x116a011cc31011a 0xae470e40fb80e2)) (q (w 0x3ec2fa823f1582 0x1b8c1ce80310b12 0x23402b808b0dda 0x398c357860b1862) (w 0x351425b80b481f7 0x390415c80e6816b 0x1b7c69f8507016a 0x25b476c838301f6)))))) (w 0x25c430580ad00ae 0x1abc00386b10046 0x11c0e51cc6 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,710612040883680386502728474638),(2,3874194599633979097127),(3,16241352818),(4,14794586003383372562438),(7,16980516942),(9,1026919682631073931),(10,1026919682631073939),(11,810742502202245148),(17,133050706026619),(18,131953275027628),(19,127242025229758921382625287),(20,123709018464457),(21,129),(22,16241868914),(24,133053591912571),(28,1044959370579132584),(33,133048893849655),(38,4353724365611158675470),(39,4868357723079779336619114633625626),(41,128103306305670),(43,16241778811),(64,72845898136035275971076235),(68,1139539912234213546),(69,1425454),(73,673463562802440916150167601159),(91,1139544310682984601),(93,127555564011672),(94,16980050101),(97,36876591438790081330405408),(98,264946674421302480245042307086),(99,6789090952341408063631),(100,16241320050),(101,16241844347),(104,544756790596415182150296567953),(109,554660008236503444125805297800),(114,16241352737),(119,1360506088666468073205867828372196665936068640),(121,16309264590),(122,127242468005662085500534803),(124,123314123386405014953541657),(126,316949526648482629656355668000),(130,817074581993870206836018864138),(133,38688024552122085764440078),(135,64383048328715367900954771),(138,954879131560116373),(139,995394484165582994),(146,14462490561363849658374),(151,1080964526017429616),(156,316950432346520495366154223630),(157,42041723991979901502487436035754147980),(158,38689684948264096383975441),(163,11806492703664504242205),(174,1139543212178546908),(180,1825580289944514897476308764278790),(184,12483526811),(185,1026944424327389391),(191,9298240005718076661856),(193,708174244735713846544371671072),(196,1085491215723929633),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(215,9335147001362890719400),(220,6125797787818210116377940341415978),(222,1135035762783256687),(223,316932297278558079172237991950),(239,13651140118578511626275),(240,8929156456522412081264),(241,91819019944070),(242,94018043199622),(243,98416089710726),(244,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,8855234388181939994758),(253,10588980570453130428442),(256,626468390451578603943386276044),(257,23757471843),(261,1324083581899038726),(262,1080966173405634672),(264,15168102569),(266,127558516924591),(269,819750800968704134),(270,294649376460740778028737757198),(273,16241279009),(276,16616688727486171559200523809223426057),(282,1288131758478589974),(285,1999017),(286,131951059410991),(295,10994520702001000833034),(296,10994736874783114616842),(297,10994736881380184383498),(307,837765199746654346),(308,1053937981860438154),(309,1720343),(313,102266997989527),(316,212523165492200682788326650029407069528578917757329434),(319,72846488553454369890590864),(325,5111711970866114490478215791067284),(327,76171182140358783877128334),(332,62566634081043962543734810),(336,37783285704421861342175264),(342,53175407670547263426865714277548105760),(355,2596428236965737206661004799639566),(358,316948317427429538156305973273),(370,131953275027600),(371,20771662167918654341382670979066093600),(379,282280554095039643588122443799),(380,1139544312159592629),(387,837769598330101906),(388,1089971177462849682),(389,950360688727212182),(390,1089973376620322962),(394,9298086840439994327101),(395,7545972485668694524207276902482002),(397,309514329630138468605683433504),(398,2373324208112046637570628149190690),(399,1499182),(402,139102986346675),(403,66497856869826268782346380),(404,596751179678757247349001887889),(409,96720817654024190745346080),(410,7859263338288086687922),(426,134156727967929),(427,139103791915192),(428,15571108014),(430,589390329386310641731746420243551037423630),(434,106390194929469433955590176),(441,936862535235281035),(443,6752269527285920612497),(453,792320315381066004991593152541),(468,309519165923766794971609792538),(493,7600900817820719300686),(503,8929048353083757142061),(504,1103507267864068296),(505,606663766198741064677718179986),(506,16174940209),(509,100955857970871642729218062),(511,1292603469987758190),(515,179225227747334),(522,76473450479740094089068732),(537,132505111232681),(544,170160958019083766963067033120116098588704),(545,166077403503095375009562996270938810892334),(546,12175328519691929477130),(558,12322920488329584156742),(559,2329486767356351424437063343924869841002446768916767563810),(574,2596450520188270024089781601042458),(576,12987084341976316444704),(578,12322920481182758551622),(579,12322920481182758551566),(580,12322920481182758518798),(581,12322920480632667160590),(583,7416298266895443984529),(597,16173899825),(599,8377647834508650248384997518229536),(603,1085492868750647503),(604,114363102478351),(607,1053956125546889354),(623,57491443542417847953778846112267059206),(625,1522266157712302098),(626,1522279351851835410),(629,35365286459720864111280180),(644,294649376423847289880915927054),(654,1085492868683497656),(655,7140235161609678654624763700576270),(660,12765696388745191374922),(662,12765696388745191374874),(663,12765696388745191309338),(664,12765696388194831515674),(674,123314123386407213708361757),(682,1089996469250531485),(688,2596457948433337581045924848066592),(689,932353984919879819),(690,1974329),(691,126039482375448200147861563),(692,1008906376451637281),(693,38689205310393581574504470),(694,1008923428546789520),(695,2596450515956845183492593700913184),(696,9298240006262598221958),(699,1288079524898250777),(700,12987084341976316444752),(701,12987084341976316379168),(703,911230258777000025374033780768),(704,128653062004760),(708,1139543212648169641),(712,23757406307),(713,16242262243),(715,11806479192865622130736),(720,1085492319867273425),(721,128655075270710),(723,1062978719844016334),(730,316949526648482644502111731738),(734,197919140020264),(736,1089970077414260859),(737,132505044066449),(743,8892357580805170086086),(753,1531950),(766,133606837936302),(767,16980533417),(770,277331515939561726010775109666),(771,307042076882487431396084695084),(772,495511276319016552322296805891541039661099),(782,14295687315),(784,1135039063399415980),(785,1139542662825083061),(786,38690127764707350038102030),(787,1135039063399170220),(802,1067481219825541326),(806,1026922431410167961),(807,36875595175003460301225998),(809,7708172398800220013494626989596701),(812,33247231138523453776379918),(814,16980533449),(816,139104396083425),(818,316949526648509678745534742578),(821,38688024556625685391785998),(830,916113412504581402556717522997),(831,86749393237972751969910843),(832,4125806662055278611473432932578596793771950114),(837,1058470171138973835),(841,1135041812513849524),(843,213862998491190),(844,35665377961693285567348750),(846,16376070313),(850,557106267086473628779702075406),(855,16242262139),(871,1094500068877901981),(874,134706416558269),(880,1139540463667871925),(884,76473524262212790373720271),(888,35968457975834282608156704),(889,39881586343669805999375561905334886414),(890,1909596618937516142),(896,38689979952033744615161881),(897,14351864145614343323654),(898,316949526648482647250957959200),(899,14499438098204019736582),(900,2515266397298923014271456770277404),(901,14315123789751604543522),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,1228883),(906,3449143),(907,1080949679992578107),(908,114856808354456190638047291),(909,3547451),(910,114852675792889671047413817),(911,1053965470590263392),(912,38690127764707349635448846),(914,3481873),(915,3514641),(916,3547409),(917,14647165183078376472610),(919,710613550491288791009213022234),(921,76473487400254785128300658),(922,14020088509750865256508),(923,3416349),(924,64639512227615910957281337214954061839),(925,3023135),(929,3514655),(930,316949526648496148150208380945),(931,14794739135668052885538),(932,14499591248083033849922),(933,30226429389155004641198104),(934,215512265932854),(935,16174940333),(936,16980533432),(937,10884029392041627942946),(938,282282671080404632232341659680),(940,1020101282166840624599320100896),(942,3219755),(943,2150183021712667094620374800023562),(945,3350827),(946,13893034119),(948,3481903),(950,3547439),(951,34155991763780352463994912),(952,2892087),(953,3121439),(956,3547447),(958,3383611),(959,3416379),(960,32644945066126123295170586),(962,134156727763143),(963,4722659249833927426065),(965,3350845),(966,80273610948675),(972,3547457),(973,139104530292918),(975,224308358955062),(976,14647165200672710262850),(977,1945625415956480110),(978,14942313105852063088706),(979,15052993570294320398402),(980,3187015),(983,4722659249834464329753),(984,3219787),(989,3514703),(992,34458075586179676921987090),(994,1288061931168702486),(996,15101198369),(997,129206173704365),(998,1139531665762648237),(999,2842911),(1001,1080977166776877137),(1004,1089951383434608754),(1008,3023201),(1009,1720527),(1011,3219811),(1012,3285347),(1013,3285357),(1015,7342856270845887706040300701597738),(1020,3383659),(1021,3416427),(1022,32342381650910976496230442),(1023,13288988841),(1027,1080944184179867760),(1029,747946132074413630464809678271474394627033466932473970694),(1031,316949526648482624708486250518),(1033,1139544862318485724),(1034,37782510824073876493189162),(1037,2596457949944827000563971568140338),(1038,4908922536241863292597847751778342),(1039,3449203),(1043,1085495067505270953),(1045,1090000867430719627),(1046,37783285790007848596078624),(1047,37783285790007848596013088),(1048,123709018448075),(1049,38690127764707350038134806),(1050,32342160285472444838887483),(1051,11585118278274758623261),(1052,1026919683100868776),(1053,9335133469124001595504),(1054,1085496717645291693),(1056,316950433490457350056102953052),(1057,2596450522304369702144865565147153),(1058,1860057023036440686),(1059,109412398870107956041179215),(1060,316950433269082896626931425309),(1061,16309379273),(1062,1288072926284955665),(1063,37783285817038243728547900),(1064,1891582220428034158),(1065,115460936196248),(1066,1927611017446998126),(1067,86446460676180006767288352),(1071,15772287183),(1080,39881018366872634479966099630199267360),(1087,1873567821918552174),(1103,2596428236965737206653307278721056),(1104,936862535436583047),(1111,139103859122397),(1118,4237315833064344087779009381475393138711920706),(1119,1058460275534078091),(1121,819735405792378934),(1123,837749804301860922),(1125,6775141881294957427093696311558214),(1127,316949526648482626907777875994),(1129,927821796849270862),(1131,80273610948698),(1133,1008886590141939808),(1134,1661898639432138862),(1135,1139536065151049873),(1139,133605831188693),(1141,1134987379708313724),(1143,139104396075177),(1146,911162558709727166455712587793),(1147,12322920481182758518831),(1149,16308953235),(1150,11621863147636018077725),(1151,1053956675907190985),(1152,116009685147786),(1154,1139538814132035805),(1220,33248411874279150472871953),(1224,33248411874279150472871950),(1231,13429788191944845393964),(1232,9298248970028995584061),(1233,1094500068877803727),(1234,12322934001327489499206),(1236,123155503128601),(1237,37783101309056862374191133),(1238,3383583),(1239,2629919),(1240,1135020364452995150),(1241,2842945),(1242,10589007594799740878880),(1243,783720353071489158),(1244,8892389116998885998797),(1245,316949526537802161915496316954),(1246,1008908577555570715),(1247,133606435258566),(1248,3383599),(1249,12987084341976047943712),(1250,1585320401054597185),(1251,72842392754699580916326432),(1252,111234457636801837042999341),(1253,596724882368858703393970421792),(1254,16309305557),(1255,133605831123122),(1256,37783285789990254262222880),(1257,316949526648482647250689458208),(1258,279807697253413672840874770464),(1259,13960339591),(1260,916112505662629218849355423799),(1261,1026937277300465809),(1262,584376615431939793531317059724),(1263,3547423),(1264,37783285789990254262239274),(1265,11806425149669892284448),(1266,1080949679992873053),(1267,2482463),(1268,316949526648509678745534873682),(1269,15704998011),(1270,1288079525166710798),(1271,10551974509357860085774),(1272,70122309773156655957508128),(1273,11142315338119512449038),(1274,15033565217),(1275,1094477525801844870),(1276,1013423728900579470),(1278,33247231138525652799668238),(1279,344396994778318907513279720470551418241056),(1280,3394610782212584636438),(1281,1253511),(1282,2629947),(1283,4169319985712998858769),(1284,1139543212648366288),(1285,139104530088114),(1286,302093036956031999753815719961),(1287,927827290380312609),(1288,3121505),(1289,1288072927291588630),(1290,1135037413930442924),(1291,3514721),(1292,2892097),(1293,133606435012778),(1294,3481935),(1296,1085497266461343889),(1297,24181431311148993462222862),(1298,4722803382066648162318),(1299,3121473),(1300,3383643),(1301,2892123),(1302,16912957563),(1303,10588980588047464284186),(1304,316949526648482629656624168992),(1305,38689980145717118780432426),(1307,1085492869622636697),(1309,15033663521),(1310,594245071879327059109264850984),(1311,1139536065151492256),(1312,13960339658),(1313,1139536065151606984),(1315,1288061931168702478),(1317,2596457949036250815727311991865366),(1318,106390195055573522862243872),(1319,1139544860908789941),(1320,16980418780),(1321,2547999),(1322,3416445),(1323,851282596369686674),(1324,14315123807345938333762),(1325,2596440616366093099410615099981853),(1326,131955220668480),(1327,16309330098),(1328,139104530219186),(1329,1026942225236975816),(1330,133606502391978),(1332,3383631),(1333,38689574267799654932013073),(1334,3416411),(1336,16980533480),(1337,2744607),(1338,33248411874276951449616401),(1341,1134992872366907451),(1342,316949526648482629656624103456),(1344,9335151511563212128460),(1345,113257147269167),(1346,113261375512640),(1347,123615100178949695544049670),(1349,316949526648482647250957893664),(1350,1288115259294613518),(1351,9334975834338937225364),(1352,33247231138525652799635470),(1353,132505111175335),(1354,316949526648482626907777941530),(1355,3481969),(1356,131957100232815),(1357,72845344589573134576918664),(1358,1053965469784858720),(1359,138553498763357),(1360,132502963200081),(1361,1080987070167130256),(1362,114363101986951),(1363,386275075136860651513390039069),(1364,96718788228417968880746513),(1365,6494024117452704669832),(1366,97020798561116511823216690),(1367,132506923147409),(1368,833263249520951440),(1369,309521886338902306919098548256),(1370,15168036999),(1371,3121463),(1372,495504297567688632768814535452146192965664),(1373,2028404386284037923462673126735878),(1374,784729018941410594958154289791887487737521193255539261458),(1375,2170465435547780508135207559380998),(1376,2596420795723314992150918662979598),(1377,936862532081139847),(1378,2596450506284257890817661898850330),(1379,2596428235151942684898784457383968),(1380,37783322706010695080042525),(1381,129207784136843),(1382,3481963),(1383,139104060407989),(1384,11585073225236054728730),(1385,139102986403949),(1386,38689980141187678482087983),(1387,134155989328025),(1389,1080959577744744497),(1390,1819518574713471015),(1391,14020088508102268911676),(1392,114363102470286),(1393,66496823744058005826723980),(1394,14094557334),(1395,13893181590),(1396,13577366650333239574576),(1397,13893189774),(1398,702630265642000443),(1399,1900661),(1400,1080963428250878096),(1401,1288061932712206361),(1402,837728358858350635),(1403,1026942224767189127),(1404,623994928667400459467789811856),(1405,10589007612393806233632),(1406,860217),(1407,316949526648482652748918636586),(1408,1085491219147604166),(1409,8412728722437417648273),(1410,1085492869623087313),(1411,138554707345620),(1412,15101173920),(1413,139104060407869),(1414,37783285803501053144326176),(1415,411079378153817808309071771250501725012002),(1416,34156139369260888915304480),(1417,1053956675907190982),(1418,510083889181645896527204581398),(1419,8154384215269987958920),(1420,16376422610),(1421,2596450522304369846279297107755034),(1422,38689980141205272815878223),(1423,2028466290842674116885172300431366),(1424,14027399334),(1425,4722659247634904170513),(1426,139104530301148),(1427,11806479192865420607517),(1428,1080987619922919581),(1429,2596457948433337581060219975884860),(1430,9003002016999626956948),(1431,13356005721448725102666),(1432,16174940336),(1433,1288079525166710806),(1434,9297978704020017471542),(1435,12765628834750780792861),(1436,38689205292379183065022486),(1438,134705342521527),(1439,1094498968359354550),(1440,12765709902292852490266),(1441,1058459725174284427),(1442,262466865186225991416331452422),(1443,13577312604388730871887),(1444,61057026490673648194666635),(1445,3874140545991747928098),(1446,134152700878999),(1447,302093037066771010991564382240),(1448,16175087823),(1449,36875632109028402480504874),(1450,38689869474234035106930714),(1451,1053965471932342368),(1452,86445796998753055089745952),(1453,16174735529),(1454,139103321718941),(1455,11585037213481465954351),(1457,10552375358860546015254),(1458,10552465453942837608470),(1459,1720455),(1460,1695767),(1461,6774919089564734072181553266999310),(1462,106390084321065885076414496),(1463,316950433342847364270152753211),(1464,9298244509318241714380),(1465,316949526648482624158394794006),(1466,111225344855148633803726895),(1467,371418888081810406074466517006),(1468,15906644173),(1469,2535603292889062664220725840937040),(1470,1089987120515678387),(1471,1851561),(1472,124258706907271),(1473,133605830877365),(1474,16175169744),(1475,1999089),(1476,851282596570955932),(1477,932325396946477102),(1478,1558296054712582203),(1479,123709823754443),(1480,1695891),(1481,3514715),(1482,9003002017000365203609),(1483,1062978719843991756),(1484,16980345013),(1485,129758144512075),(1486,15101173963),(1487,96718234826095207838384153),(1488,1085496717980852429),(1489,14295441555),(1490,123160135016604),(1491,123616834470152191827386402),(1492,2596428236965589632700717333872672),(1493,104580717400700518633308186),(1494,123617277192009961460531234),(1496,16309428437),(1497,316949526648496158049571561504),(1498,2535581008154634621428875781341216),(1499,16309199055),(1500,12765709907790410670109),(1502,127556637827241),(1503,106390195001530327400448017),(1504,139104060121269),(1505,1384601),(1506,106390195001530327132397600),(1507,15168299209),(1508,7342747322144660077729647742500879),(1509,38689980154715519794282518),(1510,139104597319901),(1511,133604555956371),(1512,1139543212648267957),(1513,1288072927291637782),(1514,1139544862049927341),(1515,1508776252101541998),(1516,316948317611982564876964044814),(1517,544757697290793403921059741836),(1518,1062978719844114637),(1519,1026944424864284879),(1520,7707632599821125204926016757661747),(1521,1012721392766761445256486690830),(1522,1139544860908806301),(1524,23112626448130310279620936371882964258408387190798),(1526,111230030769542853118722102),(1527,2596450522304369891297699383599130),(1528,16980517077),(1529,1139536064882999453),(1530,104576584884154602153959450),(1532,1499305),(1533,132506923172013),(1534,309519165923712737481087778833),(1535,819713961355730998),(1536,12322934001327489499150),(1537,15089733922307694616582),(1538,11806353092076122865689),(1539,940873120095352198418110701660),(1541,680007),(1542,940931148534693687421135396896),(1543,16242081990),(1544,16175087817),(1545,123615579938415747535069194),(1546,1851593),(1547,117269494144196338226946082),(1548,133606837936329),(1549,132506252443860),(1551,1139543212648112304),(1552,14942272563556993163270),(1553,133606502392010),(1554,6125881982250684735394070776823822),(1555,139104530219221),(1556,1026944424931295389),(1557,13289054361),(1558,79169132437529),(1559,1026944424058880157),(1560,16241352768),(1561,131957100494959),(1562,96718788228419618550841369),(1563,15168250022),(1564,1094504467595501774),(1565,1228935),(1566,132505379643537),(1567,15237587130515297517627),(1568,122105197422654854925770786),(1569,1288072926284922897),(1570,819754099772031030),(1571,16242057417),(1572,1982665),(1573,500916914047738633074508422806409958457378),(1574,679959),(1575,1139543212648169673),(1576,720662262310920328),(1578,128656753631382),(1579,932356186829086859),(1580,1288055334098878481),(1581,1646742),(1582,127558516859049),(1583,10588980587497104424986),(1584,279807093454708262015361998880),(1585,133048557608987),(1586,1499271),(1587,1135040162575450333),(1588,1135040163179430109),(1589,138554707419337),(1591,139102986313901),(1592,16980443349),(1593,133605830910133),(1594,1139539913106604205),(1595,96718788498638895130804256),(1596,121509860958346),(1597,11806479192865622065184),(1599,1288079523354746894),(1600,139103791669429),(1601,1139539913106481325),(1602,139102986395829),(1603,113813010653318),(1604,792727004046802990),(1605,35969712453515984687718432),(1606,4564002723181297100501243107164215),(1607,111229513841833338821271623),(1608,12322920480632666775566),(1609,1080949679992610849),(1610,1139539913106366621),(1611,114363102011527),(1612,8855279414832968810608),(1615,13288923274),(1616,8265082710607321956496),(1617,98416425255046),(1618,133605831123130),(1619,8966135548799832473746),(1620,10469720097),(1621,1017922379652120710),(1622,83569394008097),(1623,67707557569739948162424879),(1624,76171182131344440615600298),(1625,15168299174),(1626,125358554316999),(1627,1017927327454445702),(1628,9335151502765642449052),(1629,128653330300961),(1630,11031603344631304355874),(1631,11437499272096421175334),(1632,1876175),(1633,1695894),(1634,15570952358),(1635,13892706442),(1636,131953878499355),(1638,16175087782),(1639,8412728729037641613469),(1641,132506990485670),(1642,129207784546474),(1643,113259361722383),(1644,111225898279992691517685777),(1645,38690127764690308614586390),(1646,1998905),(1647,8264843975289668640829),(1648,8265078190510791786529),(1649,927827290380263451),(1650,1080966175620202523),(1651,1099011915513610422),(1652,15827788350986566361114),(1653,111225787599531549741875280),(1654,12987016787981905813536),(1655,927803650880184367),(1656,1089985469771300960),(1657,114852565085400332491038749),(1658,113253993013263),(1659,1089970077414260850),(1660,837768498281513018),(1661,16309428405),(1663,91278068840496857342099494),(1664,98967590600768),(1665,9298244509318241452204),(1666,58829174300736),(1667,133606434980006),(1668,133606435258534),(1669,1139539913509036205),(1670,1080977169931051089),(1671,115460935975058),(1672,8892375604000980631728),(1673,8264979100320718872634),(1675,1139543212648366256),(1676,12322906976431257542726),(1677,1026934528185385107),(1678,12322920481182758133774),(1679,139104530301116),(1680,13356496618756112220227),(1681,1026944424327389329),(1682,9335115476167445512380),(1683,111225898279992691584794671),(1685,13355929156955920621615),(1687,15168250030),(1688,16175169712),(1689,16174784685),(1690,15638225106),(1691,139104060137653),(1692,1085492869623152852),(1693,16980517033),(1694,16980287657),(1695,1139544862318485692),(1696,16980517045),(1697,12765628834750780792858),(1698,1085492868750647441),(1699,132504641470609),(1701,15168037033),(1702,20771662180298961502433196991788474427),(1703,9335151513212613910701),(1704,9298244509317838848174),(1706,138554707419347),(1707,4787193422950786419182440184782988),(1708,16174882999),(1709,9298212923638247186507),(1710,15101296721),(1711,1085491219280551951),(1712,1053956125748215946),(1713,1085491769305907352),(1714,9335115480016877224109),(1715,1139539913106628796),(1716,8855364996965891448886),(1717,1058460825156141226),(1718,6789217058629136621704),(1719,927841582420713487),(1720,815239504021627016),(1722,114912791191690),(1723,128656685785152),(1724,16175112368),(1725,1974456),(1726,133606837518517),(1727,71335294173751263511289996),(1728,8707921672960638042284),(1729,8265069165717538734161),(1731,66496823744058005491163275),(1732,896305464738879200475201789994),(1734,124806650757288),(1735,1026919682631073959),(1736,1135041812513841332),(1738,15089733908563463725062),(1739,123615100178949695544115210),(1741,106692426456437832179646511),(1742,8929309628943226716335),(1743,14027399352),(1744,1558296054712647739),(1745,11437499272096421175318),(1746,124806986391724),(1747,1098978376717500568),(1748,810742502202212376),(1749,1026919682631098536),(1750,927840490828922958),(1751,16174620825),(1752,10469466139),(1753,871582932391923894095792701472),(1754,1085491767225467048),(1755,1085491767225417775),(1756,128656685785178),(1757,1008919573410086987),(1759,1044959370579083311),(1760,1139514620849135674),(1761,128655343706227),(1762,1008905284121591904),(1764,272374313882111892612714856462),(1765,32342123247851515010088977),(1767,27587070081730625902063692719007721929571882385414),(1768,123709823361169),(1769,1139544311555645621),(1770,96718788444595699669393440),(1771,11806492703664571342873),(1772,13577312602188029632529),(1773,101716973510795),(1775,1008919572671488015),(1777,5111721881337825933207185560600721),(1778,139103321694353),(1779,229),(1780,128656685785135),(1781,1080965627274182828),(1782,837769598330101899),(1783,594274089419844137426158207116),(1785,52895891710510119625957409),(1786,6936696433977169379421),(1787,10551947470166701637649),(1788,6126025545815589565057008316809254),(1790,123315045737123898500644930),(1791,1324083581899038743),(1794,106390084321065885076029457),(1795,8560307163784455504039),(1796,14351864159359312551942),(1797,133606434791593),(1799,123708950970513),(1800,1026944420837302417),(1801,1837532977048485940),(1802,1026944420635943057),(1803,1094507215904841937),(1804,14351864157160289263626),(1805,37782510941179011878092822),(1806,1139543212647907497),(1807,4295409710),(1810,4169446095851568209937),(1812,139104530170044),(1813,8264983604474263158880),(1814,11843327642267988451354),(1817,16174129233),(1820,132506251952273),(1822,14942159963120948363279),(1824,1139543212648169648),(1827,134156727967954),(1829,66497856761726133561598091),(1831,10551947481162623344672),(1832,123709823328401),(1834,16913350779),(1838,131948845293658),(1840,128105319366710),(1841,16913416315),(1843,122407096840666035289022479),(1844,1135007169910759478),(1847,16980025497),(1848,5132014178744612506526785484234889),(1850,163424406938721689829441093638),(1851,1053965466362183771),(1852,702640713217318928),(1853,131955220668463),(1854,1067478468093370536),(1855,104576695564622343550132250),(1856,1134986277444886544),(1857,68725987057728),(1858,9298239962829606625341),(1859,131951865233435),(1861,37782879876059934501347342),(1864,1080947480969617441),(1867,8707655931444491026493),(1868,837769592356388891),(1869,66498483964537087903039633),(1870,16980287672),(1873,16308936857),(1874,131957099815024),(1875,138554572234864),(1878,7859141725703172726920),(1879,16375947417),(1880,1089973374606598168),(1881,1080962878159519856),(1883,10469777441),(1884,139104395854029),(1885,16174735513),(1887,133054732394574),(1888,1026919682966642856),(1889,1049464069583937707),(1890,73148424621736776397291639),(1892,594281947880267333963476230187),(1894,138554170097787),(1896,747786513489713412628992614414),(1897,8855491099955487432747),(1898,10552672619530864033806),(1899,927843781712404495),(1900,16241868923),(1901,10201341985),(1902,133051108515864),(1903,98967590600794),(1904,16980041909),(1906,9298240005716868702286),(1907,63143441561285572801942744025963020348),(1909,76473450479738993033724076),(1910,66800715464475091397607563),(1911,138550948364315),(1912,8117414155483744403483),(1915,10552618576334530281486),(1917,16443654351),(1918,1058470170803527819),(1920,1089973372056199195),(1921,1008908581582118970),(1922,102258473934875),(1923,102265050841115),(1925,16443416783),(1928,837755300987248698),(1930,1134992876326101017),(1931,1080949682677350433),(1932,581655),(1933,11585118295317188853789),(1934,114852565058373787260248124),(1935,100949475383920686996774982),(1936,8255266880),(1937,139104530112690),(1938,102262836568097),(1939,123159127375905),(1940,657601420891791393),(1941,131953878589552),(1942,62871558931738411075223692),(1945,810742502201761825),(1946,1085496716705276043),(1948,15368724513),(1951,1080980472493310064),(1952,13614273622888107409456),(1953,936862535571259531),(1955,133605830877331),(1957,1058448728246075526),(1958,12765696388745191374907),(1959,13892665478),(1960,936862535571259526),(1961,9335137998015013961932),(1965,1080992567254704207),(1967,1135039612953796816),(1968,85771571175457),(1969,1171591),(1970,76171182126832591563128891),(1973,128657893703713),(1974,6510297121),(1980,85767947296801),(1983,15033122849),(1984,11843219566322291957792),(1985,1085466478122246234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e0a056c16b0315 0x2e4405c40b59a6e 0x15c011800d0022 0x182c32089708047) (w 0x121c21b85f50bf2 0x1abc73186ed0dc6 0x342073c0070d62 0x2d744b440d181aa)) (q (w 0x3560d38ca91eda 0x2b82012c0570049 0x20ac1f940fb93b6 0x100c07d8c790022) (w 0x1b6c2f8850708d2 0x96c3098c6f0f96 0x398c76c82e5004a 0x8c02b896d0d5e))) (q (q (w 0x100a012c0070d62 0x162462782e1107a 0x2c142bd896881f7 0xd743f280fb0936) (w 0x1bb43718ebf0146 0x25ac4b686af1cc6 0x1c35888d51296 0xae461880570116)) (q (w 0x16a424b40fb8a66 0x3ec25b8a0904fe 0x1b7c69f8507016a 0x3b6406a80250c16) (w 0x8c4b686af1cc6 0x3afa012c0070d62 0x2542db8487091a 0x17d4435849b086e)))) (q (q (q (w 0x1bb43058f830b12 0x1c35886af1cc6 0x8b411b80570116 0x356051848a816b) (w 0x111207dc4111d7d 0x127c4ea87b300c6 0x352031c4af01aa 0x2d42028971020a)) (q (w 0x8fc02f80e70b6e 0x12bc56081a10f66 0x1abc2e986ed0146 0x15c04588d51296) (w 0xc41168237077a 0x2a5c3c78a69135a 0xf0c7bc83e10f2a 0x1c3588ed91cc6))) (q (q (w 0x30c4012839d0572 0x8b42db80fb0dc6 0x960128031046e 0x2d624b835713b5) (w 0x1ce2073c1b718b1 0x152404f8a591b2a 0x26b4456854517c6 0x2ea43c783c3084a)) (q (w 0x1bb437189e313fe 0xb0c46a894b12d6 0x32142e0410589f2 0x4141b68edd1786) (w 0x398c76c85331906 0x30c402b808b0d5e 0x41600386b11eda 0xda41b584251895))))) (q (q (q (q (w 0x2a5c1f18dd50c86 0x15ec3f287df0f32 0x235437686e3020a 0x15c0458c310586) (w 0x41600386b11eda 0x128c0a6c4971d7d 0x3afa0b7c0230936 0x28c1b3886b016a)) (q (w 0x1e641ae83e3012a 0x270c56387e50b76 0x1b8c7b6816f020a 0x25ac4b68e630dda) (w 0xb0c01188d51296 0x243c02b808b1862 0x5ca05ac0070d62 0x4164b6849718e2))) (q (q (w 0x2fa40b7cc491485 0x17e42dd81051d7e 0xd7440c86410c86 0x1b8c46f886b012a) (w 0x25ac4b68e630dda 0x1abc01188d51296 0x15c0458c310586 0x1c35880b512d2)) (q (w 0x21ac4fc8ebe820b 0xdb40858b230146 0x1b8c0828edd023e 0x30c4161890f0046) (w 0x2d44b480570116 0x532082c0070d62 0x237c76e40238046 0x28c253810b10d6)))) (q (q (q (w 0x1b8c082849b0046 0x30c4161896d1cc6 0x25a448780570116 0x39400386b1016a) (w 0x38740188d248047 0xc63058e41183e 0x1abc731802312e2 0x9400386b112da)) (q (w 0x1abc0188e628047 0x9400386b112da 0x1bb403188f6804b 0x1b8c1f1878f14d2) (w 0x1abc2e980fb0586 0x8c20288d51296 0x1c358802512e2 0xc602b808b1862))) (q (q (w 0x129c4b488df10d5 0xd743de88f70946 0x398c37686e30146 0x23544a5896b12da) (w 0x25c41618023080a 0x3b7402b808b004a 0x30c4072803106da 0x3ec00386b1121e)) (q (w 0x2132003c0cb0046 0x25c2011c2d1136a 0x26a444740258de6 0x1a9c44c40319db6) (w 0x30a46e840579136 0x154c1e087cc80c7 0x32e2338d6a816b 0x240a072c02b10a9)))))) (q (q (q (q (q (w 0x88c4cc8945169e 0x41628184ee81f7 0x5364a18e8507c1 0x5e64cd82c3128d) (w 0x1a7a0bdccef12c5 0x5b46c34181820a 0x7060d38a3b13ea 0x25e2130ccdf1275)) (q (w 0x360c4be427f9e72 0x35c4fa42839a1a 0x11342c942b1834e 0x216a15accb315d6) (w 0x10ec4c842e3876a 0x27b21abc97b0647 0x1ae44b443cd87fe 0x14e453543f3924e))) (q (q (w 0x130c4af840287ff 0x28c0124413899e 0x964b1899b116e 0x1d3a216cbb11879) (w 0x1222222c1ff1c2e 0x108c5a5445b894e 0x11861ba8d7c8847 0x125a27bc37b0d45)) (q (w 0x63227ec49908ce 0x26c44b1452382a6 0x14ae32d87348a4f 0x29b452a838f1e9a) (w 0x27b40b3873d0efe 0x3d0c2e745458a72 0x4b428b4549896e 0xd72096c41109da)))) (q (q (q (w 0x145e37686e30146 0x21922afc5a51cf9 0x15d67b088a70356 0x3daa2bece7712d1) (w 0x16262b98f6d0d6a 0x10a2d2c47b1eb5 0xff44dc40438d2a 0xa625d80288b83)) (q (w 0x3c6a209c4c90825 0x1bec63b45c98d5a 0x177637f8dd48bab 0x2efa2f5c63311ed) (w 0x1be4526461b8dfa 0x35631980d48c3f 0x2f1222dc62b08b5 0xe0c764465b8dfa))) (q (q (w 0x1aee35a8d888d63 0xe2a365c6b916a5 0x1bf43ac438b8dfe 0x193e35c864e8da3) (w 0x42a379c1d11c1d 0x379c633410b8366 0x1cc637e8ac68e5b 0x2daa39cc6f71655)) (q (w 0x1bdc2b045a58b4a 0x4e637d81388ac3 0x6fa37bc1dd0ebd 0x18ac16341bf835a) (w 0x1d6637d8a4a858f 0x2ea2293c5271dcd 0xfe4194475b8dfe 0x1d7e3178d4c8653))))) (q (q (q (q (w 0xcca3bdc177154d 0xac0a643338dfe 0x15163598544829b 0x11f2220c4411619) (w 0x18b40dc447d8dce 0x4ee0e5813a8373 0x21c213ac2751571 0x18cc25746e78dfe)) (q (w 0x1a9631786a4895f 0xf8222fc3d708bd 0x26b43c786ff8056 0x18bc35d47938346) (w 0x1e763168cfe8d77 0x213a37dc6fb16dd 0x1bf45d947ad8c52 0xca626883288dfb))) (q (q (w 0x2c523afc6ab0ebd 0x26d40d047b38056 0x245a3dac0950582 0x10b450a47b99cd2) (w 0x2502216cd311662 0x1adc49047cd9e42 0xef46c646b792a2 0x11d468f47f78782)) (q (w 0x1fdc20188038dba 0x205e34185c70b8a 0x20a645a86b51159 0x27ac530881714e1) (w 0x1abc52f8e551e46 0x10440058c9e902f 0x144241eccb71966 0x54c6fa484f8cd2)))) (q (q (q (w 0x3c1242dc5310a52 0x59c4c448719b62 0x238e23d89691b76 0x21b2227c467089d) (w 0x9cc33a48e391c6 0x1e16342878484e7 0x1f3e29687cf0341 0x27ba296c4dd0a59)) (q (w 0x191a33fc3a50cfe 0x18342d3864b1d86 0x47c487464799aa 0x19c0ca464b911a) (w 0x63a033c17502e2 0xc6c43541718516 0xa2e431886510f2 0x23de4ac81671245))) (q (q (w 0x1b6247cc16717e9 0x7ec546495f97aa 0x37b413349799b62 0x2a3478381a084cf) (w 0x13b41828676934f 0x26c621a89dc9353 0x249a0bac06d02e9 0x238e4ad897b11c6)) (q (w 0x26d600680110165 0x121a4dccd5b12e9 0x64451d49d58332 0x1ae41e649dd834e) (w 0x27e63238f52879b 0xd5e4b4835712b5 0x27f24fdc7430341 0x2c924ffccd7047a))))))) (q (q (q (q (q (q (w 0xa2a50ace29051a 0x682145c86d1a1a 0x25c1e64a1f95f6 0x24e449b8865123e) (w 0x8fc4fe4a358056 0x291629c89669473 0x41a524c0a312c5 0xed44994107824e)) (q (w 0x64a525ca7b114a 0x63a526c06502ea 0x29144ac406780ce 0x297e5288d38948b) (w 0x39545408b790db1 0x299e1028cb294c3 0x39543368a5f14c1 0x2612336c007102e))) (q (q (w 0x23fa4c2c96d0d6a 0x154c2a78a4302e6 0x261472a800701e6 0x39540038b250a9f) (w 0x1a241ca86dc91ff 0x1614288842b0806 0xe54273866c872b 0x153c2c288ff08e2)) (q (w 0x1c4f588171caa 0x2c9472a454f930a 0x1b4c11d466d800e 0x39541e088390cda) (w 0x27ac003881705fa 0x1c72a8e29130a 0x1a2633787e28cdb 0x2bda369c3d113d5)))) (q (q (q (w 0x3d8c4eb8d6108de 0x19b407989850016 0x1dc42bd4839800e 0x2c4c08c849b06a6) (w 0x1b8c201840918aa 0xc042d182eb0dd6 0x1a246138533130a 0x15f42c4866d01e6)) (q (w 0x27ac40b8e550a9e 0xb0443546e3800e 0x1da43a182a918fe 0x1dc637687750eee) (w 0xd3408c83670295 0x1342c0877106a6 0x45c04680a703ae 0x11a42ad84951052))) (q (q (w 0x20e40f386e308de 0xbac37587cd0b12 0x168c17e8e55060a 0x15f44f588170602) (w 0x22c00380f30a9e 0x1a24533866d0da6 0x1c40b866d01e6 0x2e9c1b883e2822f)) (q (w 0x1d2c3d287a703e2 0x17bc2af85f685fb 0x153e3188bee8603 0x2e1c01483f10b09) (w 0xfc62df84c10b82 0x157e4b686b91255 0xf2217cc2f90f35 0x27ac17c855f17e6))))) (q (q (q (q (w 0x1a0c4f58d4f000e 0x391a2bec6d7000e 0x290c2be8cb90a02 0x1a0c4f5855f17e6) (w 0x1974003455f800e 0x128c49b455f8abe 0x157c516457d9286 0x1606251892e8abf)) (q (w 0x16262ca8b7f0601 0x168e3438b8319cd 0x17fc516465d8602 0xbe40d7466d800e) (w 0x285452889eb0cda 0xbe6003855f145a 0x12044e184a11bf9 0x303413d870a8abf))) (q (q (w 0xf841ef82250d9a 0xe9435689f08cdb 0x17c13786f68d13 0x9e202fc38f071a) (w 0x43405642798842 0x5cc7a18a408da7 0x1b5e20887e30a02 0x145428985ad0615)) (q (w 0x245a185c12b06f6 0x246445188611c4a 0x24bc314892c8dc7 0x1dd621d84868ee3) (w 0x5223bbc5fb19d5 0x3c1a196c14f065a 0x28bc0cf47cd9b62 0xbae17588169053)))) (q (q (q (w 0x205e45583a3126d 0x24e241cc24912c1 0x11e247fc88d06da 0x6dc011492b80e2) (w 0x24240db88608047 0x261674c890e92db 0xd724f5c2d91c39 0xac11e8875036e)) (q (w 0x250c470898712a6 0x28be7a0864093e3 0x190247ac4a711e9 0x3641724a518586) (w 0x6ec1504a5f850e 0x275c7a88a4094c3 0x29061978a4e93af 0x3592527c65118d5))) (q (q (w 0x11c45984a678c26 0xcac0d74a6b9a62 0x38a43a885ff1bce 0x29be27385128bff) (w 0x16542078c9f186d 0x210637c884094ef 0x17fa53cc7bb0915 0x2f747a945ff942a)) (q (w 0x10742bc4a7b8c16 0x287450b81990912 0x128437a88551516 0x130c260823c8af3) (w 0x250c0db887494ff 0x2a262268c569503 0x2822546cf4f0822 0x7144e94aa7882a)))))) (q (q (q (q (q (w 0x59c29841c5894a 0x18b446e8d269573 0x2b6604a835c958f 0x2b62570c95510ee) (w 0x25443a4ad98582 0x200e341880295ef 0x100a57dcad90f45 0x2c566cf869f0a16)) (q (w 0x249c4be8b0d1301 0x2cee0e78e109657 0x3a5a561c02f1585 0x2d3e1f183df0572) (w 0x21c14884750321 0x10340238434810f 0xa461618730808f 0x103636e895f0791))) (q (q (w 0x10d644686ab1135 0x162a398c3cf05f1 0x22ca5a9cde71606 0x2c0c459c93f035a) (w 0x28ec2ba81a70b16 0x4ac5a98574927f 0x2c0e0d48a3b034e 0x1bea4eac9d50a5d)) (q (w 0x18ee4e88a8b0c76 0x144a5b0c77d0719 0x18b407e4b6b8206 0x7e45784b6f8586) (w 0x2e461e78a4a95e3 0x18e43668a110af5 0xa0a31bc6f90c6e 0x250231cc49b0b0a)))) (q (q (q (w 0x168237cc87305a2 0x213c60845a19762 0x212c5b884030856 0x2ec45c38a710806) (w 0x213e2df8d7914d6 0x21ce6c78d8d1999 0x8cc43982d507a9 0x2dc66bd8cfb1bce)) (q (w 0x213a2d9ce070b65 0x1a54064833716e2 0xe943974b718706 0x2ea627e84028e5f) (w 0x3cc5d7c41113ad 0x2ecc5db84b69767 0x9cc34f44b781e6 0x9ce27386850a26))) (q (q (w 0x17362e688270d45 0xc9a413c11f1665 0x21e2193c30714ae 0x17541f1899b05a2) (w 0x33045d446e58dca 0x28ac2944a578822 0x1f8c2738a569753 0x139c69a8ca4976f)) (q (w 0x100c3c285109777 0x14442d48b3e8f0b 0x2efc2d489a8977f 0x16444f44bbf8a22) (w 0x1c3458f87ed0cf6 0x24a21ec43d0876 0x366c2bd403d807a 0x67c0488e088127))))) (q (q (q (q (w 0xf4401640918346 0x265431887a28cf7 0x2f2258fc0c90d5e 0x2f1637a8625159a) (w 0x28825e4c11f17a5 0xb22e1c5c30e66 0xa54519402d879e 0xc4c2e1834d12ca)) (q (w 0xaec15e8709061e 0x1de45068a310572 0x182c4ca8b1f0c62 0xe0c1e186df0bf2) (w 0x22e4299898b11ca 0x266429c899d0a76 0x324481836d16de 0xc4e0158945038e))) (q (q (w 0x1e9407c84a113a5 0xaf41cf8c410e22 0x18cc5068a310576 0xb322e1c36d038e) (w 0x131472089950c62 0x240c1b68b6f1332 0x1cce01589450192 0x33dc3188bd11329)) (q (w 0xae416f82dd141a 0x24c42e189650e66 0x14d429b899d0626 0x255447285330a72) (w 0xdb45b789991316 0x25140e380c91206 0x12ac50643138056 0x2dbc4cc86331516)))) (q (q (q (w 0x71c064890306da 0x12ae01589451132 0x2eb442083af1c25 0x3c510899d0bf2) (w 0x28c428c82b9057a 0x262c4728705141a 0x240c1b68b6f1332 0xac4a281c70192)) (q (w 0x25cc18984ab12ca 0x26522e1c0071132 0x13142e1863110be 0x266418984ab12ca) (w 0x240c064836d16de 0x251444c81c70056 0xbf2189c973000e 0xdbc3c786d107de))) (q (q (w 0xb0c5b780c3108a 0x262c4aa88e50c5a 0x71c01589030192 0x12ae28d8519128a) (w 0xc4c016c02d1235 0xfbe1f789448627 0x274c29a84a10f4d 0x285c1b280f90e0a)) (q (w 0xfbc53e45c390aa 0xac4a289030576 0xdc407e42bb8192 0x12ac48d43ef857a) (w 0x12c40038a0d13a6 0x71c01580c90c5a 0xc4c43b82c11132 0x1e8a255c903128a)))))))) (q (q (q (q (q (q (q (w 0x2ac46bd470595c2 0x2106598874f0e67 0x12ac4cc83130936 0x2ac66d9899c9467) (w 0x1f943cc85651551 0x240c519800f1562 0x251444c81c70056 0x12ac4cc831310ee)) (q (w 0x4dc39380be8957 0x71c0e2884310aa 0x26425286330582 0xac48180c9000e) (w 0xc4c2558877128a 0x130442040999132 0xb209bc09912fe 0x71e4a281c586da))) (q (q (w 0x71c189c00716dd 0xac06481371332 0x226443b81c31206 0x1c07e4137928a) (w 0x1c120e3c02b0192 0x4dc4b28633000e 0xac064898b11ca 0x21dc0e189030582)) (q (w 0x266209bc9451132 0xc4c4cc44ab9082 0x18cc0e389448627 0x134c42f41c79206) (w 0x1c1609b809912fe 0x22640d981c712ca 0x26467841c7928a 0xed40038a308e4f)))) (q (q (q (w 0x18cc39381cf1172 0x39044ce870512ca 0x32426981c70572 0x25fc0d9802b1206) (w 0x4dc4a288990132 0xac48180c90626 0x7144a288990366 0x28c209bc9451132)) (q (w 0x1c0c60b836f075a 0x47459d88b902ae 0x336c1ae81a10236 0x1abc064898d0146) (w 0x262c56c887713be 0xac58f88e512aa 0x226404c897f0366 0x4dc4ca8631128a))) (q (q (w 0xfd453e41579206 0x130c35780c901f6 0x2b6443b815712ca 0x2c7c47289551316) (w 0x251444c81b30056 0x240c09b89950c62 0x22e207dc09912fe 0x46c41981551676)) (q (w 0x26c04f870b0e06 0xf5c48d835d0576 0xfbc4c6836d06de 0x2b6443b80c90d5e) (w 0x2c7c47289551316 0x251444c81b30056 0x240c09b89950c62 0x3ee07d809912fe))))) (q (q (q (q (w 0x18c431282971789 0x55408f802c82ab 0x266415c8a210bf2 0x130c07d8b6f01fa) (w 0x2b6443b815712ca 0x1abc4ca8b1f0c62 0x2644bf81b3026e 0x262c4aa88e51132)) (q (w 0x251401589030192 0x237c70a89a0805b 0x2b840168945131a 0x240c4c588e514fa) (w 0xac06487a3128a 0x74471c40998446 0xb0c160899910ee 0xb44a289030132))) (q (q (w 0x18c41f889948133 0x18b44cc863312ca 0x26207dc98d1206 0xbda04cc0fb000e) (w 0x20745af8221067e 0x2f2c481898b132a 0xac06482231262 0x267c2568a5081f7)) (q (w 0x38f4381880914b2 0x2e34298853501da 0x3ec2e98495086e 0x24c41d08bcb02ce) (w 0x1bd454b88551726 0x2114368887f0efe 0x2dbc061831912fe 0x259404f809b011a)))) (q (q (q (w 0x3243d1835d0146 0x26411182c312aa 0x2514015898b11ca 0x37e207dc9030c5a) (w 0x4de3b081f10442 0x3b641980ed0a61 0x10dc09b8c210e1a 0x21545c985d3092a)) (q (w 0xa6209bc6f50ed2 0x88c01580c902c2 0x1764297415592e6 0x14ec0ad82a50c7e) (w 0x7c41db82210456 0x2e4c4bf8137132a 0x1bd43b48a9710aa 0x2345b780c30632))) (q (q (w 0x28c4b2809f0136 0x255406487a306ba 0x239404c82230586 0x18b44a2802b1316) (w 0x3ec1c187891206 0x11c08681f481f7 0x100c025815101be 0x1e9c042807b09e2)) (q (w 0x72c25685bb1bde 0x9f445c8a510c7e 0x262c4aa826d0762 0x30c31a802d131a) (w 0x211436886f5152e 0xd9c4bf82c30c5a 0x88c064890316de 0x11e01589450132)))))) (q (q (q (q (q (w 0x108417e84fb180d 0x298429c882f1bf2 0x7c407d82210c3e 0x1da442a8a17008e) (w 0x1e3c43f8a550dea 0xc644bf88450da2 0x1c3c4b98b6f0186 0x38f43b0809f0136)) (q (w 0x234051896502aa 0x32400387a306ba 0x26411182c312aa 0x18b44a2802b1316) (w 0x2962023c8e51206 0x2b1c4e984f1084a 0x1c0c023849b13b6 0x26c04f896502aa))) (q (q (w 0x1e8c368835d0146 0x18b41618007108a 0x26344c5895511ca 0x25fc01589030192) (w 0x11e4a280990446 0x21545c9816101d9 0x3ee02381e081db 0x2b409bc39d1461)) (q (w 0x52406380c106ce 0x24c445c81cb021a 0x25fc01689ef18fe 0x2ac3ec88550e86) (w 0x2343128119014e 0x251404c822301f6 0x2ae4b980c90056 0x52c0c78367026d)))) (q (q (q (w 0x20c1948cf6815b 0x37c07084030066 0x72c4c680451536 0x21c0c380808183) (w 0x12c024840319ee 0x374070806f00e2 0x351406087d900f6 0x263408681130222)) (q (w 0x13c43d340818396 0xe7424e8bad1bc6 0x28c45458579133a 0x2b41b3853317e6) (w 0x72c040848f0296 0x26644bf802d131a 0xae466d8119008e 0x1e8c4aa835d057a))) (q (q (w 0x6840a9898b11ca 0x240c05589650146 0x1d0c4a280990446 0x20601580c910aa) (w 0x6840408c631171 0x1d0c05589650146 0xac48180c910aa 0x49c66140818446)) (q (w 0x3cd42628c970fb2 0x18c4319899512ca 0x11c4cc802d1206 0xb40038080805b) (w 0x26543188afa805b 0x262c4aa88e50d5e 0x88c01589030192 0x11e0168877128a))))) (q (q (q (q (w 0x1c57d862d0955 0x2514111802d10ee 0x25544c580c90056 0x8a2040c90311ca) (w 0x30341d980e902ca 0xf840d181a1017e 0x277c3948a551552 0x15ec3f287dd0f32)) (q (w 0x21e04a82c10a72 0xe741e18f010f69 0x22e4043899d082a 0x20424d84bd144a) (w 0x18b4319899912ca 0x11c003897315f6 0x23940168877012a 0x3244c6898b12aa))) (q (q (w 0x88c4bf802b1206 0xb633d89450132 0x47c4198387069d 0x3e2023c7a30ef2) (w 0x25c09c4081950e 0x2ae11b8bbc8133 0x23c2056cd330795 0x386c49c40c187a6)) (q (w 0x3260d88c42818f 0x225a06fc1670349 0x2162074c88b0c56 0x13045d740fb9676) (w 0x16145d98c68826f 0x2f5c68c41399126 0x178c44241558c5e 0x222c44380991646)))) (q (q (q (w 0x4e42698859026e 0x4642c381a71136 0x35541b385130056 0x22344498d7b18d2) (w 0x224c09c8b051762 0x3fc1b083068273 0x139c1928513072a 0x161469c84c71e46)) (q (w 0x55e4498139096e 0x224c6248a4302b9 0x29c209cc1570272 0x222a0abc5ff120a) (w 0x18ac44a808b151a 0x21ea0aec6290c5a 0xc7a0c3cb3b02b2 0x221c09c88970186))) (q (q (w 0x190c2ab8d5c838b 0x225c1d183d710f6 0x71e443802b0272 0x220c42c818716a9) (w 0x71c1f081c505a2 0x224c1b386a30b76 0x1e3c4438139112e 0x61e0158c3f101a)) (q (w 0x3f443d82d101f5 0x4e444b8893028e 0x1e3c0c388870056 0x6a207dc02b187e) (w 0x1b620c3c1a716ba 0x28fc2f385831df6 0x3d8c55a8aa515d6 0x57444a808b1116))))))) (q (q (q (q (q (q (w 0x3ec314862d0c56 0x4e444b8893030e 0xbcc22140fb805a 0x1374441858f111a) (w 0x22c5b38c65156a 0x18a4316862b02ba 0x6a42aa8586838f 0x27420f0c893034e)) (q (w 0x220a0fac2d1036e 0x6a40ac8b55038a 0x7d442c8b3b10f6 0x3ec44d83a5038e) (w 0xac09c88971126 0x39d207dc02d110e 0xe4400e805b05ea 0x1f1452385c9038b))) (q (q (w 0x3c2c57c41c782b2 0x2ed42dd8b070d36 0x21642c282d10936 0x71c43d8b3b0aaa) (w 0xccc3c789ad0efa 0x222443e889b074a 0x221c09c88971126 0x78434a88830dde)) (q (w 0x22320e3c02d01f6 0x16ec10a88811b96 0x225c168802b0c86 0xc7a0fac8870272) (w 0x164c0fa881915b2 0x161464a849b112a 0x21f459d855710b2 0xac44988911112)))) (q (q (q (w 0x3b846d481e1110e 0x7141c741f597f2 0x26b43be87c5148e 0xe8c0ac83330f1e) (w 0x7840e381f510f6 0x3ec37786951106 0x4e444b888910fa 0x2214758802d110e)) (q (w 0x6dc708885881f7 0x221c44981a70352 0x22c2ca8ab4838b 0x18a4316815d112a) (w 0x100c2378bb282bb 0x14cc3448bbb0b8a 0x216404c888c838f 0xd9c5ef8d231116))) (q (q (w 0x224c34d86a30d0a 0x221c44280fb038a 0xb4442c41e18b0a 0x16ec5dd8bb51a46) (w 0x71c2c2849b03c2 0x221c44981571136 0x3ec0ae81c5110a 0x175207dc139112e)) (q (w 0x2eda0aec3a50e3a 0x3cc36b8cc70052 0x10c06141c59126 0xf3c1e888831102) (w 0x225c44985550352 0x15c07d88870272 0x1b3c43d4057838a 0x226c4438057076a))))) (q (q (q (q (w 0xed443d85551126 0x221c449889b00ae 0x15c449816e80af 0x4c47b188a082df) (w 0x12ec5e78ae7079e 0x15c521816f01e6 0x17fc02bc0fb1126 0x7161e780fa82df)) (q (w 0x178a0e3cbd91119 0x21ec31581c70146 0x225c2618de51116 0x61c07d802b0272) (w 0x10c01680570b0a 0x5be0b781c51106 0x190440c8ad90bc5 0x18b42f141c585a2))) (q (q (w 0x7141e18ad2838f 0x161c42c81d30936 0x21f40b781870b0a 0x221c01588911112) (w 0x225c07d81c700ae 0x2bec2f1416f8272 0x61e448888910fa 0x2cec43d838b0bc5)) (q (w 0x1e8c3cc818710b2 0x71c443802b1126 0x226c09c889701f6 0x15c2c381a702de) (w 0x220c64585e2830f 0x268c44541c5879e 0x71444341c79126 0x161c0d38139112e)))) (q (q (q (w 0x5bc21a8187038e 0x15e07d80570b0a 0x15c02183cf1105 0x5bc21a80fb030e) (w 0x25c68e8c428087 0x11bc62384d880af 0x4e6683802c81f7 0x5be29a853714b1)) (q (w 0x100a0c3c8030059 0x6ec44741c584e6 0x32fc14a838c838f 0x159c01641e185e6) (w 0x218404b890c83eb 0x8a63a8802c8447 0xb2139c65118d1 0x47c021415782ae))) (q (q (w 0xa6633b802c852b 0x34ba15dcabb0719 0x16542d142f78526 0xc1e61c802c85fb) (w 0x37a189ca0b0059 0x3cc59240df8146 0xca63cd802c864b 0x8021b0c9fb10a9)) (q (w 0x324c53e42018aa6 0xac49789430e2e 0xe2e3798574870f 0xe565aa8b031211) (w 0x237c4a383ab02b2 0x28ec0d485751166 0x39421d6c02b114e 0xb41f0ce0f01e6)))))) (q (q (q (q (q (w 0x15d40d383ad07eb 0x24da1d6ca3b0352 0x28ec0d4862b0716 0x15d40d383e08717) (w 0x2cc21f0ca3b0352 0x1bcc542842185b6 0x20fc5f0443589a6 0x1ab44228a950b6a)) (q (w 0x10d41d644438056 0xeb651d81a90aea 0xeb44a1838b0729 0x251c1d58159005a) (w 0x6a42ba88b311be 0xf8401588a71476 0x1d3c67d88728717 0xeae21d89d4872b))) (q (q (w 0xd821d6ca0f126d 0xd8601586330146 0x259c4ac82a11245 0x259c3548960886b) (w 0x71e0e38886892b 0x12ae16982d71e65 0x190a1c5c38b123d 0x12f6015862b11ba)) (q (w 0x131e0db81b310b1 0x13660b383a5071d 0x894179836900bd 0x13c60528b4880bf) (w 0x1a54179829f16e5 0xb214fc02b1376 0xbfc016456794ca 0x15e6343802c85ff)))) (q (q (q (w 0xb22c1c6730059 0x19d401645a38ce2 0x16562ca802c8bb3 0xb2338c6510d25) (w 0x19442c9467393ee 0x19be337802c8b27 0xf8a334c6690059 0xac1ee43e38056)) (q (w 0xc26328830887bb 0x270a277c65109dd 0xac24046758056 0x19de341802c8903) (w 0xb2273c4e70059 0xac32044ed89da 0x18f6015863c8c83 0x1b3233dc02b0d8d))) (q (q (w 0xac31f46838056 0x1a1e01586c88c7f 0xc322bdc02b0af5 0x1a14016430d8ca2) (w 0xc16182802c8d0b 0xf7a181c3030059 0xac32143df8056 0x189601586248c87)) (q (w 0x20aa335c02b0cd5 0x194458346898ca2 0x1b1e015880e8d27 0x2ce2364cb250059) (w 0x194460746cd8056 0x1b465d8802c8d9f 0xb236bcc270059 0x26fc01646f39832))))) (q (q (q (q (w 0x1c7601588448e0b 0xb2393c02b1091 0xac3d140b7816e 0x1d4601588508e53) (w 0x1bd23cdc02b10fd 0xac58e46f58056 0x1f16473802c8f47 0x20ca3ecc9cf0059)) (q (w 0xac32948038056 0x20264e6802c8ca7 0xb2407c84b0059 0x308c01645fd8bfa) (w 0x20ae3288c48903b 0x311a419c02b1179 0x23ec01648418ca2 0x21260158c34908b))) (q (q (w 0xb2425c02b1581 0xac4e9485199ce 0x2166639802c90ab 0x1b52396c6510e59) (w 0xac69346d58ca2 0xd561aa802c90bf 0x336243bc02b13d1 0xac52d487f8056)) (q (w 0x22460158a8a9103 0xb22b5c02b0ad5 0x329401648939a3e 0x206e015881a9133) (w 0x2a52450cca70059 0xac6eb48b38056 0x22f66e9802c9173 0x29f246ec02b15a9)))) (q (q (q (w 0x38a401648e58056 0x23c65c1802c91cf 0xb247dc02b1391 0xac3a249039436) (w 0x2416705802c8e8b 0x336a48dc02b1551 0xac58d49318056 0x233e01588ce928b)) (q (w 0x2c8a3c3c02b0f0d 0x194476249558056 0x25ce0158a2492cb 0x210a4bfc02b16a9) (w 0x3d1c01648438056 0x26360158bca9317 0x1eba2b7c02b0add 0x3cc01647af8056))) (q (q (w 0x265659f802c81e7 0x16d209ec02b0279 0xac64645b58056 0x26763288d9c9333) (w 0xd924cfc6511aa9 0xac1ae43658056 0x3f601580fc86bb 0xb2380c02b0e01)) (q (w 0x19446c849a194e2 0x51e01581469347 0x26ea0dfc02b037d 0xac55e49bb8056) (w 0xb3601582cc937f 0xb2085c02b0215 0xac16349c39a12 0x27260158bd8858f))))))))) (q (q (q (q (q (q (q (q (w 0x30fa4e6c02b15fd 0xac39049cf8056 0x1186230802c8e43 0x602216c42d0059) (w 0x111401641818ca2 0x1e3288006888b 0x1992357c6510d5d 0x194415a46658056)) (q (w 0x8e0158022856b 0x4123dac02b0f69 0x4b401641058ca2 0x274e0158a1e825b) (w 0xffa4eaca150059 0x6bc01643ff8056 0x16262c4802c835f 0x227a4f4c02b1461))) (q (q (w 0xac47a489f8056 0x153e015854e91eb 0x157a1e6c02b0799 0x26a4016455f8056) (w 0x27de0158a2e9353 0xb2336c02b0cd9 0x1974016467f8cfe 0x12de25b802c8cbb)) (q (w 0x21a1f7c02b07dd 0xac57d40878056 0x282e53b802c93f7 0x24a507c02b16dd) (w 0xac31d40938056 0x1e163c2802c8c77 0x2b1a2e1c02b0b85 0x16840164a158056)))) (q (q (q (w 0x286e5db802c8b43 0xb22ffc5ff0059 0xac5284a1f94de 0x28960158b4e9443) (w 0x2df221ec02b0879 0x213c0164a2f8ca2 0x1ba6374802c909f 0x11a518cbbf0059)) (q (w 0xac07640478056 0x28ce0158ac481db 0x5522aac6510aa9 0xac0ae41558056) (w 0x3ee32880fa8057 0xb20aec1c50059 0xe5401641c5864a 0xe561f0802c864b))) (q (q (w 0xb21f0cea30059 0x1c5c497402d85fa 0x1946595893a85fb 0xdee1bd830b0d45) (w 0x26040bf83a513ed 0xcd46c74a3f92fa 0x39219ac4ef0802 0x1006317854119d2)) (q (w 0x1a4a528c36d13d1 0x4a52dc51309d2 0x20da530c2d705a6 0x18bc496483791fa) (w 0x18c404548fd9246 0x29be26e88f894cb 0x2462538ce5d12dd 0x18fa53bc9170c52))))) (q (q (q (q (w 0x1bf2211c6410846 0x249c48389230d2a 0xbcc3634a7d925e 0x246478f890c950f) (w 0x2840d24a8b922e 0x2a6e11f85f4952b 0x2a9645181ad1211 0x24544848e110ad1)) (q (w 0x37aa2b4caa5034e 0x2a9606b80d91a8a 0xb1a1e5c2850795 0x25b2163c5fb0876) (w 0x245459d45698ad2 0x275c273817292db 0x277c3944aa98a22 0x2af666785869563))) (q (q (w 0x2b0648a8029185d 0xb441b385bb0eb5 0x140c48c869f0d36 0x24543f1813717be) (w 0x4de2c2849b0ad2 0x2b164d68a6900ad 0x2b1e2dd85bf17d9 0x24741e885d5120d)) (q (w 0xb4447689191a76 0x2ec1b383e31236 0x1e3c4068ac70d46 0x73409b890d158a) (w 0x21842c3849b1212 0x24544b685550b0a 0x175448e4ad38ad2 0x15a46bd8bf106ce)))) (q (q (q (w 0x27b44874ad59212 0x241c56a878f135a 0x15a42aa83d11a72 0x25b4111863311da) (w 0x2b4c486862b1232 0x13045604ad5922a 0xf444c24ad995aa 0x2b542b48b69033e)) (q (w 0x2b6448c862d11da 0x2cd2570c9ad15a6 0xf441b389071d3a 0x242416886ff07c6) (w 0x25b4560886102e6 0x18b44768ae10f1e 0x2b4c56a8ad91232 0x2f7a476c569122a))) (q (q (w 0x24345e386851852 0x29dc315859510a2 0x2b0648c88ed122a 0x2b4e3c88a550d0d) (w 0x2b5607986d11a71 0x2ea476c8ed122a 0x28dc61785cd0b96 0x7342c345cb8982)) (q (w 0x24542e588ec95b3 0x242409b88608b97 0x4de4b685cb1582 0x245409b80291851) (w 0xf8c57e8bec8053 0x15a4562878f101a 0x129c315890905a2 0x172c48c8029121a)))))) (q (q (q (q (q (w 0x2242014c96d10c2 0x275209bc6bf0d82 0x36d225bc1ff096e 0x172e0fb8d3105aa) (w 0x224c19b8c950b26 0x35d235fc3c70c32 0x334c3e5821b0016 0x172c5f982d50b26)) (q (w 0x3c23d874f1a62 0x224c0ff81f7066e 0x1afe35f83c70c32 0x2a9c36f84cd1749) (w 0x16fc5c28d330b26 0xcdc30c81ff0b96 0x15ea0ffc4b70d7e 0x15ea25bc797142e))) (q (q (w 0x37fc1a644cd8fb6 0x12c62846bf869e 0x27d413f81a717e6 0x20c07046c18062) (w 0x1b0451d48ed85ba 0x24566a389f48d83 0x245416f8d711a01 0xc402588ed0376)) (q (w 0x24560d38a3b13ea 0x1ec0a4812911b5 0x38ac0ba4185830a 0x444196818b0252) (w 0x4ec16f8dc5078a 0x12c476818519c2 0x351448a81a70062 0x156c360840313ea)))) (q (q (q (w 0x4ee13f8a3b0ab2 0x6160058cb51955 0x1a54316829f0e41 0x81c15f82a884ff) (w 0x18b40cd8e190e16 0xee413b82a68337 0x198a13bc3890632 0x2374120859115ba)) (q (w 0x1fb43c48277071a 0x6640af82090e1a 0x9fc363835302c6 0x1c6c3bc876d05e6) (w 0x18b43a8881f0e52 0x198a0ccc6b30d2a 0x66c3f683210b22 0x26ec12082470e1a))) (q (q (w 0x4840cb854f12fe 0x1db440f81990246 0x1a5431687290ea2 0x18fa0cbc2f30d66) (w 0xb0c0ccc795152e 0x3e20cdc62d0bba 0xd9c2ea42778e1e 0x8ac18c8708853f)) (q (w 0x278c2ee829104fa 0x1f943cc84a316ea 0x8ae32d87df152e 0x35ec190c62b125d) (w 0xd4417983671246 0xdf467c432d86a6 0xe3631589188713 0x15ea1dcc3a10d01))))) (q (q (q (q (w 0xcbc439454f9456 0xb6416a8d7b170e 0x23fc3ac897485b3 0xf722acc939195a) (w 0x251a1eec7290f32 0x1e6a360ca4b15da 0x1b1e3148adf14aa 0xf8a384ca1d0de9)) (q (w 0x3ca446d47899432 0x23764fa80a711b7 0x23b66f384111551 0x15ea47fcb4d0569) (w 0x379c2a449159752 0x25b621789a08a93 0x286605389db0925 0x190a553c765190d))) (q (q (w 0x2a5c554ccc50b76 0x2a443a082051da6 0x126c54c81a30cb2 0x23b45d789030062) (w 0x2340958119079e 0x22c11e8765136e 0x379c2e78aa707a6 0x204c5c845cf8d9e)) (q (w 0x22d44b98a9c91db 0x1e4a4dbca6512de 0x2a7c2bd893b11da 0x136c0c689b71026) (w 0x68c4d687db03b2 0x337433548ed8936 0x23b45808943153b 0x4ac08c862d0922)))) (q (q (q (w 0x46454e48ed8116 0x2a745548942953b 0x68c3a08a971602 0x23b40458659040a) (w 0x140462b806d00ca 0xfe41fe85050a06 0x173c08c808d154e 0x24ec4b988a691db)) (q (w 0xd9c28e4a9d9272 0x136c0c68a9d0cd6 0x4ac24d88ed03b2 0x1414280806d00ca) (w 0x2a9c2e783f907fa 0x2ebc6f3808d0232 0x69c0c6857489b7 0xb0473c857a8a3b))) (q (q (w 0x126c0c68a9d195e 0x1f6c580849103b2 0x68c26d89ad047a 0x1b4032808b0a3a) (w 0x2a9c095811918ae 0x173c2808505011a 0x2c61e980b08923 0x2bac55387650922)) (q (w 0x136e0b38c5e8923 0x1476435886316c6 0x27d42638c2d0085 0x193c1e7891e8b9f) (w 0x13744328939012a 0x124409585cf086e 0xad45908a1a91db 0x76442d89b6856b))))))) (q (q (q (q (q (q (w 0x2a642608a6512de 0x1cf41ce8a6d0cb2 0x39c16080950f0e 0x1472073c2930936) (w 0xad410280e7079e 0x3d3c226806b11da 0x173c21b873109ba 0x1d940958491092e)) (q (w 0x136c59940e78232 0x39e073831e89b7 0x1d9407380710161 0x140c47f40b18922) (w 0x29c24b89db09ce 0x1d947a78de70162 0x1ac03a818c8163 0x25a426d892681cf))) (q (q (w 0x14766f38a188923 0x1bfa3b2c1cb1b0d 0x143c058478795b6 0x1b04525891e8163) (w 0x21b4740857a8d83 0x126c21b891491db 0xbc01b8ac30932 0x2a342ca8caa91ff)) (q (w 0x245628780b10252 0x26de355853911fd 0x25ac492809114b1 0x14e42a3894b11aa) (w 0x13e474087431dde 0x2244072880310aa 0xd409c4a19945a 0x2c408089150262)))) (q (q (q (w 0x1f342b549158a1e 0x28044934a4b8922 0x4145c34a018af6 0x2a345518bae951b) (w 0x143c48a81010d9e 0x2a9e0948f4e951b 0x255c474898f04ed 0x215441785371136)) (q (w 0x189440180ed00b2 0x1a541e8808b0c5a 0x23fc4cd891d1266 0x46426d8019136e) (w 0x2854657893a80b3 0x124434a83d10116 0x46402c891112fa 0x18f202cc49b000e))) (q (q (w 0x1c7443b880d026e 0xf442ac892481db 0x1a54076862d0116 0x243c4b8896912ea) (w 0x16dc2c785bb00b2 0x1c26e81191966 0x131424d8901122a 0x126421b8a8d192e)) (q (w 0x2c45538131005e 0x1b6202cc50f0202 0x126402c8cb30bce 0x2c45538131005e) (w 0x1b3c2808101020a 0x166480850f122a 0x40402c812911b5 0x2a345a180590062))))) (q (q (q (q (w 0x2c8452b40598a1e 0x143c4eb8901198e 0x16ac11786a081db 0xe741cd41378436) (w 0x25d426d893284ef 0x243c26d89068ab3 0x1b662c98b508bcf 0x3c0c40184db14e1)) (q (w 0x1f342f38a4b0d2a 0xd41e88cb68bcf 0x23fc51d85e691ff 0x126421b80750eca) (w 0x126c36c8aa3014e 0x327c01a81311626 0x45c05884dd0232 0xff402c85930202))) (q (q (w 0x143c36785010a0a 0x69c0738a3a8bcf 0x164c2f38cb28db3 0x50c34f45e780b2) (w 0x4dc15a8065031a 0x275c1e88cb70cd2 0x404005813102da 0x196058850f0bce)) (q (w 0x4de6f389db06e5 0x54411783d10435 0x2c50d82b50862 0x19bc13b42b593ae) (w 0x2a7465b8adb0f26 0xad404680af00de 0x139c2a4800b03ae 0x158a0ebc9d70936)))) (q (q (q (w 0x19409b81d700da 0x143c2f384e70232 0x404058800b0262 0x32dc334869e80cb) (w 0x1940a0800b07a2 0x2c400581310bce 0x25b42ae40658202 0x2ebc036c46f0806)) (q (w 0x179c0328de709ce 0x139c03689d680cb 0x10dc62b406d9bce 0x28a45b185290116) (w 0x28043f287db13be 0xb2c1d3870a826f 0x2ba456f8091044e 0x277c54b8a550eee))) (q (q (w 0x1f943ef87dd1dde 0x25c42bd856b0bfe 0x25bc4b4886b124a 0x4dc4a588d512d6) (w 0x13744eb849b13b6 0x1bbc2738549022e 0x2ff449c40919bce 0x17fc4ed89751d02)) (q (w 0x25a4492897113ae 0x244273854912de 0x1642f3806500da 0x4de6f381190a1e) (w 0xb141c9834710c1 0x50637786430d62 0x24644c9834716bd 0x81466285bb0282)))))) (q (q (q (q (q (w 0x1bbc575808d184a 0x1da462b808b02ce 0x1d0421b877f152e 0x50659984db0e7a) (w 0x249c29c85ff1265 0x50421b851c83af 0x137409b81d709b6 0x2442738549022e)) (q (w 0x1642f3806500da 0x24608c80b10a1e 0x246048849b175d 0x1dc209bc5ff1431) (w 0x4de09b8a7102ce 0x200c53884db0ee1 0x10dc20c8491026e 0x13740578c5714ae))) (q (q (w 0x139c2a4849b13b6 0x2d8a057cde7022e 0x2bc0458a991562 0x1b40488baf13b6) (w 0x16408b811900ca 0x143c2f384e70a92 0x3cb420140599bce 0x29c28e844900d6)) (q (w 0x27d4032cde713b6 0x2c0988059034e 0x139c28780b10202 0x179c27380ed0bce) (w 0x124c418845280b3 0x12d42298aea80d7 0x1642878cc700d6 0x2bc40558da680d7)))) (q (q (q (w 0x126465985ed056e 0x5cc28184c10986 0x250a036cde7092e 0x1a5450a887512aa) (w 0xd9c53f81d30052 0x1a7c26084c30936 0x16dc2dd80070b0e 0x3d3c094806d0116)) (q (w 0x5cc53184e70a06 0x331c24b84990976 0x2c408c890100d6 0x1ae6f380590a1e) (w 0x14040c081430b0d 0x1645d7817309ce 0x2c4035800b0262 0x381202ccde70202))) (q (q (w 0x1ae2588ae90fc2 0x243c4838e1b1239 0x3ca036c5691222 0x1db4394409189de) (w 0x1fc7768190814f 0x2ae6f38b3a80ff 0x191a057c007150d 0x100a058cba11bce)) (q (w 0x379c52140ed9bce 0x4de6f381728203 0x520a0cde71609 0x379c00940159bce) (w 0x5ce6f382728027 0x2fca0c0cde7185d 0x379c69141d79bce 0x9ce6f38a62844f))))) (q (q (q (q (w 0x385213bcde71a21 0x379c6d542b59bce 0xd1e6f389648597 0x30a21b9cde71a35) (w 0x379c32643939bce 0x100e6f38d44874f 0x28da20acde70829 0x379c46f44199bce)) (q (w 0x114e6f38ec08893 0x18a248cde713b5 0x379c6c740639bce 0x6be6f381ae8927) (w 0xfc224bcde71361 0x379c70843f19bce 0x12ee6f389f88933 0x21ca260cde70f09))) (q (q (w 0x379c5ef45039bce 0x15266f386e88a3b 0x55a2b1cde71629 0x379c0ae41579bce) (w 0x15566f3855482bb 0x802192cde70649 0x379c53042019bce 0x17b66f38e708bcf)) (q (w 0x2af2323cde71549 0x379c56a464d9bce 0x6166f381848cdf 0xc7216ccde705b1) (w 0x1b1c4f488e509fe 0xf7a18ec6290f5a 0x1e3c22f87a7175a 0x3f222fc2bd107e)))) (q (q (q (w 0x108a27fc34b067e 0x242c1a186f50bae 0x278c2ee8319079e 0x90c1248921126a) (w 0x175e466829314ca 0x1794358c6b51295 0x1e3c40681a30bae 0x27043b487fb0e86)) (q (w 0xa4c53287670ed6 0x242a2ebc3eb07ce 0x24d427f85e5879e 0x19ac1a085e48d6b) (w 0x1ac449a86b50c4a 0x175c4f989210552 0x24d22ebc29314ca 0x19aa2ebc5d70586))) (q (q (w 0xd9c07e821d0696 0x175c4a989351af6 0x1f8c02c8cc28697 0x175e327894a80b3) (w 0x1fec2428aa11a41 0x2dc4072879b0f76 0xf941e889210d6e 0x1ad631785d307ce)) (q (w 0x2dc4072809714f1 0xf941e889210d6e 0x38cc69046b787ce 0x1e6c3dd87fb090a) (w 0x174c1f383e501ca 0x1adc43346e98c5e 0x18bc2e986b505b6 0x6ec337894c8d6b)))))))) (q (q (q (q (q (q (q (w 0x213c15c80a30696 0x18bc49a86e90d2a 0x1ac44a486b50116 0x73c2c5434b80b2) (w 0x175c490466f89a6 0x25c0d886b587a2 0x1064444866f10ce 0x1ad220cc3e907ce)) (q (w 0xfa41f380970356 0x219c26984208cdf 0x106620c88a90cde 0x335429c823f0d95) (w 0x24d4076894b074a 0xfa42ca86f31132 0x31ea210c3d11242 0x24d41d285d500be))) (q (q (w 0x199c41187990e36 0xfac356842105e6 0x2dc414983e9129e 0x10644a683d11242) (w 0x34c2210c34b12a2 0x10844ab860b05b2 0x24d2210c34b12a2 0x10644a684210376)) (q (w 0x108602c89488833 0x1acc4ec44198832 0x352337c3e907d6 0x1644a486330e12) (w 0x23cc35ac3e707ca 0x1ba65b884190d6f 0x1ab44ab81ff1dd5 0xd2c4a885950dd2)))) (q (q (q (w 0x2ae2356c3830832 0x252c374c3e907ce 0x1acc33788211726 0x213a356cb710d5a) (w 0x1a542ca85bf0b66 0x1adc1a58951066e 0x22f425d44198832 0x16544a586ab12ae)) (q (w 0x1ab44908059000e 0xd2e20c834b12a2 0x252a20cc6b90dd1 0xf9c36485330a52) (w 0x2cbc2fc895707d2 0x3945668b930bbe 0x1ac41f583e70dea 0x16ce1a589530c5a))) (q (q (w 0x6ec43384991299 0x69c49a8395036e 0x1ab464584208d5b 0x16cc49a834b12a6) (w 0x1d1c1b583dc8b67 0xc5c36d8825073a 0xb0c1f688cd129e 0x199c17788770cf2)) (q (w 0x254c3168751103e 0xfa434a83eb0696 0x177c59785f912ae 0x1bd44e68acd0486) (w 0xf9c35885b30d2a 0x254c49a862d07d6 0x1c35a43178696 0x252a1eec69511e6))))) (q (q (q (q (w 0xcdc19489570d56 0x105c109813887db 0x99412d81e50596 0x20244d480ed19aa) (w 0x25442ca8859101e 0x84e479831707ba 0x29b418bc4191295 0xf9c1f280d50f6e)) (q (w 0x108447982131242 0xfb435889508427 0x3fc57243dd800e 0x2e043c684ed0532) (w 0x84c33785950d16 0x252431489511042 0x254c1ee80e50c56 0xf4449043dd8696))) (q (q (w 0x84a1eec21307ba 0xc5c49043ed87a2 0xc5e1ee8b9307da 0x287466189a51291) (w 0x106426d87d10232 0xf941e889210d5a 0xd2c4a983e907ce 0xc5c34a86eb0426)) (q (w 0x11ac07643dd9296 0x203c2d38b290cba 0x25444548595120a 0x1fec2948b2f0a82) (w 0x126c24287b714da 0xf944a580f30b0a 0x254c1f483eb07ce 0x84c37586ef0696)))) (q (q (q (w 0x55c4ab80591292 0xc5c1ee894d0d2a 0x84c398890a8427 0xd2e3688140862f) (w 0x136a1eec2130bc9 0xf9c35683eb96d2 0xf7449086b907d2 0x23ca1f6c9491296)) (q (w 0x1f4450e80d507a6 0xf74490894b0832 0x242c1f383e507da 0xf9c1f543dd8426) (w 0x253449a81bb07d2 0x175a1f5c9211296 0x24841f589490146 0x24d40dd83e907ce))) (q (q (w 0x84c48583cf129a 0x84c1e9890a87d3 0xc5c1f488f307d7 0x2484727894a862f) (w 0x277c109890b079e 0xf9c1f2848b0f7a 0x2c0a1f2c4210146 0x242c1ee85870aaa)) (q (w 0xf9418b81a70426 0xfc44a4421391e6 0x18c4319895312a2 0x23cc18b82130c5a) (w 0x2e74076421387d6 0x21442e2865d0d0a 0x86438282310b2a 0x10bc2c242198272)))))) (q (q (q (q (q (w 0x335402c80ed01e6 0x4e41e882b31132 0x8642ca8cab0e0a 0x16541af8298862f) (w 0xf7618b84e70272 0x33541ee85c501d9 0xc021eec7050b2a 0x16541ee807711e2)) (q (w 0xc5c09c87050462 0x3b41398b8e80ef 0x171432e835f0532 0x78a139c2310b2a) (w 0x1dc13987d90606 0x4e43828219062e 0x103c07640778b2a 0x86603b859519aa))) (q (q (w 0x86434283550d3d 0x4de09b85a68433 0x9ce205844701d9 0x4dc13983070b09) (w 0x4de40e80770b2a 0x1f145cb848d0b09 0x165440e813707fa 0xe6444c413780ee)) (q (w 0x86610c85950fb2 0x86409b8b7901d9 0x4dc2078076826f 0x4de2e280ba80ef) (w 0x59604e81650341 0x866109811b1b2d 0x67c31281611825 0xc42e181650432)))) (q (q (q (w 0x24ec464893d110e 0x9ce109872913be 0x17fa181c2270b09 0x2fe4680431781e6) (w 0x9ca1aac6131dc2 0x20ac0768b2906f6 0x18cc23d86150c1e 0x203c0ae42738182)) (q (w 0x9cc1c5836086bf 0xd7c02c893705f2 0xf3c48f81670c2a 0x2b243e742738182) (w 0x59c453838b0a82 0x15f41734399923e 0x24ec1bd80310a72 0x20ac07683991652))) (q (q (w 0xd544a385f904e6 0x183c4a1862d05f2 0x33d41e7835f126e 0x24e430a80590182) (w 0x2dea139cbf91a02 0x2de449d857d1d06 0x250c31385bb0cf2 0x35ec351869f150a)) (q (w 0x251c14985f900b2 0x3041e782f906aa 0x9ce139837503fa 0xb9e447811f1005) (w 0xd560cf89af07bd 0x6de16881b701f9 0xd7e0d089af07c5 0x26b45348c9117a5))))) (q (q (q (q (w 0x1b5c07643998146 0x282a1eec6110bd2 0x7121f2c00704ca 0xf940038ea707ba) (w 0x2ac26343dd80b2 0x43a1f2c0310352 0x1404289410f89d2 0x7ec0cf43e78aba)) (q (w 0x1e2430d41fb82ce 0x2ac43c41c98392 0x3c540da81b11302 0x70e0e1891a8363) (w 0x7121f4cc5b01d9 0xfa4308881d088e 0x45c1f5c5950dae 0xfa650f83e887db))) (q (q (w 0x165410888f10025 0x25e43e789248423 0x33d40cd8a4887e3 0xe5436087cd07e2) (w 0x160c2dd8327153e 0x16240fc85790072 0x183410888a109ba 0x3cc2f7808b0bf2)) (q (w 0x98c12e82651986 0x4456580690896 0x16541f48cd5047e 0x99a01cc3eb00ee) (w 0xbfc159821b03ee 0x262c51882991386 0xe40f284ed1352 0x16541f48cd51876)))) (q (q (q (w 0x28b44d48f4a8073 0xfa466a803907da 0xd7201cc5951876 0xaa40ed84ff1226) (w 0x1da439489310146 0x1c42034c2130dea 0x66e10985c307de 0x84c0d18e67033d)) (q (w 0x846114899a83cb 0x1a4a114ca7b17a1 0x99e598825d8ada 0x67a114c2290975) (w 0x30ea159c34f14a6 0x143c14c42ff806a 0x1c01c85950e0a 0xf4417f821b0462))) (q (q (w 0x124445f421b8e62 0xf7c13c84808463 0x1cdc3c787db0dfe 0x31fc4b9873d135a) (w 0x25f44f282311492 0x1ed444b88750892 0xe5445b8e870f5e 0xe6c045839d0786)) (q (w 0x25c44c388e107a2 0x240a13cc2131286 0x3a9c1ee827900ea 0x246427684e7100e) (w 0x165414c40758e62 0x4e203ac00700ea 0x86c03a8139882e 0x184436b818480eb))))))) (q (q (q (q (w 0x79c1e885670b2a 0xc141ee87311d4e 0x1d60038ea500ea 0x4e661d80350271) (w 0x1d6752800700ea 0xf0c4a18e870f5d 0x3cc4734185873a 0x225c1e78919030a)) (q (w 0x105c01784bf0252 0x60a0c2c1390016 0xf44055808b0062 0x3242bb8875116e) (w 0x258c44b83cf1232 0x187c27985288307 0x6d41b285390e92 0x1614203897d0f56))) (q (q (w 0x3543ba849b0836 0x1f6c1e8808b1492 0x1d044d68a6d143a 0x6144cd81830e7a) (w 0x258c0798c330876 0xbc0948897097e 0x1d44b889870232 0x264c20b80190016)) (q (w 0x2e61d82130272 0x6631987090bd5 0x73462882390295 0x1dcc3414183821a) (w 0x266c6498e850342 0x30342328604830b 0x3a14470818502fa 0x89439e8a550e6e)))) (w 0x53445b899b164e 0x9ec0d089ad0f1e 0x26b43c7814d030a 0x14d8342)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,710612040883680386502728474638),(2,3874194599633979097127),(3,1007731),(4,14794586003383372562438),(5,1080966723966746736),(7,16980516942),(9,98967590600843),(10,98967590600851),(11,810742502202245148),(12,4501537022726927597615),(17,4169319980767075581969),(18,623994323983012590088373002272),(19,127242025229758921382625287),(20,123707273224246),(21,940931148534693687421135446048),(22,15772065906),(24,15033630753),(28,15771811954),(30,673463562802440916150704545799),(33,15100739608),(35,2474746158742485949388903751614489),(38,4353724365611158675470),(39,4868357723079779336619114633625626),(41,128103306305670),(43,100955857970871642729218065),(44,207),(47,3501383073074167873625085761191209626340040750),(49,123708481183889),(50,64080706283422559432220811),(51,66497856892333821558685842),(52,3691700640901559968093359787335712),(53,309519165923789312967666040849),(54,76170591614836251503804438),(58,131953945698416),(59,15772426354),(63,507612241893141447603477659787),(64,16617317561419301641822431885672923142),(67,1393962649320538930688423243772140595269861393),(68,1139539912234213546),(69,1425454),(72,995412080043081874),(73,279805884528888647934802255904),(76,309512515798619631599745237009),(83,166584199856238),(85,15100780689),(86,1135039609933611188),(87,35667554925196912213024790),(88,1085496717980836020),(90,1139534414541709485),(91,1139527814250438770),(93,127555564011672),(94,16980050101),(96,12281446446),(97,36876591438790081330405408),(98,264946674421302480245042307086),(99,37782510891630619883995158),(100,1288072925815160849),(101,129206643695786),(104,66498631664601462463430801),(106,1504245711217672239),(109,554660008236503444125805297800),(111,10551947481162623344662),(114,235303676592238),(115,8117481711128026448011),(116,1080977170468036632),(118,14228750536),(119,1360506088666468073205867828372196665936068640),(121,14832746610),(122,127242468005662085500534803),(124,123314123386405014953541657),(125,8855432565811024363635),(126,36876591425279282179866656),(128,139103322218696),(130,134704335569011),(131,7748434236364347834515),(133,292764215570276366),(135,7859114700806605160595),(138,954879131560116373),(139,1917051),(146,14462490561363849658374),(150,113811735601266),(151,1080964526017429616),(155,110513133781144),(156,15771689074),(157,1139543211910078497),(158,4058720595962793377809),(160,132506252378321),(163,1441187618846343197),(166,343044505860537508040349010746022664814606),(170,36876591411782778559782982),(171,16980385906),(174,112163609329778),(178,1288079526508888075),(180,1825580289944514897476308764278790),(183,117269494288334069109948482),(184,623988277582909994478114914452),(185,138554640146547),(186,102264984453263),(188,1135039055814598703),(189,1080977165501472815),(191,9298240005718076661856),(192,123709018407069),(193,8301796027828255506579),(195,139101979770994),(196,1085491215723929633),(203,1382802750975056111318139732779841349853913116),(204,11843318662559813140528),(205,91302018075489950276384713516491471264828726714826777),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(215,1139509673315336306),(216,138546786869273),(219,36876591438814820677648401),(220,747778050270777577357435068458),(222,1135035762783256687),(223,2398342468350481932302),(224,8265132239754171080737),(225,11806208971939372015633),(226,139104060293234),(227,123155503128600),(228,34155733486830477442940945),(235,139103053611165),(239,13651140118578511626275),(240,52178486683627208446127590441239322671),(241,91819019944070),(242,122414291183444772698456086),(244,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,126035128894307208792604731),(253,36875595075916021021016086),(255,139104395567159),(256,9335106467319728701647),(257,23757471843),(261,1324083581899038726),(262,1080966173405634672),(264,1080965073961107568),(265,67),(266,127558516924591),(268,1841990940970115082),(270,294649376460740778028737757198),(273,927841588460568591),(275,123709286916241),(276,1139543212648317134),(277,1382800026556064457905028199057750219362140188),(280,1058462474557333643),(282,1288131758478589974),(285,1999017),(286,131951059410991),(295,10994520702001000833034),(296,10994736874783114616842),(297,10994736881380184383498),(302,76170886933893068560138355),(304,1008892086827352125),(307,623994626140761609736207597683),(308,1053937981860438154),(309,1720343),(313,130307899973696),(314,60486364449180741304786930597185806368),(315,1085495068646342832),(319,302092130372176610940256731158),(321,1080987069696835665),(325,5111761499046524724092959772114960),(327,76171182140358783877128334),(328,279805884528870633537433624608),(330,123705259122711),(332,124258908258418),(335,11806749441829015871520),(336,37783285704421861342175264),(342,53175407670547263426865714277548105760),(344,8264934056631018258465),(345,35665377961693285567381526),(346,123705595469969),(349,3501383070581053986107205716584766583720722438),(355,309519165923762285324668370958),(357,98967590625448),(358,35667370372187782130171929),(364,16174686383),(369,5756032738067560767504),(370,131953275027600),(371,4543636121866508355864078164688922),(373,15704481843),(379,15168249903),(380,1523835),(382,1080966175620202557),(384,1058470170803470504),(385,123709823811729),(387,1062978719508447346),(388,819754100241612915),(389,15637864601),(390,837769598262722675),(393,139102315233394),(394,9298086840439994327101),(395,16980230258),(397,309514329630138468605683433504),(398,170161456581011569414705721242754954313760),(399,1499182),(400,1080966172600033338),(401,272379150766126104626415747086),(402,132505111167090),(404,139103992987762),(406,6288057064647607969753542150111254),(409,11806740428032691372064),(410,4280053947442429280310920821751923),(419,6715425585332478730355),(421,132506252353650),(426,2398346976348357214230),(427,4746638506655829155805977047678990),(428,15571108014),(430,71946696584522930836057815901683318798),(431,2398328957551801221134),(432,4501537022175023988762),(434,12986944727088460570656),(441,113813144912019),(443,6752269527285920612497),(445,1499289),(451,594267439663528267238825902128),(452,6863022055920292274234),(453,102265050890273),(454,1080963973576777782),(457,123709890822301),(458,10469916705),(460,15237506044278776127520),(467,101716369694873),(468,309519165923766794971609792538),(469,57495885444595850154701056089455714337),(470,113260167282721),(476,276878198174161652819479450289467636353755606197534754),(485,1135011022429913265),(486,4353927047386203684878),(493,7600900817820719300686),(495,1441187618913452064),(496,12147957874),(497,1441187618644951072),(498,10201079841),(499,1135030266232406166),(503,302093036955887874669195558937),(505,123157785567328),(506,1013397887357427826),(509,100955857970871642729218062),(511,4612167956919938048017),(512,309521886412756851503273320474),(513,132505379938449),(515,179225227747334),(518,9335151500564874297500),(521,1013426478417846350),(522,9335137998013873062076),(529,7464206541842138004810708526923810),(534,9298244509314483101810),(537,132505111232681),(538,623984046342262075012954841120),(542,766339072451075684604239362189914676888382997968072097798),(544,20771479611373918284407259527203119136),(545,2535593389066406164736285002391578),(546,132506252058738),(548,139103321661585),(551,128656887890123),(553,98967926169768),(557,12322933991431280402446),(558,12322920488329584156742),(559,2525646196587185198306931844544603413999664969540528521248),(560,132503433551986),(574,302090920856209824533436432410),(576,1585320401323098144),(578,12322920481182758551622),(579,12322920481182758551566),(580,12322920481182758518798),(583,7416298266895443984529),(584,116562259992721),(585,98967590600871),(586,1135035762783248462),(587,4787223137138765071650748412035208),(588,123705796829329),(597,6641625099886482169889),(599,1022662088029662530512739385376),(603,1445708812874547232),(604,114363102478351),(606,36876591438811523149586480),(608,115462412763250),(614,1855536378965262368),(620,94905289075256004283162674),(623,57491443542417847953778846112267059206),(625,1522266157712302098),(626,1522279351851835410),(627,14295916658),(629,35365286459720864111280180),(630,14161174642),(631,116562393710707),(632,61057211016662830317445259),(635,15570755737),(638,113813212414094),(639,302090617443996643330334392343),(641,132503232151720),(644,294649376423847289880915927054),(651,71946960255851707353657124652480479264),(654,123709823811791),(655,7140235161609678654624763700576270),(657,8117288054694178029595),(659,7707939643711617773671350822092860),(660,12765696388745191374922),(661,940872213031940002235445379123),(662,12766097225604768948250),(663,12765696388745191309338),(664,12765696388194831515674),(674,309519770017737200168606105614),(676,9335106467318923386994),(679,1562802403186180128),(682,123709890470003),(684,623977999425785753325233504278),(687,8276094665860160089353458796740640),(688,309519165923766780676683456544),(689,114912656818325),(690,1974329),(691,129758144053362),(692,12214255649),(693,3579082725447983906838),(695,302086689431369227345536303136),(696,9298240006262598221958),(698,10470162465),(699,1288079524898250777),(700,16443154546),(701,1585320401323032608),(702,1080977166776803392),(703,911230258777000025374033780768),(704,8855274878243026100282),(712,23757406307),(713,15705333875),(714,15772442738),(715,11806479192865622130736),(720,1085492319867248754),(721,134155586912370),(722,827016490425324027076103684110),(723,1062978719844016334),(730,36876591425294127935930394),(734,197919140020264),(736,1085496718383653069),(740,1414199006430904349),(741,1085497267736461485),(742,16174940329),(743,10201727009),(746,11806479192865622130720),(748,134154512908402),(750,11806425149670160719904),(753,1531950),(755,810745251450986635),(757,1504246261309030447),(758,626446022704158281875865084041),(766,132506923155570),(767,16980344946),(770,277331515939561726010775109666),(771,307042076882487431396084695084),(772,495511276319016552322296805891541039661099),(782,14295687315),(783,12987070831177367224352),(784,1135039063399415980),(785,1139542662825083061),(786,4501537039216447504398),(795,2535603291982294453977864919719968),(796,1080984870673580113),(797,20771662180298961502388160993769775136),(798,13577312605488510992464),(799,13577312605488510992432),(800,13577312605488510795824),(801,13577312605488242360368),(802,1067481219825541326),(803,4300328926383309274431919636971656),(805,100065759412247),(806,123708950970525),(807,3357676757270472687630),(808,623994323613987615729839890464),(809,940939013525403965817992208413),(812,33247231138523453776379918),(813,12987016787981637378080),(814,1058470170803372146),(816,139104396083425),(818,36876591452328371358941234),(820,134705409843314),(821,2398328957551801188366),(822,528181378281776873853403463729148384788512),(824,1135041810500321395),(825,842271545871089778),(826,1585320401054597152),(827,16980549746),(829,14020088513050675347548),(830,916113412504581402556717522997),(831,37783138157505163483897870),(832,4125806662055278611473432932578596793771950114),(833,14020088513050138345532),(834,16443416690),(835,14020088513050675347516),(836,1062974317032202355),(841,138554036093043),(843,213862998491190),(844,35665377961693285567348750),(846,16376070313),(850,68006025366425663868977166),(855,15704481907),(861,13355924648408021327914),(863,767611684758361278896310435880),(864,138550948626493),(867,37783433399998032458252348),(869,3394610782212651966506),(870,3579064711049474424854),(871,14228701299),(872,16174981234),(873,56826413324833400894414988),(874,134705007009907),(876,8265132248550264102945),(880,1139540463667871925),(881,594281947732747471301391278134),(882,6490995067489196742456742148243488),(883,4868288370328578165624912596033568),(888,35968457975834282608156704),(890,233104653336686),(891,262473513392659557448776220682),(892,1053921485226065969),(893,37783285790013895976951867),(894,36876591438807675395760160),(895,1441187618913386528),(896,4353724365611024564249),(897,14351864145614343323654),(898,129208187142258),(899,14499438098204019736582),(901,14315123789751604543522),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,1228883),(906,3449143),(907,1080949679992578107),(908,114856808354456190638047291),(909,3547451),(910,227057339383918),(911,1053965470590263392),(912,4501537039216044851214),(914,3481873),(915,37783212025546252755623965),(916,237502699847790),(917,14647165183078376472610),(918,138554036166771),(919,710615365872289090911743508506),(921,1085464828653699216),(922,14020088509750865256508),(924,309519165923766794971811274812),(925,3023135),(929,3514655),(930,36876591438797776032579601),(932,14499591248083033849922),(933,30226429389155004641198104),(934,215512265932854),(935,16174940333),(936,230905630081134),(937,10884029392041627942946),(938,282282671080404632232341659680),(940,309519768837001462063827255318),(941,279807698175818435469169262624),(942,3219755),(943,309520677302469796687564628027),(945,3350827),(946,66496713050082214595928203),(948,3481903),(950,3547439),(951,34155991763780352463994912),(952,1080992565912526906),(954,100949364703452945466384398),(955,111225787599531549674766416),(956,3547447),(957,37782879822005744863281181),(958,3383611),(959,3416379),(960,32644945066126123295170586),(963,96722920790031218923503648),(965,3350845),(969,2398346971950310670350),(972,3547457),(973,228706606825582),(974,11142342363015744405542),(975,224308358955062),(976,14647165200672710262850),(977,4353913537139225280591),(978,14942313105852063088706),(979,15052993570294320398402),(980,3187015),(983,292766964819116057),(984,3219787),(985,62266099726595083441799190),(986,2398346971400554889233),(988,1135035761172635702),(989,3514703),(992,34458075586179676921987090),(994,124259646742642),(996,15101198369),(997,129206173704365),(998,12483526683),(999,36875632109028400601186318),(1001,1080977166776877137),(1011,3219811),(1012,3285347),(1013,3285357),(1015,7342856270845887706040300701597738),(1019,1139535512979595432),(1020,3383659),(1021,3416427),(1022,32342381650910976496230442),(1023,13288988841),(1025,4501537039216447537174),(1027,1080944184179867760),(1028,15168348274),(1029,747946132074413630464809678271474394627033466932473970694),(1031,15772229746),(1033,1139544862318485724),(1034,37782510824073876493189162),(1035,927827290380279867),(1037,309520677413186298723403530290),(1038,129758144315506),(1039,3449203),(1043,10551947470167238508569),(1044,36875632109028400601186326),(1045,1646707),(1046,37783285790007848596078624),(1047,37783285790007848596013088),(1049,517249969381996858393991276495674932789314),(1050,32342160285472444838887483),(1051,37782326473739374294351901),(1052,8634004010904221769771),(1053,9335133469124001595504),(1054,124258706964654),(1056,14027399283),(1057,302093036955887879617400537105),(1058,12282126450),(1059,109412398870107956041179215),(1060,11806208973589042167833),(1061,272366455901177885670498369550),(1062,1288072926284955665),(1063,16174678130),(1064,1099007516862759026),(1065,115460936196248),(1066,36876591425296876513656864),(1067,86446460676180006767288352),(1069,7018179236681074962464446951866442),(1071,13577312602188096602159),(1080,102265050603547),(1087,13577312602188029493265),(1088,292187098679285145366935371805),(1096,36876591425296876782092320),(1097,139104060145778),(1100,124259109650546),(1103,279807698323392388059114111008),(1104,8338874179505261527154),(1111,139103859122397),(1113,36876591425276533602140186),(1116,1441187618913443865),(1121,819735405792378934),(1123,837749804301860922),(1125,6775141881294957427093696311558214),(1127,36876591425276533602074650),(1129,927821796849270862),(1131,80273610948698),(1133,1008886590141939745),(1134,8265073670418691309601),(1137,4746638506658633277094459983134752),(1138,36876591425279282448302112),(1139,139102986403954),(1141,1134987379708313724),(1142,106394770293986003725320208),(1143,139104396075177),(1146,111225344864161880372420625),(1147,113262180548635),(1148,104576584884154602153959483),(1149,13578424996245872812077),(1150,1053955574985515066),(1153,129206173646962),(1173,71334740861516985543000203),(1176,4501537022175023988758),(1183,10470211617),(1186,302093036956032014048943144986),(1194,292764765258956817),(1199,139104597278893),(1209,436899197002948622),(1215,4243246565901516333082),(1218,102266795638811),(1220,33248411874279150472871953),(1222,4353927047386203684886),(1224,33248411874279150472871950),(1226,1017928976990388338),(1228,557129238669591922964911570999),(1230,8892393617848190492787),(1231,138554640064627),(1232,16980443250),(1233,1135041810433212531),(1235,1288131758478589966),(1236,124257364500594),(1237,37783101309056862374191133),(1238,3383583),(1239,2629919),(1241,2842945),(1242,113259563843727),(1244,1135035757279961163),(1245,36876480744811541320515610),(1246,1008908577555570715),(1247,91302018075499478680611890929185724726762697534947346),(1248,3383599),(1249,129208186880114),(1250,1585320401054597185),(1251,72842392754699580916326432),(1252,35667554925214502788243470),(1253,596724882368858703393970421792),(1254,36876591425302374742835242),(1255,1860051525008474171),(1256,37783285789990254262222880),(1257,3579064711049474424846),(1258,139102986281074),(1262,8265132240304329556001),(1263,3547423),(1264,37783285789990254262239274),(1265,11806425149669892284448),(1266,1080949679992873053),(1267,2482463),(1268,36876591425279282448367648),(1269,1139543212647899305),(1270,1288079525166710798),(1271,10551974509357860085774),(1272,130875075059018915121586190),(1273,11142315338119512449038),(1274,15033565217),(1275,279807698323392388059114176560),(1277,20273120532430232182430087198347100177),(1278,33247231138525652799668238),(1279,594273483849850400382780702746),(1281,1253511),(1282,2629947),(1283,4169319985712998858769),(1284,1139543212648366288),(1286,302093036956031999753815719961),(1287,36876591438790081061969952),(1288,3121505),(1289,1288072927291588630),(1290,36876591438811523149332527),(1291,3514721),(1294,3481935),(1296,111225344864161880439529519),(1297,24181431311148993462222862),(1298,792352958149339777467081490464),(1299,3121473),(1300,3383643),(1301,2892123),(1302,16912957563),(1303,950359589014364275),(1305,302077016844076552413734240282),(1306,62266542547532047360458784),(1308,51685637288420236104777742),(1309,15033663521),(1310,594245071879327059109264850984),(1311,343044507442817996288361622658005191819312),(1312,139102986379445),(1314,1135020362305347662),(1315,1288061931168702478),(1316,1080977167783157775),(1318,544750443661985150461935739019),(1319,138554639982707),(1320,302093036955887881816960663577),(1322,3416445),(1324,14315123807345938333762),(1325,1135034659513720947),(1326,131955220668480),(1327,594274089530533616215502471304),(1331,1139539913509404845),(1332,3383631),(1333,16174915760),(1334,3416411),(1335,104579868472162513561706555),(1337,2744607),(1338,33248411874276951449616401),(1339,1080992565644091446),(1342,39881383643386212112642274720402063392),(1344,131951059927073),(1345,113257147269167),(1346,113261375512640),(1348,1058459725174530187),(1349,6774919089568276229852973167591478),(1351,9334975834338937225364),(1352,33247231138525652799635470),(1353,132505111175335),(1354,1288072925882269703),(1355,3481969),(1356,131957100232815),(1357,129758144315435),(1358,1008892083807191054),(1359,138553498763357),(1365,6494024117452704669832),(1366,97020798561116511823216690),(1367,132506923147409),(1369,309521886338902306919098548256),(1370,15168036999),(1371,3121463),(1373,2028404386284037923462673126735878),(1375,2170465435547780508135207559380998),(1378,15237506044828867362833),(1379,13577853090225319968822),(1380,37783322706010695080042525),(1381,129207784136843),(1383,139104060407989),(1384,11585073225236054728730),(1385,11843372712352948256828),(1387,134155989328025),(1388,123709823361177),(1389,1080959577744744497),(1393,66496823744058005826723980),(1395,13893181590),(1396,13577366650333239574576),(1399,1900661),(1401,1288061932712206361),(1402,837728358858350635),(1403,1080943082922696719),(1406,860217),(1409,12282200097),(1412,15101173920),(1413,139104060407869),(1414,37783285803501053144326176),(1415,411079378153817808309071771250501725012002),(1416,34156139369260888915304480),(1419,8154384215269987958920),(1420,16376422610),(1427,11806479192865420607517),(1428,1080987619922919581),(1430,9003002016999626956948),(1432,16174940336),(1433,1288079525166710806),(1435,12765628834750780792861),(1438,134705342521527),(1440,12765709902292852490266),(1442,262466865186225991416331452422),(1443,13577312604388730871887),(1445,3874140545991747928098),(1449,123705796771985),(1451,1053965471932342368),(1452,86445796998753055089745952),(1453,16174735529),(1454,139103321718941),(1455,11585037213481465954351),(1456,15237560077027937501226),(1458,10552465453942837608470),(1459,1720455),(1461,10403102867),(1462,106390084321065885076414496),(1464,132499137585207),(1466,111225344855148633803726895),(1467,371418888081810406074466517006),(1471,1851561),(1474,16175169744),(1475,1999089),(1476,851282596570955932),(1477,932325396946477102),(1481,3514715),(1482,9003002017000365203609),(1483,1062978719843991756),(1484,16980345013),(1485,129758144512075),(1486,15101173963),(1487,96718234826095207838384153),(1489,14295441555),(1491,123616834470152191827386402),(1493,104580717400700518633308186),(1498,2535581008154634621428875781341216),(1500,12765709907790410670109),(1504,139104060121269),(1505,1384601),(1508,10551893424772149936153),(1510,139104597319901),(1513,1288072927291637782),(1517,544757697290793403921059741836),(1522,1139544860908806301),(1528,16980517077),(1532,1499305),(1533,132506923172013),(1534,309519165923712737481087778833),(1535,819713961355730998),(1536,12322934001327489499150),(1537,15089733922307694616582),(1538,11806353092076122865689),(1541,680007),(1542,940931148534693687421135396896),(1546,1851593),(1547,117269494144196338226946082),(1549,132506252443860),(1552,14942272563556993163270),(1557,13289054361),(1561,131957100494959),(1563,15168250022),(1565,1228935),(1566,132505379643537),(1568,122105197422654854925770786),(1569,1288072926284922897),(1570,819754099772031030),(1574,679959),(1576,720662262310920328),(1582,127558516859049),(1584,279807093454708262015361998880),(1586,1499271),(1591,139102986313901),(1594,1139539913106604205),(1597,11806479192865622065184),(1599,1288079523354746894),(1600,139103791669429),(1604,792727004046802990),(1605,35969712453515984687718432),(1607,111229513841833338821271623),(1609,1080949679992610849),(1610,1139539913106366621),(1611,114363102011527),(1612,8855279414832968810608),(1616,8265082710607321956496),(1617,98416425255046),(1620,10469720097),(1624,76171182131344440615600298),(1628,9335151502765642449052),(1629,128653330300961),(1630,11031603344631304355874),(1631,11437499272096421175334),(1633,1695894),(1636,131953878499355),(1638,16175087782),(1642,129207784546474),(1643,113259361722383),(1649,927827290380263451),(1650,1080966175620202523),(1654,12987016787981905813536),(1657,114852565085400332491038749),(1658,113253993013263),(1664,98967590600768),(1665,9298244509318241452204),(1666,58829174300736),(1669,1139539913509036205),(1671,115460935975058),(1673,8264979100320718872634),(1675,1139543212648366256),(1676,12322906976431257542726),(1685,13355929156955920621615),(1688,16175169712),(1689,16174784685),(1693,16980517033),(1694,16980287657),(1696,16980517045),(1697,12765628834750780792858),(1701,15168037033),(1704,9298244509317838848174),(1707,4787193422950786419182440184782988),(1708,16174882999),(1710,15101296721),(1711,1085491219280551951),(1713,1085491769305907352),(1715,1139539913106628796),(1716,8855364996965891448886),(1718,6789217058629136621704),(1719,927841582420713487),(1723,128656685785152),(1725,1974456),(1727,71335294173751263511289996),(1728,8707921672960638042284),(1734,124806650757288),(1744,1558296054712647739),(1745,11437499272096421175318),(1746,124806986391724),(1750,927840490828922958),(1751,16174620825),(1752,10469466139),(1754,1085491767225467048),(1755,1085491767225417775),(1756,128656685785178),(1759,1044959370579083311),(1760,1139514620849135674),(1761,128655343706227),(1762,1008905284121591904),(1764,272374313882111892612714856462),(1767,27587070081730625902063692719007721929571882385414),(1772,13577312602188029632529),(1773,101716973510795),(1775,1008919572671488015),(1780,128656685785135),(1785,52895891710510119625957409),(1787,10551947470166701637649),(1788,6126025545815589565057008316809254),(1790,123315045737123898500644930),(1796,14351864159359312551942),(1799,123708950970513),(1804,14351864157160289263626),(1805,37782510941179011878092822),(1807,4295409710),(1814,11843327642267988451354),(1822,14942159963120948363279),(1829,66497856761726133561598091),(1831,10551947481162623344672),(1832,123709823328401),(1834,16913350779),(1840,128105319366710),(1847,16980025497),(1853,131955220668463),(1855,104576695564622343550132250),(1856,1134986277444886544),(1858,9298239962829606625341),(1859,131951865233435),(1861,37782879876059934501347342),(1864,1080947480969617441),(1869,66498483964537087903039633),(1870,16980287672),(1874,131957099815024),(1878,7859141725703172726920),(1879,16375947417),(1881,1080962878159519856),(1883,10469777441),(1884,139104395854029),(1885,16174735513),(1894,138554170097787),(1896,747786513489713412628992614414),(1897,8855491099955487432747),(1898,10552672619530864033806),(1899,927843781712404495),(1903,98967590600794),(1904,16980041909),(1906,9298240005716868702286),(1911,138550948364315),(1912,8117414155483744403483),(1915,10552618576334530281486),(1918,1058470170803527819),(1928,837755300987248698),(1931,1080949682677350433),(1932,581655),(1934,114852565058373787260248124),(1938,102262836568097),(1939,123159127375905),(1940,657601420891791393),(1941,131953878589552),(1946,1085496716705276043),(1951,1080980472493310064),(1959,13892665478),(1961,9335137998015013961932),(1967,1135039612953796816),(1970,76171182126832591563128891),(1973,128657893703713),(1983,15033122849),(1984,11843219566322291957792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c3a18297148d 0x22dc49780e5070e 0x5f64a18c9305fa 0x2a64053c0a713e5) (w 0x1d620c2c08b1326 0x79e1b6811f0366 0x70a10dce7b063d 0x12dc2ea41c386da)) (q (w 0x3cc2c342798a72 0x144a14bc64d04f7 0x30ca17fc12709da 0x4b44b1430580ee) (w 0x275204cc9710132 0x24bc04c899b0aae 0xdd41bc83cf1d66 0x73c43a8943034e))) (q (q (w 0x1eba04cc367052e 0x2f9436e8cc9073a 0x73444b85570cee 0xe943d743279286) (w 0x266c1e8892f1992 0xa544aa808b064e 0x73444b80991232 0xa5c0e788751286)) (q (w 0xe94108409986ce 0x8443da831e8423 0x250c0d3892f1992 0x26414b81cf10ea) (w 0x25542f14327879e 0x250c44b836d069f 0x246414a81cf10ea 0xde614b81cd064e)))) (q (q (q (w 0x24bc66482110f5d 0x264193891906f2 0xa5c0e688971286 0x21d43da808a8133) (w 0x8464a180ab07a6 0x84214bc1cd0c99 0x250c4978cc9074a 0x2bdc1af4211879e)) (q (w 0xf2193c08b15b6 0x1c9412387030c72 0x258c73d89ff0e16 0xc641b887410742) (w 0xc9c6fb87b500b2 0x38c1e9808b15b6 0x250c4b8898711c2 0x21d444b8cc9125e))) (q (q (w 0x266c1e785570426 0x155c56c80ab0422 0x1262108c2111336 0x8445408327834e) (w 0x144218858a8423 0x49c028cc510306 0x60e00681cd056a 0xde604c85550b0d)) (q (w 0xaca1c3c05912c5 0x1a544978cc905e6 0x73c1a7887487bb 0x225c4a1836d07ba) (w 0x60c14a8379034e 0x26604c82111232 0xf44497871715a1 0x1cf43bf80991d0e))))) (q (q (q (q (w 0x264743819f0307 0x84602c8e7a839f 0x3a1c40181cf0116 0x73e34a80070132) (w 0xd3e73d8a490e41 0x2640e78c931285 0x4640e88b52839f 0x22a0e7c1cf052a)) (q (w 0x6ac1b0884d0306 0x22dc4b181cf10ea 0x1a5400380991d0e 0x3600680111e9e) (w 0xa847698ac90d95 0x25c418f892f0a82 0x3a144cd8c93116e 0x12e40a641839286))) (q (q (w 0x12d40c185d3088e 0x324c0038e8706e6 0x25c44cd85411286 0xf3c008812f116e) (w 0x60e04c800d1232 0x3a1c0a68a49063d 0x266c2a089431926 0xc7a0a6c8b712e2)) (q (w 0x60c4b1814d0ef6 0x1c45b83cf125e 0x250c04c899b1926 0x4020a6c00d1232) (w 0xc0c0a6c14d1056 0x60e00689190c3a 0x2640e9814d0b0d 0x126c53a41ab8306)))) (q (q (q (w 0x14742c289630436 0x14545d1814d080a 0x4bc0c188750356 0x3448c89431926) (w 0x3604c8e870022 0x1d4795412f85fe 0x10ec30486ba829b 0x67c0b282188307)) (q (w 0x60c40089df0357 0x1f1c3f487eb0406 0x14f429f84e50f86 0x38c5dc8b370a62) (w 0x225c74388b711c2 0x3a9418280991e2e 0x3403b89930876 0xc7a0c1c96312e2))) (q (q (w 0x31fc48c81cf8146 0x60c3ea89df0aee 0x3c5c44b88b712e2 0x60e09789630132) (w 0x3a142a4820111cd 0x3a1c48c87af073a 0x60c09680771286 0x3404c812f112e)) (q (w 0x59404784b2801b 0x5bc3d08e190f7e 0x144a047c2130a6a 0x115c2974099824e) (w 0x15ac39e87c114da 0x146c29c819f1052 0x225c4cd81b50a32 0x46407f81270626)))))) (q (q (q (q (q (w 0x25c44c380e30a26 0x534276800d12fa 0xe743d7894281ff 0x187c299899b11ce) (w 0x67c4d687db0902 0x225a096c1b5023e 0x13b407f812d0132 0x25f44b888451232)) (q (w 0x13b40834099801a 0x41e1098abe81ff 0x1c32004c2130011 0x84c387412d8426) (w 0x60e10987a4825f 0x1e9a100c21314b1 0x84c3a4421b8426 0xde6109870286e7))) (q (q (w 0x20ca1f4c2130e0d 0x84c27543eb8426 0xfc61098c2087db 0x373a205c2131805) (w 0x84c6fe44178426 0x106e10984408833 0x3862210c2131c79 0x84c55d442f8426)) (q (w 0x11061098e088863 0x5a2223c2130c0d 0x84c1ae41698426 0x3e610980f886bb) (w 0x26fa22bc213095d 0x84c40544658426 0x3be10980ee88d7 0x145a245c2130e95)))) (q (q (q (w 0x84c2af44af8426 0x21e10980868967 0x10f225ac21313f5 0x84c15d443d8426) (w 0x5be109816e8577 0x65a040c2130101 0x84c22f41978426 0xf7c1b3869c8427)) (q (w 0x250c24087e50f32 0xe741e1883b13ca 0x164079445f8cee 0x117e4cd845f11ce) (w 0xe1c045843b0731 0x264a25bc5951326 0x12e621b843b103a 0x17e425c83990115))) (q (q (w 0x10ec77e89928733 0xe6433d44bb886e 0x15bc26e85a30cf2 0x20f440389630976) (w 0x12dc4d483cf0016 0x29543ed85390d56 0x84422f861f0fba 0x250a108c3d10116)) (q (w 0x16a405d43998376 0x1654134445f83ee 0xe741e8839b08be 0x266c33c85391566) (w 0xa6418985d90022 0x24644298d0f06da 0x1d444b8e911286 0xf3c5b38c990a22))))) (q (q (q (q (w 0x9c4109824e84d3 0x1ff460283e31a32 0x28a41018799143a 0x1d8c3f687d50fa2) (w 0x10ec07c81830a52 0xe4076899308aa 0x261c28a8405081e 0xdb428d851911c2)) (q (w 0x201c02a81310a72 0x246427384ed09ba 0x11ec07985ff1336 0x3a4444b8075079e) (w 0xe1c00583831286 0x60e3c783de80eb 0x21d43de87990385 0x161424d84c9090a))) (q (q (w 0x246421d83d10116 0x3b44b180f3060a 0x103c02c83cf1326 0x25c44a188970072) (w 0x144c2738515080a 0x960e680248387 0x55c1e88b090116 0x145401c840f01da)) (q (w 0x1640e1851309ce 0x16341138a808387 0xe4c1ca4213834e 0x70c10980f315ce) (w 0x25f20e1c51309ce 0x29242f142138732 0x17fc4cd853916ee 0x30cc079897d029a)))) (q (q (q (w 0x258c01c89930876 0x70e4b881c300b2 0x69c012800d0261 0x3cc2ff80770b0e) (w 0x17e425c8528801b 0x128424583eb09e6 0x29543ed83650af6 0x2f4c39e89ad14da)) (q (w 0x14e408c89870266 0x9a47438098804b 0x266c01280750262 0x5344b180f30bfe) (w 0x344be82130422 0x1641e8808b0016 0x2e1e789710386 0x1dd2006c17710e1))) (q (q (w 0x18ac47a40258c5e 0x266314877680eb 0x29320a6c6350dcd 0x2d5c1ab41c38022) (w 0x22dc0df88748423 0x233a0dfc943125e 0x25fc484424f82b2 0xbcc5b04269923e)) (q (w 0xf7c3b88a770f1e 0x26b4266431393d2 0xe1e0dd894686af 0x144426e89b90ab1) (w 0x17140ae84fd12ce 0xd444d81b10b6e 0x464094802f006e 0xbe09c86eb1876))))))) (q (q (q (q (q (q (w 0x266a01ac0a30115 0xb6413340378c56 0x284c045415d8b7e 0x5f6672817c8363) (w 0x6cc4be82b5112d 0x250c6498a810376 0x22cc19d88028367 0xad671686fe84cf)) (q (w 0xcee1b6811f07b9 0x11aa22fc05b0ded 0x1e3c3bc824d055a 0x273c39489bb079a) (w 0x1644b18c3301de 0x264c34a88e1130e 0xe841228312849b 0xcdc1068993049a))) (q (q (w 0xf7409189710d2a 0x14c2126c92f1992 0x4640d084830e26 0x330c4b142ad833e) (w 0x2e4c4b8820d055a 0x1e0c3a1819f0232 0x3324497897f15a2 0xab657a8940841b)) (q (w 0x2282189c57313e9 0x325c79443dd8b2a 0xea23dcf35098a 0x3ca402282170252) (w 0x6d40e384111512 0xe64316808b0ae6 0x18b45c5831308f6 0xee189847b0732)))) (q (q (q (w 0x206a022c0a91be5 0x2bbc0a28335073a 0x251c17985150a22 0x71c37781bb123e) (w 0x83c2b480d7036a 0xf442ca830d0b1e 0x183c2fc8d1707a6 0x98c15b85ab0c92)) (q (w 0x3adc02281a700f6 0x22c315839905b6 0x15cc01d8f270c66 0x19142d840a98626) (w 0x1ec06e80a90b4e 0xb6c02281a71d6e 0x18cc045862b0732 0xc4c2b9803b1e4e))) (q (q (w 0x1a0c55b832c8153 0xf9c1ce8119070e 0x1d940c585f90a66 0x226456585a71ea6) (w 0x100c08980a90b5e 0x3742b482050996 0x98c03d83d3056e 0x1bbc37681a71e52)) (q (w 0xf4475b81b5038e 0x18ac1cc82db008a 0x3c9c319808b0626 0x2ad4054c5730076) (w 0xec79386330116 0x17a469841298ae6 0x2a410b82b70252 0x22c1cc82db008a))))) (q (q (q (q (w 0xec79386330c56 0x247a01dc5730626 0xdfc0a840458376 0x36bc34885028153) (w 0x36341804129970e 0x14e41ab89ec828b 0xc642128b4a836b 0x1f6c37f83e30cb6)) (q (w 0x28442bd41c78f1e 0xcbc5c3420f8cf6 0x59c23e8936842f 0x18ac4b8430d874a) (w 0x47c159431392b2 0x266c3158966865b 0x85e10b8d7a866b 0xc4c29c80371489))) (q (q (w 0x121c22c8890806f 0xd5e07287bb093a 0x137a219c2df0865 0xeda22cc1a10142) (w 0x3e4040878b03da 0x7b608e85390a6e 0x101c21c87a90401 0x1f6c5348489090e)) (q (w 0xf7c16481ed0af6 0x68c08e813507c6 0x1e644ef816513da 0x128c4b9851b0a32) (w 0x16f42238b46823b 0x71a0f6c2cf0592 0x1bfc321864104fa 0x26b4001878f03da)))) (q (q (q (w 0x1ea43f981a1080e 0x8041b985390a42 0x121c01283650af6 0x1ef43f288190912) (w 0x128c28d8519023a 0x346422386408007 0xeda08ec7bd1032 0xf8c1b781351666)) (q (w 0x4743cc89df0dfe 0x190c39d819e823b 0x86409785bd02c2 0x101c08e81eb03de) (w 0xdcc3d4878b0fe6 0x14ec29b816f01f2 0x128c28d85190a72 0x47600180a1013a))) (q (q (w 0x7ae2bd8a2b09bd 0x3d608480f50e7d 0x24742fc8539041d 0x173469d8d310936) (w 0x35ec05d86790466 0x42648c8e61170e 0x2dd428c851b088d 0x1f9440c865b0af6)) (q (w 0x128c05182c306ba 0x16943e9848883db 0x24e40b3891e83df 0x68404784588403) (w 0xde40b7408f9006 0x12142438021083a 0x860b281610a42 0x245a092c3e90249)))))) (q (q (q (q (q (w 0x128c047420f992a 0x2e4c3a1849d0942 0x22a047c69501ca 0x47c498427d8586) (w 0x1a5405743b78d2a 0x10e6021888e87d3 0xd3c13f8ed70e41 0x256a13fc6951cf6)) (q (w 0x29c493434f80b2 0x249a053c97b0e3e 0x12642e74045808a 0x116650181a70352) (w 0x116622c8a030061 0x26021f9cf2507e5 0x4441e54387870e 0x11ee03d87650322))) (q (q (w 0x161c07988410725 0x140407644838c9a 0x12e653985ea896f 0x6a60d384990351) (w 0x229225dcdb112fd 0x18ac1d641ad835a 0x15a40d684bb097f 0xe2c3608b031926)) (q (w 0x6a42248327072a 0xf641f441a989a6 0x69c24141ad92fe 0x23e20d4c1a90aea) (w 0xc9e68c87b714da 0x11bc2398ae309dd 0x1d9446d438b87fa 0x3b41f3861d0226)))) (q (q (q (w 0x28ec22c81a70716 0xf66018812b13ea 0x13bc1fe899f09a9 0x3dac01c83d90206) (w 0x11424d86bd064e 0x10ac2028f271efe 0x13740d480310256 0xff440984d487b3)) (q (w 0x17b21f3c4ef020a 0xe21f4cc510206 0xf1400944c587ce 0x29b442d83c5878e) (w 0x3dac68c843b0f6e 0xfa446d807b098a 0xddc1ec838703ae 0x28ec24d81a709ba))) (q (q (w 0x10147938f7f13ea 0xc4095842b08b2 0xc409585130352 0x183c09443778352) (w 0xf1e23880ed09aa 0x100c0b981130ec9 0x1bc09f82b087b3 0x11bc065876508f6)) (q (w 0x169c34483d909aa 0x28ec03d8031034e 0x143c46d83dd13ea 0x11641bb83c7024e) (w 0xf660d480310856 0xff41c5810309dd 0x144c01c899f09aa 0x28ec01881a707b2))))) (q (q (q (q (w 0x10c21c5c1a90856 0x91454a89f7059e 0x25dc0bf897d067a 0xe945a0838f0722) (w 0x59c5b8843b0c5e 0x46409388db00aa 0x277c38d8a6d0a26 0xc9c3de87b709ba)) (q (w 0xe2c7b58d1902aa 0x114018849b070e 0x10140d48f271efe 0xe2e1bb856908b2) (w 0x169a1ecc6950bfd 0xf1c64a8bc31b1a 0x3dac01881d71cde 0x28ec0eb83d902aa))) (q (q (w 0x126c20283770ad2 0x10ac1c58f7f1e4e 0xf9c4cf43778352 0x100c26884e70a02) (w 0x3dac01d851112fa 0xddc793862b0c5e 0x14421c5c1a913ea 0x148c0d643c789ce)) (q (w 0x145428881190a02 0xf7608983c7034e 0xc461585690806 0xf9e4fa8a3b00f6) (w 0x179c0698ddb1ad9 0x10ec2b38f6a81a7 0x11c40a980730a62 0x12c09f84d5031a)))) (q (q (q (w 0x69c05280d301ae 0x28ec03d8f270062 0x37c04543e993ea 0x3943a18b9307d2) (w 0xe2c1f38f271efe 0x464022845911b6 0x24436784dd0a2a 0x10c61bb81a90a22)) (q (w 0x1e3c2cb833d09b1 0x1cf44d682c30efe 0xb3c38544c581be 0x3dac51f8379048a) (w 0x240c19e82ed05e2 0x2a5426c839100e6 0x277c38d818d01ce 0xfa406b87d5027e))) (q (q (w 0x131404580a501a6 0x59c46c897712fa 0xf641c383a50376 0x69c36780910862) (w 0x15a47938f7f0936 0x1ec02a80311856 0xe2c1f389f51476 0x464022845911b6)) (q (w 0x6a428884dd0a2a 0x1ec1c583dd06ee 0x27d451d845911b6 0xddc6158569008a) (w 0x1452048c1a90062 0xc41bb8091024e 0x2dac0c640918352 0x123c06680ed08de)))))))) (q (q (q (q (q (q (q (w 0x43409381a718a2 0x6a44fa8a3b0062 0x1bdc1108352819b 0x1ca40aa83190ef2) (w 0x26ec34a80af04e2 0x15a413482f304fe 0x13bc28981190256 0x250c3158201127a)) (q (w 0x14e40e28386815f 0x2bc40e8f6b106a 0x10ac076846708e2 0x114018849b080a) (w 0x24449d8f271efe 0x236c02a89f50806 0x71622c81a9019a 0xe7440e87391ed5))) (q (q (w 0x3b4073806708e2 0x34c06b804b027e 0x37c0d2808b011a 0x14e46d087d513be) (w 0x1140d383d9070e 0x80449d8f271efe 0x1ec04884031286 0x28ec22c80cd11b6)) (q (w 0xc4615856913ea 0x145408c80f30352 0x34e0e2851109ba 0x165413184370bed) (w 0x33d45d585310116 0x34c07287211726 0x250c31582011efe 0x3c9c04889f50806)))) (q (q (q (w 0x6a422c80cd11b6 0x144426e85150232 0x3360e286cf038a 0x144c01d812b04d1) (w 0x36846a184dd1ed6 0x34e49d80450062 0xf1402482df0561 0x5d40698539070e)) (q (w 0x69c033818d073a 0x80449d8f7f0062 0x28ec22c88db00f6 0x4ec0b940df93ea) (w 0xec6bb40df81be 0x1a5475d85688077 0x37c536803b0f36 0x44c49d8f271746))) (q (q (w 0x2e5206fca3b0062 0x37c07984e70d0a 0x3341fc83fd09aa 0x6a40188a3b0122) (w 0x40c74d409180b2 0x4345d1851301da 0x5d423d40cd824e 0x37e03d80e101b2)) (q (w 0x3dac2f985a914b5 0xf4c2b486950f46 0xf2c14080dd0172 0x40c0c5832b002a) (w 0x14540a5804909ba 0x11640d38c510a26 0x43409380110122 0x1640798f271efe))))) (q (q (q (q (w 0x3b4042847508d2 0x14cc5d1839303ae 0x49c0d3848f019a 0x1444fa40b9821a) (w 0x49c22c81a70172 0x1f22028c127127e 0x25fc2b440b98122 0x1cb44be830b0c56)) (q (w 0x3dfc0dd816702e6 0xe1c02283a51e4e 0x164079882b03ae 0x17ca073c0b91476) (w 0x144421b85f90b52 0x13747b5852f0c7a 0x1d7c11f8b93101a 0x26ec072871d0b6a))) (q (q (w 0x16ec18585690d2a 0x5cc1cc857d0e5a 0x39c49d82010076 0x3cc41581d7070e) (w 0x11451d80510a66 0x16405c8f271efe 0x65408980ae8077 0x34c288839d080a)) (q (w 0x3942da8b9309ba 0x3c9c7bf8045034e 0x14446d807b00aa 0xec4fa8a3b08b2) (w 0x2e449d857d0402 0x12ac045405580b2 0x5d4088819701ba 0x1544ee81950a72)))) (q (q (q (w 0x24f41008269073a 0x2440d3893b1192 0x1ec0bb8f7f008a 0x28ec22c805111b6) (w 0x3c9c315803b13ea 0x15a434a80590172 0x144c08984ee80ab 0x6b41ce8119032a)) (q (w 0x144a057c1a712fe 0xf1427780df027e 0x54c3b281910226 0xdec2b48055015e) (w 0x11404881a71786 0x116402888db00f6 0x18ac01d89f51476 0x16405c8f270366))) (q (q (w 0x35ec197801280ab 0x1545c3874f1b5e 0x116402888db0122 0x2cb41e340558172) (w 0x34e16d808a815f 0x11e42fc828f0f02 0xcac0a580af01da 0xf14009843b0662)) (q (w 0x12402582851ed6 0xe7406c80dd1206 0x19c0a9817500e6 0x2440d3818d0db2) (w 0x1647938f7f008a 0x116402888db00f6 0xec05c89f51476 0x128c062407380aa)))))) (q (q (q (q (q (w 0x18cc7b58185014e 0xf14045890305be 0x234038806f07b2 0x36406f82b90bce) (w 0x4ac09f856901c2 0x3dfc0228091034e 0x236c03d80591e4e 0xec4fa845900a2)) (q (w 0x28ec039811100aa 0x8cc0a740558172 0x372053c04901c2 0x4c1e5828d1256) (w 0x103c07680a7078a 0x2440d380550a2a 0x116402888db00f6 0x44c088803b13ea))) (q (q (w 0x15605c8a3b00e6 0x4c07682891aad 0x36406e80490096 0x44c02a89dd02ea) (w 0x1ec01d80730222 0x2e451d89f511b6 0x1440488459034e 0xec2c580308077)) (q (w 0x28b201dc1a70122 0xec0d3839516ba 0xee01d800707e6 0x8c403d80f30321) (w 0x12e01d81a702da 0x19cc0b5810d01fd 0xc401d845911b6 0x191c2b140519476)))) (q (q (q (w 0x1564fa81a701b2 0x1ec02a80711205 0x12411880f30382 0x12c1df83bb0026) (w 0x28ec1e889f50062 0x12e01d805104ca 0x994025844b1205 0x32c2025c03b00a2)) (q (w 0x3cc1df844d1e6a 0x44c05b81c10316 0xc40d382650096 0x14403d803b02da) (w 0x125a025c9f51476 0x11e411b80ed081e 0x70408981a701c2 0xefc1dd80130092))) (q (q (w 0x1e446e80f313ba 0x1ec0b6801108b2 0xc401d8a3b00a2 0x3c7449d405593ea) (w 0xb1c3db82c314aa 0x188402a849b004a 0x12c7b58f7f0426 0x3c9c04684f10116)) (q (w 0xf0c1c383bf073a 0x1e446e80f313ba 0x1ec0b6801108b2 0x28ec01d89f500a2) (w 0x100c16f80e080ab 0x44c009804900aa 0x27740e083bf0776 0x69c03c88dd01e6))))) (q (q (q (q (w 0x5b4008803108b2 0x28ec028807b0076 0xeec0c5405593ea 0x28c51140738222) (w 0x44c2488f270876 0xae4119849b02a2 0x4c0248aab01b2 0x96412f806f0116)) (q (w 0x12c7b58f7f047e 0x5b44fa807b00e6 0xec0188a3b00a2 0x3ab42484079834e) (w 0x36406b844f0466 0x102407640918092 0x1fc079811300ca 0x4c1df81910316))) (q (q (w 0x1e402a80710122 0x5b403d804b00e6 0xc401d81a700a2 0xe6a025c9f51476) (w 0x13bc28940518612 0x62c08980510256 0x1b4c46d816d04b2 0x69c0fe8083077e)) (q (w 0x28ec018803b08b2 0x14202ac04b13ea 0x69c01d8073079e 0x15411d801280a3) (w 0x19602583fd0ce2 0x1b5433881130381 0x1e651d83c30062 0xc402481a70151)))) (q (q (q (w 0x1744350407f93ea 0x1fc08980ed06fe 0x1441e1806500f2 0x1cc00980110096) (w 0xec0188a3b02da 0x12a008c055034e 0xe5c4ee404b9082 0x44c02580ed08de)) (q (w 0x2aac06c823302a2 0x4c024801100de 0xec0d3816d00e6 0x1544fa8a3b0062) (w 0x5402481488023 0x5ac093810d00e6 0x11640d3801111b6 0x27d451d80310076))) (q (q (w 0xbec087401180aa 0x123c02480ed002a 0x31440b58127021a 0x4403d808511b6) (w 0xc451d89f500aa 0x4601d8459034e 0x1f2400840158156 0x4641e881b08093)) (q (w 0x3940ad8743127e 0x24dc0d9862b1272 0xec02484c309a6 0x15a434a8007114e) (w 0x4400a83951606 0x15d4241858a802b 0x560d38011002a 0xf9414b8e0f0ae9))))))) (q (q (q (q (q (q (w 0xee00a8011034e 0x32ec31e85f9172d 0xeac28885bb0b52 0x1eec5c9880d0d36) (w 0x1a541d680e50e3a 0x15a465485010a0e 0x324c25f8b03044e 0x14cc58485750312)) (q (w 0x161c07980070936 0x440d380150b16 0x69c2c584830076 0x13ec1f640118022) (w 0x1cd42218c0d0942 0xe9429c882f105a 0x1e3c3cd8a55128a 0x377c10840158e3a))) (q (q (w 0xb0c1ae87288077 0x31342da40498c5a 0x284205404b9006 0x1563ff808a80a3) (w 0x2c3a032c3a514a1 0xe8437f406f8742 0x2a14319843480e7 0x30f203cc6ef0116)) (q (w 0x18ac759407b8da2 0x1d5a03fcdad0a06 0x25a2041c20b025a 0xf5c02f4085937a) (w 0x1c743c789d10baa 0x2c3402fc79b0efe 0x7740ed82aa8123 0xe940fa873c814f)))) (q (q (q (w 0x2be1d2831c8153 0x24da05bc7530d7d 0x144a05cc9391c9e 0x24b2062c91714de) (w 0xa5206bc9271cfe 0x14e423e40d98892 0x37e08c803881bb 0xd52000c00113d9)) (q (w 0xc7a070c7cd0d82 0x10bc38540e786c2 0x13bc282806681ff 0x72c289882b019a) (w 0x10f2066c39d00cf 0x121c00d84290a4a 0x129c05f8c431bb2 0x1c74406809705a2))) (q (q (w 0x111a00dc1610c56 0x206424084230a6a 0x274c1ae84ad0fca 0x14fc5a241038586) (w 0x128c0e38642821b 0xcdc3aa831e821f 0x166c2ce863e8223 0x12742a3857a8227)) (q (w 0x4ee07c84b2824f 0x4fe128812d0ec1 0x526315880d021d 0xb3c04e80a108d5) (w 0x18ac07786250592 0x1e3c03981488297 0x53e1c6890c80e7 0x5462318c8f08b9))))) (q (q (q (q (w 0x5ae2cd859d168d 0x5641d18267028d 0x67a0a3c71d0f1e 0xb0c1ae416d8e5e) (w 0x68a0bac08b0146 0x1e7447041778246 0x144401418583b6 0x48409740518c4a)) (q (w 0x122028c0510246 0x3b5c024412f8146 0x62649488c5125e 0x28c0c5cb0d12cd) (w 0x3ac232418d9492 0x74443240eb8622 0x564579884d110e 0x6561d1824e8323))) (q (q (w 0x59c220896b0e15 0x69629b821a832f 0x36820d3c2d10391 0x28a452a84d90a56) (w 0xe943c787910efa 0x91430085e08353 0x65422f8a46835b 0xf7a0d8c0e50e86)) (q (w 0x6ee2fc81b395a6 0x706251802119d9 0x71625882d10eb5 0x27416782c908d5) (w 0x36443a41c781de 0x177206cc91912fa 0x14e402541c9935e 0x167c2ce86868397)))) (q (q (q (w 0x221422489328417 0x574399421190c6 0x212a109c74f1662 0xe7411f808b19ae) (w 0x328420a80cb133a 0x345c42084d70572 0x8a630582291412 0x16fc114825d0425)) (q (w 0x8a62df825c8427 0x282434d868d0805 0x10cc10b85028463 0x2fec28142338e9e) (w 0x3840568b5b01a2 0xd9c197850b00da 0x144c6bd8b870232 0x126c2018173133e))) (q (q (w 0x16fc11886950466 0x5c4067819281a3 0x200c11a80ad02a6 0x2e1c08c832f0a16) (w 0x1d0c4cf85131af6 0x5cc20182f901ca 0x8c4068823301c3 0x3b2068c5bf0426)) (q (w 0x279c4d3417197e2 0x76466b8bdb0552 0x34cc16a84f70116 0x8b437084930b96) (w 0x185c23784730572 0x5c41fe8a6b1d72 0x333410285bf182a 0x2a4c15782e083b3)))))) (q (q (q (q (q (w 0x764114874f1662 0x7660688593199a 0x140c16d8c811b69 0x16fc3a78b310866) (w 0x84c5f884028427 0x2cc416d83588427 0x3442c981d90b7e 0x4641b1806c8453)) (q (w 0x38434a899f0a26 0x76410982290936 0x3460688593199a 0x2e5c5bf860f0925) (w 0xb42ca89c30162 0x16fc4d040e18b7e 0x8a62e6832483b3 0x23b2116c57915ad))) (q (q (w 0x29a450b8b5900ae 0x22c3c78797135a 0x213c15c82d907c6 0x126c0ec8d7b06ce) (w 0xf520ecc0d10452 0x10cc16d850308c2 0x764068874f1662 0x8dc3688402846f)) (q (w 0x3b2068c0d103b2 0x1b6c23481d98d1a 0x31bc14282890f96 0x8de2e285c705d2) (w 0x26b44c282230341 0xf8c07e878f0d2a 0xf4c11b86a306ce 0x8de17c82b905ca)))) (q (q (q (w 0x200c2b586951221 0x32e428085130232 0x14cc0eb87cd1712 0xd1c4f4423b85f2) (w 0x8ec36e8a41073a 0x2ca11dc36705f2 0xadc2fa8a0300e2 0x95c30983810b56)) (q (w 0xf4c11d81fd1a16 0x171c2e280d10506 0x534664835e80e3 0x1c40458adb19ae) (w 0x8dc141869f06ce 0xb2a038c5bb01a2 0x17bc2f8846914ce 0x3b436786110b52))) (q (q (w 0x1714038868f0d1a 0x69c48840718b8e 0xb9a059c91910c2 0xe9c05986951122) (w 0x11a42ad85f50f9a 0x18441b382f90a66 0x88c534845a8167 0x1e3c48c8861121a)) (q (w 0x69e4f483df0d2a 0x359c23b8d7f0165 0xbe41e981a7073a 0x2ce30883670506) (w 0x54c3e68115151d 0xdec1ad835f0a26 0xd641ea8cd71b4a 0x1014059808b15b6))))) (q (q (q (q (w 0x8dc41586cf01da 0x1a3c351836701a2 0x1c6038869b0d1a 0x21844868ac51019) (w 0x13c4b840b3958e 0x554434404f9992 0x190c16886f910d6 0x3b4208ac71d101a)) (q (w 0x20343b68a690bd6 0x2b6c66b885f1032 0x1a5405983d30116 0xbe43678405022a) (w 0x69e34f868d0b76 0xf4c059869508d5 0x59c4c8809d0142 0x21a4437885d0876))) (q (q (w 0xb2437c886310d6 0x1d6c0e28adb059e 0xbe42dd81a706ce 0x261453a40b3809e) (w 0x21a20d3c861121a 0x1eec37c886b1a32 0x1a5407280fd036e 0x1b3c2028b3d034e)) (q (w 0x1a341b3859305f2 0x13c05986a30d36 0x344141807111c6 0x1db4053835c809f) (w 0x23844c3808680e3 0x2912043c9711336 0x190c049880d158a 0x22c56d828b010e)))) (q (q (q (w 0x2ce068828305f2 0x26044be83a50045 0x249c4ad808510da 0x243c0da8906834f) (w 0x3a020dbc91d0446 0x1d0c3dd8a4500ae 0x19620e2c0e51122 0x14245821d026a)) (q (w 0x15ec231842509f2 0x1f9440c8a21138a 0xa2c2cd8071010e 0x22c56d80b319ae) (w 0x34414181a7038a 0x1a540db83d305f2 0xa0c02781a7038a 0x23a002c2f901a2))) (q (q (w 0x33244b188e1130e 0x14cc066404f8fa6 0x21e08c88ab1116 0x51c166804b12fe) (w 0x128c49188f7131a 0x12e3e98695009e 0xe7417e81d70dbd 0x28f429a87ce811f)) (q (w 0x1bfc1c782250cbe 0x1e3c424808f07be 0x184c39e89ad0efe 0x12742508e4f04da) (w 0x24bc75988971492 0x1f4c17c8cc912c6 0x1c4407c81028167 0xb0c1af837106de))))))))) (q (q (q (q (q (q (q (q (w 0x297c0eb81d4819b 0x33404680db18de 0x23dc6d6888b04da 0x128c254895d11a2) (w 0x171c2e2849b0d7a 0x174c04580d10fa6 0x258c05980e6819b 0x34417c80cd1992)) (q (w 0x22c2e385c5000a 0x1dfc32f8b5e819b 0x393c21d873d0c9e 0x258c49789931492) (w 0x36c0eb8c6e81f3 0x27f4519808d102e 0x23dc6d689610492 0x126c25182c31246))) (q (q (w 0x14c066808b0b8a 0xdec2e383d318ca 0x140258d691dc2 0x39a06dc0d105f2) (w 0x36c664896301f2 0xf4c029808b019a 0x35a47708c6506f6 0x34417c87d30096)) (q (w 0x201413a4053800a 0xdbc3c7863f0e56 0xd7c4d6881906e2 0x215c16189fd06ba) (w 0x9b41e9808b1bbe 0x3b841bd8dc50872 0x236449385c70b76 0x25f4042895b12ee)))) (q (q (q (w 0xf3400e81c6819b 0x244434a814b01b7 0x25f424f80cd0207 0x23644bb895b12d2) (w 0x34417c8053124e 0x1f4c05980f880a7 0xde40b784808167 0x285c599811b0102)) (q (w 0x1e5c04d809f135a 0x23dc445835f0f1e 0x278c4ae892311a2 0x33625184ad0586) (w 0x33244b180b301cd 0x1f4c1e9808b019a 0x2fe41bd882b05f2 0x377c161835e8167))) (q (q (w 0x2144be83d30116 0x1a8c1b380d10166 0x20ac07684550d1e 0x14e029869b0d1a) (w 0x25f2025c04b1ad1 0x25dc4ad89690206 0x12c059c92711b2 0x1406882f900a6)) (q (w 0x2214001822a8097 0x28c49488c5125e 0x1a341ad869e80a7 0x122420286cf0a2a) (w 0x14c7278741143a 0x28c1bd86bd12e6 0x4d41248a9080a7 0xa440a682c303da))))) (q (q (q (q (w 0x3b7c446897104da 0x14c49288d512d6 0x3b845fc86bd0146 0x1c440d2405386f6) (w 0x14641b8836f0126 0x534161826d0a36 0x23444458dad0522 0x14c4ac895d12c6)) (q (w 0x14e1bd8ee117f2 0x1e644ef89e31ded 0x24e05185eb0f7a 0x285c5b280811389) (w 0x1e5c04d809f135a 0xb0c4f1835f0f1e 0x258c46888f71116 0x3b420284550126))) (q (q (w 0x1a6c1b3868d0d9e 0x14c2cd85bb0d46 0x3722029c37b1056 0xb0c30984371536) (w 0x25f46e2803b1322 0x249c4ad8969010a 0xf4c04580531bbe 0x93201dcbf91dc2)) (q (w 0xf5c75981d7192a 0x3bc7378bc305fa 0xcec44b897f0d2a 0x24bc47089871232) (w 0x20ac17c8cc912c6 0x47c033888480a7 0x840cf8dc10232 0x1d0c3dd85331a26)))) (q (q (q (w 0x29f434a80e51122 0x24a44628925120e 0x1f5c1ab854c8043 0x52c02884f9033a) (w 0x23544b588551122 0x26140b181670d2a 0xbd407a400d801a 0xde40d58ba709c2)) (q (w 0x14dc0b7821b0102 0x27405081eb023a 0xe28d80030a32 0x228c21d81d7041d) (w 0x2a2a049c9731322 0x122c451841d192a 0x14d429b853b143a 0x2ccc2b587410a66))) (q (q (w 0x230c12a82b68137 0x49428a80e30b5a 0x274050809b0232 0xd1c1698093011a) (w 0xc4418e6f1406 0x3362e386951182 0x245c56782570595 0x77c47c82b7038e)) (q (w 0x14542fc84dd0b5a 0x46415c863d0a26 0x207c299808d0142 0x263425e880d1726) (w 0x3943a88891079a 0x171c2dd80cd0e3a 0x203434a89ce819b 0x14c207ac16b1226)))))) (q (q (q (q (q (w 0x31426e85a91736 0x17e451485130a2a 0x2c4434a87db0232 0x33442a89c50d9a) (w 0x192a062c0f50b76 0xe74299811900ce 0x25fc448814b115a 0x23544878695028e)) (q (w 0x8400680f5018a 0xec35e82f90b8e 0xe746b340679056 0x22444f485930a66) (w 0x241c01086951a96 0x412010c03b05f2 0x464092851301c6 0x31404d86cc818b))) (q (q (w 0x4cc049809d0142 0x1a6c34780bb068e 0x24e34a88c1121e 0x1e6458b8b0b07bd) (w 0x27144e987e5011a 0x220c2c980030c22 0xdfc6a582d70472 0x1a5448788c10126)) (q (w 0x1a3407686a306ce 0xe07a882b0d36 0x77c0e380810189 0x144c04e80a109ba) (w 0x1d0c40f81190342 0x3943a888551006 0x8400680f50006 0xd9c34680ed08aa)))) (q (q (q (w 0xbe403386a30d36 0xec029882b0d7a 0xe06880050096 0x25fc44880871005) (w 0x243434a8147059a 0xc4ac892311ee 0x14025803b05f2 0x40c4b4400381a2)) (q (w 0x249c46c897712b6 0x1400183d4800b 0x12c01d82f900a6 0xd42a2400381a2) (w 0x266c49783a507a6 0x6a419940058946 0x248c4b38a45074a 0x1f4c002800d92c6))) (q (q (w 0xccc7c0808a800b 0x26044be83a507a6 0x86493895b12d2 0x5d201ac2cf07c5) (w 0x14e42bd87e507a6 0x23144928933125e 0x73c0da403b9252 0x14e4b8899b0097)) (q (w 0xc6c4d688e900e5 0xf4c04582c31c9e 0x86405081a280cf 0x1062039c1630816) (w 0x115c2f58bb5083e 0x15ec1e9808b0586 0x1e3c3cb8a69142e 0x25ac4ba83a50666))))) (q (q (q (q (w 0xec029806711aa 0xec00689588077 0x1617c8021000a 0x248c4b382f309b1) (w 0x13c39484a30e36 0x366b487d30d2a 0x24bc48c83a512fd 0x20ba01dccc91336)) (q (w 0x249449989070d2a 0x1a5406d8802809f 0x25d4474891d1dde 0x144c514852c80a7) (w 0x386c2bd81190fb6 0x65a033c1670a72 0xb24091808186d2 0x3bc0a589e9059e))) (q (q (w 0x2354487869512fe 0x3d402983a500ce 0x19c4b34053809e 0xec027805312b2) (w 0xc00280b3001a 0x248a002c0d105f2 0x292433f400d8b02 0xee4cd83d30116)) (q (w 0xe9419981f50f21 0x3401d84a312ce 0x16ec10a40538fa6 0x6e42ca876f0116) (w 0xecc129892d174e 0xccc0b28847181a 0x1db44ef87f914aa 0x1f6c3ee82030f32)))) (q (q (q (w 0x15ec3f3875d0fca 0x20bc29c874d0f3e 0x23144998923125e 0x19e19b82f91252) (w 0x226c4c7851b02dd 0x4ac70d86cd0ad6 0x265a043c1670232 0x21c01c81110096)) (q (w 0x59c19b80e70d2e 0xf4c13e831a8097 0x21c0258966810f 0xee17c80670076) (w 0x107421280991195 0x150c3a687b106e6 0x285c4e2857b024e 0x1e5c534871d152e))) (q (q (w 0xe94199878f0f2a 0x25ac4ac897512e2 0x84029803b124a 0x1418b82f9066e) (w 0x26cc2ea402181a2 0x2ccc23f83431682 0x266c00a872f13de 0x175200ac1670946)) (q (w 0x37c1a18527144e 0xe940b3872f1666 0x259c522863b12ce 0x1f4c006801512c6) (w 0xdac01a40159ad2 0x7c447d866c806b 0x30341f883790fea 0x2840bb403b82c2))))))) (q (q (q (q (q (q (w 0x35c06f856a8097 0x59401a804b0076 0x277c5148a9714aa 0x1f6c3ef87dd0f32) (w 0x241c29c857b0fca 0x23144998923125e 0xe448b403b9252 0x4641d285390752)) (q (w 0x1b448e890d1232 0xd0c70d405382ce 0x23aa033c82f04f2 0x3b42768cd504c6) (w 0x16544078809132a 0x1564605848480db 0x22c017806d1372 0x26343a08c8b143a))) (q (q (w 0xbe03382f91666 0x145426e8405064d 0x46406f89970a26 0x259c03382f9005e) (w 0xec02980671336 0xbe17c8317002a 0x235c65184ed0531 0x20240768cd504c6)) (q (w 0x165440780390272 0x15ec50887188077 0x284013881080a7 0x65c20e84270afe) (w 0x22e41b483410916 0x86a013c3a50baa 0x2a5c025857f0816 0x9c3c78795135a)))) (q (q (q (w 0x12c0404027938a 0x1f943cc89df0baa 0x151c2a1816d004e 0x227c16782c900a6) (w 0x22c01d896f0bf6 0x235417c814b1916 0x24941d2897112d6 0xadc2d6869a804f)) (q (w 0x235c33c823f014a 0x13b415c81b3102a 0x22c43583430692 0x30ec2898515113e) (w 0x17ec20d8bfd015e 0x9c08c80df12de 0x243c4b588d505f2 0x25d449283a512e2))) (q (q (w 0xbe400a802f12b2 0x840688005062e 0x2ccc397898c802b 0x175450284d8804f) (w 0x25ec05783430692 0x25f4488802701be 0x25dc4b480851302 0x8400a892711b2)) (q (w 0xbe40688005062e 0x1f944ef83fa802b 0x144a010c7db14d2 0x1752013cb871346) (w 0x164c109402f8aca 0x311201dc5bf0462 0x2ec1be8d310c32 0x16fc69d8d7b05b2))))) (q (q (q (q (w 0x19e40dd8d308097 0x2e1c16c83a506ce 0x20a029c91d1af6 0x20da033c22103b6) (w 0x1b639385410cae 0x20633a861f0fa5 0x368c0af806706a5 0x25f2033c69505e6)) (q (w 0x248a041c95b0c56 0xc1404140858642 0x2360708de8810f 0x199c33184f509c5) (w 0x16c138813e8127 0x25fc4dd812103ba 0x184600401d803a 0x243202dc09d0342))) (q (q (w 0xb1403540618dc6 0x36006804e80d7 0xb82027c2570115 0xa4c1ea40998526) (w 0x2761498a988137 0x3602050c2930bf9 0xa4c3d940a58526 0x3161498d508167)) (q (w 0x22a066cd4b0115 0x317404540d19a16 0x36e149878681af 0x22a071c2d90115) (w 0xa4c03c40e782ba 0x3be4f5808a80f3 0x22a025c04b0115 0x76434f405380a6)))) (q (q (q (w 0x153c6a1408b8b8a 0x1b6564806c81eb 0x3e62cf85990cc5 0x218c08f80ab0469) (w 0x15a081c6bd0422 0x248c0818057894e 0x18dc15a4103925e 0x2ac02b8864820b)) (q (w 0xb440e8886280af 0x1b0452888e5110a 0x7440141119332 0x3e402f8ed51dde) (w 0x1ca43a889df103e 0x20bc49c411b85e6 0x1bea08ec9470afa 0x8040e541258c0a))) (q (q (w 0xdb4196412b9272 0xdb402388b88267 0x11e38e878f1136 0xe7c10f81db016d) (w 0x27a407e8cbf0742 0x207c07c87290ef2 0x2de35982f30ea2 0x1de438d81e10b2d)) (q (w 0x221a09ac3a50f32 0x804159811f1cde 0x4fe48f82f30d2a 0x340409f83670179) (w 0xf3209fc0cd01a2 0x16449b862b003a 0x174c49c82010566 0x247c179869505f2)))))) (q (q (q (q (q (w 0x1a342d486ce803b 0x52e1b3869f0d46 0x26c4a1813f003a 0x4cc074401d866e) (w 0x214737816705e6 0x16400a807f0626 0x7406880cd0d2a 0x1209fc3370136)) (q (w 0x12dc58c400580b2 0x536347882b1732 0x18440aecbc10179 0x140458c414d829a) (w 0x3b4346895f02bf 0x19e455641619056 0x2144af8a2505e6 0x584044846908da))) (q (q (w 0xbe4309804f0bea 0x3b2027c58f0d2a 0x2f0c07440899a7a 0x2140b382f30266) (w 0x1a5402a84110626 0x36340a5804e82d7 0x13e002814d02d6 0x13a045c08b0d45)) (q (w 0x4fc00e83370136 0x140c347869a803b 0x742df81ff01de 0x22200ec3370136) (w 0x4400e404f9056 0x2260808584803b 0x16e461b8451091a 0x4e00984930602)))) (q (q (q (w 0x4c3478bcd1731 0x334165401396fe 0x154c66a80a5159e 0x36fa009c0130c22) (w 0x7dc0688a67115e 0x39bc09b40138026 0x2966c68b990202 0x7ea068c9e91469)) (q (w 0x3441898085052a 0x1a8c2fa8367047e 0xbe402c8b9d1786 0x18442e385c10d2a) (w 0x359c1e48063073a 0x13c1fb81f90aa6 0xcdc00e8013014a 0x584009404f8022))) (q (q (w 0x4e0278337003a 0x4c2a98b9d18e9 0x247a009c01d009e 0x62c4b1401d802a) (w 0x116022801c809f 0x3649380850019 0x174c08d811d1275 0x4c006869505f2)) (q (w 0x59c0824063866e 0x297401b830d041a 0x18c1898083066a 0xcdc009800d05f2) (w 0x18e0088059006f 0x46c49d812b128d 0x4c34a82f90ba6 0x25d4189805e8107))))) (q (q (q (q (w 0x47202fc69512d6 0x25d2052c93b14ba 0x207c07c89710122 0x24634a82f30ea2) (w 0x30c01a83690771 0x3e4474899b141e 0x492068c69505e6 0x238412082bd06d2)) (q (w 0x27844e881350a72 0x2440688b0d06ca 0x3405282f3009e 0x4c2e983370ca2) (w 0x1c743ed878f0e52 0x16473d8751103e 0x44006c69505f2 0x33c0c7404f80c6))) (q (q (w 0x39c598850b0326 0x5cc07680e3170e 0xff43494063949e 0x1b041ce85bf00c6) (w 0x54c17c85391396 0x13c17c804508fa 0x14e402c8923123e 0x24940098933124e)) (q (w 0x372041c08300c7 0x251c49c89370402 0x4a434940cf9276 0x4cc44d80dd8b7e) (w 0xbcc02786951dde 0x16404180cf00c6 0x2232073c2f90026 0x271a077c1e701ba)))) (q (q (q (w 0xa7c35141058a72 0x3bc26c877d0f1e 0xbe404180cf01ce 0x16402785bf0026) (w 0x18e008806305e6 0x35ec5e1837d0a05 0x33e4cf85128107 0x251c4b386330029)) (q (w 0x39e02c80630026 0x35ec281837d0175 0x2a0c417849b0b9a 0x3be2df893b1272) (w 0x11649186330089 0x17346bd83891109 0xebc1d9849b0336 0x14e431989cb1122))) (q (q (w 0x24a449389251246 0xba08ec2f9118a 0x271a017c71d0f1e 0xbc319895b148a) (w 0x16407380ef023a 0x4c34a82f9066e 0x13e0088063009e 0x1ca44ef805b00a1)) (q (w 0xda031c0e50f76 0x972006c059001a 0xde3a78bfb05ba 0x4c02c800d0b7e) (w 0x17e4211400d809e 0x36008800c809f 0x1724073c057114d 0x3944ef871b0f76)))))))) (q (q (q (q (q (w 0x24dc52e82f30e52 0xbe448f89471286 0x16400680130d2a 0x6e00d874481df) (w 0x3c4411a842f0cd9 0x6c43184990d82 0x20fc4ef87bb02ca 0x394088878f0e46)) (q (w 0x214491871d0e52 0x24a44978933124a 0x4c34a82f9118a 0x6e0778059001a) (w 0xac43485331ca1 0xad43c7883f05a2 0x59c31580e90efa 0xe9410681e709b2))) (q (q (w 0xbcc02f811b066a 0x1a5417c85d30036 0x3bc02c800d0026 0x24415080d08057) (w 0x1d443c7881f0036 0x3bc0158e7b0e3a 0x4c34a82f90ba6 0x9ac34c401b80b2)) (q (w 0x24dc43282f3012e 0x267c02c8695123e 0x16142698d7b06ce 0x6c2df80130e5a) (w 0x26d4463402b801a 0x17a464480330386 0x334117805503a6 0x2fec69885030106)))) (q (q (q (w 0x1a202fcd7b01c6 0x218c02f86330582 0x7ca02fc2f91246 0x322401981c3136a) (w 0x8bc02a81d30bd2 0x34c403f8083019a 0xd9c07180b717f6 0x134c056802b00be)) (q (w 0xcbc349850b0b0a 0x1cb42c38b871af6 0x6c2df800d0026 0xce19b869500b2) (w 0x1e4017884310f1 0xbe419b805f0066 0xd9c2c380590d2a 0x161426986930a16))) (q (q (w 0x35ec19780ad0e5a 0x6c0068b870b7e 0x36008802b0026 0x4e48f80850029) (w 0x24ec4a3857d018d 0xcd40548b328037 0x6c00a80870626 0x4c06f83370652)) (q (w 0x3403b800d00b2 0x10ac114401b8022 0x1c14058868501da 0x6c2df802d10a2) (w 0x3619b800d0b2a 0x6e0b1801f00cd 0x1a5420e81551271 0x7c031821a803f))))) (q (w 0x196c67684f902a2 0x24ec02c89370afa 0x20343ed893d1192 0x18a407287bb0e3a) (w 0xfc6951286 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,282282671080314557490545295374),(1,626465367325197129461067685920),(2,8264979077781871140896),(3,1007731),(4,1805962143481282566),(5,131953945624688),(6,15772106807),(7,16980516942),(8,33),(9,8855446074959296151584),(10,8265069188807081336864),(11,810742502202245148),(12,4501537022726927597615),(13,6287831721174738657237788222734351),(14,8265069188807081279520),(15,39881424252751915545211690533494644768),(16,13023896755983721168910),(17,4169319980767075581969),(18,12322906976431257542670),(19,1135039609329336435),(20,123707273224246),(24,15033630753),(26,11806425149669825126432),(27,623994626251478112873102024819),(28,15771811954),(29,139104395337843),(30,673463562802440916150704545799),(33,15100739608),(34,1008919578711375919),(35,41873765100530611384573949838390386720),(36,2474746159650619187154273530281998),(37,1139543209090138158),(38,4353724365611158675470),(39,7464513551878648930806150228967458),(40,67959256030662567152239310962962989066),(41,5111763962229782590913236278034464),(43,6775032977329999299044896439533600),(44,207),(45,100955857984391787460165643),(48,594281948618308287030388023350),(50,2535603293493414690874673615601689),(52,3691700640901559968093359787335712),(53,309519165923789312967598931985),(54,4612222010011070980125),(55,27587070081730459748581553485415006876179471089698),(56,1072089323170820295474068848654),(57,1012721393246394805571444498457),(58,13577312604387052888081),(59,15772426354),(60,9298086856934883188768),(61,132502762168434),(64,106394327491052997184258080),(65,16174645401),(68,139103322112200),(69,16980213944),(70,1085480767545270319),(71,76473413590740151590322237),(73,7505328437694266421741739324096530),(76,797231703320035375),(77,12483739695),(78,131957099716655),(80,132506922663983),(82,76171182081796592739287072),(83,1360147563759820814),(85,15100780689),(86,1135039609933611188),(87,170161456581011569414705721242754887204896),(89,62264181247167331184148502),(90,1139534414541709485),(91,2393609092687791129364055028252704),(92,10552465386873433743392),(93,127555564011672),(94,16980050101),(96,12281446446),(97,36876591438790081330405408),(98,9298244509317838848047),(100,1288072925815160849),(101,129206643695786),(103,138554639564915),(105,132503030603822),(106,1504245711217672239),(107,127558516809774),(108,76473413347497387160166416),(109,96722920654879799057440800),(110,1135039608792490099),(112,132506923417714),(113,16174686254),(114,235303676592238),(115,6775032977328375972038567679754268),(117,91302018075499478680490193995079236330163002222526487),(118,14228750536),(121,14832746610),(122,264948488252807814700314394650),(124,13651140118578511781938),(125,8855432565811024363635),(126,36876591425279282179866656),(127,247604632505755320172889169930),(128,139103322218696),(129,454664767239267006881932636033120643506208),(130,72842392754699031160512544),(131,264949393471234821048244518918),(132,450656117982533786447737438240),(133,292764215570276366),(134,17614157433571938891911315331521527814),(135,560846487465697355258442473717614717976608),(136,23021159874993389834151006783268212642613771558944),(137,1657386792662114352),(138,318538525979858939348353217668774833471553),(139,1917051),(147,12987070831176561827872),(150,1823976541990764550),(151,2474746159650619250214564790550560),(156,15771689074),(157,8276094665860160089348510792810521),(158,4058720595962793377809),(160,132506252378321),(162,1058456975187476648),(163,302093036955887881267204849693),(164,8356632560472732714587165338910752),(167,1080977172481302582),(171,16980385906),(174,16980476085),(175,134155654111445),(180,222846737750257574251306500102),(184,139104395821256),(185,138554640146547),(188,1135039055814598703),(189,1080977165501472815),(190,594267439663528267238825902127),(191,9298240005718076661856),(192,123709018407069),(193,1855518784631537696),(194,11142914320168420458531),(195,139101979770994),(196,4868288392392138627515334552576032),(198,5111761493603111363887871381733391),(200,5801326268324235275687904300761117),(202,36876591425279282381144093),(204,11843318662559813140528),(207,157232310468630),(208,157232310468622),(209,157232310435854),(214,896306371875979284963266093101),(215,1139509673315336306),(216,11145265878356703802627431919889196711415000596509),(218,37782510941179011878092814),(222,1135035762783256687),(223,72542412068313884659154958),(224,32156760635029824148852440652864732514621227008027),(228,10588940040805330313248),(235,139103053611165),(241,91819019944070),(242,122414291183444772698456086),(244,124804368777350),(247,6774919089568275905593799191609358),(248,14905419600110310195234),(255,139104395567159),(256,12482773019),(257,23757471843),(261,1711436586065633340),(267,1974453),(270,294649376460740778028737757198),(275,123709286916241),(276,16174940274),(278,127555496779890),(281,16174940305),(286,131951059410991),(304,1008892086827352125),(313,130307899973696),(315,1085495068646342832),(317,123708883861618),(330,123705259122711),(331,123708950945945),(342,1053944571681431595),(349,427414925608023961080626757365047582867462),(355,309519165923762285324668370958),(369,5756032738067560767504),(373,15704481843),(379,15168249903),(380,1523835),(382,1080966175620202557),(383,10268860530),(385,123709823811729),(387,1062978719508447346),(394,9298086840439994327101),(395,16980230258),(399,1499182),(401,272379150766126104626415747086),(404,139103992987762),(409,11806740428032691372064),(419,6715425585332478730355),(421,132506252353650),(423,15033172046),(430,8782555735415359860523572142538766),(431,2398328957551801221134),(432,4501537022175023988762),(445,1499289),(468,309519165923766794971609792538),(475,36876480605197753311821849),(493,7600900817820719300686),(495,1441187618913452064),(496,12147957874),(501,63140865403075788378172763244100943944),(503,302093036955887874669195558937),(504,1824007879146037254),(506,1013397887357427826),(511,4612167956919938048017),(512,309521886412756851503273320474),(513,132505379938449),(515,179225227747334),(518,9335151500564874297500),(521,1013426478417846350),(523,3367562265836156610353361436879653547649679366),(524,15053106169082507141192),(528,1823983689890152463),(529,7464206541842138004810708526923810),(534,9298244509314483101810),(535,1751930493898776586),(544,1751932692922064902),(546,132506252058738),(548,139103321661585),(553,98967926169768),(555,124836680667673518697365536),(580,12322920481182758518798),(586,1135035762783248462),(599,8782587921856897865806527680757792),(602,2474746158743924822443301649252369),(604,1292577078822617135),(605,5755902125431694254135),(608,115462412763250),(627,14295916658),(635,15570755737),(639,302090617443996643330334392343),(641,132503232151720),(644,294649376423847289880915927054),(655,7140235161609678654624763700576270),(664,12765696388194831515674),(682,123709890470003),(688,309519165923766780676683456544),(690,1974329),(696,9298240006262598221958),(701,1585320401323032608),(702,1080977166776803392),(703,911230258777000025374033780768),(712,23757406307),(713,15705333875),(714,15772442738),(720,1085492319867248754),(734,197919140020264),(740,1414199006430904349),(750,11806425149670160719904),(753,1531950),(757,1504246261309030447),(767,16980344946),(782,14295687315),(785,1139542662825083061),(786,4501537039216447504398),(796,1080984870673580113),(809,940939013525403965817992208413),(812,33247231138523453776379918),(813,12987016787981637378080),(814,1058470170803372146),(816,139104396083425),(818,36876591452328371358941234),(820,134705409843314),(821,2398328957551801188366),(827,16980549746),(830,916113412504581402556717522997),(832,4125806662055278611473432932578596793771950114),(834,16443416690),(850,68006025366425663868977166),(855,15704481907),(864,138550948626493),(867,37783433399998032458252348),(871,14228701299),(872,16174981234),(882,6490995067489196742456742148243488),(888,35968457975834282608156704),(890,233104653336686),(894,36876591438807675395760160),(895,1441187618913386528),(896,4353724365611024564249),(906,3449143),(907,1080949679992578107),(909,3547451),(910,227057339383918),(916,237502699847790),(919,710615365872289090911743508506),(929,3514655),(934,215512265932854),(936,230905630081134),(948,3481903),(950,3547439),(956,3547447),(958,3383611),(959,3416379),(969,2398346971950310670350),(972,3547457),(973,228706606825582),(974,11142342363015744405542),(975,224308358955062),(980,3187015),(983,292766964819116057),(988,1135035761172635702),(989,3514703),(994,124259646742642),(998,12483526683),(999,36875632109028400601186318),(1011,3219811),(1015,7342856270845887706040300701597738),(1019,1139535512979595432),(1020,3383659),(1021,3416427),(1025,4501537039216447537174),(1031,15772229746),(1035,927827290380279867),(1039,3449203),(1043,10551947470167238508569),(1045,1646707),(1047,37783285790007848596013088),(1052,8634004010904221769771),(1053,9335133469124001595504),(1057,302093036955887879617400537105),(1063,16174678130),(1064,1099007516862759026),(1071,13577312602188096602159),(1087,13577312602188029493265),(1088,292187098679285145366935371805),(1096,36876591425296876782092320),(1097,139104060145778),(1113,36876591425276533602140186),(1129,927821796849270862),(1138,36876591425279282448302112),(1143,139104396075177),(1147,113262180548635),(1149,13578424996245872812077),(1150,1053955574985515066),(1176,4501537022175023988758),(1194,292764765258956817),(1220,33248411874279150472871953),(1224,33248411874279150472871950),(1228,557129238669591922964911570999),(1231,138554640064627),(1232,16980443250),(1235,1288131758478589966),(1236,124257364500594),(1237,37783101309056862374191133),(1238,3383583),(1244,1135035757279961163),(1248,3383599),(1252,35667554925214502788243470),(1254,36876591425302374742835242),(1256,37783285789990254262222880),(1258,139102986281074),(1263,3547423),(1265,11806425149669892284448),(1268,36876591425279282448367648),(1272,130875075059018915121586190),(1273,11142315338119512449038),(1281,1253511),(1282,2629947),(1283,4169319985712998858769),(1284,1139543212648366288),(1286,302093036956031999753815719961),(1287,36876591438790081061969952),(1290,36876591438811523149332527),(1291,3514721),(1294,3481935),(1298,792352958149339777467081490464),(1300,3383643),(1303,950359589014364275),(1305,302077016844076552413734240282),(1306,62266542547532047360458784),(1308,51685637288420236104777742),(1314,1135020362305347662),(1315,1288061931168702478),(1316,1080977167783157775),(1320,302093036955887881816960663577),(1322,3416445),(1332,3383631),(1334,3416411),(1338,33248411874276951449616401),(1345,113257147269167),(1352,33247231138525652799635470),(1355,3481969),(1358,1008892083807191054),(1359,138553498763357),(1367,132506923147409),(1378,15237506044828867362833),(1396,13577366650333239574576),(1406,860217),(1427,11806479192865420607517),(1428,1080987619922919581),(1443,13577312604388730871887),(1451,1053965471932342368),(1452,86445796998753055089745952),(1453,16174735529),(1462,106390084321065885076414496),(1464,132499137585207),(1474,16175169744),(1475,1999089),(1484,16980345013),(1487,96718234826095207838384153),(1505,1384601),(1508,10551893424772149936153),(1513,1288072927291637782),(1532,1499305),(1533,132506923172013),(1535,819713961355730998),(1536,12322934001327489499150),(1546,1851593),(1547,117269494144196338226946082),(1549,132506252443860),(1561,131957100494959),(1568,122105197422654854925770786),(1584,279807093454708262015361998880),(1586,1499271),(1597,11806479192865622065184),(1599,1288079523354746894),(1600,139103791669429),(1605,35969712453515984687718432),(1610,1139539913106366621),(1630,11031603344631304355874),(1631,11437499272096421175334),(1633,1695894),(1636,131953878499355),(1638,16175087782),(1643,113259361722383),(1649,927827290380263451),(1654,12987016787981905813536),(1657,114852565085400332491038749),(1658,113253993013263),(1664,98967590600768),(1665,9298244509318241452204),(1666,58829174300736),(1671,115460935975058),(1675,1139543212648366256),(1685,13355929156955920621615),(1688,16175169712),(1693,16980517033),(1696,16980517045),(1708,16174882999),(1710,15101296721),(1711,1085491219280551951),(1713,1085491769305907352),(1716,8855364996965891448886),(1719,927841582420713487),(1723,128656685785152),(1725,1974456),(1734,124806650757288),(1744,1558296054712647739),(1752,10469466139),(1755,1085491767225417775),(1756,128656685785178),(1761,128655343706227),(1775,1008919572671488015),(1780,128656685785135),(1788,6126025545815589565057008316809254),(1807,4295409710),(1829,66497856761726133561598091),(1831,10551947481162623344672),(1832,123709823328401),(1834,16913350779),(1847,16980025497),(1853,131955220668463),(1861,37782879876059934501347342),(1870,16980287672),(1879,16375947417),(1881,1080962878159519856),(1894,138554170097787),(1899,927843781712404495),(1904,16980041909),(1906,9298240005716868702286),(1911,138550948364315),(1912,8117414155483744403483),(1928,837755300987248698),(1932,581655),(1951,1080980472493310064),(1967,1135039612953796816),(1970,76171182126832591563128891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x161c02b8191114d 0x1ca44ef8c150202 0x24dc34a80e50f76 0x250c314801f00b2) (w 0x370c4a0891f0b26 0x7200fc011001a 0x164081401d80b2 0x3943dd872913be)) (q (w 0x7434a800d1b86 0x7c02c80028057 0x101408a87168007 0x199426e85110976) (w 0x73424d86790b76 0x1a7c35185870892 0x305402181010b0a 0x16417985930d2a))) (q (q (w 0xc1b6800d1b86 0x7c01580b706ce 0x16461940038d2a 0x440068003003f) (w 0x154436086c68007 0x161c43182270a66 0x248c08880750b16 0x247c38e880d00b2)) (q (w 0x3449689330bf6 0x1a54001892f003a 0x106200ec00d1b86 0x33b402d8051084a) (w 0x16449b8b470cb6 0x1c7440687db1276 0x3943dd872913be 0x24da015c9431192)))) (q (q (q (w 0x229c015805900ae 0x250c4a085fb0b92 0x1c6c4ef8003128e 0x3e407287bb0e52) (w 0x1d4440f801d05e6 0xe34a800d1b86 0xd4c312801b1005 0x1a54394877905e6)) (q (w 0x199426e85130232 0xd9c179869f0cf2 0x740018695016e 0x3400f800d1b86) (w 0xcdc04d40038022 0x7740c240038006 0x17ec1d984228037 0xae0018156803b))) (q (q (w 0xac009c0590025 0x1f3478883a88057 0x3449689990d82 0x3cc2c389251266) (w 0xac00980591246 0x108a009c92f0006 0x1c741b483b3101a 0xae1618a0f0186)) (q (w 0xc5a009c0110025 0xbe001802d80b2 0xce02c8c330029 0x3d2028c0590029) (w 0x15f449c82010a72 0x344a08059126e 0x4449d802f128e 0x15e0da893880ab))))) (q (q (q (q (w 0x4402a800d0065 0x10ec50388648067 0x8047b289370156 0x250401780591272) (w 0xcc009800d1286 0xa5c0e6827a80ab 0x22c444e80ae80b7 0x16c45d88b5116e)) (q (w 0xcc0098003028e 0x340178ecd00aa 0x225c43e80ae80b7 0xe94032820b112a) (w 0x1c7441f805b008e 0x4c02a802f1d9a 0x3400f800d0006 0x21e44dc8988803f))) (q (q (w 0x2814372404792ce 0x67c1a48343071e 0x1b046d880470e5e 0x3b3402a8e51039a) (w 0x161c377800d005e 0x16407985850936 0xc019801f0026 0x11e777804680b7)) (q (w 0x209c47b80c910d5 0x1e3c4d682950f5e 0x16c021836d0dca 0x161424d8047074a) (w 0xc019805901e6 0x34017801f0dde 0x343a009c0550026 0x139c286851301ee)))) (q (q (q (w 0x16c00982270d0a 0xcdc02c80f30b0a 0x1a92001c0330006 0x24e4100893719ea) (w 0x4400140139282 0x7e69d8db68007 0x140a017c2b9109d 0x164c00f80d71a82)) (q (w 0x16fc0ff800d066e 0x32fa019c02d0006 0x164c66682050aca 0x11e5b887290ef2) (w 0x16442780d31469 0x3b3448f804716e2 0x4400680030066 0x5047af8584808f))) (q (q (w 0x4444840558da2 0x81c10482bb0d8a 0x24ec4f982a500ba 0x34c424d85a10572) (w 0x34ac4e685f9170a 0x9242c78593035a 0x1c6c3fd8047018a 0x2dc4394879b0eda)) (q (w 0x247c49e8941128e 0xcc7668003066e 0x11e0088051001a 0x85c6b18143004d) (w 0x38c2df8d7b04ee 0x5cc06280278b0e 0xcc02383370b26 0xcc02a8003001a)))))) (q (q (q (q (q (w 0x11e0238003001a 0x1560f481e31999 0x2d5c47e81051b71 0x3402c81bd1aee) (w 0x4402380330006 0x164c0b9802680b7 0x11140718d02804f 0x16c02c8de9004e)) (q (w 0xc01980470b7e 0x6c2001c337001a 0x27a413782cf0622 0xe8c0ca88e51166) (w 0xe7c037400d82b2 0x1ca40618a0f0eda 0xc6400e40278586 0x24240a78014803b))) (q (q (w 0x164001831f0067 0x1640018032808f 0x5140eb8c948067 0x10dc5fc8ee11056) (w 0x24dc1008a9d1322 0x3c6400c405b80b2 0x17602b89468033 0x24ec2be8cf500b6)) (q (w 0x11c02280331cf6 0x11c73d801500b2 0x9cc183405b80b2 0x33d402e80590bfe) (w 0x11c48f893b0afa 0x5402d803300b2 0x11e02c80471cf6 0x24dc10083231271)))) (q (q (q (w 0x30467a805b80b2 0xcc49d89410afa 0x5402c80471866 0x5602c80471866) (w 0xb0c5078afd1429 0x16441c89228067 0x11c40b8a32808f 0x17602c892319c6)) (q (w 0x21944a0809700b5 0x62202dc059126e 0x2e448f405f80b2 0x3a74113406380b2) (w 0x283c36083670b16 0x19605582f90186 0x22cc4f482cf01d5 0x5641d188811006))) (q (q (w 0xa40a788a3001a 0x241c46089131232 0x5402c80031212 0x18a006c2f9063e) (w 0x39ec17c80e50e86 0x21ea031c059001a 0x335c055806503a2 0x1641f782210552)) (q (w 0x283c16186f50ed2 0x634024406585f2 0x17e403286811126 0xe8412483850846) (w 0x9c1ce839f0746 0x30c50789d10226 0x18c161805f0036 0x1da454b80150006))))) (q (q (q (q (w 0xbe43a8881f0dea 0x9e02c800d1cf6 0x29240be80ab13e1 0x16473d82f90e52) (w 0x3600a800d004e 0x9e113868d0819 0x247408085851732 0x241c487882b00da)) (q (w 0x3400180291146 0x80c4d5405f802a 0x1d340ab87e7123a 0x245c48780291146) (w 0x8c430805f00ee 0x243445183a302b2 0xc48489070052 0xc7c00a800d00b2))) (q (q (w 0xe8c0e48a468047 0x241c0148d6f1146 0x17e02c80031212 0x3b8408080270b09) (w 0x24e4415806d128e 0x9e05588a7123e 0xec4080804f0dbd 0xdbc199839d0d82)) (q (w 0x20644d6835f0f1e 0x22941ae89a70f9a 0x16446289291dae 0x14c2027c2c300be) (w 0x25644558da1021a 0x1644d380a3013e 0x28a41c782f50cbe 0x77412389ad0efa)))) (q (q (q (w 0x1bac2ee8a330f1e 0x18e6d885d30586 0x40400b86130dbd 0xe741d186c11dc2) (w 0x1bbc415804f00c6 0x2ac1bd804317f2 0x1a9200bc05f004e 0x3b5c492892d0f9a)) (q (w 0x393c4b7404f80b2 0x28cc3c78249135a 0x1a92031c2c30bba 0xe8c45a88ad0146) (w 0x1740278db100c6 0x2ac01382c3002e 0x34011805f0dd6 0x101c53a4017802a))) (q (q (w 0x16f43f887a90882 0xf443f8041007e 0x2b14391880d017e 0x232449b8865094e) (w 0x161a013c059123e 0x217a01ec58b01f6 0x1e3c40689e315fa 0x10142448b58807f)) (q (w 0x16466b86ef0d9e 0x18e401f89ad14d2 0xf40e985551652 0x5c11e8cd7004e) (w 0x1bbc02c837b0086 0x54011805f001a 0x115c02387ee802f 0xfc4e087f90036))))))) (q (q (q (q (q (q (w 0x161410182c30936 0x1dc07987e70026 0xc3a6879f02ae 0x8c00686eb00b2) (w 0x2502006c017002a 0x247c67a89390002 0x2462000c0590006 0x4e0068003063e)) (q (w 0x266c74e81010605 0x22dc1ef865306ce 0x1dfc4a180ab05fa 0x1e3c39e8a5514da) (w 0x20ac4978e4f135a 0x3324352899300ee 0x1640098a4912c6 0x5e00a800d12e2))) (q (q (w 0x266c79f8471011d 0x36c63d8b290302 0x20ac00b823d037e 0x26b44c9878f00ee) (w 0x25c46648e4f0d4a 0x24bc4b180131492 0x5402c800d1286 0xc7c483400d8022)) (q (w 0xc70f40138006 0xc18f804a802b 0xc7c0294017801a 0xc0098015002e) (w 0x28e2009c00d05f2 0x35640b880cb0402 0x16fc5048d170572 0x16454180031212)))) (q (q (q (w 0x2194252805b001a 0x24ec49b800d0076 0x4c02c8a8319ea 0x2e1424d8056802b) (w 0x251c001890904e6 0x49c09d4017801a 0x1d0c50b81a100e6 0x333410282ab0ed6)) (q (w 0x221c00b8593055a 0x2a0c00a894709ee 0x24dc484893b19ea 0x16fc00188c9127a) (w 0x1640098045001a 0x14319800e802b 0x1600a8013001a 0x54002807900a1))) (q (q (w 0x32002c0590026 0x3e006884f01c6 0x3402c80e10001 0x14007808d00a2) (w 0x60a000c00d00b2 0x291c6bd89ad06ce 0xa46b788a30746 0x1640018909120e)) (q (w 0x140a001c013001a 0x32045ad86610c32 0x3bc453a40058b7e 0x154056840500fa) (w 0x140c288886503a6 0x134c30e850b06ea 0x2e1c5ad899f0936 0x161c2c28c1b1af6))))) (q (q (q (q (w 0x16fc27b817318ca 0x340008003000a 0x4c02c8a83126e 0x68c25c8868801f) (w 0x144408c840512aa 0x134c6af83670a26 0x16146bd899f0936 0x14009805902e6)) (q (w 0x3c00680010006 0x1b440a082288007 0x4400680010006 0x2001c3830003) (w 0x96c0004005877a 0x3e1cd8000801b 0x2009c3cf0001 0xf0400040158bc6))) (q (q (w 0x8e0018df8802f 0x2001c00302d1 0x2d4000402787b6 0xfe3fb8000807b) (w 0x2020c9a90001 0x2c00040459076 0x2e01480608003 0x228c48e83b50dfd)) (q (w 0x222a023c9090052 0x1002025c31514a2 0x243448788a302b6 0x24ea027c917123a) (w 0x219449c893707fe 0x8a028c941128e 0xd32011c271197a 0xa9a029c2ef06d2)))) (q (q (q (w 0x3fa02ac6f50ed2 0x1894121824b040e 0x1bd43b480550552 0x42c14d835080ab) (w 0x177202bc11f06da 0xb0c01a879d0046 0x7740c288c88047 0x13fc1b4841680b7)) (q (w 0x5ec4f180c3006a 0x330c4ae893712c6 0x27c40181190242 0x16c38e878f0146) (w 0x7c202ec7290eda 0x256202fc7f511f6 0x17e1b4805f03ca 0x258c4f180c3006a))) (q (q (w 0x1e3c051895d126e 0x16c4ef871d101a 0x1abc34a87290eda 0x5402e8059033a) (w 0x5400f86af0d2a 0x7c04e40358b26 0xd62c98015006a 0x70417785db0125)) (q (w 0x24ec0838c010dfa 0x221c4a18449057e 0x1eec38e87db127a 0x47c3a8881f01ca) (w 0x1f0c11e89df0342 0x29c090824b0012 0x48c00a87290eda 0x3102004c6950c4a)))))) (q (q (q (q (q (w 0x241618053130e 0xaa4125817b025a 0x48c09087790556 0x1ca43b680a70c4a) (w 0x3a004c0150d2a 0x2f0c5178d01002e 0x8fc18780538a26 0x29c08c82a700aa)) (q (w 0x277c0d081530eda 0x1d4440f80f90e52 0x1a54312811f110e 0x1bf40e0893880ab) (w 0x15411e84491276 0x1f6c49b88871286 0x47c07287bb0e3a 0x68400a876d014e))) (q (q (w 0xd1407c872913be 0x1d4440f86250012 0x10140f740558d2a 0x36428a8015013a) (w 0x12d403889e302f6 0xd1419f80f900aa 0x1eec38e878f0012 0x4643a8881f01ca)) (q (w 0x164394876d014e 0x1a5400a809d0c4a 0x1244a040098d5e 0x29c00489931306) (w 0x1abc34a87290eda 0xaa2004c015013a 0x7c004405589fe 0x262c98015006a)))) (q (q (q (w 0xd600a8593003d 0x14542028bff01a9 0x1ef44868917002a 0x17e408086de80b7) (w 0xc640a484231222 0x1e4c4d68243073a 0x4640d18a910cd6 0xb0c1ae881900b6)) (q (w 0xbdc31889131182 0x246448680150b26 0xd402c8909122e 0x1646b740358012) (w 0x2600a8009006a 0x34c401d8d3b0131 0x2400a81ff0c16 0x3acc006800e806b))) (q (q (w 0x2f0c2898a2f008a 0xb0c0a988971cde 0x46408f80550342 0x1ca4312876d13be) (w 0x39ec00480070d2a 0x3402007c015006a 0x39bc5e18053001a 0xedc08c8153110e)) (q (w 0x1c34a862506c2 0x240078937002a 0x3e00a80351cf6 0x277c0ce836b00bd) (w 0x17450780c3101a 0x39ec34a871d0e52 0x5405188d112ba 0x3c67a8a49000e))))) (q (q (q (q (w 0x3e02c8015006a 0x2444076803d068d 0x1a8c087868d0b8e 0xd9c138869f017a) (w 0x19ac3c98a91135a 0xb0c1ae881917a6 0x5431989131182 0x128c0448910806b)) (q (w 0x145420285eb0936 0x20ac09780350232 0xb0c1ae87bd000e 0x18cc48988c11212) (w 0x4f201ac90d002a 0x1b7c2fa8533086e 0xfc22988611222 0xec33088ef02ba))) (q (q (w 0x2464305801f1a62 0x24346b78633006a 0x1640078009002a 0x2944e480e68013) (w 0x1eec49b89431272 0x1c39480e513be 0x3e00a8e7b0d2a 0x1fb462085910cf9)) (q (w 0xb0c4c3897107e2 0x6c02a81a102f2 0x1db44ef881f0246 0x1c39487510c4a) (w 0x39ec2e98695001e 0x33a007c009002a 0xd6312801b8232 0x1a5454189470d4e)))) (q (q (q (w 0x1c34a80348077 0x2fec1438a24800f 0x3741b3800d0c1e 0x1e3c02b888b0d46) (w 0x1a5439f89ad0e2a 0x68a006c6330b7e 0x54003800d0036 0x3c00480150076)) (q (w 0xce40788664800f 0x1b0c0f880230842 0x1db4301836b06d2 0xac50780c30f32) (w 0x39ec524872900ba 0x1a9c468895d0d2a 0x2562006c0a3126e 0x126c6af8ddf105e))) (q (q (w 0x259c00a8cd70466 0x259c00686950012 0x174c00380090146 0x2abc041400f802a) (w 0xa8c14e87011116 0x1a5449b800d001e 0x28c4b38cd70ba6 0x1e0048007002a)) (q (w 0x263c4cd8049128d 0x101468280d4801b 0x3943dd89410a2a 0x2c9a007c0151bd2) (w 0x10bc0018c1706d2 0x101406a843f0876 0xb0c4c389930a2a 0x48408c80a700aa)))))))) (q (q (q (q (q (q (w 0x1e643dd800f0246 0x3943a1800d0342 0x1db405386250232 0x1c3578de90e52) (w 0xe00a80090d2a 0x25744b18049126d 0x1ca43b680a70006 0x1abc34a80151bd2)) (q (w 0xac67a4003800e 0x292446889671dca 0x37a400480030146 0x1c3578695002a) (w 0x542c98009018a 0x31fa001c059000e 0x11c451878f135a 0x243c5b689110052))) (q (q (w 0x242416180710fca 0x2464319891d1226 0x372003c015121a 0x24442df8109006e) (w 0x3631a891d0d4e 0x195452a8cf31211 0x272463f87cf0e7a 0xa4451815b0a82)) (q (w 0x1a9c003890f001a 0x544868633123a 0x35a40108b6c800f 0x3a2c45180291222) (w 0x18cc48e8919121e 0x1c48b8015121a 0x35bc0038593018a 0x1640048003002a)))) (q (q (q (w 0x128c00c89308007 0xe0098002800f 0x188a004c0251271 0x440014005800a) (w 0x152c1da85608007 0x5400f80c4801b 0x27a41718878801f 0x10409840199086)) (q (w 0x6e09c85950072 0x7e445836d1219 0x6e00980030035 0x15f2011c003062d) (w 0xc004849b0452 0x33d400d89411276 0x24245e48741143a 0xc400a8887126e))) (q (q (w 0x5408b80688013 0x243424a8a0c806b 0x37a401a895b1116 0x213c0004035802a) (w 0xc01a82b90586 0xb1c4874035802a 0x245c48e89111ad2 0xc00082c31916)) (q (w 0x19aa01bc0150146 0x1bac378821d09fe 0x42448740398146 0x213c15c80391222) (w 0x18d400a86eb0006 0xd400a8de9006e 0x29141f58080806f 0x285c574857f0952))))) (q (q (q (q (w 0x1e543cb8a55152e 0x5ec7728b9f0f22 0xc400180150002 0x256c4ae86eb0012) (w 0x222c00d896112ce 0xb7c05d403b921a 0x21a401d884f0b7e 0x243400f811f12aa)) (q (w 0x5401a80371116 0xc00480310036 0xc0ab40098046 0x1aa405940238012) (w 0x24244a08947052a 0x13417589308063 0x13a01ac0a3052a 0x12a01bc7b90052))) (q (q (w 0x255424a88690156 0xdc14a836d006a 0x5400d8de90062 0xc601180090086) (w 0x3cc49c8d5d0049 0x33d45e48741143a 0x5448489371282 0xbc00040258006)) (q (w 0xc00a8c8b0072 0x243c74588a2805f 0xbc48b891d0052 0x1302014c0150146) (w 0x104c26784c909ce 0x255407988690b0a 0xa4486801f052a 0x10c0118031004a)))) (q (q (q (w 0x5400d8de90006 0x16400980110012 0x15c4225865c8013 0x4e40208bc301da) (w 0xc2ca8009101e 0x165419488510d0a 0x1ef428f401b8006 0x4bc25184af0042)) (q (w 0x23a44ba89670146 0x19aa00fc2c3131e 0x6a011c6590682 0x28400a401b8026) (w 0x2200dc01b0006 0xd3a012c00305fe 0x25f401582c30072 0x3632014c17f1302))) (q (q (w 0x3c216807b05be 0x2400185bf045a 0x3b40af87c48057 0x224c23a89a10b8a) (w 0x3abc0d789d5002e 0xc00480050cee 0x24dc010857a805f 0x27402c857d19ea)) (q (w 0x251c29c801b002a 0x259a010c93b1272 0x7e161801f0072 0xc606180070629) (w 0xe4455800d12c1 0x4161801f0062 0x5404e800300b2 0x3600d802f1caa)))))) (q (q (q (q (w 0x9844bd856112f9 0x5454f800d1302 0x3600d802f0042 0x20344b088d10039) (w 0x1c7450780070186 0xe7472540078586 0x234c035856110d2 0x2914013895912c2)) (q (w 0xb0c00f80070072 0x940008a0301e6 0x274001800900b2 0x6c0178e55002a) (w 0x1c46c8028800f 0xbc72a8021001a 0x1e00d8015013a 0x142006c0030059))) (q (q (w 0x1c006802b00b2 0x464011401d8036 0x100c07e851319ae 0x37a415c83670cd2) (w 0x1a8c3688b870452 0xc00a8059109e 0x3472a801d0b7e 0x1e00d8007001e)) (q (w 0x278a007c5090045 0x26841b385bb0332 0x224c0c385f90116 0x19dc75781af002e) (w 0x18c40018009000a 0x5448c82c3122e 0x5e02c890c800b 0x247429c85fb18c2)))) (q (q (q (w 0x243c4848919000a 0x1600a801b122e 0x5a00ec0031341 0x2474015886107fe) (w 0x243c00285bf003a 0x1c488801b122e 0x45a002c0110026 0x7441fa40078036)) (q (w 0x5e00280090006 0x25449b84a7058d 0x5c432823d00b2 0x24e468084451286) (w 0x6c00a8941128e 0x2f0c00183e1001a 0x200ec0050012 0x6401983671af6))) (q (q (w 0x243a000c003002a 0xd2c11e800f0016 0x161c24d81cd0002 0x37a466b80f30b0a) (w 0x6c001801500b2 0x14004800d000e 0x4c008801d002e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h79 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563735 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u98 Z1742 98),Z2762⟩,⟨⟨Z283,Z3922,Z283,Z283⟩,(R u82 Z1107 82),Z1968,(R Z2991 u60 60)⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,(R u98 Z2148 98),(R u63 Z3274 63)⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,(R Z1441 u96 96),Z2461,Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R u34 Z1810 34),Z2801⟩,⟨⟨(R u15 Z318 15),Z3943,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1145,Z2016,(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨(R u15 Z524 15),Z4051,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1306 18),Z2285,Z3359⟩,⟨(R (R u15 Z748 15) u31 31),Z1502,(R u98 (R u82 Z2577 82) 98),Z3635⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,Z1025,Z1874,Z2883⟩,⟨⟨Z380,Z3983,Z380,Z380⟩,Z1190,Z2045,Z3194⟩,⟨⟨Z594,(R Z4074 u96 96),Z594,Z594⟩,Z1350,Z2339,Z3464⟩,⟨Z793,Z1535,(R u115 Z2679 115),Z3697⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3901,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R u34 Z1918 34),Z2933⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,(R Z1229 u96 96),Z2083,(R Z3229 u128 128)⟩,⟨⟨(R u15 Z631 15),Z4109,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u95 Z1379 95),(R Z2378 u109 109),Z3524⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1630 u31 31),Z2722,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3816,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,(R u107 Z1777 107),Z2779⟩,⟨⟨(R Z295 u66 66),Z3926,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),Z1983,Z2997⟩,⟨⟨Z462,(R Z4035 u96 96),Z462,Z462⟩,Z1285,(R u98 Z2161 98),Z3321⟩,⟨⟨Z717,Z4146,Z717,Z717⟩,Z1455,(R (R Z2485 u111 111) u128 128),Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z984 18),(R u34 Z1815 34),(R u63 Z2808 63)⟩,⟨⟨Z332,Z3947,Z332,Z332⟩,(R Z1154 u31 31),Z2025,(R u63 Z3126 63)⟩,⟨⟨(R u107 Z547 107),Z4057,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1323 82),Z2297,Z3399⟩,⟨(R u15 Z778 15),Z1509,(R u115 Z2623 115),Z3642⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,Z1038,Z1882,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z388,(R Z3987 u96 96),Z388,Z388⟩,Z1197,Z2052,Z3199⟩,⟨⟨(R Z613 u108 108),Z4079,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1357,Z2344,Z3489⟩,⟨Z797,(R Z1547 u96 96),(R u115 Z2683 115),Z3725⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3906,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,(R u98 Z1936 98),Z2946⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u96 96),(R u107 Z2094 107),(R u63 Z3235 63)⟩,⟨⟨Z643,(R Z4124 u109 109),Z643,Z643⟩,Z1395,(R u63 Z2390 63),Z3540⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2733,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u115 Z952 115),(R u115 (R u107 Z1789 107) 115),Z2787⟩,⟨⟨(R u15 Z305 15),Z3932,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1126,(R (R Z2005 u111 111) u119 119),(R u124 Z3007 124)⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,(R u18 Z1290 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3328⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,(R Z1471 u31 31),(R Z2511 u51 51),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R u98 Z1838 98),(R u63 Z2821 63)⟩,⟨⟨(R Z347 u79 79),Z3953,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u95 Z1163 95),Z2031,(R u63 Z3136 63)⟩,⟨⟨(R Z559 u79 79),Z4062,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1332 82),Z2302,Z3434⟩,⟨(R u15 Z782 15),Z1514,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3663⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3883,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R (R Z1900 u97 97) u109 109),Z2912⟩,⟨⟨Z395,Z3993,Z395,Z395⟩,Z1202,Z2056,Z3220⟩,⟨⟨(R Z617 u108 108),Z4093,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1366 u31 31),Z2368,Z3496⟩,⟨Z821,(R u127 (R u95 Z1594 95) 127),(R u124 Z2693 124),Z3738⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3911,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),(R Z4019 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,Z2117,(R u63 Z3242 63)⟩,⟨⟨(R (R Z667 u79 79) u109 109),(R Z4129 u109 109),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,Z1411,(R u63 (R u15 Z2402 15) 63),Z3572⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1720 34),(R (R Z2748 u119 119) u125 125),Z3793⟩⟩⟩,⟨⟨⟨⟨Z88,Z3832,Z88,Z88⟩,(R u115 Z963 115),Z1799,Z2794⟩,⟨⟨Z310,Z3937,Z310,Z310⟩,Z1133,(R (R Z2010 u111 111) u119 119),(R u124 Z3112 124)⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R u18 Z1299 18),Z2236,Z3337⟩,⟨⟨(R u15 Z726 15),Z4162,(R u15 Z726 15),(R u15 Z726 15)⟩,(R u95 Z1484 95),(R u34 (R u18 Z2551 18) 34),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),Z1854,Z2869⟩,⟨⟨(R Z352 u79 79),Z3958,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1182,Z2041,(R u63 Z3140 63)⟩,⟨⟨Z586,(R (R Z4069 u96 96) u109 109),Z586,Z586⟩,Z1343,Z2332,Z3458⟩,⟨(R u15 Z786 15),Z1526,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3895,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R u34 Z1910 34),Z2920⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,Z1215,Z2060,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z621 15),(R Z4104 u109 109),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u95 Z1372 95),Z2374,Z3506⟩,⟨(R (R Z828 u79 79) u96 96),Z1618,Z2710,Z3756⟩⟩,⟨⟨⟨Z244,Z3917,Z244,Z244⟩,(R u18 Z1088 18),Z1955,Z2965⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,(R u34 Z2128 34),(R u63 Z3267 63)⟩,⟨⟨Z693,Z4134,Z693,Z693⟩,(R u124 Z1429 124),Z2456,Z3579⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2753,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768⟩,⟨⟨Z287,Z3923,Z287,Z287⟩,(R u82 Z1109 82),Z1974,(R u124 Z2992 124)⟩,⟨⟨(R u65 Z450 65),Z4031,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,(R u98 Z2151 98),Z3317⟩,⟨⟨Z713,Z4143,Z713,Z713⟩,Z1447,Z2476,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3841,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u34 Z1811 34),Z2802⟩,⟨⟨(R u15 Z320 15),Z3944,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1148,Z2019,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4053,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1316 82),Z2286,Z3392⟩,⟨(R (R u15 Z749 15) u31 31),Z1503,(R u98 (R u82 Z2583 82) 98),Z3637⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3875,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1027,Z1875,Z2884⟩,⟨⟨Z381,Z3984,Z381,Z381⟩,Z1191,Z2046,Z3195⟩,⟨⟨Z597,(R Z4075 u96 96),Z597,Z597⟩,Z1351,Z2341,Z3465⟩,⟨Z794,Z1536,(R u115 Z2680 115),Z3703⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3902,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,(R u34 Z1922 34),Z2934⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,(R Z1230 u96 96),(R Z2086 u43 43),(R u63 Z3232 63)⟩,⟨⟨(R u15 Z632 15),Z4110,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u95 Z1384 95),(R Z2379 u109 109),Z3525⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1631 u31 31),Z2724,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z940 u51 51),(R u115 Z1778 115),Z2781⟩,⟨⟨(R Z296 u66 66),Z3928,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z1984,Z2998⟩,⟨⟨(R Z483 u2 2),Z4036,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1286,(R u98 Z2163 98),Z3323⟩,⟨⟨Z718,Z4147,Z718,Z718⟩,Z1467,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3604⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),(R u98 Z1826 98),(R u63 Z2814 63)⟩,⟨⟨Z333,Z3949,Z333,Z333⟩,(R Z1155 u31 31),Z2026,(R u63 Z3127 63)⟩,⟨⟨(R u107 Z548 107),Z4058,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1325 82),Z2298,Z3405⟩,⟨(R u15 Z779 15),Z1510,(R u115 Z2624 115),Z3644⟩⟩,⟨⟨⟨Z185,Z3880,Z185,Z185⟩,Z1039,Z1888,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z391,(R Z3988 u96 96),Z391,Z391⟩,Z1198,Z2053,Z3200⟩,⟨⟨(R Z614 u108 108),(R Z4083 u109 109),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1361,Z2345,Z3491⟩,⟨Z814,(R Z1548 u96 96),(R u124 Z2690 124),Z3726⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3908 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1074,(R u98 Z1937 98),Z2947⟩,⟨⟨(R u1 Z420 1),Z4016,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2100,(R u63 Z3237 63)⟩,⟨⟨Z650,(R Z4125 u109 109),Z650,Z650⟩,Z1399,(R u63 (R u15 Z2392 15) 63),Z3542⟩,⟨(R u18 Z886 18),(R u34 (R u1 Z1669 1) 34),Z2736,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z953 115),(R u107 Z1790 107),Z2788⟩,⟨⟨Z307,Z3933,Z307,Z307⟩,Z1129,(R Z2006 u111 111),Z3016⟩,⟨⟨Z498,Z4042,Z498,Z498⟩,(R u18 Z1293 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3331⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,(R Z1473 u31 31),(R Z2512 u51 51),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),(R u98 Z1841 98),(R u63 Z2826 63)⟩,⟨⟨(R Z348 u79 79),Z3954,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u95 Z1166 95),Z2034,(R u63 Z3137 63)⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,(R u82 Z1334 82),Z2329,Z3439⟩,⟨(R u15 Z783 15),Z1515,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3884,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,(R (R Z1903 u97 97) u109 109),Z2914⟩,⟨⟨Z398,Z3994,Z398,Z398⟩,Z1211,Z2057,Z3221⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,(R Z1367 u31 31),Z2369,Z3498⟩,⟨(R (R Z824 u79 79) u96 96),(R u127 (R u95 Z1597 95) 127),Z2700,Z3739⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3913,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1082 18),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4020,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,(R u34 Z2119 34),(R u63 Z3244 63)⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R Z4130 u109 109),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,(R Z1418 u60 60),Z2435,Z3575⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),(R Z2749 u119 119),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,Z964,(R u34 Z1800 34),Z2795⟩,⟨⟨(R u15 Z314 15),Z3939,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1136,Z2011,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4047,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1302 18),Z2241,Z3339⟩,⟨⟨(R u15 Z729 15),Z4164,(R u15 Z729 15),(R u15 Z729 15)⟩,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3620⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u82 Z1011 82),Z1866,Z2875⟩,⟨⟨Z353,Z3960,Z353,Z353⟩,Z1184,Z2042,Z3149⟩,⟨⟨Z588,(R Z4070 u96 96),Z588,Z588⟩,Z1344,Z2333,Z3460⟩,⟨(R u15 Z787 15),Z1532,Z2647,Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3896,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R u34 Z1911 34),Z2922⟩,⟨⟨Z402,Z4000,Z402,Z402⟩,Z1218,Z2063,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4105,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u95 Z1373 95),Z2375,Z3517⟩,⟨(R u18 (R u1 Z833 1) 18),Z1620,Z2719,Z3758⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u18 Z1089 18),Z1958,Z2971⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,(R u34 Z2131 34),(R u63 Z3268 63)⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,(R u124 Z1430 124),Z2458,Z3582⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),Z2755,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,Z917,Z1746,Z2776⟩,⟨⟨Z288,Z3924,Z288,Z288⟩,(R u82 Z1113 82),Z1979,(R u124 Z2994 124)⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,(R u98 Z2152 98),Z3318⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,Z1452,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),(R u34 Z1813 34),Z2804⟩,⟨⟨Z329,Z3945,Z329,Z329⟩,(R Z1151 u31 31),Z2020,(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨(R Z536 u43 43),(R Z4055 u109 109),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1319 82),Z2294,Z3395⟩,⟨(R (R u15 Z750 15) u31 31),Z1504,(R u98 (R u82 Z2586 82) 98),Z3639⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,Z1032,Z1877,Z2897⟩,⟨⟨Z383,Z3985,Z383,Z383⟩,Z1192,Z2047,Z3197⟩,⟨⟨Z599,(R Z4076 u96 96),Z599,Z599⟩,Z1355,Z2342,Z3467⟩,⟨Z795,Z1545,(R u124 (R u115 Z2681 115) 124),Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3903 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u34 Z1924 34),Z2935⟩,⟨⟨(R u1 Z408 1),Z4011,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1232 u96 96),(R Z2088 u43 43),(R u63 Z3233 63)⟩,⟨⟨(R u15 Z633 15),Z4111,(R u15 Z633 15),(R u15 Z633 15)⟩,(R Z1391 u123 123),(R Z2380 u109 109),Z3536⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2726,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u51 51),Z1779,Z2782⟩,⟨⟨Z300,(R Z3930 u109 109),Z300,Z300⟩,(R u82 Z1120 82),Z1985,(R u124 Z3003 124)⟩,⟨⟨Z486,Z4038,Z486,Z486⟩,Z1287,(R Z2166 u108 108),Z3325⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,(R Z1469 u31 31),(R (R Z2487 u108 108) u128 128),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),(R u98 Z1828 98),(R u63 Z2815 63)⟩,⟨⟨Z336,(R Z3951 u109 109),Z336,Z336⟩,(R u95 Z1157 95),Z2028,(R u63 Z3128 63)⟩,⟨⟨(R u107 Z554 107),Z4060,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u82 Z1328 82),Z2299,Z3418⟩,⟨(R u15 Z780 15),Z1512,(R u115 Z2630 115),Z3651⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,Z1043,Z1894,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z392,Z3989,Z392,Z392⟩,Z1199,Z2054,Z3201⟩,⟨⟨(R Z615 u108 108),Z4085,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1363 u31 31),Z2354,Z3493⟩,⟨Z816,(R Z1552 u96 96),(R u124 Z2691 124),Z3733⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3909,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u98 Z1938 98),Z2948⟩,⟨⟨(R u1 Z421 1),Z4017,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R u107 Z2106 107),(R u63 Z3238 63)⟩,⟨⟨Z652,(R Z4126 u109 109),Z652,Z652⟩,Z1400,(R u63 Z2396 63),Z3543⟩,⟨(R u18 Z887 18),(R u34 Z1716 34),Z2745,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z961 115),(R u115 Z1791 115),Z2789⟩,⟨⟨(R u15 Z308 15),Z3935,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1130,(R (R Z2008 u111 111) u119 119),(R u63 Z3031 63)⟩,⟨⟨(R Z509 u66 66),Z4043,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1296 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3333⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,(R u95 Z1474 95),(R u115 Z2525 115),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),(R Z1850 u108 108),Z2859⟩,⟨⟨(R Z350 u79 79),Z3956,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u95 Z1169 95),Z2039,(R u63 Z3138 63)⟩,⟨⟨Z575,(R Z4065 u96 96),Z575,Z575⟩,Z1337,Z2330,Z3445⟩,⟨(R u15 Z784 15),Z1516,(R (R u115 Z2644 115) u123 123),Z3680⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,Z1052,Z1905,Z2915⟩,⟨⟨Z399,(R Z3997 u109 109),Z399,Z399⟩,Z1212,Z2058,Z3222⟩,⟨⟨(R u15 Z619 15),Z4097,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u95 Z1368 95),Z2370,Z3500⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u95 (R Z1600 u79 79) 95) u96 96),Z2708,Z3741⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z429,Z4022,Z429,Z429⟩,Z1254,(R u34 Z2125 34),(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R Z4132 u109 109),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,(R u124 Z1424 124),Z2446,Z3577⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u34 Z1801 34),Z2799⟩,⟨⟨(R u15 Z315 15),Z3941,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1139,Z2013,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4049,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1303 18),(R (R Z2247 u43 43) u60 60),Z3341⟩,⟨⟨(R u15 Z735 15),Z4166,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1500,(R u34 (R u18 Z2560 18) 34),Z3632⟩⟩,⟨⟨⟨Z146,Z3872,Z146,Z146⟩,(R u82 Z1012 82),Z1867,Z2880⟩,⟨⟨Z361,Z3981,Z361,Z361⟩,Z1187,Z2043,Z3177⟩,⟨⟨Z592,(R Z4071 u96 96),Z592,Z592⟩,Z1345,Z2336,Z3462⟩,⟨Z789,Z1533,(R (R Z2671 u51 51) u60 60),Z3688⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3898,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1059,(R u34 Z1916 34),Z2926⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,Z1224,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z628,Z4106,Z628,Z628⟩,Z1375,(R Z2376 u109 109),Z3519⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1628 u31 31),Z2720,Z3759⟩⟩,⟨⟨⟨Z281,Z3920,Z281,Z281⟩,(R u18 Z1094 18),Z1961,Z2972⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R u34 Z2132 34),(R u63 Z3272 63)⟩,⟨⟨Z695,Z4137,Z695,Z695⟩,(R u124 Z1436 124),Z2459,Z3589⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2756,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3814,(R u1 Z12 1),(R u1 Z12 1)⟩,Z922,(R (R Z1770 u43 43) u51 51),Z2778⟩,⟨⟨Z293,(R Z3925 u96 96),Z293,Z293⟩,(R u82 Z1114 82),Z1982,(R u124 Z2995 124)⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,Z1282,(R u98 Z2160 98),Z3319⟩,⟨⟨Z716,Z4145,Z716,Z716⟩,Z1453,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3602⟩⟩,⟨⟨⟨Z113,Z3848,Z113,Z113⟩,(R u18 Z983 18),(R u34 Z1814 34),Z2805⟩,⟨⟨Z330,(R Z3946 u96 96),Z330,Z330⟩,(R Z1153 u31 31),Z2021,(R u63 Z3125 63)⟩,⟨⟨(R u107 Z542 107),Z4056,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1322 82),Z2296,Z3397⟩,⟨Z777,Z1507,(R u98 (R u82 Z2587 82) 98),Z3641⟩⟩,⟨⟨⟨Z176,Z3878,Z176,Z176⟩,Z1037,Z1881,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z384,Z3986,Z384,Z384⟩,Z1196,Z2051,Z3198⟩,⟨⟨Z608,(R Z4078 u96 96),Z608,Z608⟩,Z1356,Z2343,Z3488⟩,⟨Z796,Z1546,(R u124 (R u115 Z2682 115) 124),Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3904,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u98 Z1932 98),Z2938⟩,⟨⟨(R u1 Z411 1),Z4012,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1233 u96 96),(R u107 Z2093 107),(R u63 Z3234 63)⟩,⟨⟨(R u15 Z634 15),Z4113,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1394,(R u63 Z2385 63),Z3538⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2732,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u115 Z950 115),(R u115 (R u107 Z1780 107) 115),Z2783⟩,⟨⟨(R u15 Z302 15),Z3931,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1121 82),Z1988,(R u124 Z3004 124)⟩,⟨⟨Z489,(R Z4040 u109 109),Z489,Z489⟩,Z1288,(R u107 Z2211 107),Z3327⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,(R Z1470 u31 31),Z2488,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u98 Z1837 98),(R u63 Z2820 63)⟩,⟨⟨Z342,Z3952,Z342,Z342⟩,(R u95 Z1160 95),Z2029,(R u63 Z3135 63)⟩,⟨⟨(R u107 Z558 107),Z4061,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1329 82),Z2300,Z3424⟩,⟨(R u15 Z781 15),Z1513,(R u115 Z2636 115),Z3661⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3882,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1044,(R (R Z1899 u97 97) u109 109),(R Z2911 u128 128)⟩,⟨⟨Z394,Z3991,Z394,Z394⟩,Z1200,Z2055,Z3203⟩,⟨⟨(R Z616 u108 108),Z4087,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1364 u31 31),Z2367,Z3495⟩,⟨Z818,(R u127 (R u95 Z1592 95) 127),Z2692,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3910,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u98 Z1942 98),Z2958⟩,⟨⟨(R u1 Z423 1),Z4018,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,(R (R Z2115 u97 97) u109 109),(R u63 Z3241 63)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R Z4128 u109 109),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,Z1406,(R u63 (R u15 Z2398 15) 63),Z3553⟩,⟨(R u18 Z890 18),(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3831,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u115 Z962 115),(R u115 (R u107 Z1792 107) 115),Z2793⟩,⟨⟨(R u15 Z309 15),Z3936,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1132,(R (R Z2009 u111 111) u119 119),(R (R (R Z3042 u43 43) u51 51) u60 60)⟩,⟨⟨(R Z510 u66 66),Z4045,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3335⟩,⟨⟨(R u15 Z725 15),Z4161,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u95 Z1475 95),(R Z2539 u97 97),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),Z1852,Z2863⟩,⟨⟨(R Z351 u79 79),Z3957,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1178 u119 119),Z2040,(R u63 Z3139 63)⟩,⟨⟨Z585,(R Z4067 u96 96),Z585,Z585⟩,Z1341,Z2331,Z3452⟩,⟨(R u15 Z785 15),Z1525,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3682⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u34 Z1906 34),Z2916⟩,⟨⟨Z400,(R Z3998 u109 109),Z400,Z400⟩,Z1214,Z2059,Z3223⟩,⟨⟨(R u15 Z620 15),Z4101,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1370,Z2371,Z3505⟩,⟨(R (R Z827 u79 79) u96 96),Z1617,Z2709,Z3749⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),(R Z4024 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,(R u34 Z2126 34),(R u63 Z3266 63)⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,Z1428,Z2453,Z3578⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R u34 Z1802 34),Z2800⟩,⟨⟨(R u15 Z317 15),Z3942,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1141,Z2014,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z518 15),(R Z4050 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1305 18),Z2284,Z3343⟩,⟨(R (R u15 Z747 15) u31 31),Z1501,(R u34 (R u18 Z2561 18) 34),Z3633⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,Z1023,Z1868,Z2881⟩,⟨⟨Z378,Z3982,Z378,Z378⟩,Z1189,Z2044,Z3182⟩,⟨⟨Z593,(R Z4072 u96 96),Z593,Z593⟩,Z1349,Z2338,Z3463⟩,⟨Z791,Z1534,(R u124 (R u115 Z2678 115) 124),Z3691⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3900,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R u34 Z1917 34),Z2928⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,Z1227,Z2070,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z630 15),Z4107,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u95 Z1378 95),(R Z2377 u109 109),Z3521⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1629 u31 31),Z2721,Z3761⟩⟩,⟨⟨⟨Z282,Z3921,Z282,Z282⟩,(R u82 Z1103 82),Z1962,(R Z2989 u60 60)⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1271,(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,(R u124 Z1440 124),Z2460,Z3591⟩,⟨(R u82 Z912 82),(R u98 Z1740 98),Z2761,Z3808⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
