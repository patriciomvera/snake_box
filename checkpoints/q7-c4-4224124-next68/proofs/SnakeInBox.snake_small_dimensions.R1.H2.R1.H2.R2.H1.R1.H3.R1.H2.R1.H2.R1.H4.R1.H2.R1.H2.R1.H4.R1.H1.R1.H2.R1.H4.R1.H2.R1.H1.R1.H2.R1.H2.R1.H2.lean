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
private def s2189377 : Store4 := (node (node (node (node (node (lf 90119) (lf 62125695688745) (lf 106390194929471083827036192) (lf 3252619)) (node (lf 113259362508938) (lf 68723570810909) (lf 7449960527) (lf 1335342)) (node (lf 6789122479188201341064) (lf 129206509461643) (lf 70926889492541) (lf 133054732320846)) (node (lf 417827) (lf 63228026200147) (lf 3162419) (lf 417827))) (node (node (lf 13355786375) (lf 92487031301390908245950482) (lf 1941733) (lf 3277185)) (node (lf 7674638256168252850316) (lf 1515681) (lf 132506722107568) (lf 16241680498)) (node (lf 10470252690) (lf 14832738445) (lf 1007735) (lf 15705350250)) (node (lf 1876149) (lf 16443416787) (lf 3260741) (lf 1876149))) (node (node (lf 1006739467) (lf 16443154581) (lf 15638012073) (lf 138548129792016)) (node (lf 12013756563) (lf 1468213065706651654) (lf 2007157) (lf 13825065014)) (node (lf 8117414157133615939732) (lf 44535523123217) (lf 3449251) (lf 8117414157133615939732)) (node (lf 12416524425) (lf 104576584825607806998102042) (lf 3359067) (lf 12416524425))) (node (node (lf 86321394720907) (lf 12416622745) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 3691175955) (lf 15638012103) (lf 1999032) (lf 16107044922)) (node (lf 6509830169) (lf 123709085573265) (lf 3473695) (lf 6509830169)) (node (lf 15906218155) (lf 139103053652125) (lf 3359083) (lf 15906218155)))) (node (node (node (lf 1204359) (lf 16174686381) (lf 15101198496) (lf 3375485)) (node (lf 26940249612303) (lf 12685058205) (lf 70926084186161) (lf 13825064995)) (node (lf 828750302635278472) (lf 5436448843) (lf 114852675792889672658288700) (lf 1876058)) (node (lf 1466531) (lf 14295916691) (lf 3359035) (lf 1466531))) (node (node (lf 13355901063) (lf 1482805) (lf 15571108006) (lf 10939924496)) (node (lf 1543675923) (lf 581699) (lf 64329148555347) (lf 475182)) (node (lf 33537051025421) (lf 100949364644900102929465414) (lf 8658067569) (lf 16242221170)) (node (lf 30239724199943) (lf 1098999269653364884) (lf 3342663) (lf 30239724199943))) (node (node (lf 9597722763) (lf 65424633258023) (lf 109412288176133265261609002) (lf 10200924184)) (node (lf 29139004497941) (lf 13490512007) (lf 16443662549) (lf 1876022)) (node (lf 2214813711) (lf 62128917192781) (lf 3383707) (lf 2214813711)) (node (lf 32438747504683) (lf 68725987057755) (lf 3539291) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 12416524441) (lf 139104127639757) (lf 10469457948)) (node (lf 83573018345606) (lf 15638012041) (lf 8389615723) (lf 737347)) (node (lf 10805813401) (lf 132505178579089) (lf 3195173) (lf 10805813401)) (node (lf 26941189349415) (lf 1135030266232406172) (lf 3309933) (lf 26941189349415)))) (node (node (node (lf 1335443) (lf 16174686353) (lf 16309379299) (lf 3539325)) (node (lf 97316511015053) (lf 16980091037) (lf 111225898279995991998988336) (lf 15033172003)) (node (lf 1946378251) (lf 14027432139) (lf 139104664395965) (lf 16912449626)) (node (lf 1384611) (lf 1744981) (lf 3522875) (lf 1384611))) (node (node (lf 40133852274697) (lf 7852236853) (lf 1908841) (lf 113259361976336)) (node (lf 82814444134824463330082835) (lf 696393) (lf 111830139851395719213236274) (lf 15033172014)) (node (lf 85837127663781805736280076) (lf 114912858300615) (lf 3162371) (lf 133056611369066)) (node (lf 3825541159) (lf 1720470) (lf 3457359) (lf 3825541159))) (node (node (lf 13624270987) (lf 11437512781245968695318) (lf 129758144512202) (lf 10201284632)) (node (lf 99516339658901) (lf 1630343) (lf 16980549845) (lf 16912449590)) (node (lf 1288081172622163982) (lf 62128917192721) (lf 3522833) (lf 1288081172622163982)) (node (lf 58827831894059) (lf 68725987057741) (lf 3473761) (lf 58827831894059))) (node (node (lf 3154239499) (lf 11585104750433446215706) (lf 139104396091565) (lf 123155772080156)) (node (lf 84628054252200188107210760) (lf 58829174317131) (lf 8255332443) (lf 16241279043)) (node (lf 15100813469) (lf 132506252353681) (lf 3326245) (lf 15100813469)) (node (lf 11142328842871013457958) (lf 794719) (lf 3457393) (lf 11142328842871013457958)))) (node (node (node (lf 4765048839) (lf 63225610018867) (lf 893029) (lf 3441023)) (node (lf 114910844559501) (lf 1548473) (lf 132506789224625) (lf 15704809578)) (node (lf 3959644179) (lf 14832771277) (lf 139104060407996) (lf 131956428636256)) (node (lf 1482921) (lf 6241853525) (lf 3547567) (lf 1482921))) (node (node (lf 110511187435657) (lf 16443154611) (lf 1908937) (lf 15369109520)) (node (lf 14161191059) (lf 1876169) (lf 134156727894226) (lf 16107044910)) (node (lf 103914386137229) (lf 113813011087502) (lf 3293443) (lf 138554706460786)) (node (lf 12416524455) (lf 1549291054346960968) (lf 3277139) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 31339772813337) (lf 1941613) (lf 128653061865496)) (node (lf 1237015) (lf 5973352521) (lf 7986896951) (lf 15033172026)) (node (lf 2214830105) (lf 123709085573321) (lf 3490077) (lf 2214830105)) (node (lf 4094042157) (lf 139103322218701) (lf 3309923) (lf 4094042157))) (node (node (lf 5301985295) (lf 68723570860085) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 101715631349911) (lf 99740291233316286277107722) (lf 8255135803) (lf 13825253454)) (node (lf 15100813457) (lf 8855446076609906966672) (lf 3457327) (lf 15100813457)) (node (lf 1450033) (lf 1843297) (lf 3391859) (lf 1450033))))) (node (node (node (node (lf 155655) (lf 62125695688721) (lf 123709890896033) (lf 3449251)) (node (lf 113259362508934) (lf 68723570745373) (lf 7449960495) (lf 442403)) (node (lf 720660063086346376) (lf 113263389532298) (lf 68727329366109) (lf 138552290541646)) (node (lf 811043) (lf 63228026183699) (lf 3408183) (lf 811043))) (node (node (lf 10134610055) (lf 133602810945683) (lf 2007269) (lf 83572547584016)) (node (lf 7674638256168252850312) (lf 1450145) (lf 1990771) (lf 16912449571)) (node (lf 10470252682) (lf 8707854109071898132620) (lf 1007727) (lf 16107044965)) (node (lf 1026919682631073954) (lf 14295916693) (lf 3293509) (lf 1026919682631073954))) (node (node (lf 1812062219) (lf 31339772796967) (lf 1925227) (lf 85772107743256)) (node (lf 14161240211) (lf 13893181639) (lf 13724904574675183108148) (lf 737334)) (node (lf 8117414157133615939724) (lf 62128917192783) (lf 3482023) (lf 8117414157133615939724)) (node (lf 15637881001) (lf 1810525) (lf 3391835) (lf 15637881001))) (node (node (lf 95118293049483) (lf 12416524441) (lf 139104396091627) (lf 10940022812)) (node (lf 3691175943) (lf 13490512009) (lf 1900728) (lf 16241279034)) (node (lf 6509830161) (lf 132505178595473) (lf 3490079) (lf 6509830161)) (node (lf 11879686285) (lf 1135030266232471756) (lf 3391851) (lf 11879686285)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 1859683) (lf 3391869)) (node (lf 82208726765350394861289480) (lf 16980091061) (lf 70926083956785) (lf 13825761358)) (node (lf 828750302635262088) (lf 6241755211) (lf 114852675792889672121417788) (lf 15704342618)) (node (lf 1859747) (lf 133604958691475) (lf 3391803) (lf 1859747))) (node (node (lf 13356032135) (lf 4094074931) (lf 127558517047462) (lf 9664053264)) (node (lf 5570224147) (lf 614467) (lf 64329148424243) (lf 548910)) (node (lf 85835946946058649289785356) (lf 100949364644900102929465358) (lf 8658067553) (lf 16912449637)) (node (lf 10846928731713944436742) (lf 14161600663) (lf 3244363) (lf 10846928731713944436742))) (node (node (lf 10403029131) (lf 65424633258007) (lf 109412288176133265261412394) (lf 10200989720)) (node (lf 46731190542357) (lf 1695943) (lf 16443662517) (lf 15704342582)) (node (lf 2214780943) (lf 62127843418129) (lf 3424519) (lf 2214780943)) (node (lf 58827026571307) (lf 53332555816989) (lf 3318163) (lf 58827026571307))) (node (node (lf 1171471) (lf 33539064422427) (lf 139104127639725) (lf 10469531676)) (node (lf 31338296188951) (lf 1044949476249747592) (lf 8389615707) (lf 15033172035)) (node (lf 123705863938201) (lf 132506252353737) (lf 3227941) (lf 123705863938201)) (node (lf 25841409253391) (lf 1135028616360984732) (lf 3285391) (lf 25841409253391)))) (node (node (node (lf 89070240874630) (lf 1080961228892078224) (lf 1089999767986790562) (lf 3359103)) (node (lf 88520417992841) (lf 139100905971869) (lf 111225898279995991730552880) (lf 15033720928)) (node (lf 3959660571) (lf 14832738507) (lf 139104597410012) (lf 15033213024)) (node (lf 1417379) (lf 5973385299) (lf 3277117) (lf 1417379))) (node (node (lf 84122371432583) (lf 12416622771) (lf 1621353596925313064) (lf 9664413712)) (node (lf 10134659219) (lf 11953940565911115726914) (lf 111830139851395168316571698) (lf 827438)) (node (lf 103914386186389) (lf 114363102478534) (lf 3187075) (lf 138554169589866)) (node (lf 3825606697) (lf 1622166) (lf 3490127) (lf 3825606697))) (node (node (lf 11476885643) (lf 11437512781245968597014) (lf 129758144512170) (lf 123155503644696)) (node (lf 117108525703317) (lf 1646665) (lf 16980549813) (lf 548922)) (node (lf 1288081172622131214) (lf 123709085573325) (lf 3424531) (lf 1288081172622131214)) (node (lf 58827026554891) (lf 68725987057693) (lf 3490145) (lf 58827026554891))) (node (node (lf 5301723147) (lf 11585104749883086422042) (lf 139104127393965) (lf 10469810204)) (node (lf 88520954929301) (lf 58829979639883) (lf 8255332411) (lf 16912449603)) (node (lf 10805780625) (lf 8855446076609906966728) (lf 3211559) (lf 10805780625)) (node (lf 11142328842871013457934) (lf 6376087631) (lf 3482023) (lf 11142328842871013457934)))) (node (node (node (lf 79187223900077411688054791) (lf 32439284424723) (lf 958565) (lf 3473791)) (node (lf 114910844559497) (lf 1548465) (lf 132506990739664) (lf 16107044899)) (node (lf 3959644171) (lf 15906513101) (lf 1056891) (lf 133055940280416)) (node (lf 1876137) (lf 7852466261) (lf 3178821) (lf 1876137))) (node (node (lf 756688309946753158) (lf 12685090997) (lf 1908905) (lf 128652524994576)) (node (lf 10403111059) (lf 1745101) (lf 134156727894194) (lf 16241279022)) (node (lf 121508719730837) (lf 1712209) (lf 3326211) (lf 121508719730837)) (node (lf 15637749927) (lf 104576584825608357357961290) (lf 3293523) (lf 15637749927))) (node (node (lf 24740957921293) (lf 31339772715033) (lf 68727060930667) (lf 131951596797976)) (node (lf 1677910035) (lf 7047094345) (lf 16443580601) (lf 827450)) (node (lf 2214830097) (lf 132505178595529) (lf 3359007) (lf 2214830097)) (node (lf 7315365933) (lf 123709890863261) (lf 3342691) (lf 7315365933))) (node (node (lf 113809185431691) (lf 33539064438813) (lf 7584211051) (lf 133051376877596)) (node (lf 101715094462601) (lf 129206509478091) (lf 2072701) (lf 15369617486)) (node (lf 1335331) (lf 8855446076609906933904) (lf 3506479) (lf 1335331)) (node (lf 26941189365777) (lf 106390194929471084095537232) (lf 3424627) (lf 26941189365777))))) (node (node (node (node (lf 9518817198302440800262) (lf 11216124826914660876304) (lf 15101296848) (lf 3187075)) (node (lf 113259295359110) (lf 11658900734477227950124) (lf 7449731119) (lf 1335350)) (node (lf 828750302635278484) (lf 128656552321162) (lf 114852675792889672658419804) (lf 15033172058)) (node (lf 1368227) (lf 12470512450370236071954) (lf 3424567) (lf 1368227))) (node (node (lf 13355835527) (lf 98968060313746) (lf 15638225095) (lf 85771570872336)) (node (lf 7674638256168252833928) (lf 12685090977) (lf 65428794531939) (lf 16912769148)) (node (lf 10403070090) (lf 1695823) (lf 974959) (lf 16108003440)) (node (lf 1368103) (lf 16443482325) (lf 3342661) (lf 1368103))) (node (node (lf 5033287691) (lf 65424767508519) (lf 59930564976683) (lf 10200834072)) (node (lf 14161436819) (lf 13893181639) (lf 13724936101521842143284) (lf 15033172022)) (node (lf 8117414157133615890572) (lf 53331750412305) (lf 3514795) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 53332555817045) (lf 3473755) (lf 15637749897))) (node (node (lf 95118293082253) (lf 1515689) (lf 132507057873101) (lf 10469359644)) (node (lf 10268893331) (lf 15638077641) (lf 16376463544) (lf 16912449594)) (node (lf 18143888220177) (lf 132506252353741) (lf 3522847) (lf 18143888220177)) (node (lf 15906250925) (lf 1008927826794610844) (lf 3457387) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 11879653521) (lf 13060772240729089523746) (lf 3416479)) (node (lf 82209907429036952849072140) (lf 12684992669) (lf 111225898279995991999184976) (lf 737315)) (node (lf 1269787) (lf 5436448781) (lf 139104664527069) (lf 16107044954)) (node (lf 368681) (lf 16309182611) (lf 3473723) (lf 368681))) (node (node (lf 13745036271623) (lf 4094107701) (lf 15570878630) (lf 9664118800)) (node (lf 5570256915) (lf 680003) (lf 111830139851395719213367378) (lf 13825065006)) (node (lf 85837127537679366701088780) (lf 100949364644900102929432590) (lf 8657969249) (lf 16913309820)) (node (lf 92370185240710) (lf 1720518) (lf 3359055) (lf 92370185240710))) (node (node (lf 10403045515) (lf 65424633159703) (lf 109412288176132714901618730) (lf 10201022488)) (node (lf 86321931657363) (lf 13893165191) (lf 139104664576213) (lf 16107044918)) (node (lf 1812127759) (lf 62128917192777) (lf 3244301) (lf 1812127759)) (node (lf 58827831877675) (lf 68725718605853) (lf 3375457) (lf 58827831877675))) (node (node (lf 3154255887) (lf 11585104750433446281258) (lf 130307900154029) (lf 113260167282716)) (node (lf 84628054144109948558278664) (lf 1663051) (lf 8389615675) (lf 15704342595)) (node (lf 10805813393) (lf 123709085524113) (lf 3260709) (lf 10805813393)) (node (lf 61026049810471) (lf 6510338139) (lf 3375473) (lf 61026049810471)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 827491) (lf 3383707)) (node (lf 114910844559503) (lf 139100905906333) (lf 132507057856721) (lf 1335397)) (node (lf 6107144219) (lf 15906480331) (lf 139104597409980) (lf 15369764960)) (node (lf 1482915) (lf 6241820755) (lf 3309885) (lf 1482915))) (node (node (lf 92919001325703) (lf 12685058227) (lf 1974505) (lf 123154966773776)) (node (lf 10403094675) (lf 1679561) (lf 134706483716307) (lf 1876014)) (node (lf 121506572230805) (lf 114363102478478) (lf 3195139) (lf 133057014022256)) (node (lf 7046832169) (lf 53332287332377) (lf 3539279) (lf 7046832169))) (node (node (lf 13624369291) (lf 11437512780695877238806) (lf 129758144315562) (lf 10201374744)) (node (lf 954862087250813074) (lf 5973286983) (lf 16443416757) (lf 13825065018)) (node (lf 1288081172219478030) (lf 132505178595533) (lf 3424537) (lf 1288081172219478030)) (node (lf 94569476931722) (lf 139103322218709) (lf 3514795) (lf 94569476931722))) (node (node (lf 3154239495) (lf 1548349) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 84122774184073) (lf 50033081278475) (lf 8255266907) (lf 13825163342)) (node (lf 123705863905425) (lf 8265082710607389065360) (lf 3359023) (lf 123705863905425)) (node (lf 11142328842871013425166) (lf 778331) (lf 3506545) (lf 11142328842871013425166)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 1876195) (lf 3506559)) (node (lf 6493974569610265067656) (lf 1548449) (lf 132506990739632) (lf 16107462768)) (node (lf 6107127819) (lf 14027432077) (lf 1056887) (lf 138553498501216)) (node (lf 1482925) (lf 7852433429) (lf 3195205) (lf 1482925))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 16175145161) (lf 131951059927056)) (node (lf 12013723795) (lf 125358554317000) (lf 134156727763122) (lf 16912449582)) (node (lf 6936696433977169445004) (lf 53331750412365) (lf 3350935) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 104576584825608357357961242) (lf 3342675) (lf 12416589993))) (node (node (lf 42333143965709) (lf 12416622745) (lf 68726792478797) (lf 133051108442136)) (node (lf 1677910023) (lf 7047159881) (lf 1999080) (lf 1876026)) (node (lf 6509830173) (lf 114912858284177) (lf 3408159) (lf 6509830173)) (node (lf 11879686315) (lf 139103322218653) (lf 3309929) (lf 11879686315))) (node (node (lf 113809185431687) (lf 68723570860077) (lf 7584211023) (lf 138548935098396)) (node (lf 101715094446217) (lf 113813212455051) (lf 68727732084845) (lf 128656685744206)) (node (lf 319523) (lf 8855446076609772716176) (lf 3522863) (lf 319523)) (node (lf 62125695688749) (lf 106390194929471084095537184) (lf 3309941) (lf 62125695688749))))) (node (node (node (node (lf 1138823) (lf 11879686289) (lf 15101296800) (lf 3219847)) (node (lf 1187857) (lf 11658900734476825231388) (lf 1974385) (lf 1335354)) (node (lf 828746454143238280) (lf 1679437) (lf 114852675792889672658419772) (lf 827482)) (node (lf 1400995) (lf 16309199059) (lf 3522871) (lf 1400995))) (node (node (lf 11208417415) (lf 133052988022946) (lf 15571108038) (lf 9663963152)) (node (lf 1204243) (lf 103366442483872) (lf 65428794531891) (lf 442414)) (node (lf 1286173) (lf 44535523139655) (lf 14093889000144529899614) (lf 16241279077)) (node (lf 30239724216359) (lf 16443416725) (lf 3211591) (lf 30239724216359))) (node (node (lf 5033385995) (lf 30239992635415) (lf 109412288176133265261609034) (lf 10939990040)) (node (lf 15944596496403) (lf 1646791) (lf 16980549875) (lf 827446)) (node (lf 2214813719) (lf 62127843434513) (lf 3547567) (lf 2214813719)) (node (lf 1400875) (lf 53332555817037) (lf 3490139) (lf 1400875))) (node (node (lf 112710479126669) (lf 1515673) (lf 132507057873069) (lf 10469425180)) (node (lf 10268893319) (lf 14027399305) (lf 8389615731) (lf 13825065027)) (node (lf 88521223381137) (lf 123709085556881) (lf 3178789) (lf 88521223381137)) (node (lf 15906349229) (lf 1135030266232471708) (lf 3539307) (lf 15906349229)))) (node (node (node (lf 1335435) (lf 16174686377) (lf 13060808269526108487714) (lf 3506557)) (node (lf 82209907429036952849072136) (lf 16980091053) (lf 111225898279995991999184944) (lf 1335386)) (node (lf 1946378259) (lf 7315628109) (lf 139104664527037) (lf 16241279066)) (node (lf 10773348927599370633250) (lf 133055135768722) (lf 3506491) (lf 10773348927599370633250))) (node (node (lf 22541666230281) (lf 7852204085) (lf 15168225446) (lf 9664151568)) (node (lf 5570453523) (lf 811075) (lf 111830139851395719213367346) (lf 737326)) (node (lf 85837127663781805736280084) (lf 100949364644899552838074382) (lf 1729453183732678752) (lf 131957099724906)) (node (lf 3288670247) (lf 14094483606) (lf 3408207) (lf 3288670247))) (node (node (lf 11476787339) (lf 11437512781245968695334) (lf 130307900334283) (lf 113259898847256)) (node (lf 117108257235091) (lf 13893165191) (lf 139104664576181) (lf 16241279030)) (node (lf 1288081172622163990) (lf 62127843385361) (lf 3457297) (lf 1288081172622163990)) (node (lf 32438747488267) (lf 68725987057749) (lf 3408225) (lf 32438747488267))) (node (node (lf 5301739535) (lf 11585104750433446281242) (lf 139104396091597) (lf 10469720092)) (node (lf 84628054252200188107210772) (lf 50033081294923) (lf 8255332459) (lf 16107044931)) (node (lf 123705863938193) (lf 132505178546321) (lf 3309861) (lf 123705863938193)) (node (lf 61026049777679) (lf 6510338127) (lf 3408241) (lf 61026049777679)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 860261) (lf 3408255)) (node (lf 97316510998665) (lf 1135011022027194524) (lf 132507057856689) (lf 1876131)) (node (lf 50031738724379) (lf 13758980237) (lf 139104597278908) (lf 128657893703776)) (node (lf 1417385) (lf 7852433491) (lf 3350935) (lf 1417385))) (node (node (lf 92919001391241) (lf 12148170901) (lf 16175145161) (lf 9664503824)) (node (lf 12013707411) (lf 1745097) (lf 134706483716275) (lf 15704342574)) (node (lf 103914386186381) (lf 114363102445710) (lf 3260675) (lf 138554572243056)) (node (lf 11879653543) (lf 53332287234073) (lf 3162451) (lf 11879653543))) (node (node (lf 13624500363) (lf 1515577) (lf 129207784521898) (lf 15369175064)) (node (lf 954862087519248530) (lf 7047028807) (lf 9298262528114529304756) (lf 737338)) (node (lf 1318945) (lf 114912858316945) (lf 3391773) (lf 1318945)) (node (lf 1417261) (lf 123709890928797) (lf 3162467) (lf 1417261))) (node (node (lf 5301723143) (lf 33539064504349) (lf 9298226494919463764140) (lf 128653330300956)) (node (lf 101715094462613) (lf 58829174300683) (lf 8255266875) (lf 123159127523406)) (node (lf 15100813465) (lf 8855378520966094717072) (lf 3408175) (lf 15100813465)) (node (lf 11142328842320922066958) (lf 778319) (lf 3539313) (lf 11142328842320922066958)))) (node (node (node (lf 10134560903) (lf 63225610002451) (lf 1908965) (lf 3539327)) (node (lf 7674566190327676371080) (lf 1515697) (lf 132506990543024) (lf 16241279011)) (node (lf 6107389979) (lf 15906611405) (lf 1056879) (lf 15704342629)) (node (lf 1876141) (lf 14832804051) (lf 3227973) (lf 1876141))) (node (node (lf 900812294652502150) (lf 16443220149) (lf 16175145129) (lf 133050571571216)) (node (lf 14161207443) (lf 1630279) (lf 133605831098546) (lf 475190)) (node (lf 8117288054694580748428) (lf 53331750412361) (lf 3416479) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 104576584825608357357895706) (lf 3277145) (lf 15637815465))) (node (node (lf 9887797121271134789642) (lf 1515701) (lf 68726792478765) (lf 138548666662936)) (node (lf 3691192343) (lf 14027399367) (lf 16376463544) (lf 15704342586)) (node (lf 2214797329) (lf 132506252353743) (lf 3440927) (lf 2214797329)) (node (lf 12684992683) (lf 139103053717661) (lf 3342697) (lf 12684992683))) (node (node (lf 79174434898054) (lf 68723570860061) (lf 7584210991) (lf 376867)) (node (lf 101715631349897) (lf 129206375243915) (lf 70926889558077) (lf 131955220676686)) (node (lf 352291) (lf 1728595) (lf 3244337) (lf 352291)) (node (lf 26941189333009) (lf 106390194929471084095471648) (lf 3342709) (lf 26941189333009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca2230c41908c1 0x1cee1a1847d07de 0x7ca39ec2bf0759 0x18542ad473f80da) (w 0x1d0608f86d88ab7 0x15d23a1c411084d 0xfc420045758c2a 0x1d1e2ad85cc8e8b)) (q (w 0x184c293474982a6 0x18542e6474b8a92 0x173430a86128e9b 0x1d46200874f8a4e) (w 0xcda2c4c6150b11 0x18542f647538046 0xd5c1ae82bc8eab 0x1d662a385648eaf))) (q (q (w 0x15d42f6475b82a2 0x187630e85268ebb 0x159429385470c3d 0x15e42f985608acb) (w 0x1d8607383b28ebf 0x1d8e27a84f70dad 0x1c123b2c11f02a1 0x7ca3b3c3f107ea)) (q (w 0x18142c0476983a2 0x8860c782210ace 0x5422c0c2df0765 0x37c0a9476b8ebe) (w 0x8cc112476d82c2 0x1dc6231849a8edf 0x10223b9c4c70979 0x1524304477586be)))) (q (q (q (w 0x1dde2ea85d28a93 0x13923bcc5f30b61 0x1dee20f842304ce 0x16ca3bec36b0811) (w 0x15042c245b38baa 0x16163a383fe8a83 0x17342e0c6150b81 0x1b5c27586e48eff)) (q (w 0x1e0e2a2858e8f03 0x15743c2c60d0b15 0x1e0e3c185c68f0f 0x1822347c68f0025) (w 0x1a9400947898b82 0x1a4e34980128f17 0x1692343c6870025 0x1e362b882b30a7a))) (q (q (w 0xf641ea83590579 0xcca3c7c4070812 0x186429347918596 0xf641ea82bc8c33) (w 0x15e62a185788f27 0x486091800d0241 0x4a091c3530579 0x9ba34bc2bd0d2e)) (q (w 0x15042af4795842a 0x124c2a385f68f2f 0x1a1634280128f33 0x182a3cdc5470af9) (w 0x15142b1460b8c1a 0x15142e983fe8ac7 0x1e7627385088a8b 0x1e7e21084230a29))))) (q (q (q (q (w 0x1a9639686a50345 0x14f60c7853d0ae1 0x160a2b8c4c709c1 0x1cb612a826f0f0a) (w 0x16b23d0c4c70975 0x104422945498a92 0x14fc2e183bc8f47 0x1e9630a85ac8a7f)) (q (w 0x18342e147a78b9a 0x1eae16583368f53 0x13723d6c2670215 0x1de42b047af898e) (w 0x1ae23d9c32d0f63 0x14a432d47b5886a 0x14403f47b78cbe 0x1c2a03fc3370666))) (q (q (w 0x1d8e3b186df09f2 0x4a3dcc6810025 0x8dc06b468b8d16 0x107421184b8846f) (w 0x7d43af81528f77 0x1efe1c483b08f7b 0x17c22b2c56502a5 0x120c35c45438a86)) (q (w 0x11ec35b45f18e5e 0x1c5a2f8c5f108fe 0x1c123e0c6b10906 0x1f0e338871d079a) (w 0x1f16210831b08f1 0x1f1e15b82bb06f9 0xcda30ac6150bc1 0x74413847c9859e)))) (q (q (q (w 0x180c2fd47cb84fe 0x123c3aa85e08bf7 0x18342c145e18892 0x108423b47cd8bf2) (w 0x1f4630285308f9f 0x1f4e0c780050ace 0x17e20e9c1cb03a6 0x1f3412845f98c1a)) (q (w 0x7440fb47cd895e 0x14cc29880048fab 0x14ce30585ee8a63 0x15da2f7c029066d) (w 0xaf22c5c58b0c1a 0x151c2c847d786b6 0x16462c486088a8f 0x17922d6c7550b59))) (q (q (w 0x87413747558be6 0x1f6e0e8844a8fb3 0x2722f1c60d0bc5 0x151c13647dd841a) (w 0x1f8621b849a8fbf 0x126a3aec75d03e5 0x18142db47e388b2 0xd7c20245b78b36)) (q (w 0x1f9e26885168fcb 0x12423f4c45b0a15 0xb2c19c47eb88b6 0x1fbe26084dc8fdb) (w 0x135a3f8c39f0579 0x1fce26e84e3047a 0x48a3f7c4310fdd 0x1e642be412386b2)))))) (q (q (q (q (q (w 0x191e32380128afb 0xacc00287d10b35 0x31c018802d0b37 0x59407780f10196) (w 0x85c10d87d282cb 0x18c146813c8f33 0xec41cf84068fa3 0x6460c880128fa7)) (q (w 0x1fca3fac36b0579 0xaf23fbc4dd0846 0xc6420347f985ca 0x1e340c747fb8812) (w 0xf9c15d83e88f1b 0xfa62ea85f487cf 0x13822fac3a50971 0x18b20e1c4dd0386))) (q (q (w 0x15723fec6a700da 0x1d3c1fe47ff8c1a 0x20063d486168e9f 0xf24401c5270776) (w 0x166a402c3ed0a56 0x10b2177c2ef05ea 0x54a403c2e505be 0xdda3cbc2510f2e)) (q (w 0xadc202840702de 0xc7c23b48098576 0x11ec22d844688ef 0xb8c01f480b89d2) (w 0x10d4250480d8042 0x204608f814e901f 0x20442e1c7ff0b85 0x1fd23ffc11f077e)))) (q (q (q (w 0x4541df47f586ca 0x11da409c4f505e6 0x11de250849b03ca 0x17962f285f30b89) (w 0x190a40ac113029d 0xfa40bc62302b6 0xfe05280a1003a 0x206627583c9077d)) (q (w 0x206e02a804d0669 0x1aba1f4c3e90ba5 0x85425e45d389d6 0x207e1a1848c903b) (w 0x149a410c1610c91 0xf4c3a746178c2e 0x209626484b89047 0x4022d2c5a50565))) (q (q (w 0x104441248278066 0x20ae19d83fe9053 0xfea416c1770f1d 0x752309c6130e9a) (w 0xca23a6c225001a 0x151c30f482f8676 0x20ce29382731063 0x187c2c3c5990b0d)) (q (w 0xec241ac52704a2 0x9ba41bc3ad0052 0x161c12a483984fe 0x7e4050862a9077) (w 0x226035808902ae 0x12fc22b82390e99 0xc5423684110972 0x1ad43408829057a))))) (q (q (q (q (w 0x1d363bf83fe8143 0xc7c414c31b0809 0x10a40dc84e2907b 0x1dbc270483f8876) (w 0x20fc0d184cb0976 0xaf423686b50d02 0xaf423681a29083 0xaca236c3a10996)) (q (w 0x20fc236459f8b3e 0x1a0435a80a10822 0x1ad4208884088db 0x12ec1c380a1018a) (w 0x286050841108da 0x11b624685330a09 0x144a420c43509b9 0x3944104843898e))) (q (q (w 0x1152340c6810026 0x9ca422c1c705da 0x21263548847823e 0xaca425c11f077d) (w 0x102c25c45a38b46 0x184e3098526909b 0x1bc19587a707fd 0x213e08f86a88f4f)) (q (w 0x171a2dbc5b70565 0x20c429348518baa 0x8540e388489063 0x15c181484989d6) (w 0x9ba429c45308a2 0xf5428948319062 0x102c176845090ab 0x149c40083bc90af)))) (q (q (q (w 0xc4c18884049003 0x1ad441282bd10b3 0x2096050841108a2 0x17542e3811f1031) (w 0xfb442486a90b1e 0x212616583ac8b8f 0x12e426385c70d79 0x209435886af097e)) (q (w 0x1e8c208845105da 0x10d424d45c78142 0x216e0bc862a904b 0xcb242ec06f02a1) (w 0xecc2d8885f857e 0x159430d80d90be6 0x5422d8c06f0a4e 0x8da3d9c06f0f66))) (q (q (w 0x6140d64237816e 0x135e21184d6835b 0x752209c18b0825 0x62411341d5830e) (w 0x8960c48224844f 0x11e223ac42108e9 0x6243b744798842 0xb0615482c08edf)) (q (w 0x10ca17cc2ab05f1 0x106c2624417882e 0x130e20d84c28867 0x6aa1c2c2ad0709) (w 0x60c20741ab82fa 0x60e0c1840c881f 0x1efa206c3f10ed9 0x5dc3d644c581ca))))))) (q (q (q (q (q (q (w 0x1eb61fa88108edb 0x8823dfc3ed1031 0x13b43e542218302 0x201627588048f97) (w 0x1ffa404c3d71011 0x5fc0e947ff89f2 0xbbe15582ee83a7 0x123d9c3f70f65)) (q (w 0x14ec00245398a72 0x14d629a80048a77 0x6a002c5370009 0x154c058401b8a96) (w 0x14de2b3818e8163 0x63a2a5c569031d 0x15b40c745538ad6 0x63e2b7818e8acf))) (q (q (w 0xaca2b4c59d0565 0x187c29342b38b42 0x149e30d85268ad7 0x155a297c6210a5d) (w 0x180c2aa45578c1a 0x6e301801a8aab 0x153a058c6030161 0x17542ac454f8be6)) (q (w 0x15462cc85508ab3 0x14d22b6c6050bad 0x181c2a545358c0e 0x15a630385688a97) (w 0x167a2a9c6010aa5 0x17ac002456f8c02 0x159e2f58566800b 0x16ea159c5eb0565)))) (q (q (q (w 0x172c29c45998b96 0x16762e585a28a73 0x4a29dc5970a75 0x6540094185830a) (w 0x62e0c58012832b 0x4a0bdc17b0025 0x6240094187830e 0x64e0c980128313)) (q (w 0x4a2cbc6950025 0x1a74009459f8d42 0x168e33180128b43 0x4a2ddc6990025) (w 0x2c0d140138c52 0x3e00781a28017 0x103a008c0110345 0xabc0c141a3855e))) (q (q (w 0x68e20a81a28307 0x104a0c1c4150305 0xfd43ff42af883a 0x104e3b784e0881f) (w 0xaf41c583a10976 0x114435a85c710b2 0x16ba2e5c0a10822 0x45c41c45d58f52)) (q (w 0x3c00581888baf 0x17ae1cf85f48313 0x17ce25d83a1097d 0xcbc2fac7b102a1) (w 0x18ac332806f022a 0x18060ab817902e2 0xcdc19980510609 0xeb421284dc860b))))) (q (q (q (q (w 0xfcc42486ac8c07 0xe9430185ea8c0b 0x3cc0744603873e 0x2dc20383b1106e) (w 0x180c26484bd0752 0x1f3a079c6b5057a 0xea624d84a103ca 0x17c440587550a4d)) (q (w 0x11d2303c6b70d72 0x2154306c51703ce 0xaf41c380f28c37 0x1e241df40f38d6a) (w 0x9fc1e681170a16 0x188626488408c3f 0x204a314c3871091 0xdfc4264663879a))) (q (q (w 0x544037885a8d2b 0x45440985c90eb2 0x19941e187fb02ae 0x5c4332469987b6) (w 0xcac2d787a90cc6 0xcec1b3862b00de 0x12043fd8699080a 0x102c223469d85e6)) (q (w 0x1a7407946a18c2a 0x1e422e5c5cb0d6e 0xd4c202869d8626 0x172e07985cb0d5a) (w 0x176a3ffc40b097d 0x16f2408c1a30a76 0x2c3dc45bd8a76 0x12f240cc00f0022)))) (q (q (q (w 0x17d4195483986fe 0x1ffa2fac06f068e 0x210a3ffc21506fe 0x172c35e83d91052) (w 0x10d423b45cb81e6 0x172e2e586ae9053 0x172c426c3f50d5d 0x18742b1814e8b97)) (q (w 0x216e305850890ab 0xbba430c15b0f65 0xafc19448638706 0x219e22c850490cb) (w 0xca2434c7890779 0x116c17985050a92 0x9fc3ce454988fa 0x11f43a586a90c12))) (q (q (w 0xf0c27888490d5a 0x1aba435c6650d7a 0x216c2ae46058c0a 0x56c354814f04fe) (w 0x185c255853e90b7 0x1a9c26c883510d6 0x1ab406c847d022a 0x19941e188490762)) (q (w 0xf54270825709e2 0x1abc1eb83a5073e 0x172c35d86b5057a 0xaf41cf86050d72) (w 0x99440c453f8d6a 0x14fa302c6b504be 0x1ad415e83a51082 0x45c434879c8a7f)))))) (q (q (q (q (q (w 0xef23cec4f104fe 0x21a628485d70956 0x11f424685ad0651 0x12ae25585088b5b) (w 0x1772435c0d90765 0x1443dc486d8b3a 0x1e761e6879c90df 0x101a438c45b0919)) (q (w 0x5e41bb48738a7e 0x21d629f840510e6 0x10d443bc2a109c5 0x21d643a887310f3) (w 0x145c235823b1031 0x13440e184e10a26 0x37c42d487b8d6a 0x1a9c1e681150982))) (q (q (w 0xa84324866509c2 0x212242dc17702e2 0x13c442d487d86fe 0xd8431586bd10b7) (w 0x21fe202887b0d76 0xd84315885b0d75 0x172c43986af080a 0x144a42dc53f10ea)) (q (w 0x1af4306c4d10c1a 0x21cc2e5887f10b6 0x14fc43a87e50d5e 0xec229fc6b5057a) (w 0x45c434485b86fe 0x213429f4869879a 0x4541e683bc8a7f 0x50c05a80d4909b)))) (q (q (q (w 0x1ad440c40d5828a 0x16de2db83849033 0x200e24082f31005 0x1cec439c0170581) (w 0x21d61a1847d0656 0x184e23e83430c25 0x10c00b853b0b51 0x1cec19588750706)) (q (w 0xd0c27883bb077e 0xf7c1f082bc8b53 0x1994148851910eb 0x1ddc1ff86b502ba) (w 0xbb41dd487f8c3a 0x171c208837f08a2 0x220e0e281089103 0xeb2105c20b1031))) (q (q (w 0x1cec1dd82bf06fe 0xeb405f838e910b 0x10dc21348878766 0x9c0d64889858e) (w 0x223616384269117 0x2222447c2b510a5 0x2b41c248918822 0xe142cc85d89127)) (q (w 0xeec22380ad0346 0x18242e086150f7e 0x224c1dd45998a0a 0x21cc19448938f7e) (w 0x84431548738656 0x21cc19d8345093e 0x16e444985c50ef2 0x11742b482b30b4e))))) (q (q (q (q (w 0xbcc35586b30b32 0x104444788809127 0x225610884a0911f 0x10c00b80ad1021) (w 0xcac1df83bb088e 0xe141588872888f 0x1429a85b90b4e 0xeec0218017015a)) (q (w 0x1704194832b077e 0x161fd85cd0f4a 0x12e200bc41108a1 0x224435b4043870e) (w 0x10e26680428a6b 0x3a2dcc2931031 0x39c41048118512 0x416046818d02))) (q (q (w 0x208610882a68003 0x11e2439c2c70759 0x115c05081e1056a 0x10a244bc411002e) (w 0x214a44cc42f05c2 0x226e20880170626 0x53a44ec2d10765 0x3943dc489f8b0a)) (q (w 0x15b40d148a181ce 0xadc16f88869147 0xadc1638886914b 0x14d62408534914f) (w 0x22a615a84370751 0x1dc2455c0d910b5 0x37417748ad886e 0xefc0a783810706)))) (q (q (q (w 0x5d43248115077a 0x13c40ab867f0d66 0x42c05980d685df 0x13d435743838212) (w 0x22c615b87f2915f 0x105a2a2c5450c39 0xf3c1e8886d90da 0xffc20081b505ba)) (q (w 0x150c3bb848d0922 0x6b216ec5270c3a 0xae21484270056 0xaa200c2c70765) (w 0x82c1ba48b3907e 0x82e24e849b037a 0x22321bac46508a1 0xe943f9488d8872))) (q (q (w 0x22de21a8841116b 0x22e615b843d0fe5 0x206245dc4390fe5 0x11a415e48bd837a) (w 0x99c27148bf8a32 0x123432484311183 0x1d2c16e85ed02c2 0x21b216ec6ab0d66)) (q (w 0x6e40d6486d836a 0x230e1d9842b004e 0x1fca462c2910a31 0x12b2463c2b705ca) (w 0x2062256c6190bf6 0x1354105826908ce 0x210445c87f309c6 0x1ad423e86b9086a)))))))) (q (q (q (q (q (q (q (w 0x10d43f948c9864a 0x11f446486b90576 0x20ac25048c98d6a 0x206430781bd0eee) (w 0x82c22c84670a0a 0x138c26084d50576 0x10d442081610fe6 0x232435c8649114e)) (q (w 0x1ac419286b508fa 0x219c105460f8d7a 0x138c26084d50576 0x1ad421a88410fe6) (w 0x215c257482b8d7a 0x47c10e84c10f7e 0x1a9c13386a909c2 0xb740b084590c92))) (q (q (w 0x20ac35c834307fe 0x18242e68325114e 0x17ec30e88510e96 0x1af41e4860f0c32) (w 0x1abc35d84f10d62 0x183e26c86a685bb 0x123216ec6bb05ba 0x17442a185050fde)) (q (w 0x135a3f7c5cf0c16 0x20fc40c482b847e 0x11ac14a851890af 0x6f4104881890cf) (w 0x210424e84e309a6 0x232e23184351193 0x16e628b81c30b71 0x10ec466c60509c5)))) (q (q (q (w 0x219c2dc84d31032 0x16e61e183cb0cca 0xaf421884d109b9 0x21fc22c8469091a) (w 0x1d2c2f686b5114e 0x1abc23e85b909e2 0x232c35c83430d76 0x1aec30786b105ba)) (q (w 0x16e601b810885bb 0x14fa43fc4d31031 0x1ed2465c2b70576 0x109422848cf88fa) (w 0x14fc41e88d190b2 0x1ad43f9888705c2 0x2342469c2dd1196 0x234c170853f08d2))) (q (q (w 0x234616e88cb110e 0x14623b8c7f50ee1 0x1e4c23487fb054a 0x16c246ac6b50a7e) (w 0x1994177862b068e 0x10241e183dd02ae 0x235416988a5080a 0x13c430e856310a2)) (q (w 0x11f427186bb0d5e 0x234c46887710d72 0x183c35a82dd1196 0x12a423642dd8d76) (w 0x1ae4303834308b6 0xf2440182f30902 0x1adc35d86af09e2 0x202a177c431086a))))) (q (q (q (q (w 0x11b42f684a50c2a 0x1ae41a1845b091a 0x13c421882ef086a 0x1adc17984810d76) (w 0x1ae2177c6af0792 0x141422c845b0416 0xadc15d84c109aa 0x18243f984dd09c6)) (q (w 0x13c419286b50e96 0xf2435b84810d76 0x1ac435e82ef0d5e 0x82e35d860f05ba) (w 0xbbe14982951031 0xf0c1e586650a32 0x184c16a85a888db 0x1cec246845908da))) (q (q (w 0x10d421d86b90686 0x1ac4179867f0d56 0x1d2c2f684310416 0x120430e88510b66) (w 0x1abc27882dd0d6e 0x129635d860f0d76 0x21b2254c47110ad 0x1cec248848d05ae)) (q (w 0x116425486b90686 0x219216bc6ab0d66 0x12a624d84270676 0xafc23681b90855) (w 0xb5c25486b90e76 0xf1c26e84e309a6 0x18742f685b3078a 0xabc35d84f10e96)))) (q (q (q (w 0xb7435b82f30902 0x129410586b10d5e 0x11b623985188857 0x10ae35d860f0855) (w 0xb5c44284a90d71 0xe0445382bd060e 0x200c2f685b310a2 0x13c435a874b0c3a)) (q (w 0xbcc24082af0d76 0x1ac435782dd0d6e 0x137426984d10856 0x1aec307820b094a) (w 0xafc19d85ac8417 0x116c34c8887080a 0x14fc21884350d72 0xbcc35a88bb0fe6))) (q (q (w 0x232c35782dd0d6e 0x180216bc6bd0416 0x1e4c2038887057e 0xbcc24086b50872) (w 0x232c35782dd0d6e 0x1012215c2d70416 0x230c3c982bf105e 0x1ad430e85b3114e)) (q (w 0x120415786bb09e2 0x1abc16e86b705e6 0x82c21584e305ae 0x218a105c6bb0c1e) (w 0xbbc28b42d78702 0xb761e183cb0cca 0xcac249808907fd 0xc443bc85430b9e)))))) (q (q (q (q (q (w 0x214c2e287a9062e 0x284440834305da 0x10d421c86b9112e 0x148429283250822) (w 0x82c21886bd0792 0xbbe20888b28113 0xbba215c0a1111d 0x1ac4357820b0112)) (q (w 0x28444d88428113 0xc9426e84738872 0x2261058089098e 0xd1435c88950c55) (w 0x1aac002833b0686 0x149410584a30cfe 0x5241df40058a42 0x17b43d285c10656))) (q (q (w 0x116c3f7848d07fe 0x1ed41e482f30686 0x10c435b85210a4a 0x12a61f483fe894b) (w 0x16642e083930775 0x1fbc28283fb0c12 0x1484292834308b6 0x122d4c3c905e6)) (q (w 0x1af41e486b705e6 0x166422c8892800b 0x82c25183b7076a 0x19222ccc3c905e6) (w 0x1494002859904ce 0x16a435c84e30a42 0x1af425284dd0982 0x1610584a30d6e)))) (q (q (q (w 0x2062252c4590a29 0x17aa2ccc23b051e 0x123415e85ed0d42 0x145c28a8459063e) (w 0x1ad41a184390b32 0x138417985210a4a 0x131c26e84310386 0x137435b87b50416)) (q (w 0x1ac41058005098e 0xac420b40058112 0x37c0a740898986 0x1600286ae8563) (w 0x1f8a2d4c34310e1 0x18241fd85050676 0xfee1e484eb0b9a 0x120429a842b0d6d))) (q (q (w 0x13041fd85c10e96 0x184c35c84351082 0x13ac002820b064a 0x223a1fdc6b10792) (w 0x16a424686b708b2 0x1ae42f688510686 0x233c21a874b0c3a 0x1410583250862)) (q (w 0x10ae35883c909d6 0x16dc19f82d50651 0x11743df8393015a 0x223c35b82f31006) (w 0x1374260850508b2 0x187430485b310a2 0xc9435586b30e96 0x13ac002820b0946))))) (q (q (q (q (w 0x10ac1fd86b10792 0x120417786b6815b 0x1af4105842b015a 0xca6032809c815b) (w 0x126c25084671179 0x2b605686ae87f7 0x17b424685990949 0x13d423986b68857)) (q (w 0x1d2c26384dd0d5e 0x1ac419283430856 0x10c427081c3000a 0x82c26384dd119e) (w 0x131c26e87b5015a 0xfaa002c20b015a 0x2b6202840902de 0x1410584390b95))) (q (q (w 0x1176208888c8857 0x11ce002820b0b96 0x1e942e08615088d 0xbcc2a485050c12) (w 0x1aac23986b708b6 0x11f435e84a30cfe 0x82c21584dd0982 0x232c056442b8d5e)) (q (w 0x82c00285cb056a 0x10ac1a3862b0676 0x22a2056c6bd0ba6 0x137427184cb07f6) (w 0x2b435c87f5087a 0x82c2e588cb0d6a 0x5c420340ad800a 0xf3433283c307f7)))) (q (q (q (w 0x2b435e86af000a 0x10ae21c84dc815b 0x172c0568447898e 0x1e42002c20b000a) (w 0x9fc43440ad85f6 0x11ce21a85f08417 0x1aea252c2cb084d 0x7840ea45358c1e)) (q (w 0xbb443e83ba8a93 0x135427045998f22 0x82430288190b5b 0x8c45080e88b63) (w 0xaf41d983370712 0x1ad442488a70596 0xb343a983b28c03 0x180618086008c0f))) (q (q (w 0x1662307c3df10f5 0x214400286ad09e2 0x166635d84f10c3a 0x180605686010f21) (w 0x11ce15784730949 0x1435685990c02 0x180603d83388b33 0x1f1c40288a105da)) (q (w 0x10d41bf88870766 0x230435888490596 0x17341ff81610c92 0xcec35d84f10e96) (w 0x1ab435885350b32 0x21ea309c6bd000a 0x21241658887073e 0xecc445842e8d33))))))) (q (q (q (q (q (q (w 0x1a8616584a50876 0x1ab434c873b855e 0x1ee2309c0050c26 0x1d323a9c07d00f6) (w 0xbb418083bb0d02 0x21043e387530672 0x221c1d983a10712 0x1ac442482cb06fe)) (q (w 0x11cc19d86bb09e2 0x1ab429a85990c26 0x134415e4389800a 0x14d6235851488e7) (w 0x1aba2ccc60d0579 0x21bc19b43898712 0x183616587910c0e 0xb2c30680bf0765))) (q (q (w 0xb0c443460d9092 0xbec1ba4613856e 0xa3c145881886eb 0x117405088808d03) (w 0xe2c15e47718d5e 0xb3c16287b90b8e 0x1a541dd42cf8d6a 0x2221c5c4e91016)) (q (w 0x76429e85df0bfe 0x8c42468491036a 0xbb41c586ae8113 0x1acc044833b0f22) (w 0x18542e084a30cfe 0x142c2e885430b9a 0x173c30585050982 0x130a044c4e908b6)))) (q (q (q (w 0x5a0dac59d0bfa 0x10c05082bd05f6 0x1ab420886b508ba 0x213c1de4043800a) (w 0xdfc35785cd0b82 0x18a415e40a19092 0x1834315835706ba 0x2821aec6b502c6)) (q (w 0x21441df40a1915e 0x174c3b8438b8c3a 0x17342e080890d6e 0x130e2e986bc8113) (w 0x1ab435e80890d71 0x10e42e34089800a 0xb3c1dd874306fe 0xbb417d83010d5e))) (q (q (w 0x170404485f1112e 0x1435684c30b9a 0xcec1ae83fe8113 0x1ab404482cf8c1a) (w 0xe6c0da4089800a 0xc0419a41b58462 0x14121aec7530f72 0x1ac20dac50b036a)) (q (w 0xe2402183890112 0x1ab405082ce8087 0x1adc1c486b1000a 0xd543eb40438086) (w 0x212425a84a48113 0x10c1c484351082 0xbba021c0050d5a 0x6f425040a1886a))))) (q (q (q (q (w 0xbbe1658304859f 0x8921c4c2c30609 0x170c0aa439b846a 0x1fc2261c11f077e) (w 0xf2435745c78626 0x173e02186b10d7a 0xb2c1d980bf1091 0xd743a987c88ba3)) (q (w 0xb2c307888686bb 0x1ac435783cb0cca 0x1cec00286ad0086 0x174e2e780050d5a) (w 0x9a621d826909c5 0x173c26381c305b9 0x1ac402186af0ba6 0xb761f484928087))) (q (q (w 0x1ab446581230811 0x10c0b786b5000a 0xb0c1c683ac87d3 0x232c09184048b9f) (w 0x1ad400286ad0086 0x17c6144813c8ba7 0x17f6161860700fd 0x48c2e983db0a7e)) (q (w 0x1435680431196 0xfaa1f4c3e90d6a 0x48c20283e90d3a 0x1435686b51196) (w 0x1e0c13843e98086 0x101430987928a7f 0x1ab435a88cb0246 0xfa61f48043000a)))) (q (q (q (w 0x172c2e7835d0bf9 0x1ad4465812307d2 0xe2402180050d5a 0x48c1f485cb056a) (w 0x1435686b51196 0x134c27040058086 0x145c23784728087 0x10f421f86810a32)) (q (w 0x134c272435d8d6a 0x11c410786051032 0x21fa1c4c49b0942 0x1a0424f85150412) (w 0x11c430284e087d3 0x10fc1ae83e90a1a 0x14b435c83898712 0x103a1f4c52b0d7a))) (q (q (w 0xe9415e446f81be 0xd7434083190a2a 0x1ad41728495087e 0x232423888cc86bb) (w 0x14b435c83e906ba 0xd76358852b0d7a 0x141f4c5290f69 0x128410488cc88e7)) (q (w 0x1429486b908e6 0xfa435e44738d7a 0xabc45943e9800a 0x18142d8849d08ce) (w 0x14a435c84e304ca 0xdac07983e9000a 0x1ae423987f506ca 0xd7435a86bd0a52)))))) (q (q (q (q (q (w 0x10e43c94365800a 0x1ad41ae840507d3 0xd941ae840910ee 0xa7428c4473800a) (w 0x101c0bc8377107a 0x1e5a24ac6b50f26 0x1aec10e84e581be 0x95c32484c70d4e)) (q (w 0x1374037815b0d52 0x199428e84e31182 0x18ac43b840707ba 0x11cc24a82e506da) (w 0xd94002835d0d5a 0x126c2868840892b 0x1ad42028793087a 0x12541b2800506ba))) (q (q (w 0x173e26888408b63 0x16c435a85d38fea 0x141ae8365092a 0x12562a3827086bb) (w 0xd541ad85cf0579 0x14ac35c86bd0712 0xd7400286b50a5a 0x10bc01380e8800b)) (q (w 0x174416582af0766 0xd641a980f30d32 0x1ad43c7847302ee 0x14358835d06ca) (w 0x3ce13284e2800b 0xef21a9c1e50a29 0x2fc0c24355822e 0xb341d9435b804e)))) (q (q (q (w 0xd9622a86ca86bb 0xe263d2885f0765 0x1faa239c27f0a15 0x13a43f445b188f6) (w 0x46408d853a8bfb 0x183627c884a8c0b 0x183e1ed83d70579 0x1a12315c3df0fcd)) (q (w 0x2c3648011001e 0x8d611a85168c93 0x1b12324c6c90c91 0xa24324466582c2) (w 0x2d40a2467f851a 0xba401f40b58286 0x1a12340c0a5038a 0x54234ac0bb1036))) (q (q (w 0x17f234cc11507ea 0x164613f87cb0b22 0x1f6166807d066d 0x12ba166c8b509b9) (w 0xd6c1d9469d843a 0x15f40fa46a9875a 0x16c40e8875c8afb 0x1abe11c82248d5b)) (q (w 0x141a359c4bf0972 0x6ec0d646b588be 0x1c5a213c427085e 0x9b235bc6d903a2) (w 0x1524228458b8b16 0xb2c217454988ae 0x1af616382bc8d73 0x18ba39dc2cb084d))))) (q (q (q (q (w 0x17e425847538406 0x93e10e824e8ebb 0x129620e841f0949 0x13823b8c2cb0765) (w 0x144441542a5854a 0x162e2c581f68f6b 0x9b23dcc4350851 0x48a3e4c21704f2)) (q (w 0x1f8e20487d787ae 0x12ec25c80c50825 0x115a3f3c4c70827 0x18c218ac453062a) (w 0x15923f4c07900da 0x44c33c456580f2 0xd0c19547eb8dc2 0x2016296881e9007))) (q (q (w 0x167a3efc7df0ad5 0x202e394800f0016 0x1b74007800b0d0d 0x17562ea832a9033) (w 0x20621c4c3890b99 0xc6c3e748198022 0x10ba3e7c49d0942 0x1044214481b8822)) (q (w 0xd141a886fe903f 0xf241e5867c905f 0x213e3fa84a09097 0x212c33783d30e21) (w 0x101c3fd83ea9097 0x217e263851490af 0x274051831d00d1 0xc7618f847480d3)))) (q (q (q (w 0xfaa23ac4c11071 0x1f0a41cc2b5056e 0xc7428b47c39096 0xdb415e431d8a2a) (w 0x1e4c1f2484b86ce 0xf961d288750632 0xdea431c47f0925 0xffa1bcc379056a)) (q (w 0xe4081437b8686 0x21a60bc840890cb 0x21b615b87f51151 0xf9628a83e50a31) (w 0xeb2437c4350939 0x13e41aa4871884a 0x21ee3fa840486ab 0xaf243ec2f3077d))) (q (q (w 0xa4c28b487f86de 0x220620884128527 0x149a442c1d10891 0x10143b3488b89da) (w 0x224e21c82bc911f 0x225e018802f0f19 0xdda1c5c1170715 0x1cca450c2b70576)) (q (w 0xdc43f448a985e6 0x2f435748af86be 0x17cc1c383b10972 0x1abe21f87ce8be7) (w 0x42a158c1590561 0x26c34a47cf812e 0x4f4082810b003e 0x192234ac2a70f9e))))))))) (q (q (q (q (q (q (q (q (w 0xcd23e7c20f0412 0x1ff404f86c1062e 0xc5e353806b00f2 0xcda19ac4690a31) (w 0xc5c360820d101a 0xa8c03580790ffa 0xd0c36043178d4e 0x1d9436148b58d9a)) (q (w 0x1ff41ab86c09177 0xd921abc6a700f2 0x1e6c0f981c703a2 0x1b1429688630bee) (w 0xcec3fd83110636 0xd5e353835708fe 0x101c324820706f9 0xd5c15e83a509aa))) (q (q (w 0x1b2417284990d9a 0x138435f82a303f2 0xa7c27181bf0862 0x44c3ad85f686af) (w 0x58c1a8866710c6 0x78c3fe862d028a 0x13541d38649040e 0x14b435381f9074a)) (q (w 0x44c0a1866686cb 0x17dc3ac8151021a 0x58c1a881e310c6 0x7e43fe862d0426) (w 0x1d6e366852d0d4e 0xd441e184a910c5 0x81c316875b02c6 0x1b341b288928953)))) (q (q (q (w 0x138435f829b0d92 0xa7c27181bf0862 0xd5c20486c50ece 0x135415e43658546) (w 0x1b241b287cf087a 0xd9614f84e309c2 0x1a5406c88150ccd 0x1e418b86c1020a)) (q (w 0xd94353829b1176 0x6fc0ce82130482 0xd5c2048767086a 0xa7c27084e30546) (w 0x2b436543178d7e 0x123c1a1845b0d82 0x14b42b085430926 0x43403c8154815b))) (q (q (w 0x1a5409e80d90d82 0x199c3258067020a 0x2b418b815d02c2 0x134c12082130da2) (w 0x10c414d81f9033a 0x1b3423f81bf06ca 0x10243b386c5086a 0x138427182a306ae)) (q (w 0x1922056c6a7053e 0x1b3429680ad0952 0x10243b386c5086a 0x138c21881bf06ae) (w 0xa6c14f82a303f2 0x1922056c6bf0d4e 0x130a18bc207041a 0x7c01e435789f2))))) (q (q (q (q (w 0x12a6068810a86cb 0x1da2261c0790d81 0xe9420344d58906 0x984254469589c2) (w 0x1d6e1d287b48d4f 0x16c2306c3f50c19 0x11f440245b18a52 0x62600881888ed3)) (q (w 0x17f23dac4ed0f91 0xfcc40945fd8a52 0x1f3e1fa884c8f93 0x21722ebc4eb0bad) (w 0xfcc331480587ee 0x1d961fa87648cc7 0x12409c2b91171 0x11f4401484d8ece))) (q (q (w 0xdee296837a9007 0x16da42ec4f71109 0x13b430f45b7855a 0x16a629685a88c3f) (w 0x1aba2c8c5290b21 0xfdc2fa4863832e 0xe2e27c838a8beb 0x82a356c4830d59)) (q (w 0x14a43f7420b89e2 0x20400380828fdf 0x20e27587ce8103 0xdea3e7c3ef1005) (w 0x120c42e437b87de 0x16a624085a89007 0x17d21abc3f506ad 0x14a435645f588fa)))) (q (q (q (w 0x1c740ae867c8d5b 0x206636e881890bb 0x214a30fc2f30c3d 0x108424e48858842) (w 0x10d427148b9883e 0x22f621a84de9177 0x114c228805703a9 0x14dc451844880af)) (q (w 0x18d41a386f69193 0x114c18a84789197 0x17962f2844c88f3 0x2c00780110315) (w 0x440c248cd883a 0x135e1d084d6830b 0x233e31f83470e01 0x446088810f0a75))) (q (q (w 0x16c62fe85330b61 0x114a2fec2e509c5 0x1422468c47903ca 0x138a23ac3bd08ea) (w 0x137a469c2650876 0x87412848d584ca 0x235412f88cc91af 0x4432348d589be)) (q (w 0x195c0058657001e 0x3c00585ba8c8f 0x61a2ddc7210022 0x1a2a46cc0110016) (w 0x1bec008800f0016 0x237621f84e291b7 0x1d9446fc1130cdd 0x10d401548e182a2)))))) (q (q (q (q (q (w 0x12bc2fd855e91c7 0x744089867691cb 0x15743c2826d04de 0xbcc38248e791c2) (w 0x13dc13848e98dee 0x237e08f88de91d7 0x238a476c2f3081d 0x97c23888ef919a)) (q (w 0x23ba238c8bb04ca 0x99645d825f04ca 0x12723f8c7f1106d 0x82445d851509b6) (w 0x9962388265051e 0x11c635f81d10d95 0x3c008800b0d25 0x23be08a8668906f))) (q (q (w 0x23c60af81610c69 0x20da479c00f0025 0x4440548378e2a 0xdec03c87489017) (w 0x222e294888a8e93 0x63a47ac1130561 0x8be20d81b1045e 0x106e07280e7030d)) (q (w 0x1ef247bc0790ded 0x137247cc48500f2 0x1bf247dc423083e 0x200a47ec4850906) (w 0x3411248ff88b6 0x13e429f83be9203 0xf441e785a48a7f 0x240e2ec81a287a3)))) (q (q (q (w 0x15aa482c11b0a61 0xd842044907892a 0x101c1eb884a9213 0x11141df490b8812) (w 0x1ea423a490d8a16 0x17341bd44758c16 0x24461af880e921f 0x244e138878702a9)) (q (w 0x2456265825f09c1 0x14c248bc84b0811 0xb642cd453181c6 0x1041ce80a9002a) (w 0xff41ff8509061a 0x4c40978151029e 0x15642b187770c12 0xf4c137858f0b12))) (q (q (w 0xfc4276827f0226 0xf2444f40418a56 0x2a629583f1023e 0x10ca186c5c30f91) (w 0x10f44274397872e 0x10ce27987d8873b 0x13722acc4c70a2d 0x417c47d98a1a)) (q (w 0x7dc0a682548003 0xbe608c8904829b 0x14da427c24b02a9 0x6a40d3890585f2) (w 0x9b43da814d04fa 0x151c2c3879b1066 0x14c20a6c4ed0ad6 0x69c3cc453181c2))))) (q (q (q (q (w 0x24660e481cf0352 0x1f7e24181d10fbd 0x12ca48dc3710811 0x17fc0c184af072e) (w 0xe5e29b853d0ada 0x14e2259c4110fcd 0x105a038c07500e2 0x76c248848f05b6)) (q (w 0x99c27041db83b2 0x101c2fe879285b7 0x1d7c0f9456d8812 0xf2408f84748bff) (w 0x13b408f879509da 0x21fe1b4887e8fcf 0x128248ec1d104d9 0x1d921b7c43706de))) (q (q (w 0xc4047443780f2 0x23e2fe84048063 0x121427c82f30fb5 0x1f6e1b687928943) (w 0x1c3a48fc175080d 0x1d7c0fb492189ce 0x13ac23a475f82a6 0xf24275850888eb)) (q (w 0x248627589209247 0x1bfa2b2c4850ac9 0xf223dc48108f6 0xd0c31e42e985d2) (w 0x1ce2417c82f0c62 0x2486490871109e2 0x54a492c5290e31 0x3c46c492780f2)))) (q (q (q (w 0x44608885a491b3 0x24a627884f50e61 0x1bfa405c7291015 0xdea495c48508fe) (w 0x18ca16ec34305ba 0x8da496c6410792 0xc3434c4237874e 0x47c27c8854861b)) (q (w 0x24c62768710925f 0x15143d48309077d 0x1c3a499c3c70c2e 0x13be494870b09de) (w 0x23ca494c0370139 0x19ea479c00b0022 0x8e40c4493587a6 0x1c0048124926f))) (q (q (w 0x24e608f86be8013 0x138209fc067027d 0x344080493b89a2 0x24c627c8930927b) (w 0x24fe235829510bd 0x250626c821d1061 0xef24a1c0370201 0x138216bc3bf05ae)) (q (w 0x1bfa130c2610996 0x168a4a2c6fd08b6 0x251e007800b0022 0x3c00580110b41) (w 0x1a34374878c8b43 0x1bbc3c6468d8e0e 0x1c2a383c69b0e46 0x137a3c6c7330792))))))) (q (q (q (q (q (q (w 0x74442344df8996 0x1f261e587c8908f 0x120c0e885e50c19 0x1e263c485048bcb) (w 0x6fc4a4c1dd11b1 0x4426c859e9297 0x2536324800b001e 0x1cba4a7c15d0cd1)) (q (w 0x1cd24a8c73304ca 0x4542fa495384ca 0x82446645f585e6 0xa3c14588cc92ab) (w 0xf2c2c2869892af 0x5740b186248b0b 0x256e08987ca92b3 0x2576296852b0e6d))) (q (q (w 0x257e37081d10e5d 0x25860cc819d0425 0x162a4b1c0790da9 0x1d4c370458b83a2) (w 0x1bfc10186308ea7 0x259e11f84e092cb 0x1e024a0c4f31281 0x108402b47819262)) (q (w 0x25a60ad86709263 0x1b8a4b5c1a50859 0x1c3a4b6c4f109f2 0x25b64b686d709e6) (w 0x44007800b0d1d 0x5840ae864292df 0x168639285a092e3 0x25ba43ec4f510f9)))) (q (q (q (w 0x18e4479496f8e12 0x81c10885a091e7 0x58c0b0862292e7 0x25de4a2870292eb) (w 0x142e38189450a15 0x25e60b68207054d 0x25ba4bdc2891015 0x1e824bec28d0512)) (q (w 0x80c356497f8312 0x25e21a8c06d06a2 0xedc2db4979851a 0xef41fe80af076a) (w 0x1e143d485cd108e 0x2a42ae855b0612 0xf240b087ad081e 0x164433640af823e))) (q (q (w 0x204614688108b6f 0x260638083450c7d 0x260e37281d10e65 0x221a300c3010c01) (w 0x261616588490742 0x616007800b0309 0x1e44b1811f0de9 0xc724c3c153029e)) (q (w 0xa3c29a435386a6 0x26260b681408a6b 0x1abe0cb820f0d5d 0xa9a4c5c1e50425) (w 0x1b5a4c6c1691022 0xa9a4c7c669022a 0x1eb4337499183f2 0x1dac0f94993902a))))) (q (q (q (q (w 0x251e33a89468ed7 0x25ca0bec17d045d 0xae4436422f841a 0x93e26c824e90db) (w 0x23e246bc4d911ad 0x13dc48e48f987ee 0x11ce2768472923b 0x231a30dc3d50c35)) (q (w 0x13dc3ef42b98572 0x231e0b389088fbf 0x24621cec2b70739 0x59c48549198302) (w 0xb7623e82dc92e7 0x179227ac4f5108d 0x56c2fa45e589f2 0xfc61f8889e8beb))) (q (q (w 0x1021f7c3ef0e91 0x6340ed404182ba 0x76e0c08798831b 0x162a2b2c3f70ac9) (w 0xfb42c2458b8906 0x13a6274890c8b0b 0x1f9a16bc4f105ad 0x14ac49143ed87da)) (q (w 0x1d261f9887c89e3 0xb7230dc4cd0c35 0x13dc2c542dd8a5a 0x16160ae85848b17) (w 0xfb216bc3f305ad 0x78446c43ed8a56 0xfce22d871683c3 0x7444af82030c75)))) (q (q (q (w 0x1f9e08b867c8f33 0x1a62423c15f0c49 0x19f4036869982b6 0x19f243ec6410e22) (w 0x56433c489f82b2 0x2436144883691b3 0x211a491c289054d 0x238240bc81702b2)) (q (w 0x211e4b6861d0ac6 0x23824cac1e708f1 0x25a431a49978eb2 0xd3c2ce496992b2) (w 0x236646c865a869f 0x21aa4ccc1590ce1 0xd2c1a7486b857e 0xd3e3e185908697))) (q (q (w 0x164613f811304dd 0x266e32e81590cf5 0xaf23e9c7d31095 0x256c398487390e6) (w 0x6aa4adc67b0dc6 0x152c11085730006 0x106440140038302 0x8ac0d78003082a)) (q (w 0x13d447581f703b2 0x178c2bc81d109aa 0x120c2ae85610f0a 0x85427a4003823e) (w 0x1b64279871a8303 0x1e400184368357 0x6be10682a68007 0x11e2110c8d1054d)))))) (q (q (q (q (q (w 0x13e4347422b830e 0x59c08044158d0e 0xe1c25e4419819a 0x8d611c823488f3) (w 0x1bd22a5c5eb07c5 0x1c221fbc3f507ee 0x67c49843f587ea 0x133423c4573883a)) (q (w 0x13363c9840488f3 0x126a401c2b906ed 0x1ae220fc41f0842 0xb2c2e886a90316) (w 0x24c619b80510d53 0x267633685910da9 0x13824cfc6290245 0xfdc4c289a18542))) (q (q (w 0x1aa24d1c767080e 0xbbe3c882ef05fa 0xfdc3b3899f111d 0x1aa217ec9a307ea) (w 0x223e30387910602 0x223c1fb860705dd 0xe7c42442ef87ee 0xfd4177888f8246)) (q (w 0xbbe3b382fd07ee 0x8ae0c581930455 0x3bc07880c9112d 0x3c6227833281df) (w 0x10d421481b710c5 0xa942ac41b791c6 0x183c20342fd898e 0x1c0c3a4871087eb)))) (q (q (q (w 0x1f9c38843f78e66 0x11ec23e872e8ecf 0x218e20f88288fcf 0x9601280230765) (w 0x193c328845b0c3d 0xbbc0ac88d90cb2 0x11dc21e860e8c3f 0x47c1de441f883e)) (q (w 0x1bc320447785de 0x21b6436860e912f 0xbcc03785d50e91 0x1c8431c811f0902) (w 0x1fd41b887090df6 0x107c2eac2ef0676 0x11ba20fc3d70786 0x1b1438b865311d2))) (q (q (w 0x25d4478865288df 0x23b405487168df7 0xbcc08f853e8e13 0x9fc29f48ed85de) (w 0x14fe17982ef022e 0x104418f85eb07d5 0x74447649759136 0x18842ea882891db)) (q (w 0x23822eac3c311f6 0x237c03c87cb0f0e 0x25d42ea499f85de 0x221620e88848bab) (w 0x15743c2879508e9 0x2214448860e8f2b 0x107e2ea83db083e 0x175615a82b707c5))))) (q (q (q (q (w 0x247422687ff0775 0x17042c482f303a2 0x21022c4c2ef0c2a 0x170c3a446158996) (w 0xc6431083e28fff 0x221620f886390c6 0x226c208831f0a95 0x107e20f88850a97)) (q (w 0x1bf23ddc7bb10e5 0x128223dc47b0fce 0x224c26e48738eaa 0xf5c1ed88fb110b) (w 0x152c210860e9123 0x247644d845d12ea 0x16de37f85b70df9 0x1cbc33c895f0a7d))) (q (q (w 0x269605e876e9347 0x1e2622d87890e91 0xb1c2fe84b51185 0xe7c40e48c38872) (w 0xa8430f885711ce 0x143c084e105b6 0x55c4cb42db85de 0xe9428488570c22)) (q (w 0x1e433b82db0982 0xf0c00285b711da 0xb6e177811f0f02 0x1d2422d88730b89) (w 0x16dc13f89a30cee 0xf0c4ba811f05b6 0xb6e1778005083e 0x22443dd88c30811)))) (q (q (q (w 0xf5c1ed81710c1e 0xb6e47d82db07b7 0x1fa408f87950ec9 0x16de177815702da) (w 0x47c0e884950c21 0xfb224ac6fd0a16 0x10dc237855d0f0a 0xc8434043ed8df6)) (q (w 0x21c42f543218632 0xfb419083e3073e 0x138426e8267053e 0xc8617780050786) (w 0x47c03c884f04dd 0x151c3a585890d96 0x142430886090eb2 0x16dc23d83210982))) (q (q (w 0x1e04002849507ce 0x12e2190c2ef0786 0x1c5a1f1c4dd084a 0x1d24384872f0686) (w 0xf8c2608505128a 0xdfc1d883ad01b2 0x15743d4860b08ee 0x5b43f4811f0eca)) (q (w 0xf8e177800502ae 0x193c36080df015d 0xbbc37b86f90dfa 0x151c0c084ba815f) (w 0x1d242f285c90816 0x1c220c0c11f05e6 0x1b2c1a1816101be 0x60439787170cb2)))))))) (q (q (q (q (q (q (q (w 0x128c2708267015e 0x99c4bc86308303 0x1bf446d80af06a2 0x13d2057c6f70dfe) (w 0x1ea42a386170496 0x1d241ab86cd0b92 0x1e408f82f30f12 0x37c1f7435185de)) (q (w 0x58c16e43ed82c2 0x25e421881f90c76 0x196413388c1054e 0x1c5c2dd86cb07da) (w 0x132c05783510e5e 0x9d41f181810982 0x128c1e180050642 0x11ec1f388d30f02))) (q (q (w 0x107c16d854b05de 0x6060b88408815f 0x268a16dc8fb07b5 0xf0c00282db12ea) (w 0x14ac29487190dfe 0x2be177841f015e 0x143858157133d 0x180c337897510ae)) (q (w 0xbbc05786f505b6 0x1ab4133899085bb 0x140b080790ca2 0x55c469897d0686) (w 0x116c3f7837b05de 0x1e041e1854b0e16 0x1c141a183e708fa 0x2bc38686f505ba)))) (q (q (q (w 0x5e443e40af883e 0x113420585eb10ae 0x17242e287590eaa 0x1ccc1fb898305e6) (w 0x1e041e189750ece 0xbbc00287110e06 0x107c39b847d05b6 0x1216ec0af0e06)) (q (w 0x17143bc87cf00f2 0x152c39982f30c1a 0x1c441e182dd0e3a 0x2bc381841f0e6e) (w 0xfcc38c40af85de 0xc8622d84a085bb 0xd4637a83430e19 0x10221edc4370e09))) (q (q (w 0x5d420443e386da 0xb243b0417586da 0x1acc05e84be86db 0x39408143f38762) (w 0x13e423b43f7819a 0x137447d83e8883f 0x1704487444d898e 0x11de3c3827288df)) (q (w 0x1da21f1c17907c5 0xe7c1d644958862 0xc7c21c8425057a 0x70c209895710be) (w 0x2bc26388fb09ba 0x128621d88d4815f 0x23ec31087f51051 0x17d431744b987ce))))) (q (q (q (q (w 0x1b5436f86690dc2 0x544094808c8a0b 0x16c42fb87590aa2 0x14a41a382030922) (w 0x1c2c386863308b6 0x141437a87110cde 0x55c23d85cb0fd2 0x180c42b82ef02f2)) (q (w 0x20e405783c30972 0x1e9a094c97507ce 0x54225cc2ef068a 0x218a282c2ef0ffe) (w 0x4a405786dd10da 0x1bdc29587028a13 0xbcc1a1872e8a17 0x152e177832f065a))) (q (q (w 0x12e216ec2dd0e39 0x17b424a44b982c6 0x1f3c32687a51182 0x1afc36a896307da) (w 0x1b64179845b109a 0x1b5436f86e50dc2 0x2bc36b82db0786 0x1c72094c5090252)) (q (w 0x4a216dc95d124a 0x12562268129923a 0x1d32215c42b10e9 0xf0c33487c902ba) (w 0xd0c29686df0dae 0x1b5409482650dc2 0x131c21582ef015e 0x125436c86dd0252)))) (q (q (q (w 0x3641c440af815e 0xd0c24283ef06f6 0x3dc09e438985de 0x4a425980ae8857) (w 0x4a61778800815f 0x25fa0e1c4c70385 0x229c3074495919a 0x53e177814e8a13)) (q (w 0xff20a9c2ef02a5 0xbbc0a843fd85de 0x556177815482a3 0xef21dfc2ef077d) (w 0xbbc1dd43bd85de 0xffe17783fe8777 0xcaa1e0c2ef0781 0xbbc196432b85de))) (q (q (w 0xcbe177832e865b 0x1e5a2a8c2ef0f79 0xbbc3a7458985de 0x16de17788148b63) (w 0x1d2a2ddc2ef1069 0xbbc3ce45cb85de 0x15ae177856a8bcb 0x185a2fac2ef0c31)) (q (w 0xbbc30e460385de 0x149e17785268c23 0x215230bc2ef1065 0xbbc105461985de) (w 0x1617780048417 0xe2a30ec2ef0ea1 0xbbc1aa438b85de 0x12b617784ac86ab)))))) (q (q (q (q (q (w 0xac22a2c2ef0a89 0xbbc47042b185de 0x1ab617788308c3f 0x222a384c2ef11e9) (w 0xbbc274474985de 0x1d2e17787de89d3 0x53223ac2ef08e9 0xbbc489414d85de)) (q (w 0x1d3e17789328e9b 0x13923a8c2ef120d 0xbbc4a044e585de 0x1d9e177876a8ec3) (w 0x211a3afc2ef0ebd 0xbbc4c9476b85de 0x1e5617789868f13 0x24ba3cbc2ef1045))) (q (q (w 0xbbc493479d85de 0x1cd4132873885df 0x22da3d2c52d0a56 0xd7c20287290f26) (w 0x204c3ec87e48f4f 0xd7c3d387e1087a 0x134c0de880a86bf 0x10f40f284dd09c6)) (q (w 0x1334394839d0fc2 0x22dc202439d8e52 0xe761ce843d8e52 0x5c41b5872907e9) (w 0xe7439485d286d7 0x3ce21f80f28ba7 0x21ba2d6c25f0b59 0x1e144ad87a788ce)))) (q (q (q (w 0x44c10481510aba 0x1aec371880b02b6 0x1fd433d80f30b5a 0x18fc2e987390e52) (w 0x1bc1ce836b06e2 0x1c041ce83710c7e 0x23ec43d435f86be 0x2ba1b5c35f0c42)) (q (w 0xdac1af88790eea 0x1b7c186866886bf 0xd52186c6d70daa 0x1eb4477436b8f06) (w 0x14a4352439d829e 0x1bc0a945d38b42 0xfc408a870e8f77 0x3a403e833b0f7b))) (q (q (w 0x37c28e85d10766 0x1ef23e4c2cb0cba 0x37c3e487010686 0x5cc38d867b0cba) (w 0x55c28e817902da 0x1f26218896a8f7b 0x1f663f6807b0d51 0x1d640aa811f0dc5)) (q (w 0x124c2be85f7049a 0x10c421a87350406 0x147435d81ad085a 0xcec165870f0a4a) (w 0x18fc3f6806b0f22 0x1f0c1f847d98fb2 0x50408f871b1336 0xa643718009080e))))) (q (q (q (q (w 0xe8c27085130542 0xaf442489850fe2 0xcec18882af089e 0x8c0138337085e) (w 0x184c1ae80d901ce 0xb2c28e87290e1e 0xc04157842686bb 0xc06165835d0d52)) (q (w 0x1c18088d30fb1 0x1f0e01286a886bb 0xc0618087ed06ba 0x9342fb875905dd) (w 0x80c1aec57d0926 0x149428e863f119e 0x1f66180870100f2 0xcec1a184090e35))) (q (q (w 0x149428e835c8fbf 0xf4c1c4435d80f2 0xa3c38d867b0e72 0x1d6c4a6840712f2) (w 0xd740fc82a7047e 0x1e43ec81730fbe 0x234c18087010e52 0x1cd4460843109c2)) (q (w 0x24121c4c2671176 0x1d640f981550392 0x6a42fb82290f36 0x124c4a6824d034e) (w 0x1ca40fc82070afa 0x147434f86f10e4e 0xc0438080790a4a 0x1c6c0ae867a8afb)))) (q (q (q (w 0x1d6c4a6840712f2 0x1b8c2be82a7047e 0x230421884e10e52 0x234c1c481570fbe) (w 0x1c0413388bb0e6a 0xfd433d423f8602 0x18fc0b1815b0e36 0x1ca41c48157047e)) (q (w 0x8fe00288c10872 0xcb21c4c3cb0e1d 0x1d1c1ff475b90d6 0x22ec11e84d68e8f) (w 0xf24387423d9082 0x22943c947e187fe 0x1f9639484070812 0x169239ec73d0659))) (q (q (w 0x1f823ffc3b5076e 0xc04380851d068a 0xcec39e47e18e72 0x1f8438d843d047a) (w 0x15842ad87790b9a 0x1494037815f02a6 0x197406f83010e02 0xabc471443d847e)) (q (w 0xaf42d6894d08ce 0x22541b7886f06d2 0x3cc21e863f0422 0xda6394843504ca) (w 0xaec1b98179080d 0xb3615c82cd0fe6 0xe1402280770b79 0x1de41de83bf065a))))))) (q (q (q (q (q (q (w 0xac42ae85610f52 0xeb408a80a7057e 0x1fc41cf870f01d2 0x1f4c203867b0786) (w 0xaf40bc88090722 0x1a7c378872906e6 0xc0438085210a4a 0xcec1b4823f0cba)) (q (w 0x29e03c800480ef 0x15a42d585a70001 0xf3c1e483b70ade 0xcb4195837b0e8a) (w 0x150c3bc85cd0b52 0x14740a985610ab6 0x1ef2000c1610a4a 0x208ac16d126a))) (q (q (w 0xc1c1b3871b014e 0xae4166843100ee 0x1bc439387290676 0x197406f83010e02) (w 0x18fc1b48735047e 0x1a0445840018e72 0xf4c1f64077807e 0x19433d88690e36)) (q (w 0x138441582a68573 0xae44a6825f0b5a 0xc04380872900ee 0xda439a823f0cba) (w 0x1b6203bc73911a6 0xd742be886902c2 0x253412f84e30862 0x1ca403b81f9040e)))) (q (q (q (w 0x1f7c469823f0cba 0xc0438083690e6a 0x1c6a03bc63f000a 0x403b8179022a) (w 0x18fc1b487350e72 0x1c6c1c4867a8003 0x1cd40bc816d0f7a 0x1114230407786d2)) (q (w 0x8040fe84170ed2 0x1429288f90ebe 0x17a42d382c10032 0xedc2ce85690bba) (w 0xdec3a2830b076a 0x1de42e6832d0656 0x5842b0855b0a86 0x1f7c053871b081a))) (q (q (w 0x427d80770fca 0x149428e86f10e4e 0x197406f83010e02 0x18fc1b48735047e) (w 0x1f643e488f88003 0xcb415f86bb0406 0x57c0a985610ef2 0x4043806f068e)) (q (w 0x1c0429283690e6a 0x8fc32e80df0602 0xc3c24840018d9e 0xd242e685ed07fe) (w 0x1de03c832c8033 0xffa053c363101d 0x54208ac33d078e 0x11c29d423f8226))))) (q (q (q (q (w 0x11e1ff832b07a2 0x1b415cc5ff02a5 0x149428e85e08583 0x79440742cd8a42) (w 0x1f744054301904a 0x4de1468289026e 0x55403c87ed0e01 0x423f86110ac6)) (q (w 0xc2e296810d01b2 0x2744bc820d1015 0x3d607a80f701a2 0xc2e108830b0e69) (w 0x27401b80fb1319 0x1544b686bb0616 0x19743948061009a 0x974405430b8c7e))) (q (q (w 0x81c106810b061f 0x202a19ec0f5013a 0x19ec032820d0d4e 0xc3e131830e86bb) (w 0xcf4032835d054e 0x167c011801f026e 0x18fc32e80bb0616 0x3942cf40bb8cf6)) (q (w 0x19ec03080e7026f 0x202c10689288617 0x3d409e828d0512 0xc8207ac67b0616) (w 0x1d24398870f0eaa 0x1aec380892b08aa 0x13c02887350f8a 0x34c2cf887f00f6)))) (q (q (q (w 0x1ca4052810b0166 0x13e39c80230002 0xdc0278049026d 0x1b8c14482911016) (w 0x1261878023054e 0x83440580d10be1 0x25e2024c0490122 0x124032828d0856)) (q (w 0x18fc33d80bb01ea 0x5840b1815d0cba 0x99c4bc404982ae 0x3442dc880a809f) (w 0x25ea028c04f061e 0x144080813d006e 0x202a028c04f061e 0xc3c0688139035e))) (q (q (w 0x25c491880a80f7 0x14403d8101006e 0x19ec028c04f061e 0x55c0b1815d0c7e) (w 0x250c405407b8092 0x24618782890266 0x202c04bc0d10209 0xc3c04882a7041a)) (q (w 0x57431f867b009e 0x1ec024815702c6 0x1240b0865c8093 0x5543ac856a8093) (w 0x55c394890a809f 0x18fa03dc0490e36 0x266c32e807b02be 0x24648c81f480f7)))))) (q (q (q (q (q (w 0x12438d81570811 0x183c0ad867a8167 0x2cc1b8863f080e 0x1c6c0ab87290efa) (w 0x47c38740b38092 0x3d61ee84068177 0x1d4422c88450715 0x44c13f84730e1e)) (q (w 0x247c33d895b0786 0x1b8c000872912e6 0x183c4038408826f 0x19ec0fa81a5080e) (w 0x18fc101815b00da 0x15e42a38609026e 0x14a43a4856b0b96 0x439487391242))) (q (q (w 0x1ec024871b02ae 0x1cd435d847f0dc6 0x55c203407b8166 0x18fa059c0490e36) (w 0x1e4c33d83e302b6 0x1ca403d80b307ba 0x185a024c0490e36 0x80c39f407b83a2)) (q (w 0xd1c43040b388fe 0x170c1e041af8a3e 0xc0e18983028617 0xc3e2da875902a1) (w 0x22b2190c0af114d 0xcaa19ec7930806 0xafc443430f861e 0x47c185876486bb)))) (q (q (q (w 0xda62e7887a86cf 0x9c21b7c4db0a29 0xe7436b43718f0e 0x118c1f243738f12) (w 0x1144188885286f7 0xe262948702870b 0x127a1c5c75d0c05 0x1df41fa439186c6)) (q (w 0xbcc24084b8873b 0xf3e12f84de878f 0x5d648f81750f25 0x101428b84d10245) (w 0xf4e1e583be87a3 0xc760ce84d30639 0xf020b5c16b0739 0x1e643a9439d85e6))) (q (q (w 0x166a1f2c1f503ee 0x18340558393008a 0x54428874f06aa 0x1864308856302a2) (w 0x15142d882d90226 0x11608b83d2802b 0x1bfa055c4f30b95 0x5e431e806f0f56)) (q (w 0xb66035833b0812 0xf0c38687eb077d 0x1c6419d840886ab 0xcec1aa84048727) (w 0x6cc04543558a36 0x32c38380ef005e 0x4c409682810506 0xbe391869b0dde))))) (q (q (q (q (w 0x15743d4817106a9 0xe4c16c815702a2 0xe4c0b887eb0e32 0x5c43f5408b8e32) (w 0x20e2065c7190726 0xcec2028171088e 0xe04159852e81df 0x1c3441c83bd09f6)) (q (w 0x1c8c37780ef0e6a 0x22c18481710a36 0x32c0a8855d0f52 0xb4c1c982d902ae) (w 0x1c6419d84050786 0x4b63c886fe81df 0x4b2098c33b0682 0x6ce04582ed0676))) (q (q (w 0x16c0d880c90e0d 0xee4017816501da 0xb400d82b30b7e 0x1cd416b838101ba) (w 0x1c340578737077a 0xc9c20283c30f26 0x3bc09881b3064a 0x1c94391869b0dde)) (q (w 0x5e431e851b0676 0x5dc32d81710cf2 0x155c045830905da 0x157c2aa855d0f52) (w 0x32c0a885610a9e 0x1c641c982d902ae 0x4b417a870c8037 0xcec04582ed0036)))) (q (q (w 0x7407f803a8037 0x10b419b81b90126 0xb1420484e305d6 0x20ec2b5401d8872) (w 0x136410e8616805b 0xee3ac8152805f 0x55202dc7870b21 0x22e2c881130f0e)) (w 0x1eaa049c0d90ee1 0x10dc38740c986c6 0x4065c56b0eb2 0x76c4850092))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16241320050),(1,282282671080404632232341659680),(2,46),(4,1269895),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,11693373604735889813747258229949999758127772467229),(11,133606502392010),(12,1020101282166840624599320100896),(13,1080934836585889873),(14,123709018464457),(18,1171591),(21,15571108008),(22,316949526648482624158394794006),(23,316949526537802161915496316954),(24,673463562581079987266189926414),(29,238046415077390),(31,515043509127709532471063355532),(32,309515236545801054768156917789),(33,16980050101),(34,104576584839118605343219741),(35,144821174244834347997701456513360710631421721821623598299004125190),(36,16241279009),(39,38690127764707349635448846),(40,599211341839879915828285677682),(43,129758144512172),(45,10588994115336873066525),(52,435806883542358030672054009992),(56,14942159963120948363279),(59,12322920481182758518831),(61,2596450522304369891297699383599130),(62,114363102011527),(63,936862535235272838),(64,13825605775),(65,1558314196654506013),(68,1085492868750647503),(69,37783433134251014592053262),(71,123709823721656),(72,411079378153840092741046876589527474200590),(73,1695767),(75,6789217058629136621718),(80,16309428459),(83,132505044123793),(84,37782510941179011878092822),(85,15237587130515297517627),(86,1450038),(87,16309264590),(88,127242468005662085500534803),(89,1360149213027319825),(90,8117414157133615882380),(93,133048557854747),(100,132505043869838),(101,40211743323016009672818935657142804512),(106,544757697290793403921059741836),(118,73144735002669766719004719),(120,8744815161659289624774),(121,1974441),(122,139103321718941),(136,2028448957264014187361745726824454),(138,106390194929469433955590176),(144,1278107),(145,1026944424327389391),(148,316949526648482644502111731738),(155,4237569022587381889109903556712569019671887919),(159,66498483964537087903039633),(166,1427417853497764600781885775894221886650138658),(167,157232310468630),(168,157232310468622),(169,157232310435854),(170,157231907782670),(181,1085492869622636697),(186,1139536065151049873),(189,80273610948643),(190,1819518574713471015),(192,15101198493),(193,23757406307),(194,1026919682631073959),(195,94018043199622),(196,1026919683100868776),(197,124804368777350),(198,111234457636801837042999341),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(202,99515601338502),(209,23757471843),(213,133055940354144),(214,11275657350),(215,38992027002555304658550801),(218,4237315833064344087779009381475393138711920706),(219,138554640253154),(225,16980533417),(233,2170465435547780508135207559380998),(234,11544125578),(237,2028404386284037923462673126735878),(240,1067478468093370536),(261,7708172398800220013494626989596701),(272,623994324019996167825358405792),(274,12081062034),(275,16241819827),(277,9298240006262598221958),(279,98967925956720),(282,139102986346675),(283,134702188167317),(286,138554707419347),(287,1288061931168702478),(295,11437499272096421175334),(304,16308936857),(306,2072817),(308,1384601),(329,1139544860908757149),(338,16376111265),(343,16242262243),(344,1288059731944095769),(348,33247231138525652799635470),(352,33247231138525652799635473),(358,294663885489303280962750513194),(359,1085495067505270953),(365,138554573062273),(366,9298240005718076661856),(372,1049431081818857606),(375,1288072927291637782),(380,14351864159359312551942),(382,139104530170017),(384,16174940333),(385,121509860958346),(386,1053956675907190982),(389,10588980587497104424986),(390,70729761208626298352828430),(391,33248411874279150472871950),(394,129207784546474),(395,98967925956662),(398,1139542662825083061),(400,14832746697),(404,53199119357155448965939336),(405,12322920481182758551566),(406,12322920481182758518798),(407,12322920480632667160590),(410,1139539913106628796),(414,76473450479740095162982561),(421,122407908650548009959440401),(423,41875225513251143328992567770589929498),(424,1080977166776877137),(425,9335151511563211866289),(427,3394610777814538043406),(429,116009685147786),(430,16242081863),(431,16175079538),(434,900812294585450633),(435,36875595175003460301225998),(436,1139543212178546908),(437,11621863147636018077725),(438,13490135175),(439,1139540463734718649),(440,10588980570453130428442),(441,157240632016918),(442,1085496717980852429),(444,1080987069898670224),(445,76473450479740094089068732),(449,64079857652130375701569672),(450,1062978719844016334),(452,1135020364452995150),(453,316949526648509678745534742578),(456,1085497266461343889),(459,4125806662055278611473432932578596793771950114),(461,12685041810),(462,104576584884154602153959450),(468,9298244509318241714380),(477,12765696388745191374922),(478,12765696388745191374874),(480,12765696388194831515674),(483,38689574267799654932013073),(487,16309354677),(488,9335079445721897361596),(493,86446460676180006767288352),(497,15101141137),(498,747788327911271369108258865166),(499,138553499295900),(500,1139538814132035805),(502,34155733486838173957218329),(503,34155733486838173420224534),(504,38689205310393581574504470),(505,16309305554),(507,720662262310920328),(509,15101296797),(510,12987084341976316444704),(511,12987084341976316379168),(512,1646742),(519,3394610777814538125334),(521,16376553698),(522,80273610948731),(524,55616380669045303061651592),(525,94018513068170),(527,1558296054712647739),(531,15168225414),(537,11585073225236054728730),(539,10551947481162623344672),(550,139104530211037),(558,16309379273),(566,1139531665762648237),(567,12802549347244810297376),(568,128646484713515),(570,8458366497383761163934009743867930),(571,10588980569902770634778),(572,139104530112690),(573,131957100494959),(586,9335147001362890719400),(592,134155653709993),(594,1876175),(596,6789217058629136621704),(597,7707632599821125204926016757661747),(598,316949526648509678745534873682),(601,16980533483),(609,113253321924623),(610,14295441555),(614,1139536065151500488),(618,11142315338119512449038),(619,1135041812513841332),(626,35665377961693285567373326),(628,63145347830456800377835441619514777626),(631,16242262139),(632,14020088509750865256508),(634,11585037213481465954351),(642,32342160285471891928596494),(644,1089996469250531485),(645,1135030265225158734),(659,1909596618937516142),(664,14351864157160289263626),(665,3121521),(666,139104597401773),(667,14315123789751604543522),(668,14942159955973048975366),(669,15089733908562725388294),(670,15089887040847405711394),(671,309517351981630540618521722909),(672,3449143),(673,3481969),(674,316949526648482647250957893664),(675,3547451),(676,129207784521866),(677,6774919089564734072181553266999310),(679,3481873),(680,33247231138523453776379918),(681,14647165183078376472610),(683,3416349),(684,139104530170044),(685,3383583),(689,3514655),(690,38690127764690308614586390),(691,14794739135668052885538),(693,1945625415956480110),(694,1139536065151303840),(696,16980533432),(697,1925349),(698,3383599),(700,3481903),(704,14027399318),(706,4722803382066648162318),(707,3547447),(708,35665377961693285567348750),(709,32340979549720044529565710),(712,11585118295317188853789),(715,80273610948709),(716,76473413581748347780825288),(718,14942313105852063088706),(720,1080962878159519856),(721,702641815480746012),(722,15052993570294320398402),(726,1745077),(728,316949526648482647250957959200),(729,3514703),(731,1288061931168702486),(733,316949526648482624708486250518),(736,3383643),(739,1026942225236975816),(741,1860057023036440686),(744,1695891),(745,9298239976027773534337),(746,138553499295945),(747,11585118278274758623261),(753,3416427),(754,316950433269082896626931425309),(757,133605831188693),(759,936862532081139847),(761,16309305557),(762,1891582220428034158),(764,3416435),(765,3449203),(766,14027399352),(768,1058459725174284427),(770,15089733922307694616582),(771,13960339591),(773,3416445),(774,1558296054712582203),(775,1026944424931295389),(776,1927611017446998126),(777,16242041033),(778,16309428405),(780,38690127764707350038134806),(781,76473524289237686672859340),(782,316949526648482647250689458208),(783,1288115259294613518),(784,16309428437),(788,16309199055),(789,139102516641949),(803,810742502202212376),(804,98967590600758),(817,12765709907790410670109),(818,123148926459929),(831,103915124400182),(832,70427603630808318149271692),(834,80273610948662),(835,80273610948666),(837,927821796849270862),(838,27203930336646697224339496),(839,80273610948698),(841,1008886590141939808),(842,123709353820320),(843,7822338331537795268742),(844,1288079523153321998),(846,916112505662633731795905372215),(848,1851599),(850,1135006073687965820),(852,13892665478),(854,316949526648482626907777941530),(855,138554640253097),(857,133605831098514),(858,940873120095352198417707663405),(859,1053965464549842987),(860,15168299174),(862,125358554316999),(893,123155504037921),(900,1288061932712206361),(918,2474746143630839399212046044315670),(925,15168299142),(928,123151745507355),(929,133606435258566),(930,12987084341976047943712),(931,10589007612394074669088),(933,38689980141187678482087983),(934,36874451373270504478785550),(937,1080943079298834479),(938,3481963),(939,1026937277300465809),(940,3547423),(941,12322920481182758133774),(943,33247194222517308220424206),(944,38689869474234035106930714),(945,1917051),(946,1288079525166710798),(947,33247231138525652799668238),(948,13577312604388730871887),(949,599210131843986991691763810318),(950,123705326993544),(951,12416606354),(952,1695894),(953,139104530088114),(954,132506252337312),(955,3514721),(956,3481935),(957,1876121),(958,132506252288160),(959,2892123),(960,2064507),(961,2842939),(962,3416379),(963,2580767),(964,1288115259294613526),(965,1134987379708313724),(966,1135035756072149085),(967,1139536065151492256),(968,13960339658),(969,1139536065151606984),(970,1288142746280001558),(971,2596457951153826584630849458929693),(972,72544182901655031775617067),(973,3547439),(974,38689980154715519794282518),(975,16980418748),(976,139104530219186),(977,133606502391978),(978,133049564938337),(979,132506923172013),(980,3416411),(982,1288079525166710806),(983,16980533480),(984,2744607),(985,33248411874276951449616401),(986,11585118260682304167978),(987,1135039057694302232),(988,16175087782),(989,1288072926284922897),(991,12765709902292852490266),(992,128657893744736),(993,13892706442),(995,1080987070167130256),(997,94905289007684416478355482),(998,2474746160557867102811193612845078),(999,12322934001327489499150),(1000,6383294111765882896523),(1001,8412728722437417648273),(1002,91277958146518317667762190),(1003,8412728729037776216221),(1005,9335079445721964486801),(1009,8412728729037641613469),(1011,1080992567254704207),(1012,113259361722383),(1013,131951865233435),(1015,874023451168855952463902769232),(1018,1085492869623087313),(1019,138554707345620),(1020,1049464071731683532),(1021,15101173920),(1022,9664118799),(1023,123314123386405014953541657),(1025,76171255940832136789590160),(1026,1288072926284955665),(1027,14027399334),(1030,109412682498185),(1031,16174940336),(1032,1026924630164873355),(1033,138554707419337),(1035,85772108693537),(1036,98967590600762),(1037,133606434980006),(1039,133606435258534),(1040,1085470876638642321),(1043,55616491349509745386070151),(1044,9298244509317973385424),(1046,1139536065151492249),(1047,1080977169931051089),(1051,1008905284121591904),(1052,138553297805468),(1054,15906644173),(1055,1851561),(1056,1999089),(1057,139104530301148),(1060,1720527),(1061,1026944424327389329),(1064,3514715),(1065,1062978719843991756),(1068,15101173963),(1069,1228883),(1070,1135030261869674529),(1071,139104530301116),(1074,7416311777694326096017),(1075,1139539913106366621),(1076,15101198481),(1079,16175169712),(1080,15638225106),(1082,1139536064882999453),(1083,1900705),(1084,1974433),(1085,1085492869623152852),(1087,1085492868750647441),(1088,16376553707),(1089,8597011493599558443158),(1090,134155721146572),(1091,16242081990),(1092,16175087817),(1094,1851593),(1095,1026944424931369167),(1097,128108407193804),(1098,132506722107537),(1099,1134986279256711183),(1100,15168250022),(1101,1094504467595501774),(1102,1228935),(1103,1134992876326101017),(1104,1080981022584717456),(1105,26106282083),(1106,16242057417),(1107,1982665),(1108,9298212923638247186507),(1109,679959),(1111,1085491219280551951),(1113,1900770),(1114,1080977166776803382),(1115,1135040163179430109),(1116,16175112368),(1117,1974456),(1118,16376537272),(1119,76473229087281614337671356),(1120,1900697),(1122,139104060407965),(1123,1013423726149181585),(1124,4036600957672830479006978947683521765348540450),(1125,8265069165717538734161),(1126,124806650757288),(1128,9298240006267967250602),(1129,169),(1131,11437499272096421175318),(1132,1080949682677350433),(1133,927840490828922958),(1134,16174743721),(1135,10469466139),(1138,86744929094392163838214194),(1140,1008919573410086987),(1141,11585037196439035658266),(1144,123154966257689),(1145,810742502202146832),(1147,1008919572671488015),(1149,229),(1150,128656685785135),(1151,109412398870107956040917039),(1152,12081062027),(1153,27112915043),(1156,123708950970513),(1157,1026944420837302417),(1158,8264992619920727711840),(1160,132506252337328),(1162,1990837),(1163,1026944424326987921),(1164,247607957310063223079140941863),(1165,132506251952273),(1167,123709823328401),(1173,131955220668463),(1174,1134986277444886544),(1176,936862535571259526),(1179,1103507265045233832),(1180,6107349019),(1181,16980287672),(1182,55617266144289887205113992),(1183,1139544312159510685),(1186,8855491110951476633678),(1187,810742502202245148),(1188,1026919682966642856),(1189,1049464069583937707),(1191,85768417001505),(1192,128651182866538),(1193,139104462192752),(1194,1085492316847087784),(1196,85771571437601),(1199,1080992560945946667),(1200,131953543487632),(1201,113253590360079),(1202,8855364976073895190575),(1203,12685082805),(1204,123155772473377),(1206,1982587),(1207,98967590600794),(1208,85772108308513),(1209,1026944420635943057),(1211,9298240005716868702286),(1212,101166680875153),(1214,103915124400218),(1216,8929151952371149709393),(1217,1135035757279698987),(1218,16443654351),(1220,8117414155484147122321),(1221,1080994214576455824),(1222,68915560912578892004532363),(1223,10469457947),(1226,76171182140359338062487722),(1228,1008892084880678937),(1230,94908277600937028084154418),(1232,1999009),(1234,12416606359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189377,get4 s2189377 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189377 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a077c17101e9 0x14640ed845905ee 0x9d413d81a70352 0x15e4475827303ee) (w 0x15742b087850bc6 0x3bc33d811302a2 0x121402487270de2 0x1e9438d81d100f2)) (q (w 0x3fe367800501da 0x4b6294835f0e69 0xf0c08985050e1d 0x1ce407780ff0cf6) (w 0x3b43d2871b025a 0x3b600280790092 0x1ca43c9833d0ef9 0x18fc1ae81ae81ff))) (q (q (w 0xf5407f873507c6 0x3bc33d81130f26 0xa8404740ff8e52 0xcd41bb408f880e) (w 0x101c202829d02f2 0x3fc1328325011e 0x44c0a885630c22 0x12400080ef0cf6)) (q (w 0x1cc40028079090a 0x1e9406540ed81da 0x12400080ed0e36 0x11a076c005090a) (w 0x260403b874505aa 0x44c33d816900a2 0x16cc32e8151021a 0x38407185cd0eb2)))) (q (q (q (w 0x15ac30880d901be 0x1bc429585650b96 0x124000869f0e4e 0x1e424283250d9e) (w 0x11e0768739000a 0x11c38d812d0195 0x424280ed0e72 0x1972023c0050092)) (q (w 0x1b406f863f118e 0x12405d8151029e 0x1b409b863e80a3 0x44c38481510cba) (w 0x1436786e30092 0x151c3ac85cb0c12 0x19ea065c0010ad6 0x15ac3ac80cb00a2))) (q (q (w 0x1c0400286cf0002 0x2442028c6e3008e 0x11fc39a87750546 0x11c380800500a2) (w 0x11fc4a940518dc6 0x19ec06f81130c32 0x1ce441680ef0cba 0x124394800100a2)) (q (w 0x11c38080050d9e 0x7426640518dc6 0xa941e8401d8e52 0x48c3c984d10f1e) (w 0x4b439c801d06b2 0x11c380872900a2 0x24c30c401d8dc6 0x439a847f0176))))) (q (q (q (q (w 0x11c38080050092 0x7438d87a50dc6 0x1b4064863e80a3 0x11c380800500d6) (w 0x1e42049c0510dc6 0xdea064c7290112 0xf2433d87390522 0xccc19d83ff0b0a)) (q (w 0x1e9439480c9056e 0x1240a8855b0b9a 0x118c46240c98596 0x11439c83c30cf6) (w 0x32417687bf0c1a 0x120c398855d0f52 0x2ec0a885630c22 0x1e9402480470e02))) (q (q (w 0x24c38780050002 0x1b8c00e871b00a2 0x59c432401d92da 0x11e0368766808b) (w 0x1c0a024c079065d 0xe3a028c71d0f9e 0x7141c140938742 0x32604984e08177)) (q (w 0x32e41788cb0e31 0x3b6372823f0cf9 0x3be36c84f90e09 0x245a07fc3c9078d) (w 0xc4419b412d91f6 0x131c1a941318672 0x16e02d85b6826f 0x11a0a7c3890dfd)))) (q (q (q (w 0x10840f040478226 0x83413182a682cb 0x6ce19287e6835f 0x186a0d7c173035d) (w 0x13b42c841b98576 0x1de242807683b7 0x14fa024c4850091 0x14b400c41e1879a)) (q (w 0xa0627c83668033 0x152a02dc4ed00b5 0x14ac3cb41b38366 0x22e276808a8507) (w 0xa96131825d0015 0xace28b831f10bd 0x1ad215bc4b50759 0x5e444b42d384fa))) (q (q (w 0x14a433c42d78e3a 0x269425e42d98cfa 0x25c44cc865285d7 0x127c4a5849a85eb) (w 0xbde18a8465070a 0xc2632880df0d85 0x494090804b0289 0x4140b9803c8243)) (q (w 0x11bc1de4107820e 0x1bd408f86d48623 0xc9608f839c863f 0x5420eac90103a9) (w 0x492193c61f131e 0xbcc140432f809a 0x1c0c38886e50e66 0x14445487108503)))))) (q (q (q (q (q (w 0x52028c7030e6e 0x79c42140158796 0x39420c43338ab2 0x20e1bf8082867b) (w 0x5021a0c25d09c1 0xd0c4bb41218242 0x115a0a0c493091e 0x1ea0b2c45102ca)) (q (w 0x12cc3b1407b8906 0x1b821aac78112da 0x20fc0b243678686 0x132c209437b8822) (w 0x18bc27686408703 0x19a4276867c8713 0x5961c081648727 0x1e4a1cec2f30655))) (q (q (w 0x263a1dcc3dd0cea 0xafc03b43bd91be 0xf1e49c86c2877f 0x1e421e8c87905b1) (w 0x121e9c6071262 0x78631781e103a2 0xc6e437831b101d 0x70c47d823b0929)) (q (w 0xec211dc5590ae2 0x1abc4aa43f5870e 0x20a4310887e8807 0x8ee199823a881b) (w 0xf02174c1c505d1 0x1b431e4333823e 0xace26382b2882f 0x17ba0b7c16f1215)))) (q (q (q (w 0x14ac4a844198046 0x10ae23384548843 0x240a21ec99508a5 0x14da222c4d500e2) (w 0x11140fe82011146 0xeac35941fd91fe 0x10140654445884e 0xadc44440cb8676)) (q (w 0x11741d482bd05be 0x188442087af057a 0xade21a88b90636 0xc6e0c288cd0f71) (w 0x185447d81bd0412 0x136400082b71176 0x4c609882bc8003 0x2bc0dec2cb07a5))) (q (q (w 0xea431480888753 0xbac2704089815e 0xbae1c384c90762 0xb3e21f82cf09c5) (w 0x4c616584a50261 0x421ddc77f0775 0xfca21fc289051a 0xb02223c3ad084a)) (q (w 0xabc0db444b81be 0x15e4048804688bb 0xbba048c23f0ac2 0xcfc2d2446181be) (w 0x1ffc2d8861d078a 0x4563088777022a 0x22da19fc1770811 0xf1632b84050752))))) (q (q (q (q (w 0x195c45b8879080d 0x195c1e287f50c42 0xec405e8224878b 0x21ec23c8387046a) (w 0x22632b83c50112 0x195c453879306d1 0x1eba044c089078a 0x1211ac23b07d2)) (q (w 0x20c328436988fe 0x1bc3ad87ba8107 0x1ea404183ac878b 0x20143d9855d057e) (w 0x190c32f86230226 0xfec17e815702f2 0x11f432680af080e 0xcec044865b0c9e))) (q (q (w 0x44c1ae87b28107 0x5e432186231142 0x11f420383fb02ae 0xcec044865b0c9e) (w 0xdda17ec64d0106 0x1d821aec319114a 0x197c294827f022e 0x5bc3c986430ca2)) (q (w 0x7417e835d07c6 0x193432586570106 0x22432d864f08fa 0xdfc20f86508107) (w 0x157415f87a9075a 0x1bc089823f0f66 0x5e43218623068e 0x10240c083c302ae)))) (q (q (q (w 0x193c23e8083080a 0x20e32680890cb6 0x150446b4089837a 0x32400e855f04ae) (w 0x212406c838706e6 0xfec0ab85d10ee2 0x2244478123080e 0x193432586570106)) (q (w 0x22640d801c8107 0x5320c0c2eb0579 0x7f217ec48303a2 0x1d5410e82170436) (w 0x15ac29382fd0f36 0x99432d41fd8906 0xbf6295865f0a5a 0x1be316806f0d81))) (q (q (w 0xd1e366852d0d89 0x1c1217ec2fd0ca5 0x11a1f4c70d0a5a 0x18b436586bf03a2) (w 0x1ada023c0050cce 0x14132895f0a5a 0x55408f870a88c7 0x18ec1b0886888cb)) (q (w 0x11be03c806d0dfa 0xe5c239c5710039 0x15742fc851d1306 0xbe428d81eb02aa) (w 0x5fc0e481a70a6e 0x1bb438f89190352 0x11f6002847103a2 0x1c5c4af84af06bd))))))) (q (q (q (q (q (q (w 0x11f4295852909fe 0x15743c285f904de 0x176c17c818302aa 0x147428d853d0a6e) (w 0x69c0f581c902fe 0x1bb438f89190352 0x11f6002847103a2 0x1172210c52d0841)) (q (w 0x1c5c132835f0946 0x11f222ec72f0842 0x139423ec25704b2 0x11bc06f80910aa2) (w 0x196433b863b0f32 0x55c0bb817102f2 0x1c7c365851f0a3a 0x117424386df0dda))) (q (q (w 0x212a048c4210e2e 0x246400e83e50372 0x1c7c365851f043a 0x24420486df0dda) (w 0x14a439984870e42 0x6e6210871708ba 0x6e412a847d04a1 0x157c2b085410af2)) (q (w 0x147423780df08ca 0x108438b86df0d96 0x17f415e41b98cb2 0x99c0ba87fb1142) (w 0x2443c784090372 0x117424385290e66 0x24639084210e2e 0x6e636e82670ad9)))) (q (q (q (w 0x1fec203816b07d5 0x14a413386e10d2a 0x74436e81b91306 0x14ac4c141b98122) (w 0x2440e884630db2 0xd7c25188b688bb 0x14a43708463880e 0x74422e86dd1306)) (q (w 0x56433444658122 0x101c1e183dd061a 0x193436e878f12c6 0x2440e8845d0372) (w 0x1ebc44341b988ca 0xc363c982e505be 0x119647d80af116d 0x11be32085290c79))) (q (q (w 0x6a410f821903a5 0x14741298251034e 0x1b4429486cc8433 0x20dc29586a4843f) (w 0x1c8c294872a84a3 0xd2c018859c88fb 0x4ac097805d072a 0x31c08780b1050a)) (q (w 0x63c2b381d30b26 0x5fc28e84e504b2 0x157c29481cb03a2 0x147c2a881a9034e) (w 0x15842a7855d0aae 0xc603680df02a6 0x86402ec2350039 0x157c2a080310486))))) (q (q (q (q (w 0x37c03681530aa2 0x19a431787531306 0x5c40bc85290c9a 0x1b4c22e895f02ee) (w 0x147c23886db0dba 0x6e40ab809103a2 0xc443c81b88063 0x190429586348063)) (q (w 0x2c621087168123 0x31e362852b0da1 0x6da087c423126d 0x8241078233119a) (w 0x8240878265117a 0x3141d8410f841e 0x89405ec0bd018b 0x197a097c9610257))) (q (q (w 0xb640ac88d90a52 0x1a54096812e8373 0x4be16d82a3053e 0x4ba0e5c0df0105) (w 0x4dc113412f821e 0x43c09783530472 0xef423b8326821f 0xc74095412f8a36)) (q (w 0x29c048412b84ca 0x139403c806d0a16 0x24606382db0a3a 0x23c417a840d1311) (w 0x2dc11382fd0122 0x1dbc11982670182 0xb6c45c821504ae 0xaba048c10f0256)))) (q (q (q (w 0x2440db88bd096e 0x2032048c12b05b6 0xa9c19b81c104ce 0x11bc0bc83610146) (w 0x1ac03c806d029e 0x29c457880e814f 0x128c1198226814f 0x2de43c835f054e)) (q (w 0x80c3a9808b0e6d 0xf4423781cb0572 0x55c0bb817102f2 0x312045c21f0a3e) (w 0x22c153876f134a 0x4ac04880a7016e 0x24610a8031021e 0x24604880bd0735))) (q (q (w 0x10d40db83cf055d 0x100c15b82ae816f 0x8fa05bc1b7016e 0x1b4089815b06e2) (w 0x30625f801c817b 0x4ba05bc265016d 0xef43b38753043a 0x31605b80310a3e)) (q (w 0x31e370852d0db1 0x43e33c852d0ce1 0x1b82095c4f507d1 0xb64076823f0a52) (w 0x3b616d815702e2 0x4be39985290e5d 0x7dc2bd856301d9 0x4de05b80310a3e)))))) (q (q (q (q (q (w 0x6de2d0852d106d 0xc720e0c06d08dd 0x14b420b41d38516 0x6da0fbc06d0c6a) (w 0x6da107c207041a 0x10ec43a82bd08da 0x1d7c0d284291132 0x147c315816d03ee)) (q (w 0x2dc3cf81d30062 0x44c23b421582ae 0x37c10a810f0e12 0x87415780310a36) (w 0x85605b80c7003a 0x7dc0898477047d 0xbf40b48173021e 0xc428d8157042a))) (q (q (w 0x2dc063801d043a 0x4ae3c2812a842b 0x83c0fb81f30aee 0x74c018851f03f2) (w 0x2dc063801d043a 0x235c095858283a7 0x95c13382fd01be 0x87410a81d3054e)) (q (w 0x4ae05b80c7003a 0x1564159839f1109 0x24409584c70ee6 0x11342ac412b8f3e) (w 0x55c3f480c483a7 0xb941708409060a 0x22cc1f183dd07b2 0x8564468792841f)))) (q (q (q (w 0x1464047883d0b31 0x74c1578215011f 0x4ae05b879f0256 0x2c439080b7011d) (w 0x83c3c9408f8256 0x74c00e82af011e 0x23e09580b10e42 0x5e420487db080d)) (q (w 0x1b0c34c86668163 0x56c023412b87ba 0x18b4101851f024e 0x199a023c0b70d9a) (w 0x158c095804707f6 0xc43fe80b30af6 0xd1c058862d0d9a 0x23c023c6c9016e))) (q (q (w 0x10bc1df8964811f 0x6942bc877903e6 0x874136858b0b1a 0x147c28d801d055e) (w 0x1252095c0b70062 0x74e3d084c70942 0x4ac0f9848b0035 0x15e405b851f0fd2)) (q (w 0x7410e826d0b1a 0x9d4350851b0062 0x23ec0e982af008e 0x244047828f0516) (w 0x56c062412b87f2 0xa44334862f00da 0x23ec0e9801d008e 0x244047828f0516))))) (q (q (q (q (w 0x19dc05e863a808f 0xc428d80470256 0x11e047829104ea 0xabc023883f036d) (w 0x2dc04888fb03a6 0x11e047828b051e 0x66c0e982af107d 0xa3c05b8091036e)) (q (w 0x2c2047c08f0516 0x23c023809191f6 0x1cdc13f80bc808f 0x15e416080b30ea6) (w 0x3b40458561048e 0x87c018851f0a36 0x5c416c846f02ae 0xb6c0bc81c1026e))) (q (q (w 0xac2045c047016e 0x1b8432d87cb0f0e 0x112a047c7370fd6 0x67c2e940b382be) (w 0x4b205ec1a10336 0xb6c14f80c58d2a 0x3b604580b7008e 0x7cc24482011191)) (q (w 0x85c13a827b014e 0x15e41398271043a 0x15742b087850bc6 0x1a8c37281130e12) (w 0x146c3db808f0a52 0x11f410f80310a3e 0x2f448582d9025e 0x11c05b82db0116)))) (q (q (q (w 0x99c062408f81da 0x11c16d808f014f 0x1fe2047c08b016e 0x23043fd84090d2a) (w 0x68c22440ed84ce 0x1d341398501043a 0x14f429b85db05f2 0x179c0d487850f6a)) (q (w 0x1a6c37787370aba 0x1d4c0a9803b0ebe 0x57c0ff820303f6 0x3b43db80b301be) (w 0x2f4047846f0382 0x11f416d812f0116 0xc405b8047043e 0x207a018c51f0a36))) (q (q (w 0xa9c00e888109b6 0x9cc01dc275043a 0x6a429b82f90e9a 0x146c3af87b5034a) (w 0x15743c280310a3e 0x11e377869b02a6 0x7415384110879 0x954129821d04ae)) (q (w 0x1cdc02381c703d2 0x7fc10181fb0ea6 0x87c018851d03f2 0x157c2a0846f08fa) (w 0x17a023c1c102a6 0x17f42a68377060e 0x102434a85530246 0x76c2c4825704b2)))))))) (q (q (q (q (q (q (q (w 0x1bbc00d8919011a 0x15cc1fc851d0a52 0x15743c2847d0062 0x7d40d3817f0a9e) (w 0x7040a985610af2 0x11c05981cf0392 0x87c28f80df02be 0x9d4110401b88de)) (q (w 0xbe400e826f0822 0x95c12c8537072e 0x6c37989190b12 0x110c28e851b0392) (w 0x17e43c2847d0062 0x2cc0e3817f0aba 0x11c0fa81a9034e 0x7040a985610af2))) (q (q (w 0x147c237815f01be 0x14a4372401b843e 0x8140fa40478dc2 0x154c0c7857f00e2) (w 0x24640e4825304b6 0x1bbc138821b042e 0x14a413f805b0d36 0x37c28f851d0a36)) (q (w 0x15042ae87850226 0x1c242b085790abe 0x94c12b80c480bf 0x104446840718a3a) (w 0x9d41cb82a7003a 0x1624137825704b2 0x147428d80711232 0x1e1408980df0886)))) (q (q (q (w 0x157c2a0855d0bf2 0x17c37986a30e12 0xc42b9890b05b2 0x87c23e801b010e) (w 0x17e02381c9038e 0x14740d3825b04a5 0x7e40d2803a80e3 0xae43af874d04e6)) (q (w 0x44c28f851b00be 0x1504038855d0f0a 0x242c16c87090abe 0x11c01885730036) (w 0x53a01dc21f01be 0x6e401d80791212 0x1edc023801b1216 0x101a00dc0310ae6))) (q (q (w 0x1e3c4508409061a 0x15cc00d84090162 0x994231401b8062 0x6e01885730036) (w 0x1e9a01dc4110701 0x1e4c45f405f8412 0xa7449d88770872 0x23ec00d80718542)) (q (w 0x1a7400e40878062 0x216422880170816 0x22e28e851b107a 0xe8420288491005) (w 0x22c0c082bd074a 0x11c27084390982 0x21e40bc82a110ee 0x37c0a9855d0bf2))))) (q (q (q (q (w 0xc447d80870382 0x6c43c817902ae 0x1c410f40478106 0x21e401880470d92) (w 0x226c00e401b8036 0x5dc3bd80ec808f 0xc4c449401b8036 0xa9c0df894908aa)) (q (w 0xb6c269850d0a22 0xe9401885730036 0xa9a038c8bb09c2 0x11ac28781b7037e) (w 0x21e00d82db0062 0xa3c14880bb036d 0x134c26880870a32 0x138403888bb05b6))) (q (q (w 0x21e133801b1182 0x11ac15e8441036d 0x71c2058453062a 0x1e142fc8273095e) (w 0x8fc00e855d043a 0x10c2b884d10226 0xb6c06381f7021e 0x6c28e851b068e)) (q (w 0x5cc0ab80310ae6 0x1304460808702d2 0x99c45d826709c2 0x17e02f8030810f) (w 0x24542d688130579 0x17c128408b84ca 0x3cc01885730116 0x1fda02fc01b04ca)))) (q (q (q (w 0x17c15d80a1086a 0x1f3202fc03104ca 0xac26082570816 0x147428d84dd09c6) (w 0xa641b7402b91a6 0x1e2420588e48117 0x21d4189815708a2 0x6dc147833500e2)) (q (w 0x22c27080430982 0x147428d82b508d2 0x87401588d30ae6 0xc4259801d018e) (w 0x21c17e80df05b6 0x1c600d805f068e 0x13442d68535036d 0xac0388439057a))) (q (q (w 0x12cc469801d043a 0x31c16d80310ae6 0xbf402f834701be 0x1bea00dc01b010e) (w 0x12015c1571042 0x12cc00e401b8036 0x4a430484aa8063 0x6c27685cb0d5a)) (q (w 0xc0430a831a80bf 0xb9c1b2810480e3 0x21e0cc84a901a2 0x6c1a287470f75) (w 0x8740f5802c8117 0xb600d802f09b2 0x72046c2070fd1 0x245446d408f8f46)))))) (q (q (q (q (q (w 0x23603c808d11a6 0x23400e84d90985 0x37c04b864e811b 0x634136409781b2) (w 0x6c40f585df0a6e 0x235c12a860505f2 0x1a2437f8097005a 0x1e403a86e70df2)) (q (w 0x130c10e825f0452 0x15044b180ab0bda 0xd542b585470bea 0x1c0a04bc01b1256) (w 0x8741aa899d0086 0x151c03c84c312c6 0x97c49583550ad6 0x10a04bc01b012e))) (q (q (w 0x64088404384be 0x172c30c83b5076e 0x6600d84e70506 0x37c00c80430e05) (w 0x1a2437f866d0c9e 0x1e403a86e70df2 0x5b40bc817311ee 0x24ac261809702ae)) (q (w 0x7404681f90422 0x88c00e40198fd2 0x1d6265801c8087 0x72046c4cf0039) (w 0x104400e40978976 0x2ae25182ae8143 0xe3a058c4b50039 0x6c3a240b38946)))) (q (q (q (w 0x2ee00d83fc816f 0x7205ec3870039 0x6c24640c5871a 0x3b600d848e818f) (w 0xffa087c01b0a0d 0x132400e41118036 0x4b600d85ba8257 0x72097c4a3110d)) (q (w 0x6c2e541378e86 0x54e00d85e4829f 0x17d20b6c01b0ad5 0x6c30841738036) (w 0x6362f5801c82ff 0x82a0c7c01b0c31 0x5c00e419b8036 0x67e25188a6802f))) (q (q (w 0x184a0d0c01b0369 0x104c00e41a38946 0x6c6440801c834b 0x15120dac01b0959) (w 0x6c1f841b78036 0x7062f9801c8373 0x13a20e3c6b30039 0x6c3a541d38036)) (q (w 0x6c23a801c83b7 0x53600d814c83d3 0x16120f5c01b0ac9 0x6c3b041f78036) (w 0x128c00d876a83f7 0x80e251898483ff 0x720d5c4a30355 0x6c3ce420588f2))))) (q (q (q (q (w 0x2be057801c8417 0x72107c3f30039 0x6c0944215927e 0x85e251823c8253) (w 0x7210cc7af0039 0x128c26b421b922a 0xbe00d802e843f 0x72110c81f0039)) (q (w 0x6c00a4223879e 0x13e00d804e802b 0x25b2064c4a30191 0x128c27742278946) (w 0x8d600d838a8467 0xb4a049c4a30125 0x6c07f42398036 0x8f624a801c81ff))) (q (q (w 0x1ea11fc37b0039 0x70c00e407b8036 0x50600d81408387 0x720b2c1650039) (w 0x6c08a42438752 0x91e222801c822b 0x7211dc23b0039 0xfd400e425185d6)) (q (w 0x96615b801c84a7 0x1422137c4470039 0x128c1ae42838946 0x6060c0801c850b) (w 0x7200dc01b03f9 0x98400e407180e2 0x7601d801c83fb 0x11ea00cc4a30031)))) (q (q (q (w 0x74c138403b886a 0x13b408b83cd04fe 0x74e1b585d6822f 0x50a130c4830009) (w 0x72a092c0b5024a 0x874096417782ee 0x9c60ae86768397 0x18b2145c21d00f5)) (q (w 0x2b4153429d82ea 0x192c150c267015b 0x234c33f42a382c2 0x99c153815d0cce) (w 0x56433342af82ae 0x58436283dd0563 0xa7436242b38c96 0xa76364815d02b6))) (q (q (w 0x58c36242b38566 0xade14882a2856b 0xacc33383dd0d8a 0x55c15b42b382ae) (w 0xade36481750d8a 0xa7615b829d0ccd 0xac614e82b10c95 0xac40b080f50d89)) (q (w 0x3d60ab829d0c96 0x55c0b184070d89 0x3d431682b3053b 0x1b1448f862c81eb) (w 0x5640ae815b0c96 0x3d41f342b18cce 0x55c34a42b18562 0x1b24204884b04ce))))))) (q (q (q (q (q (q (w 0x192c0ad862d02ae 0xac633382b102b2 0xc5a159c1570215 0x28c15bc2b301a2) (w 0xa9a15cc2b102ae 0x42c15881570272 0x27204cc09902ae 0x55c15c8099056e)) (q (w 0x25415740998562 0xac44b986c50132 0xc5c05240958d92 0x55c011868500c2) (w 0xacc06680d1012a 0x55c08480990562 0x55c364890a812b 0x99c04a40998562))) (q (q (w 0xdc33f82b0812b 0xa8c3624095812a 0x25604a81570132 0x29604a829d0c59) (w 0xde41bb82e70ed9 0x4e60528319012a 0xac409c816b0569 0x4e636480950c5a)) (q (w 0x5ae0ab87750569 0xc6407a85d506f9 0x4e43eb862d02d6 0x29404a82b10d92) (w 0x29419f82b4814b 0xa82052c0950c5a 0x2940ab84070276 0x25431681630d8a)))) (q (q (q (w 0x57c31640958562 0x199404a864b0132 0xfea04ac0950c96 0xfea04cc1710fc6) (w 0x3b2052c6c90506 0x140c0db41398bda 0x1734088413b89fa 0x1c540ae867482d7)) (q (w 0x974131800e836f 0x1a4c0ae85a2853b 0x1a4c0b180128543 0x6dc148879e8027) (w 0x1c35e8426836f 0xc0c0d182bc8547 0x21d20d1c2a30a92 0x107404182f5033e))) (q (q (w 0x11fc016804e8547 0x1c6408f8005005b 0x99438281ab0db2 0x19d2157c4d907ba) (w 0xf5448b865702b2 0xac60ab881705ea 0x3d406f8161055d 0xa8c0d142af8562)) (q (w 0x19640db83e107be 0x19442a3821d09ea 0x3d426c816d0c9a 0x99432d847f044e) (w 0xabc15883dd000a 0x1e4c0ad86388347 0x6de4b4819f0772 0x6dc0d1877b02e9))))) (q (q (q (q (w 0x19bc0ae870482eb 0xb626c802c8347 0x14dc0d3820103e9 0x52e23f814b0a62) (w 0x9ec13b81cf005a 0x5b40fd802f0f36 0x1b6408986b108fe 0x1c4c37587190356)) (q (w 0x3d426c815d0d22 0xa1c0ec81f28357 0x12ba0dbc26b045a 0x76c0e4818302fa) (w 0x17642ca81b704da 0x52408c81a90a72 0xb409682550236 0x151c2c3879b043a))) (q (q (w 0x11fc0b985fb02da 0x12ba08cc4f309b2 0x52c2ec82310306 0xbc0e481cf0a72) (w 0x3840a3807b03f6 0x1e6c2fd811901c6 0x136423f816d02e6 0x1403dc21d09e6)) (q (w 0x19cc33586690cf2 0x3d427d81ab0cc2 0x38e13382a681c3 0x2e406040f5840e) (w 0xe9c120823701ae 0xd601a810081af 0xc2a08cc3bb0221 0x1b6408dc7ad023e)))) (q (q (q (w 0xbb408c412d8e0a 0xa420c83390676 0x28421340298046 0xa208cc3ab01ce) (w 0x222014c4eb0792 0x2fc08c80e9004e 0x24c42041198756 0x51c3e381bc828f)) (q (w 0xeac08c80bf025e 0x52607386a8828f 0x36408d80290dc9 0xa611380d9025a) (w 0x6d42f6813b018d 0x1c4426c8369029e 0xa4361870d0e0a 0x1ae4216840b0862))) (q (q (w 0xd6c08c822706fe 0x51c03e83630676 0x3a4011833905da 0xa61d580bf0292) (w 0xa435c844f0a25 0x52407480230672 0x4bc1cf80bf0126 0xa61ad83ab0232)) (q (w 0x145c14d829100d1 0x3a400f80230a6a 0xa4428b401f82ae 0x7e00f80e70542) (w 0xcdc343806b06ad 0x8ac22b836305da 0x1a3c3c583c90316 0x364073841b0d26)))))) (q (q (q (q (q (w 0xe7c0a38029003e 0x46404983ab025e 0x584326401f817e 0x1ae1b481fa80d3) (w 0x24e0b0811f0cb6 0x482063c1610ca1 0x25c40ab809304ea 0xd8c1d18069018e)) (q (w 0x51c00f80e900fa 0xa404a80bf073e 0x1a608c83ab025e 0x47c21987830781) (w 0xbd409086d904ea 0xce417680690e0a 0x25400f80e90046 0x2fc1bf802902ae))) (q (q (w 0x4bc1cf83a3044e 0x51c30083ab0232 0x201c098401f8756 0xeac1e9835b0f86) (w 0x2ac013873a8047 0x7c05586b9003e 0x13840588246803f 0x2fc00380e904ce)) (q (w 0x107c3194029803e 0xa401140698c5e 0x101a00fc01f017a 0x48c2e383a11342) (w 0x1f0c19b833906b2 0x8e47d801f0756 0xe7c06480f9080d 0x7c0de8123017a)))) (q (q (q (w 0x2fc011800701d2 0x1fbc088401f91f6 0x1afc05486d08047 0xa604a86c50d86) (w 0x3a2049c01f1091 0x714055c0071182 0x2fe47d88108163 0x4f403082e91181)) (q (w 0x3a40b480b1017e 0x1f4414e40b1800e 0x3a40b480b10216 0xaf2058c8fb000e) (w 0x50c02c83130642 0x18c0ee89790102 0x16647d8169054e 0x3c040c1bf1181))) (q (q (w 0x24c0b482a700b2 0x2c406980d101ee 0x16647d800701d2 0x16602c88d3017d) (w 0xa7408581c51181 0x5a414680bf0266 0x20415340b191f6 0x13a040c16904c6)) (q (w 0x3dc09080af044e 0x24ac00240c781b2 0xde4191889281f3 0x42c09a80d3080e) (w 0x262c02580ab05d2 0x1fa407c80c7054e 0x2040b4810d000a 0x16404980b100aa))))) (q (q (q (q (w 0x2ae47d800701d2 0x3a08cc8fb02dd 0xa9c4bc809b0952 0x27204dc8fb02d2) (w 0x13a08dc0fb053e 0x1e04002892b0032 0xe40908875015e 0x26c007809f01a2)) (q (w 0x2ac08d82a712f2 0x12c026810d02d2 0x24c02c80b10102 0x23ec06c800701d2) (w 0xc8c21c81808033 0x7944bc83791182 0x48420380d1001e 0xa9c05684d9015e))) (q (q (w 0x3a201cc8fb02d2 0x6401c800704ce 0x15402580b10102 0x24c00380e900b2) (w 0x3c21a82228033 0xa9c056820909b2 0x99c47d80bf02d2 0x12e13188dc8073)) (q (w 0xba425440398072 0x82400784e3000e 0x23ec0b4898d0422 0x10ac47e80c680b3) (w 0x154029809d0fd2 0x18c09e810d009a 0x3dc07d829d0412 0xe402580bf00b2)))) (q (q (q (w 0x5a40498019000a 0x1e47d800701d2 0x64a00cc2270395 0x23ec17b403981ce) (w 0x23ec15e405386ea 0x16647d879280ab 0x42031c8fb0245 0x23ec007401191f6)) (q (w 0x2e47d800a801f 0x622040c8fb10e9 0x23ec3e9409391f6 0x27e47d860e8137) (w 0x2522055c8fb10fd 0x23ec3ab40ad91f6 0x31e47d81848163 0x8f2074c8fb0549))) (q (q (w 0x23ec21f40fb91f6 0x17647d805c821b 0x223a08dc8fb0505 0x23ec038412391f6) (w 0x26647d809880e3 0x1dc2096c8fb0539 0x1b9c098c849003e 0xab415583328267)) (q (w 0x16bc3d486e909f2 0x1b4c15582a90092 0x152024c1330d56 0x10e40b2812b10b2) (w 0x4dc0dd80a1034a 0x4ac0d841338112 0x18e03183848257 0x4d616282fb00a9))))))))) (q (q (q (q (q (q (q (w 0x18c09a80470809 0x11e00b81330142 0x63442983310809 0x28400b80470576) (w 0x20f402a40478266 0x4ca023c12b008e 0x542023c047058e 0x1f2031c073023a)) (q (w 0x464320407386c6 0x227c0b0815f0e3a 0x94c200805480fb 0xbfc10d823e823b) (w 0x65c0ea412b823a 0x3041108043035a 0x4ac0c380c504de 0x28408e8315113a))) (q (q (w 0x8e22d80228087 0x4761e1823b0f19 0x227401382d10111 0x22606283b0804f) (w 0x682095c0490a75 0x12402041338092 0x4d6024814c8083 0xbe209bc0490a61)) (q (w 0x12400a413b8092 0x4560248114802b 0x52a00dc0490035 0x12403d41478092) (w 0x1ee09880ae8093 0x1a00ac4f90029 0x12041ce4007801a 0x22e0b1808a801b)))) (q (q (q (w 0x520a4c4d90515 0x156c0b5401582ba 0x1a94074893c8297 0x19c04e820d040e) (w 0x21740b186410066 0x1543fd81570e3a 0x94c0ab878b06da 0xce044807d0cbe)) (q (w 0xcc04480250f15 0x2260ab87fa8067 0x13840828241043d 0x58432f82670762) (w 0xcc0ab80890e3a 0x154164878a8113 0x1e2a0a6c0d30172 0x40c02a8021098a))) (q (q (w 0xecc1d8814d008a 0x116044815710ba 0x55c022809b067d 0xeba022c07d0cbe) (w 0xb9c16f83f70166 0xfec19f809f07ae 0x56c0b1867d0e3a 0x1f432f80450c82)) (q (w 0x18f2019c1570066 0x12c37d404582c6 0xa3414488f28097 0x1fc20c81048113) (w 0x126424b8057084a 0x82447980d11182 0x22437d8157054e 0x18ec318804b04ce))))) (q (q (q (q (w 0x121423f804502c6 0xfe400282610df6 0xa540a2404592b2 0x52c3b2404b80ca) (w 0x4ac08a40578792 0x37406d86830d8e 0x158c03181eb08c2 0xd44196406382fe)) (q (w 0x219c365407f8366 0x93c07582548113 0x26e2c3821d09b2 0x35200cc4d90031) (w 0x51a04fc251015e 0xbc3cd8279039e 0x124016816d03f6 0xb604a84d908fe))) (q (q (w 0x196401687a70cb5 0x14326811f0292 0x195404a81d7040e 0x89c09386510c8a) (w 0x97c144802a805f 0x7ea015c0f30c8e 0x11fc024802d04fa 0x193408f802d812a)) (q (w 0xbc015865b000a 0x19443228655044e 0x86c015c1270df6 0xbe1fc816112e2) (w 0x58401788d30c8d 0x3540588242805f 0xa340328251013e 0x55c015802f033a)))) (q (q (q (w 0x5844b883f90df6 0xbe04186528057 0x1cea041c4650509 0xe44165836301e2) (w 0x11fc37b871900e6 0xfa039c005090a 0x27c06a80b10baa 0x20dc1288065042a)) (q (w 0x95c12f82990032 0x1cc36c802f01be 0xa9c4bc890c80e7 0xfc10c85d481b7) (w 0x94405880d50d02 0x1f040328019013e 0x97c14c8073106e 0x55c36c80db04ae))) (q (q (w 0x254015802f01be 0x4e201fc11911a6 0x88c0f884310aea 0x1c7400d84d9048a) (w 0x1c5c18e82dd03a2 0x1c6423f87130d22 0x4ec0e4853680e7 0x12410e802d026a)) (q (w 0x12623f809509b2 0x1240b681a90135 0xd54039801d09b2 0x1a44017809504b6) (w 0x1438c847f0e26 0x12601586d90452 0x102c0f986a111ed 0x6c2fb82cd0f36)))))) (q (q (q (q (q (w 0xb7438e80ed03a2 0x7423984310e2e 0x1a441aa825f0446 0x1438c847f0e26) (w 0x1b6402480190db2 0x20dc06f847f0512 0x83410381190e32 0x49c01f81f90422)) (q (w 0x14015802f012a 0x1e41de804e8033 0x2424057866d09b2 0x37c002847f080e) (w 0x1f433784eb012a 0x55c0ac840700b2 0xbc00c82f507c6 0x246c46c401b8056))) (q (q (w 0x55c00c82f50036 0x26408d80ae8033 0x6437d88170037 0x55c00c86fb080e) (w 0x6e00d84068033 0x1fec41c812306ed 0x6c20381750812 0x1dd4041402b82ae)) (q (w 0x102400d802b02ea 0x101a015c157080e 0x29c0ab802b00f6 0x642015c1570032) (w 0x13a017c0e7000e 0xbc084403f826e 0x6401b8263067a 0x160434b404982ae)))) (q (q (q (w 0x28c09680e900ce 0x3f407b8329013a 0x13e153812101a6 0x12e066804b0021) (w 0x18402a82c30109 0xcbc1d9814300ce 0x13c06980f7004a 0xa9c12e804b0242)) (q (w 0x19435240258522 0x12e153814304ba 0x186144828d0d49 0xcbc02680e50065) (w 0x19405a804e8067 0x12c12e86a50066 0x1240128061054e 0x13a012c1570032))) (q (q (w 0x50c09280b5009a 0x9744b7803380ca 0xca025c97d054e 0x36c12e8837051a) (w 0xac012804b0792 0xf0c02481570032 0x55c0718018804b 0x5540f780048067)) (q (w 0x17c2c7872d0ac6 0x47c26c8433043a 0x71c00f868a8097 0x1574002815500f2) (w 0x233406c804b03d2 0x7e40c811f0016 0x10cc27884c1012d 0x17242e085470c12))))) (q (q (q (q (w 0x206408f88cd083e 0x1e0441b801f10b6 0x4344be839b00c2 0xa44144828d017e) (w 0x254012803304ea 0x209a00fc0490056 0x394082402581ce 0x1c082403381a2)) (q (w 0x3440128033032a 0x150c0a0402584ba 0x107c2e286a911a2 0x304460837f0862) (w 0x2b435283c903f2 0x3c23f8093119a 0x47c01680fb0016 0x165c0bd896f082a))) (q (q (w 0x3c0058011106e 0x49c0128819045e 0x1240ab80190056 0x7c00282070422) (w 0x251c0ae88368023 0x55c0d780f5003f 0x96008802b0032 0x42c10280cf0735)) (q (w 0x38414b40338706 0x44012801f01e6 0x9c438b40498056 0x13624280048097) (w 0x1b6437b811303f6 0xef40fd404f8ce2 0x5744a7866d009a 0x25413a8391009e)))) (q (q (q (w 0x4401581e7040e 0xb2024c0250092 0x19e4002802d877a 0x5744a786610ce6) (w 0x13602482270022 0x1c6436c811300d5 0x254024804d0ce2 0x9413a80110056)) (q (w 0x7c0e182968093 0xac0088049009b 0xd3c025404f804a 0x17e42e87190ce2) (w 0xa3c0ef81e7011e 0x1b640898005009e 0x9401580110ce2 0x14cc3b4404f8092))) (q (q (w 0x13043368431021e 0x99c27081311182 0xe4c047804b08b6 0xa3c0ef81e710ba) (w 0x19e413a802b0032 0x44027804d02ba 0x12e02480250056 0x2ac05e88710381)) (q (w 0x940f3849d093e 0x12e02582110092 0xa5c01b82630065 0x94024804b003e) (w 0xac008801902ae 0x8444b382a6803f 0x6400f825d02ae 0x1c640ae8678804b))))))) (q (q (q (q (q (q (w 0x641a0801e8067 0xdc0168074806f 0x1401580250066 0x5743398661129e) (w 0x1382016c01f0022 0x6412e80e1011a 0x7ec00e805e806f 0x44c01b885d04fe)) (q (w 0x25401686710db2 0x94019847f003e 0x7e002802b0022 0x68c07784f9129d) (w 0x460158011003e 0x6a429b813b007d 0x7d40e781c9034e 0x7e0b6879b03e6))) (q (q (w 0x7c24281310ded 0x18d4000806d01de 0x25434887130db2 0x84c00281f90452) (w 0xa24153819d0332 0x444b4815704ba 0x7a012c0190056 0x18dc313862f0002)) (q (w 0x7e114809502c6 0x181c07280070329 0x34412e8087020a 0xe22016c0050fd2) (w 0xb400f826502c6 0x141098025008a 0xa9c0fc819d0332 0xac00889690512)))) (q (q (q (w 0x7e0ab801904ba 0x39c07480350015 0x3940038012804b 0xac00889690032) (w 0xce1318104805b 0xf201ac2e30765 0x640ab80350066 0x402019c02d0022)) (q (w 0x55c016803304ce 0x2409e402d8032 0x7c012828d03c6 0xac008896902ae) (w 0xa340718019005a 0x640ab802d004a 0x7c015801112d2 0x2c00780128013))) (q (q (w 0x99c01788828017 0x84174400f9182 0xe2009c1090766 0x3c0058013000e) (w 0x7c0ab82671182 0x25a400c8009019a 0x1a2003c02b0022 0x1ec403b4009925a)) (q (w 0x154061813e8017 0x39406684c50762 0x1e402b870a801f 0xd0c36f8007000a) (w 0x22ec39986fd0e5e 0x4613384730262 0xea00cc6cb09b2 0x22ac11a401f8406))))) (q (q (q (q (w 0x1b7c10e801f0416 0x1c2c11984c10d96 0x63c4558128803f 0x64003801e8043) (w 0x44460826709c2 0x1408e83ec8023 0x196436581310dfa 0x436540198022)) (q (w 0x7c00c872e803f 0x1d8c03186cb09b2 0x4c437e88fd0e16 0x140088659000e) (w 0x1d0438240118e2e 0x7e06c80428033 0x3c05983a30241 0x3e0b383b1033e))) (q (q (w 0x5fc3ac85b30789 0x25a012c34502da 0x117c26084490816 0xae27b81cd0472) (w 0x31a010c3c90041 0x14c429883f08ce 0x10d400e80a10442 0xb61678070803b)) (q (w 0x18b436083c70f65 0xbcc0408088805f 0xce0fb830f0cce 0xa4a01ac3670da9) (w 0x5dc1b9403789a6 0x67c02c840707f6 0x6c1cf83ea8073 0x5dc1d884070ff6)))) (q (q (q (w 0x5c400d403b81b2 0xe400dc03b06e6 0xd5426c817f0ac6 0x66c04886d08073) (w 0x1824428854700de 0x53c0bf816d03fe 0xf605286670d86 0x54c1e684a703a5)) (q (w 0x164065802e807f 0xfc368809104ca 0xec41d9837f057e 0xf405286670d86) (w 0x4ba01ec3550d7e 0x101401788a1057e 0x24413280590196 0x1ea4305819b0da2))) (q (q (w 0x3641b9855d0f0a 0x1afc333819f007a 0xbe01c80a50d86 0x158c00dc05d0035) (w 0xe6017835502fe 0x18cc31d81e105ad 0xf619687b30c4a 0x16c13981d10ced)) (q (w 0x1e41f282810492 0xafc1d6837f000a 0x11c1aa83f9007a 0x101419d805d0076) (w 0x101c0bc83fb077a 0x15e42ae8785015e 0xbc00d85610ef2 0x19b201cc0390002)))))) (q (q (q (q (q (w 0x1bd438186fd022e 0xfec02e80470072 0x182c3d48785015e 0xe6017801b0aba) (w 0x1b7c37286630cd1 0x1ea401c86d70daa 0x6c02e83fb0aba 0x6e0178047015e)) (q (w 0xe36580030009 0x6c36186c10d7e 0x1a3200dc02f008e 0x2dc088839905aa) (w 0x23a400682f10056 0xafc1d680c5044a 0x62006c32d0656 0x3413984f506a2))) (q (q (w 0x1f543da8249034e 0x1734028801103a2 0x178c30585790ef2 0x15742b0855b0f0a) (w 0x6c00282ef00f2 0x3610d800106aa 0x28410783ab084d 0x360068043004e)) (q (w 0x4cc22c80171289 0xbb430585cd0176 0xd241a6855d0ab6 0x1eb405483c9081e) (w 0x1be437b87030dfe 0xd5400d800d0dea 0x1fc1ed400d8002 0x1f542bd85630b66)))) (q (q (q (w 0xecc15f800500f2 0x4a00bc01101b2 0x230446d816912f2 0x7f413482670cda) (w 0x1a24381864f0082 0x92c00b86f90dee 0x36400f80df049a 0x8ec00d8001001a)) (q (w 0x8c3704001815e 0x20641038259006a 0x361aa821b11a6 0x4200bc7950009) (w 0x1b54045862f001a 0x8ec37286d70792 0x6600d86d9015e 0x7437083ef0009))) (q (q (w 0x1b5c1e486d50032 0x1b64057823b0dca 0x3431740198036 0x6400f801101fe) (w 0x1b5c36a86e50792 0x2bc11d801b0db2 0x5fc2b18016801b 0x109406b401786aa)) (q (w 0x230408384e112f2 0x25bc012800904ce 0xdfc19287050612 0x234c1d8889d0766) (w 0xd540bf88510436 0x107a004c0d90802 0x1bd437b87030792 0x441d8800906fe))))) (q (q (q (q (w 0x214400b80d9003e 0x8ec006800102fe 0x61aa801b015e 0xa419d802d1169) (w 0xc400140098d8a 0x1afc36186c10012 0x1b0c02180028013 0x2406c86bf0d82)) (q (w 0x82000c01b0002 0xc24329865f023e 0x12c426084e104ce 0x5cc2fd83b106fe) (w 0x12001c0d9044e 0x13640bf8563086e 0xecc1df80048013 0x16cc004870506a2))) (q (q (w 0x99406c822702fe 0x136410e80df0006 0x5a400780128013 0x138c33682750102) (w 0x193c00a81fb04ce 0x1be437b8689063e 0x100400180090dea 0x87400b80d901be)) (q (w 0xe00084d90036 0x322004c1eb0009 0xec444e81070172 0x1934200826711a6) (w 0x1b5400480d901be 0x411384d90006 0xf2418886cc8007 0x261bf86d1042e)))) (q (q (q (w 0x22d4002800b086d 0xecc15f800904ca 0x1b0436182270762 0x10d444a862c8013) (w 0x1b0419d88b5068a 0xcc01b86488017 0xf2c333800500f2 0x2c01481b90786)) (q (w 0x234c0cf800901b2 0x1b0c36083c70d7e 0x6c00080030d8a 0x7b412a40018262) (w 0x157c3c2854104e6 0x149429187950aba 0xe242831f0daa 0x26000813101f1))) (q (q (w 0xc06f88c10c9d 0x121436a86c1043a 0x2421a8131000a 0x7447e40038002) (w 0xc0048131000a 0x70002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2189377 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1189,Z2460,Z3854⟩,⟨(R (R Z350 u79 79) u87 87),Z1519,(R u63 Z2820 63),(R Z3982 u87 87)⟩,⟨Z612,Z1894,Z3192,Z4111⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,Z3553,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1259,(R u98 (R u82 Z2586 82) 98),Z3890⟩,⟨Z403,(R u96 (R u95 Z1638 95) 96),(R (R Z2910 u119 119) u128 128),Z4012⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1949 98),(R u63 Z3237 63),Z4144⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3637,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1334 82),(R u124 Z2693 124),Z3917⟩,⟨(R u65 Z449 65),(R (R Z1770 u43 43) u51 51),Z2965,(R Z4038 u91 91)⟩,⟨Z720,Z2018,Z3333,Z720⟩,⟨(R u82 Z1010 82),Z2302,Z3733,(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R u124 Z1436 124),Z2778,Z3941⟩,⟨(R u15 Z524 15),(R u98 Z1828 98),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R Z4061 u93 93)⟩,⟨(R u15 Z784 15),Z2046,Z3464,(R u15 Z784 15)⟩,⟨(R u82 Z1109 82),Z2375,Z3801,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1223 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3873⟩,⟨Z361,(R u96 Z1538 96),Z2874,Z3993⟩,⟨(R Z616 u108 108),(R u34 Z1906 34),Z3200,(R Z4126 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2094 107),Z3589,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3899⟩,⟨(R u1 Z408 1),(R u34 (R u1 Z1663 1) 34),Z2920,(R (R Z4018 u87 87) u93 93)⟩,⟨Z679,Z1979,(R u63 Z3266 63),Z4148⟩,⟨Z934,(R Z2166 u108 108),Z3651,Z934⟩⟩,⟨⟨(R u65 Z221 65),Z1356,Z2722,(R Z3922 u87 87)⟩,⟨Z471,(R u107 Z1781 107),(R u124 Z2994 124),(R Z4043 u91 91)⟩,⟨(R u15 Z726 15),Z2025,Z3341,(R u15 Z726 15)⟩,⟨Z1025,Z2332,Z3741,Z1025⟩⟩,⟨⟨(R Z298 u66 66),(R u124 Z1440 124),Z2787,(R Z3945 u93 93)⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1841 98),(R u63 Z3126 63),(R Z4083 u109 109)⟩,⟨(R u96 Z815 96),Z2053,Z3489,(R u96 Z815 96)⟩,⟨Z1130,(R Z2379 u109 109),Z3816,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1228 96),(R u115 Z2525 115),Z3879⟩,⟨Z382,(R u96 Z1542 96),Z2883,Z3999⟩,⟨(R u15 Z620 15),(R u98 Z1932 98),Z3222,(R Z4132 u109 109)⟩,⟨(R u82 Z901 82),Z2117,Z3596,(R u82 Z901 82)⟩⟩,⟨⟨Z159,(R u18 Z1306 18),Z2647,Z3906⟩,⟨Z429,(R u34 Z1720 34),Z2935,(R Z4025 u87 87)⟩,⟨Z695,Z1985,Z3317,Z4159⟩,⟨(R u18 Z972 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3684,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1364 u31 31),(R (R Z2747 u119 119) u125 125),(R Z3930 u109 109)⟩,⟨Z497,(R u115 (R u107 Z1792 107) 115),(R u124 Z3003 124),(R Z4049 u91 91)⟩,⟨(R (R u15 Z748 15) u31 31),Z2031,Z3399,(R (R u15 Z748 15) u31 31)⟩,⟨Z1038,Z2343,Z3761,Z1038⟩⟩,⟨⟨(R u15 Z314 15),(R Z1471 u31 31),Z2794,Z3952⟩,⟨Z590,Z1855,(R u63 Z3136 63),Z4097⟩,⟨(R u96 Z819 96),Z2057,Z3496,(R u96 Z819 96)⟩,⟨(R Z1151 u31 31),(R u63 (R u15 Z2392 15) 63),Z3829,(R Z1151 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1239,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z395,(R u96 (R u95 Z1633 95) 96),Z2904,Z4008⟩,⟨(R u15 Z630 15),(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),Z4137⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3620,(R u82 Z907 82)⟩⟩,⟨⟨Z185,(R u82 Z1323 82),(R u124 (R u115 Z2681 115) 124),Z3911⟩,⟨(R u65 Z441 65),(R u98 Z1737 98),(R (R Z2959 u123 123) u125 125),(R Z4030 u87 87)⟩,⟨Z714,(R (R Z2010 u111 111) u119 119),Z3325,Z4166⟩,⟨(R u82 Z998 82),(R (R Z2244 u43 43) u60 60),Z3703,(R u82 Z998 82)⟩⟩,⟨⟨Z244,Z1397,Z2753,Z3935⟩,⟨Z512,(R u34 Z1810 34),(R u63 Z3031 63),(R Z4056 u93 93)⟩,⟨(R u15 Z778 15),Z2042,Z3456,(R u15 Z778 15)⟩,⟨(R u18 Z1087 18),Z2369,Z3773,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1507,Z2805,Z3957⟩,⟨Z597,Z1877,(R u63 Z3140 63),Z4106⟩,⟨(R u96 Z823 96),Z2061,Z3540,(R u96 Z823 96)⟩,⟨Z1182,Z2435,Z3835,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1192,Z2476,Z3861⟩,⟨(R (R Z351 u79 79) u87 87),Z1520,(R u63 Z2821 63),(R Z3983 u91 91)⟩,⟨(R Z613 u108 108),(R (R Z1900 u97 97) u109 109),Z3194,Z4113⟩,⟨(R u18 (R u1 Z840 1) 18),Z2083,Z3574,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1271,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨Z404,(R u96 (R u95 Z1640 95) 96),Z2912,Z4015⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1955,(R u63 Z3238 63),Z4145⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2152 98),Z3639,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1343,Z2700,Z3918⟩,⟨(R u65 Z450 65),(R u107 Z1777 107),(R Z2989 u60 60),(R (R Z4040 u91 91) u109 109)⟩,⟨Z721,Z2019,Z3335,Z721⟩,⟨(R u82 Z1011 82),Z2329,Z3735,(R u82 Z1011 82)⟩⟩,⟨⟨Z281,(R u96 Z1437 96),Z2781,Z3942⟩,⟨(R u15 Z529 15),(R u98 Z1829 98),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R Z4062 u93 93)⟩,⟨(R u15 Z786 15),Z2047,Z3465,(R u15 Z786 15)⟩,⟨(R u82 Z1114 82),(R Z2376 u109 109),Z3803,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,Z2488,Z3874⟩,⟨Z374,(R u96 Z1539 96),Z2879,Z3994⟩,⟨(R Z617 u108 108),(R u34 Z1910 34),Z3201,(R Z4128 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2100,Z3591,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1293 18),(R (R u115 Z2644 115) u123 123),(R Z3900 u87 87)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2922,(R Z4020 u87 87)⟩,⟨Z692,Z1982,(R u63 Z3267 63),Z4151⟩,⟨(R Z941 u51 51),(R u107 Z2211 107),Z3665,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z225 65),Z1357,Z2724,(R Z3923 u91 91)⟩,⟨Z472,(R u115 (R u107 Z1789 107) 115),(R u124 Z2995 124),(R Z4045 u91 91)⟩,⟨(R u15 Z729 15),Z2027,Z3343,(R u15 Z729 15)⟩,⟨Z1027,Z2333,Z3756,Z1027⟩⟩,⟨⟨Z300,Z1455,Z2788,Z3947⟩,⟨Z571,(R Z1850 u108 108),(R u63 Z3127 63),Z4085⟩,⟨Z816,Z2054,Z3491,Z816⟩,⟨Z1141,(R Z2380 u109 109),Z3823,Z1141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1231 u87 87),(R Z2539 u97 97),Z3880⟩,⟨Z384,Z1545,Z2884,Z4000⟩,⟨(R u15 Z621 15),(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z4133⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3602,(R u82 Z902 82)⟩⟩,⟨⟨Z172,(R u82 Z1316 82),(R (R Z2671 u51 51) u60 60),(R Z3908 u109 109)⟩,⟨(R u65 Z434 65),(R u34 (R Z1729 u2 2) 34),Z2938,(R Z4026 u87 87)⟩,⟨Z703,(R (R Z2005 u111 111) u119 119),Z3318,Z4161⟩,⟨(R u18 Z981 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3686,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1366 u31 31),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨Z498,Z1799,(R u124 Z3004 124),(R Z4051 u93 93)⟩,⟨(R (R u15 Z749 15) u31 31),Z2039,Z3405,(R (R u15 Z749 15) u31 31)⟩,⟨Z1039,Z2345,Z3762,Z1039⟩⟩,⟨⟨(R u15 Z315 15),(R Z1473 u31 31),Z2799,Z3953⟩,⟨Z592,Z1866,(R u63 Z3137 63),Z4101⟩,⟨(R u96 Z820 96),Z2058,Z3500,(R u96 Z820 96)⟩,⟨(R Z1153 u31 31),(R u63 Z2396 63),Z3830,(R Z1153 u31 31)⟩⟩⟩,⟨⟨⟨Z113,Z1247,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z398,(R u96 (R u95 Z1634 95) 96),(R (R Z2906 u119 119) u128 128),Z4009⟩,⟨(R u15 Z632 15),(R u98 Z1943 98),(R u63 Z3232 63),Z4138⟩,⟨(R u82 Z909 82),(R u34 Z2131 34),Z3632,(R u82 Z909 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1325 82),(R u124 (R u115 Z2682 115) 124),Z3913⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨Z716,Z2011,Z3327,Z716⟩,⟨(R u82 Z1000 82),Z2297,Z3704,(R u82 Z1000 82)⟩⟩,⟨⟨Z261,Z1402,Z2755,Z3936⟩,⟨(R u15 Z513 15),(R u34 Z1811 34),(R u124 Z3112 124),(R Z4057 u93 93)⟩,⟨(R u15 Z779 15),Z2043,Z3460,(R u15 Z779 15)⟩,⟨(R u18 Z1094 18),Z2370,Z3774,(R u18 Z1094 18)⟩⟩,⟨⟨Z330,Z1508,(R u63 Z2808 63),Z3958⟩,⟨Z599,Z1881,Z3177,Z4107⟩,⟨Z830,Z2062,Z3542,Z830⟩,⟨Z1185,Z2456,Z3837,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1208 u32 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3866⟩,⟨(R (R Z352 u79 79) u87 87),(R Z1522 u32 32),(R u63 Z2826 63),(R Z3984 u91 91)⟩,⟨(R Z614 u108 108),(R (R Z1903 u97 97) u109 109),Z3198,(R Z4124 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2088 u43 43),Z3575,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1282 u91 91) u93 93),(R u115 Z2623 115),Z3896⟩,⟨Z405,(R u96 Z1644 96),Z2914,Z4016⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1958,(R u63 Z3241 63),Z4146⟩,⟨Z917,(R u98 Z2160 98),Z3641,Z917⟩⟩,⟨⟨(R u1 Z207 1),Z1350,Z2710,Z3920⟩,⟨(R u65 Z452 65),(R u115 Z1778 115),(R Z2991 u60 60),(R Z4041 u91 91)⟩,⟨Z723,Z2020,Z3337,Z723⟩,⟨(R u82 Z1012 82),Z2330,Z3738,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u124 (R u96 Z1438 96) 124),Z2782,(R Z3943 u87 87)⟩,⟨(R u107 Z542 107),(R u98 Z1837 98),(R (R u124 (R Z3123 u108 108) 124) u128 128),(R Z4064 u93 93)⟩,⟨Z788,Z2051,Z3467,Z788⟩,⟨(R u82 Z1115 82),(R Z2377 u109 109),Z3806,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1225 96),(R Z2511 u51 51),Z3875⟩,⟨Z377,(R u96 Z1540 96),Z2880,(R Z3997 u109 109)⟩,⟨Z618,(R u34 Z1918 34),Z3220,(R Z4129 u109 109)⟩,⟨(R u18 Z890 18),(R u107 Z2106 107),Z3594,(R u18 Z890 18)⟩⟩,⟨⟨Z146,(R u18 Z1299 18),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3901 u91 91)⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),Z2933,(R Z4022 u87 87)⟩,⟨Z693,Z1983,(R u63 Z3272 63),Z4152⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3680,(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1361,Z2726,(R Z3924 u93 93)⟩,⟨Z486,(R u107 Z1790 107),Z2997,(R Z4046 u91 91)⟩,⟨(R u15 Z735 15),Z2028,Z3375,(R u15 Z735 15)⟩,⟨Z1032,Z2339,Z3758,Z1032⟩⟩,⟨⟨(R u15 Z308 15),(R Z1469 u31 31),Z2789,Z3949⟩,⟨Z587,Z1852,(R u63 Z3128 63),Z4093⟩,⟨(R u96 Z817 96),Z2055,Z3493,(R u96 Z817 96)⟩,⟨Z1142,(R u63 Z2385 63),Z3826,Z1142⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z389,Z1546,Z2897,Z4003⟩,⟨(R u15 Z622 15),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z4134⟩,⟨(R u82 Z903 82),(R u34 Z2122 34),Z3603,(R u82 Z903 82)⟩⟩,⟨⟨Z175,(R u82 Z1319 82),(R u124 (R u115 Z2678 115) 124),Z3909⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z2946,(R Z4027 u87 87)⟩,⟨Z704,(R (R Z2008 u111 111) u119 119),Z3319,Z4162⟩,⟨(R u18 Z983 18),Z2236,Z3688,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u31 31),(R (R Z2750 u119 119) u125 125),Z3932⟩,⟨(R Z509 u66 66),(R u34 Z1801 34),(R u124 Z3007 124),(R Z4053 u93 93)⟩,⟨(R (R u15 Z750 15) u31 31),Z2040,Z3434,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2367,Z3763,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u15 Z317 15),Z1500,Z2802,Z3954⟩,⟨Z593,Z1867,(R u63 Z3138 63),(R Z4104 u109 109)⟩,⟨Z821,Z2059,Z3536,Z821⟩,⟨(R Z1154 u31 31),(R u63 (R u15 Z2398 15) 63),Z3831,(R Z1154 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨Z400,(R u96 (R u95 Z1635 95) 96),(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨(R u15 Z633 15),(R u98 Z1944 98),(R u63 Z3233 63),Z4140⟩,⟨(R u82 Z910 82),(R u34 Z2137 34),Z3633,(R u82 Z910 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),(R u124 Z2690 124),Z3914⟩,⟨(R u65 Z446 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨Z718,Z2013,Z3328,Z718⟩,⟨(R u82 Z1007 82),Z2299,Z3706,(R u82 Z1007 82)⟩⟩,⟨⟨Z262,(R u96 Z1432 96),Z2761,Z3937⟩,⟨(R u15 Z517 15),(R u34 Z1813 34),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R Z4058 u93 93)⟩,⟨(R u15 Z781 15),Z2044,Z3462,(R u15 Z781 15)⟩,⟨(R u82 Z1103 82),Z2371,Z3799,(R u82 Z1103 82)⟩⟩,⟨⟨Z333,Z1509,(R u63 Z2814 63),Z3960⟩,⟨Z605,Z1882,Z3182,Z4109⟩,⟨(R u18 (R u1 Z833 1) 18),Z2063,Z3543,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1186,Z2458,Z3848,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1222 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3868⟩,⟨Z353,(R Z1526 u32 32),Z2859,(R Z3986 u93 93)⟩,⟨(R Z615 u108 108),Z1905,Z3199,(R Z4125 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2093 107),Z3579,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1283 u91 91) u93 93),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3898⟩,⟨Z406,(R (R u96 Z1658 96) u128 128),Z2916,(R (R Z4017 u87 87) u91 91)⟩,⟨Z671,Z1959,(R u63 (R Z3247 u31 31) 63),Z4147⟩,⟨Z922,(R u98 Z2163 98),Z3644,Z922⟩⟩,⟨⟨(R u1 Z212 1),Z1355,Z2721,Z3921⟩,⟨Z460,(R u115 (R u107 Z1780 107) 115),(R u124 Z2992 124),(R Z4042 u91 91)⟩,⟨(R u15 Z725 15),Z2021,Z3339,(R u15 Z725 15)⟩,⟨Z1023,Z2331,Z3739,Z1023⟩⟩,⟨⟨Z288,(R u124 (R u96 Z1439 96) 124),Z2783,(R Z3944 u91 91)⟩,⟨(R u107 Z547 107),(R u98 Z1838 98),(R u63 Z3125 63),Z4079⟩,⟨Z814,Z2052,Z3488,Z814⟩,⟨(R u82 Z1120 82),(R Z2378 u109 109),Z3809,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1226 96),(R Z2512 u51 51),Z3878⟩,⟨Z378,(R u96 Z1541 96),Z2881,(R Z3998 u109 109)⟩,⟨(R u15 Z619 15),(R u34 Z1922 34),Z3221,(R Z4130 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2115 u97 97) u109 109),Z3595,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z158,(R u18 Z1303 18),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3902 u93 93)⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z2934,(R (R Z4024 u87 87) u109 109)⟩,⟨Z694,Z1984,(R (R Z3290 u32 32) u60 60),Z4158⟩,⟨(R u18 Z971 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3682,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1363 u31 31),Z2732,Z3928⟩,⟨Z489,(R u115 Z1791 115),Z2998,(R Z4047 u91 91)⟩,⟨(R (R u15 Z747 15) u31 31),Z2030,Z3395,(R (R u15 Z747 15) u31 31)⟩,⟨Z1037,Z2341,Z3759,Z1037⟩⟩,⟨⟨(R u15 Z309 15),(R Z1470 u31 31),Z2793,(R Z3951 u109 109)⟩,⟨Z588,Z1854,(R u63 Z3135 63),Z4095⟩,⟨Z818,Z2056,Z3495,Z818⟩,⟨Z1148,(R u63 Z2390 63),Z3827,Z1148⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z391,(R Z1551 u93 93),Z2898,Z4004⟩,⟨Z628,(R u98 Z1938 98),(R (R Z3226 u125 125) u128 128),Z4136⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3613,(R u82 Z906 82)⟩⟩,⟨⟨Z184,(R u82 Z1322 82),(R u115 Z2679 115),Z3910⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),Z2947,(R Z4029 u87 87)⟩,⟨Z705,(R (R Z2009 u111 111) u119 119),Z3323,Z4164⟩,⟨(R u82 Z997 82),Z2241,Z3697,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨(R Z510 u66 66),(R u34 Z1802 34),Z3016,(R (R Z4055 u93 93) u109 109)⟩,⟨Z777,Z2041,Z3452,Z777⟩,⟨Z1076,Z2368,Z3765,Z1076⟩⟩,⟨⟨(R u15 Z318 15),Z1506,Z2804,Z3956⟩,⟨Z594,Z1868,(R u63 Z3139 63),Z4105⟩,⟨(R u96 Z822 96),Z2060,Z3538,(R u96 Z822 96)⟩,⟨(R Z1155 u31 31),(R u63 (R u15 Z2402 15) 63),Z3832,(R Z1155 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1251,(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨Z401,(R u96 (R u95 Z1637 95) 96),(R (R Z2909 u119 119) u128 128),Z4011⟩,⟨(R u15 Z634 15),(R u98 Z1948 98),(R u63 Z3234 63),Z4143⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3635,(R u82 Z912 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1332 82),(R u124 Z2691 124),Z3915⟩,⟨(R u65 Z447 65),Z1746,(R (R Z2964 u123 123) u125 125),(R (R Z4034 u91 91) u93 93)⟩,⟨Z719,Z2016,Z3331,Z719⟩,⟨(R u82 Z1009 82),Z2300,Z3729,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z272 u2 2),(R u124 (R u96 Z1433 96) 124),Z2762,Z3939⟩,⟨(R u15 Z518 15),(R u98 Z1826 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4060 u93 93)⟩,⟨(R u15 Z782 15),Z2045,Z3463,(R u15 Z782 15)⟩,⟨(R u82 Z1107 82),Z2374,Z3800,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1510,(R u63 Z2815 63),(R Z3981 u87 87)⟩,⟨Z608,Z1888,Z3190,Z4110⟩,⟨(R u18 (R u1 Z836 1) 18),Z2064,Z3547,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1188,Z2459,Z3849,Z1188⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
