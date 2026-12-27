import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 86871887822876) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528744465) (lf 11806208974138999439392) (lf 1908841)) (node (node (lf 17043571204103) (lf 105564793733166) (lf 17043571204103) (lf 17043571204103)) (lf 58827831894059) (lf 120410416455883) (lf 16712114419)) (node (node (lf 117108257235091) (lf 15369617486) (lf 117108257235091) (lf 117108257235091)) (lf 32439284441139) (lf 133605361361107) (lf 3195173)) (node (lf 87421711769747) (lf 66524816023577) (lf 977398781112287384) (lf 3440993))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 696393) (lf 7181459499)) (node (node (lf 113810124955787) (lf 113261912113206) (lf 113810124955787) (lf 113810124955787)) (lf 12684992653) (lf 14832771277) (lf 136905641238713)) (node (node (lf 118207768879251) (lf 14630559834) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273753084066) (lf 5973385237) (lf 3424567)) (node (lf 8043618172539944263818) (lf 9150449853405433594024) (lf 120410617757850) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 131951999451166) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540153895) (lf 127008023109831) (lf 647215)) (node (node (lf 97317584773263) (lf 12483035194) (lf 97317584773263) (lf 97317584773263)) (lf 11745419407) (lf 113813078204559) (lf 134156258083004)) (node (node (lf 7896026205551489900678) (lf 868453) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685090997) (lf 1540279456911474758) (lf 3547567)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 53332555800657) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (lf 7046766631) (lf 14564270279) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 114912858284177) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 136355548954736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 53332287348809) (lf 3293523)) (node (lf 18144022470681) (lf 12953559197) (lf 2007269) (lf 10939990040)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 88521357631633) (lf 1441187618644951072) (lf 136905372803303)) (node (node (lf 25840603750411) (lf 119858445107246) (lf 25840603750411) (lf 25840603750411)) (lf 102816082649227) (lf 119860593524939) (lf 16443662517)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 120410953375891) (lf 3326245)) (node (lf 120407060603027) (lf 136902151184567) (lf 1558296054712647754) (lf 3162467))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 1876169) (lf 16175177901)) (node (node (lf 113811198828687) (lf 12214640694) (lf 113811198828687) (lf 113811198828687)) (lf 26941189349415) (lf 14832738445) (lf 136905573990584)) (node (node (lf 100615582834823) (lf 131956025983066) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 14564368595) (lf 3359035)) (node (lf 51131384569877) (lf 33539064487979) (lf 53332555816989) (lf 3424633))) (node (node (node (lf 1812062219) (lf 11678277678) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 963883583378350214) (lf 7583965233)) (node (node (lf 6493974569610265067656) (lf 131953878499386) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 114363102445710) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 16241279077) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443220149) (lf 1540278906820018198) (lf 3293509)) (node (lf 8117414157133615890572) (lf 33539064438813) (lf 1585320401323032608) (lf 113259361976336))) (node (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 7046766601) (lf 15638077641) (lf 134706483716307)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 941365585509941392) (lf 3424537)) (node (lf 7969822190145161576584) (lf 828762948696850582) (lf 66526963769429) (lf 3424599)) (node (lf 18144022437905) (lf 1581243) (lf 6913024039) (lf 105563317338136)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 106115557171377) (lf 136904835915945)) (node (node (lf 87420906365067) (lf 126455514972206) (lf 87420906365067) (lf 87420906365067)) (lf 3288703019) (lf 5436448843) (lf 9150688575524852891828)) (node (node (lf 30238650327059) (lf 14362124374) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 1089988771796639890) (lf 3309867)) (node (lf 120407194820755) (lf 106115288703129) (lf 121510733439179) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 113260301500446) (lf 40134926016521) (lf 40134926016521)) (lf 1417385) (lf 125358554317000) (lf 925799)) (node (node (lf 7600842271574581174406) (lf 131953610063926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 3288719375) (lf 5436465223) (lf 16443613373)) (node (node (lf 118209782145171) (lf 1876064) (lf 118209782145171) (lf 118209782145171)) (lf 3825639445) (lf 14832836821) (lf 3522875)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 14832853205) (lf 3219847))) (node (node (node (lf 5033517067) (lf 12885426211) (lf 5033517067) (lf 5033517067)) (lf 127005875298439) (lf 5436416071) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 113262583201856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 62128917192783) (lf 3326211)) (node (node (lf 101715631349911) (lf 15435907174) (lf 101715631349911) (lf 101715631349911)) (lf 11437233557518980268054) (lf 118211661586583) (lf 3342663)) (node (lf 1288047087694561294) (lf 12685107381) (lf 126459139874978) (lf 15369109520))) (node (node (node (lf 112710479093899) (lf 16107044899) (lf 112710479093899) (lf 112710479093899)) (lf 12416589993) (lf 15638012041) (lf 134156727894194)) (node (node (lf 14161436819) (lf 868419) (lf 14161436819) (lf 14161436819)) (lf 106114751733905) (lf 63228026200147) (lf 3490077)) (node (lf 50029859676187) (lf 35737953558569) (lf 136903762043093) (lf 3359067)) (node (lf 53328528793617) (lf 1532087) (lf 128108608413863) (lf 119856968712216)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 864779649745617040) (lf 680003) (lf 8855486620552901755048)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 14027432139) (lf 1693419988130267192)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 5973385299) (lf 3277107)) (node (lf 120409073868939) (lf 136902151184553) (lf 120960977617098) (lf 3506547))) (node (node (node (lf 110511187370119) (lf 10604027934) (lf 110511187370119) (lf 110511187370119)) (lf 1876141) (lf 127007486189767) (lf 876623)) (node (node (lf 44533509398537) (lf 12482797626) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 5302181903) (lf 16376496316)) (node (node (lf 6715326495144419672198) (lf 16241279072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622771) (lf 14832803989) (lf 3408193)) (node (lf 103914386137229) (lf 103916399648923) (lf 14832853149) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 8486322024707295297670) (lf 5436416009) (lf 132506722107568)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 3547567)) (node (node (lf 101715094446217) (lf 16107044970) (lf 101715094446217) (lf 101715094446217)) (lf 1396146124410372118) (lf 118761685827734) (lf 3211601)) (node (lf 10671579279) (lf 106115557138589) (lf 958565) (lf 133050571571216))) (node (node (node (lf 918828891648401546) (lf 16643981347) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637881001) (lf 58829979639883) (lf 66528306159701)) (node (node (lf 46731190542357) (lf 117661569302606) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 102158438020455122562727954) (lf 3440927)) (node (lf 32437673615379) (lf 66524279136281) (lf 136903762043033) (lf 3539291)) (node (lf 35736342732817) (lf 1499295) (lf 1044962122311188646) (lf 10201415704))))) (node (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (lf 53330676293657) (lf 1441187618913452080) (lf 66528037642343)) (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 58827831861259) (lf 113813212455051) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 126457662455886) (lf 99516339658901) (lf 99516339658901)) (lf 63225610018867) (lf 120410819158163) (lf 3227941)) (node (lf 87421711769739) (lf 94300641436780481642561560) (lf 1117012018828214424) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (lf 1368227) (lf 11953940565911115726914) (lf 7181262891)) (node (node (lf 113811198697611) (lf 117659958689846) (lf 113811198697611) (lf 113811198697611)) (lf 15906349229) (lf 15906513101) (lf 136905641107641)) (node (node (lf 87421443301511) (lf 15369715802) (lf 87421443301511) (lf 87421443301511)) (lf 8929043885775664726162) (lf 7852499029) (lf 3506487)) (node (lf 8043618171440365453450) (lf 9150449853405433594008) (lf 1810525) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 133051511095326) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628540203047) (lf 118211393151111) (lf 1974385)) (node (node (lf 97316510998665) (lf 15369453626) (lf 97316510998665) (lf 97316510998665)) (lf 792729753094504590) (lf 114363102478534) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 1876074) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416622741) (lf 12617969311018801217558) (lf 3178821)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 53332555800609) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 786467) (lf 13624369291) (lf 13624369291)) (lf 3825606697) (lf 15638012103) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 133053792796736) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 132505178595473) (lf 3178773)) (node (node (lf 7969714099905612644488) (lf 136355683172466) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388647) (lf 66526963769431) (lf 3342675)) (node (lf 18144022470673) (lf 12685058205) (lf 1892455) (lf 95667712540696)))) (node (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (lf 88521357598865) (lf 12953559225) (lf 132506789404873)) (node (node (lf 43432789794827) (lf 11677728814) (lf 43432789794827) (lf 43432789794827)) (lf 783720904639398026) (lf 113263389532298) (lf 16712114389)) (node (node (lf 30238650343447) (lf 136353267253326) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 3162407)) (node (lf 102814874558603) (lf 101717107875993) (lf 1558296054712647706) (lf 3342691))) (node (node (node (lf 13355901063) (lf 102265185058846) (lf 13355901063) (lf 13355901063)) (lf 10773348927599370633250) (lf 1745101) (lf 132507057627309)) (node (node (lf 6420178585566483398790) (lf 15369420854) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189349391) (lf 15906480269) (lf 136904768684216)) (node (node (lf 118207768879239) (lf 133055537627226) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 14832804051) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 53332555767837) (lf 3449251))) (node (node (node (lf 2885804043) (lf 12214255651) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 1035941177416278150) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 133053390143546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 113813011087502) (lf 3260675)) (node (node (lf 84122774184073) (lf 16242221170) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 119311441748167) (lf 3342661)) (node (lf 1302559) (lf 11658617006051033448476) (lf 1585320401054597152) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 15436374118) (lf 86321394720907) (lf 86321394720907)) (lf 11879653543) (lf 14027399305) (lf 134706483716275)) (node (node (lf 14161207443) (lf 14630469699) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 1080978823225868432) (lf 3490073)) (node (lf 7969822190145161560200) (lf 1515577) (lf 66526963769417) (lf 3490135)) (node (lf 35736342749209) (lf 1581239) (lf 6912794663) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 119857237147676) (lf 1543626759) (lf 1543626759)) (lf 106113677861009) (lf 869298094524989600) (lf 136905372803273)) (node (node (lf 96216999387275) (lf 11677810734) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 6241787981) (lf 2039929)) (node (node (lf 47830836371475) (lf 15369683030) (lf 47830836371475) (lf 47830836371475)) (lf 102816485367955) (lf 1089990970819895442) (lf 3211569)) (node (lf 120407194820747) (lf 136902151184565) (lf 121510733439131) (lf 3359091))) (node (node (node (lf 9740205152083120300038) (lf 117658348077086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482921) (lf 1630279) (lf 925775)) (node (node (lf 7600842271574514024582) (lf 133053121708086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3154468903) (lf 5436465167) (lf 16443482301)) (node (node (lf 118208171532423) (lf 15435874400) (lf 118208171532423) (lf 118208171532423)) (lf 7852204085) (lf 16443449557) (lf 3277117)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (lf 6715398561535624495238) (lf 7047028807) (lf 132506990739664)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 53331750412305) (lf 3350935)) (node (node (lf 101715094462601) (lf 131956831289446) (lf 101715094462601) (lf 101715094462601)) (lf 1396146674501828646) (lf 118761685926086) (lf 3424585)) (node (lf 1288046537603203086) (lf 103916399599773) (lf 133056209641634) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 8560262142083443769480) (lf 134156727763122)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 63228026216531) (lf 3522845)) (node (lf 50029725442067) (lf 35737953558553) (lf 119311441764505) (lf 3391835)) (node (lf 53330676293663) (lf 1532079) (lf 127008828350631) (lf 10201333784)))) (node (node (node (node (lf 9597689991) (lf 10469851164) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 811075) (lf 9150634525732254580904)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 14832738507) (lf 1693419988130136120)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 6241820755) (lf 3309875)) (node (lf 6862900449933387776138) (lf 136902151184537) (lf 990912328639266970) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 15369224222) (lf 92919001391241) (lf 92919001391241)) (lf 1876149) (lf 113812943986823) (lf 876591)) (node (node (lf 79724190736521) (lf 113262180548666) (lf 79724190736521) (lf 79724190736521)) (lf 97318524477583) (lf 114912858300615) (lf 16376365244)) (node (node (lf 7895918115861830975622) (lf 16643981408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058227) (lf 16443416725) (lf 3440961)) (node (lf 121506572181645) (lf 12550824091) (lf 14832803997) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 1384489) (lf 7047028745) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 15369502784) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 132505178595533) (lf 3383707)) (node (node (lf 119307280490633) (lf 16241279082) (lf 119307280490633) (lf 119307280490633)) (lf 12416639155) (lf 118211594469526) (lf 3244369)) (node (lf 10671546511) (lf 12953559221) (lf 1876195) (lf 136349106503696))) (node (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637749897) (lf 50033081278475) (lf 66528306159669)) (node (node (lf 10182981059645284720658) (lf 119860592590926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8855234388183685070992) (lf 120410953392339) (lf 3490079)) (node (lf 32437673615371) (lf 35737953542169) (lf 136903762026649) (lf 3244381)) (node (lf 53328528777233) (lf 1433759) (lf 1044962122311188646) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 1441187618913452064) (lf 66527500509225)) (node (node (lf 43432789811215) (lf 113261375242286) (lf 43432789811215) (lf 43432789811215)) (lf 90068884478223274941366282) (lf 120410282221707) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 13825294414) (lf 117108525703317) (lf 117108525703317)) (lf 63225878454323) (lf 133604958691475) (lf 3260709)) (node (lf 120407194837147) (lf 101717107974297) (lf 1794139) (lf 3514795))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (lf 1400995) (lf 1679561) (lf 1941613)) (node (node (lf 113810124955783) (lf 119858981978166) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 14027432077) (lf 136905574121688)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 8929061900174174208146) (lf 6241820693) (lf 3522871)) (node (lf 8043618172539877081226) (lf 9150449853405433495704) (lf 53332555817045) (lf 3375481))) (node (node (node (lf 1138699) (lf 136350046027806) (lf 1138699) (lf 1138699)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 7584161873)) (node (node (lf 114910844559501) (lf 126456320278586) (lf 114910844559501) (lf 114910844559501)) (lf 1450033) (lf 936862535504150670) (lf 3187075)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 16443187381) (lf 1540279456911474710) (lf 3195205)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 1585320401323098192) (lf 105562780467216))) (node (node (node (lf 13624500363) (lf 1335392) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 13490512009) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 132505178579089) (lf 3277077)) (node (lf 7969822190145161576596) (lf 12282388631) (lf 53332287348761) (lf 3359063)) (node (lf 35736342749213) (lf 12684992669) (lf 7047274535) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 12953559217) (lf 132506789404841)) (node (node (lf 43433863667727) (lf 11677769774) (lf 43433863667727) (lf 43433863667727)) (lf 837764100167843978) (lf 119860459298954) (lf 16712114357)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 133605361344659) (lf 3211559)) (node (lf 120407060603019) (lf 136901614297257) (lf 1558296054712582170) (lf 3211625))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 1876173) (lf 1080994217999302828)) (node (node (lf 7600842263877932630150) (lf 126456051843126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288719403) (lf 1695823) (lf 1121530463204868280)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 16443416787) (lf 3440955)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 53332555702301) (lf 3539321))) (node (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (lf 127005875364007) (lf 1035945575462789254) (lf 132507057856689)) (node (node (lf 7674638256168252850316) (lf 136351925076026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 1712209) (lf 3285391)) (node (node (lf 101715094462613) (lf 16643981413) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424759956) (lf 119311441748119) (lf 3162439)) (node (lf 1288047087694594070) (lf 12953559227) (lf 1859683) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 868387) (lf 95117487743115) (lf 95117487743115)) (lf 12416524455) (lf 15638143177) (lf 134706483585203)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 1728595) (lf 3522841)) (node (lf 1269787) (lf 35737953558581) (lf 66526963769369) (lf 3539287)) (node (lf 53328528793625) (lf 1581231) (lf 128108608643271) (lf 113259898847256)))) (node (node (node (node (lf 4764852231) (lf 10469769244) (lf 4764852231) (lf 4764852231)) (lf 864779649745649816) (lf 581699) (lf 136905372803241)) (node (node (lf 113809185431691) (lf 131953073193006) (lf 113809185431691) (lf 113809185431691)) (lf 3288702989) (lf 5436448781) (lf 66528305946681)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 133603213615283) (lf 1089990970954113170) (lf 3244337)) (node (lf 120409073901723) (lf 136901614280857) (lf 121510733373595) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 1876137) (lf 98531217785703672605851654) (lf 925743)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 3154468879) (lf 5302214727) (lf 15906611389)) (node (node (lf 118209782210711) (lf 868448) (lf 118209782210711) (lf 118209782210711)) (lf 4094074901) (lf 14564368533) (lf 3350935)) (node (lf 103914386186381) (lf 12685107379) (lf 14832853197) (lf 3383707))) (node (node (node (lf 10403029131) (lf 548899) (lf 10403029131) (lf 10403029131)) (lf 8486322024707362447522) (lf 5973352521) (lf 132506990739632)) (node (node (lf 1543675923) (lf 119859653066816) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 53331750363153) (lf 3449251)) (node (node (lf 119307280507017) (lf 133056342933606) (lf 119307280507017) (lf 119307280507017)) (lf 1396146674501828630) (lf 972895731106496662) (lf 3342667)) (node (lf 10805829783) (lf 12685107373) (lf 827491) (lf 9664544784))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 1663051) (lf 133605831098546)) (node (node (lf 1220629) (lf 16241279043) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 63227757748243) (lf 3359007)) (node (lf 32437539397643) (lf 66524816023607) (lf 136903762043081) (lf 3440987)) (node (lf 35736342732825) (lf 1532063) (lf 127558852821190) (lf 15369175064)))) (node (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 598083) (lf 9150666052578913616040)) (node (node (lf 113810124972175) (lf 105565330604086) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 15906480331) (lf 1693419987324829752)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 7852433491) (lf 3359031)) (node (lf 8043492070650799079562) (lf 136901614182553) (lf 120960977617050) (lf 3277173))) (node (node (node (lf 110511187435657) (lf 126454441230366) (lf 110511187435657) (lf 110511187435657)) (lf 1026919682631073954) (lf 127008023060679) (lf 843855)) (node (node (lf 97316511015053) (lf 117660227125306) (lf 97316511015053) (lf 97316511015053)) (lf 11879702671) (lf 114912858300559) (lf 15839494332)) (node (node (lf 7896026205551489900690) (lf 15435874405) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12148170901) (lf 9003002018649834406036) (lf 3506497)) (node (lf 121508719730837) (lf 846779546229620890) (lf 14832738461) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 3288670247) (lf 99135754527527676485877768) (lf 1990771)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (lf 97318524526737) (lf 114912858316945) (lf 3211529)) (node (node (lf 119309428007061) (lf 16643981418) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957911) (lf 1777753) (lf 3162451)) (node (lf 720663361889681550) (lf 106115557073053) (lf 1908965) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 58829979607051) (lf 13724904574675183108148)) (node (node (lf 10182981059645553156114) (lf 13825212494) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8855301943827363070096) (lf 133605092925651) (lf 3522847)) (node (lf 50029859659787) (lf 66524816023605) (lf 136903761928345) (lf 3318163)) (node (lf 53330676293661) (lf 864793395251757214) (lf 127558852591782) (lf 133051108442136))))) (node (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 1441187618913386528) (lf 108807456308923179341512744)) (node (node (lf 43433863553039) (lf 117659421818926) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 120410416439435) (lf 16443662549)) (node (node (lf 954862087519248530) (lf 131955220676686) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284424723) (lf 133605361377491) (lf 3309861)) (node (lf 102814874558611) (lf 136901614297269) (lf 51133398278171) (lf 3539297))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (lf 1466531) (lf 1745097) (lf 16175177933)) (node (node (lf 113811198697607) (lf 12214599734) (lf 113811198697607) (lf 113811198697607)) (lf 1433647) (lf 15906611405) (lf 136905574121656)) (node (node (lf 118208171548823) (lf 14630600794) (lf 118208171548823) (lf 118208171548823)) (lf 8929061901273685835922) (lf 7852433429) (lf 3211577)) (node (lf 51129237069845) (lf 1531963) (lf 53332555817037) (lf 3408249))) (node (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (lf 127005338443943) (lf 127008023044231) (lf 7584161841)) (node (node (lf 114910844690577) (lf 12483117114) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622125) (lf 114363102478478) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 16108003440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058197) (lf 1540279456911376406) (lf 3227973)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 1585320401323098144) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 1876131) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046897705) (lf 14564335817) (lf 1666395090623021106)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 132505178546321) (lf 3375385)) (node (lf 7969822186296669536392) (lf 12282290327) (lf 66526426882073) (lf 3408215)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 6913024071) (lf 102264782405656)))) (node (node (node (node (lf 89070240874630) (lf 113260167282716) (lf 89070240874630) (lf 89070240874630)) (lf 106113677893785) (lf 12953526449) (lf 136904835915977)) (node (node (lf 81605370723237347941498886) (lf 15369355310) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1417261) (lf 1679437) (lf 16443416757)) (node (node (lf 47832447000599) (lf 14362083414) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 981902380739747986) (lf 3244331)) (node (lf 120409073885339) (lf 136901614297241) (lf 1558295504352788506) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482915) (lf 1876181) (lf 925803)) (node (node (lf 7600842271574581174410) (lf 12214681654) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288719399) (lf 5436465227) (lf 16443613405)) (node (node (lf 118208171532435) (lf 827488) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 14295916693) (lf 3506491)) (node (lf 86322065875085) (lf 1414163272303001626) (lf 12839352759550854397980) (lf 3187075))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 127005338427527) (lf 1646665) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 12885450816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688721) (lf 53331750412361) (lf 3293443)) (node (node (lf 119307280507029) (lf 16644874360) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 119311441649815) (lf 3211591)) (node (lf 1288047087694594062) (lf 103916399665309) (lf 106993846205060452603936802) (lf 9664462864))) (node (node (node (lf 95118293049483) (lf 1335402) (lf 95118293049483) (lf 95118293049483)) (lf 15637749927) (lf 14564270217) (lf 134156727894226)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 63227757764691) (lf 3391773)) (node (lf 32437673631771) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3293529)) (node (lf 35736342749201) (lf 1581215) (lf 128108608643239) (lf 117657945423896)))) (node (node (node (node (lf 2617434119) (lf 15369207836) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 614467) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 133052584837166) (lf 87420906365063) (lf 87420906365063)) (lf 12684992683) (lf 100344827939109294114947084) (lf 1693419988130267224)) (node (node (lf 47830836371463) (lf 14362165334) (lf 47830836371463) (lf 47830836371463)) (lf 133602810945683) (lf 1744981) (lf 3162419)) (node (lf 120409073868947) (lf 106115288604825) (lf 120410684874907) (lf 3424627))) (node (node (node (lf 92919001325703) (lf 10603986974) (lf 92919001325703) (lf 92919001325703)) (lf 1482925) (lf 118211393167559) (lf 876647)) (node (node (lf 44533509398543) (lf 105565599039546) (lf 44533509398543) (lf 44533509398543)) (lf 3154436111) (lf 5302214671) (lf 16376496348)) (node (node (lf 118209782145159) (lf 16107044960) (lf 118209782145159) (lf 118209782145159)) (lf 7852236853) (lf 16443482325) (lf 3375425)) (node (lf 121506572230797) (lf 12685107355) (lf 121510733389981) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 8486322021408760414342) (lf 7047094345) (lf 132506990543024)) (node (node (lf 3422724115) (lf 12885688384) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 62128917192721) (lf 3514795)) (node (node (lf 119309428007063) (lf 136354877866086) (lf 119309428007063) (lf 119309428007063)) (lf 1396146674501730326) (lf 118761685926038) (lf 3375437)) (node (lf 10671579287) (lf 12685107357) (lf 860261) (lf 131951059927056))) (node (node (node (lf 112711552966797) (lf 16241680498) (lf 112711552966797) (lf 112711552966797)) (lf 12416524425) (lf 50033081294923) (lf 2007157)) (node (node (lf 15944596496403) (lf 16643981379) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 3408159)) (node (lf 50031738724379) (lf 66524279136297) (lf 119311441666201) (lf 3490139)) (node (lf 53328528777241) (lf 1499311) (lf 127558852821158) (lf 126454038577176)))) (node (node (node (node (lf 11208302727) (lf 133051376877596) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 630857) (lf 7181459531)) (node (node (lf 113811198713999) (lf 12214362166) (lf 113811198713999) (lf 113811198713999)) (lf 15906250925) (lf 13758980237) (lf 136905641238745)) (node (node (lf 100615582834835) (lf 14630518874) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 7852466261) (lf 3408183)) (node (lf 8043618172539944263826) (lf 7084382990303170461848) (lf 120960977551514) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 10604068894) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 118210990497927) (lf 843823)) (node (node (lf 114908697059469) (lf 119859250413626) (lf 114908697059469) (lf 114908697059469)) (lf 11745452175) (lf 114912858267791) (lf 134156258083004)) (node (node (lf 7896026202252887867526) (lf 15436914790) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443154611) (lf 1761367) (lf 3522881)) (node (lf 6936696433977169445004) (lf 1548349) (lf 995415378645057692) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 14630469667) (lf 13624270987) (lf 13624270987)) (lf 3825541159) (lf 14027399367) (lf 64329148424243)) (node (node (lf 5570256915) (lf 12885770304) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 132505178595529) (lf 3211535)) (node (node (lf 119309428007049) (lf 133057014022256) (lf 119309428007049) (lf 119309428007049)) (lf 12416639143) (lf 53332287348821) (lf 3277139)) (node (lf 1318945) (lf 12953559213) (lf 1941733) (lf 86871619387416))) (node (node (node (lf 17043571204107) (lf 102266258800686) (lf 17043571204107) (lf 17043571204107)) (lf 58827831877675) (lf 99740291179273090748661770) (lf 13724918087123332661300)) (node (node (lf 86321931657363) (lf 13825253454) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 118211795902611) (lf 3178789)) (node (lf 50031738740763) (lf 66524816023593) (lf 1117012018962530504) (lf 3375457)) (node (lf 35736342700049) (lf 1581121) (lf 127008761233574) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22024b2c5070aa5 0x1f12167c2cf05b2 0xb3e16787bf059a 0x131a4b3c4670861) (w 0x117c2634969899a 0x18d4448496b8996 0x18fc44a496d92a6 0x1bd24b6c96d0c62)) (q (w 0x25be39b86f58f6a 0x1ed439b4971839a 0x24dc2b687fa92e7 0x5fc0e6497592c2) (w 0x27c26e84c692ef 0x1cfe36c873e92f3 0x1b5c39e497b8812 0x1ea24bec6fb0812))) (q (q (w 0x260639d897f8f56 0x23024c1c4090d32 0x15dc218498582fe 0x26263d58780930f) (w 0x262e2e587a98f52 0x7cc2e5498d8d36 0x264637a877e931f 0x1dfa4c9c7b50f49)) (q (w 0x1ed439449958f6a 0x1c1a4cbc77f0e53 0x266611587490efa 0x8142e5499b8846) (w 0x264e4c9871c933b 0x13224cfc26f0c39 0x12644b349a18046 0x10c24d2c4c91347)))) (q (q (q (w 0x10c24d3c4dd09c2 0x1b6437e49a98906 0x26ae16684088dfb 0x26b649485a91039) (w 0x7cc4d7c11912ed 0x26ce1e2881c9363 0x15624dac4330991 0x18dc4a949b78256)) (q (w 0x5fc0e749b98c5e 0x132a4dec1f31377 0x7bc3e749a5934a 0x11043e949bf83e6) (w 0xc7400749c18f96 0x1ebc38b49c3844e 0xc36115830d0dfe 0x186a38bc37506a5))) (q (q (w 0x15624e2c4630be2 0x7424e3c45f08ce 0xc7a4e4c1ed0216 0xa6435c49cb8672) (w 0x1ca439b4297852e 0x273e1f081c4939b 0x17da4d1c5291345 0x1a0433949d1849a)) (q (w 0x101c4b781d093a7 0xfbc1f6882693ab 0x27661c5816093af 0x1cf43c1c7850f05) (w 0x1c824eec5c913b7 0x1c861ab86d58daa 0x1dc24efc9910b91 0x278e3bf89e18f6a))))) (q (q (q (q (w 0x1cba4f2c3e10391 0x1ecc39549e78dae 0x1dda4f4c6f70e57 0x218400749e793ce) (w 0x214e429800e90c3 0x3a432c865001d 0x1104261484f909e 0x16d4240859e93d7)) (q (w 0x261e2b9898693db 0x1ae24f7c9db080d 0x8ec2ef85e107ce 0x240cf49f18472) (w 0x219c007419f8342 0x1ed438e41a18862 0x27ce4c0869a90cf 0xeba4fac8670e6d))) (q (q (w 0x1b5c39149f785fe 0x27ee37d835713f3 0x27f62ef85e10d6d 0x1be44ffc7ab0ed1) (w 0x1d92501c5471403 0x28163d287658f6a 0x50a503c6d50df1 0x21340074a0981ce)) (q (w 0x228c1ba891c909b 0x16d42184a0b91a6 0x228c2b188b4941b 0x1d943bf4a0f914e) (w 0x284e1cd816a9423 0x24ea36bc6d70df5 0x1bee45388d706ea 0x8ac39387b10e01)))) (q (q (q (w 0xc3c36687188e4f 0x217411e46cd8e0a 0x1d0c211485d9226 0x177c2f086b8942b) (w 0x18d431f8606942f 0x8ac36987089433 0x108c19889988da7 0x1c2634086a88663)) (q (w 0x26662ed85e10ce1 0x194a50dc0a110a5 0x286c4684a1d8c4e 0x287e34086709437) (w 0x1d9c510c7b30ee5 0x289634086a49447 0x289e48c86091229 0x17f2514c6270cad))) (q (q (w 0x28b61238a2b8c1a 0xd1c29c81bd020d 0x130c02f80aa837b 0x121c2cc4a2f8992) (w 0x2104317883e9463 0x20f431e88309467 0x20c431c883e946b 0x23141e28818946f)) (q (w 0x220432088d09473 0x28f64be81d09477 0x3a424c849001d 0xcf4083485990b2) (w 0x20540b8891e947f 0x176c2f0866e9483 0x16f41f281c69487 0x15cc27f8556948b)))))) (q (q (q (q (q (w 0x9ac1378658948f 0x1954234861a9493 0x18c44ac4a4b8cae 0x5bc40c4a4d8c6e) (w 0x1a9a527c8c5107a 0x1962528c5dd0bc2 0x13aa529c46708da 0x132426584670932)) (q (w 0x256431d889494ab 0x18d4317889294af 0x226252dca5714b3 0x24d252ec8870ac6) (w 0x29864458a5f8c76 0x298e26f860b08e5 0x2996213842b09d5 0xe8a533c4450991))) (q (q (w 0x10221d1c3a50466 0x1eac3cb43a58596 0x322534c72d0f2f 0x1e4a535c05700ba) (w 0x13ec2aa47b58f6a 0x8c411b83a094db 0x29c613882f894df 0x1c7a12ac26d04a9)) (q (w 0x11ca539c7950f66 0x1cdc2024a7584f2 0x29e63d786c294ef 0x29ee11580010dfe) (w 0x1a6a53ec6010d31 0x15b434d4a7f8cf2 0x1e563d987949503 0x198a541c2c50cad)))) (q (q (q (w 0x41a36dc6db0f26 0x11bc02047938a6a 0x25741ba88de950b 0x1b143618000950f) (w 0x1b1622f844c8d87 0x2192544c02b0991 0x264c34e4a8b8322 0x1b142634a8d86ae)) (q (w 0xdd43ff46c58996 0x27342024a8f86e6 0x2a4e4e683b09523 0x2a5646682811131) (w 0x2a5e43e83751101 0x1cc254cc4df0861 0xde454046d98db2 0x2a061ba84088e63))) (q (q (w 0x1aea54dc6770d6d 0x2a7e33b8a9d877e 0x2832550c3751059 0x2a8e2cc8a0d8b62) (w 0xd52552c5330d21 0x4842aa4aa793ea 0xcfc35d4555930e 0x168c33b86ba9553)) (q (w 0x2ab60cb859c9557 0x2abe35e83490d6d 0x1442558c309075d 0xbc40644ab38a5a) (w 0x2ade26f84c8956b 0x194a55cc64f0c59 0x8fc2fc4abb8c16 0x2afe1628658957b))))) (q (q (q (q (w 0x1d72560c5370d79 0x1a6a3aec7430f5e 0x2a44244ac38cee 0x1a2c35d4ac5814a) (w 0x225416587d6958f 0x239244ac2a7059a 0x10e42644ac986f2 0x2b3628385a09597)) (q (w 0x156a567c4410995 0x10c2568c029005a 0x271c2ab8ad38a62 0x2a42634ad58942) (w 0x2b6621b84c295af 0x286e46880a51435 0x186a4d1c9a30ab1 0x2b6e329865704ea))) (q (q (w 0x156a56ec5330861 0x14c42ce4adf8886 0x11842184ae18862 0x2b96295843095c7) (w 0x3a573c5670d35 0x29e43a147e18fc2 0x29ea3a1c4230002 0x1ada53cc301060e)) (q (w 0x14a42cc4ae98a66 0x17462ed85d095d7 0x171a224c4610891 0x135c2e54aed93de) (w 0x2bc603184ca95df 0x26da579c5070aad 0x14dc33749b7930e 0x1a9413c86a895eb)))) (q (q (q (w 0x156c230855695ef 0x1b36366822a95f3 0x73457dc9910b8d 0x168424d859c95fb) (w 0x2c0608681cc95ff 0x1d0a581c7b30ded 0x17f223bc47708f6 0x122a23dc46908be)) (q (w 0x122e2ce859900c6 0x2c161aa8a0703a1 0x1a5a4f9c9f30809 0x1962583c6010cee) (w 0x28442e54b098c12 0x1dca586c5471617 0x16344bb87739606 0x180432c4b0382fe))) (q (q (w 0x2c4634e8b0f858a 0x172a589c3810812 0x2c5e0e78b159322 0x280a58cc16f0399) (w 0x2c6e580810d0aca 0x344066801b0085 0x10e220855a8037 0x2c76031805b098d)) (q (w 0x162c58fc9e30b8d 0x9de13b80409643 0x11fc36887350ea9 0xbfc3394b238002) (w 0x27e64fc876a964b 0xd52593c10502c1 0x2ca60e68a07940e 0x1da63b489890b8d))))))) (q (q (q (q (q (q (w 0x7324c4cb150399 0x2c5608c8a039406 0x2cae125860d0bed 0x2012267c4cf0b95) (w 0xf5c4024b2d83ce 0x168c35d85a9165f 0x1d2e3a584229663 0x1c72599c03502c1)) (q (w 0x192c352471d932a 0x1dae3c2876a932b 0x155a392c7410e49 0x130a59ac5530056) (w 0x132a59bc4c7004e 0x112c2a94b398046 0x275c4404b3b966a 0x1efc04e8826967b))) (q (q (w 0x130c59b844c967f 0x17244c881ce9683 0x2d161f588809687 0x162c5a3c9e30b91) (w 0x209c440817f03e6 0xfc41fc83eb10fe 0x2d2e08c81cc9693 0x19f43a4877d0f3d)) (q (w 0x9b43554b4d8846 0x17da5a7c6110bee 0x108a5a8c6110496 0x11142ff47478e8e) (w 0x17d44cf85fe96a7 0x2d5630486a4933f 0x19ba5abc0250991 0x1a0435b4b598d02)))) (q (q (q (w 0x7c41028b3c96b7 0x2d7e10287be96bb 0x19ca5b0cb5d0f7d 0x1602188c6850622) (w 0x5fc2c64b63871e 0x156c096858296cb 0x1d242114b678aa6 0x2da63d486968e93)) (q (w 0x2cfa5b5ca970809 0x21fa59fc1f3040a 0x2cbe0bf8171165e 0x22023aec75d0845) (w 0x1e143bb4b6d880e 0x2dbe1fa88268eef 0xd523b8c9730ee1 0x80c59e49738232))) (q (q (w 0x2dac4404b7183da 0x2dce082853c96d7 0xeba5bac5b10d6d 0x7cc0bf85c7132e) (w 0x2dde4c08404932f 0x21f25bcc5a30d6d 0x180432a4b7b8232 0x102434e82c516fb)) (q (w 0x2dfe4408a97040a 0x194a5c0c4410aa5 0x2140e74b838c12 0x28fe0718a3e970b) (w 0xc922e8c2290ba1 0x88c1294325844e 0x966111825884a7 0x174a348c5e10d21))))) (q (q (q (q (w 0x89c19145d38452 0xa36112828c8647 0x95a112c2250515 0x89c19342578446) (w 0xc9e2ee89c48517 0xc7a190c2270641 0x177c316431f844e 0x18662ee86188c5b)) (q (w 0x186a30ec5dd0c39 0x89c4e5461b8bba 0x272e0508ac4938b 0x2a9212ac22304a9) (w 0x8741424aa58bc2 0x181e2eb8606850b 0x11fa33ec5d90cf9 0x176433f447f882e))) (q (q (w 0xc3e10f830e8cff 0x13e2185c21f0615 0x106427b44f98832 0x86e10d824489ef) (w 0x173a122c4150869 0x175c50c44358442 0x28660908a468b9f 0x298a522c0771489)) (q (w 0x177c55c4a478872 0x2aae1df8aaa94c7 0x2c8a186c21f0619 0x105c23b4ab9882e) (w 0x1b3e367800088ef 0x2368c6d10001 0x1b2400046c78d8e 0x636580008d93)))) (q (q (q (w 0x8aa365c6ff0455 0x1c0c11546ff8e02 0x1c0e382822a8e03 0x108a115c7070455) (w 0x1d4c22e44238e8a 0x125e3ab849688bb 0x1ba2377c7b30ddd 0x1eac22e46e98f56)) (q (w 0x1bae3c286ea88bb 0x1bb2378c7850de1 0x1d0437946ed8e82 0x1c163d787888de7) (w 0x1c2a383c7af0e99 0x1ec4363470b8f5e 0x1bfe3d886fe8d8f 0x1b22211c7b10845))) (q (q (w 0x1e8c38046c98f46 0x1d063d187468e03 0x1c0a000c7910001 0x1df43b047038f22) (w 0x1d1e3be876e8e8b 0x1d22367c77d0d9d 0x1cd436847498efa 0x88e111800e8da3)) (q (w 0x3a117c22f001d 0x89c00742298452 0x8b6116800e844f 0x3a39ac825001d) (w 0x21dc007474d90d6 0x1d5e439800e8ea7 0x3a3b0c803001d 0x21bc007476f90f6)))))) (q (q (q (q (q (w 0x3e3de800e8efb 0x8f2003c0070479 0x3411e400b8016 0x175420d8434801b) (w 0x10d62ed85d2847b 0x298a193c26f064d 0x7b458d45d38946 0x1e2621984c28f0b)) (q (w 0x27123c8c72b075d 0x1c113435d86ba 0xf1420247a38016 0x1ebe1fc88268f57) (w 0x1ec634d8a050a89 0x1bda3d9c4811681 0x5c45a547918f22 0x200e3138ada8f7b))) (q (q (w 0x19d2412c52b15e9 0x163a435c6710a5a 0x73c413486f9446 0x21de02f848c90e7) (w 0x18b243dc4c90986 0x1b42531c6bb0546 0x2b160e881170226 0x2e0257ac68316a9)) (q (w 0x11144244b1b89fa 0x2e1e075850e9647 0x1a725c4c0f10a1d 0x18044c0c4091302) (w 0x2e2e32b8653058a 0x2c00680071091 0xbfc2768672971b 0x180411f85fc971f)))) (q (q (q (w 0x2c1e58386529723 0x2dee4eb83eb16f5 0x1af4306829b05f1 0x2e4e31386530cae) (w 0x13223d8c10f0f61 0x2e5602f8003089a 0x10125cbcb41091a 0x14b435d4b9992de)) (q (w 0x2e761848b289737 0x1aea5cfc1cd104d 0x43c2a24ba187ae 0x2e9601282229747) (w 0x1a6a3d8c3790f61 0x1cfc3d28405153e 0x181a5d3c76d0eca 0x21225d4c6ff0f1a))) (q (q (w 0x1f44da4bab80be 0x21225d6c547136b 0x16642ce80e700c6 0x2ebe27d8557166a) (w 0x165c58e8b371091 0x2ec61f081c2966f 0x2ece0c981911091 0x9125dac4f3110d)) (q (w 0x298c35b4bb78ea2 0x16725dcc68b14c7 0x1a2c35b4bbb82da 0x2efe2768556977b) (w 0x156a5e0c3490d21 0x18043294bc3804e 0x16243ba897f0d2e 0x1adc5e086bc978b))))) (q (q (q (q (w 0x13945af84069783 0x2d7e32a8653058a 0x224a5e3c4cd0ca5 0x12645e24bc98c72) (w 0x1e0c4ce4bc588ea 0x2d7c272873d0f7e 0x223c5c6499d8ca6 0x194c266899c96bf)) (q (w 0xf944408b5f0c1a 0x1af434483bf07c2 0x20142d1862716f2 0x7f4576499d8b52) (w 0x2d7c1ed888116f3 0x201430682c50536 0x16f41df86530cae 0x189c35b86b90942))) (q (q (w 0x13de3ae84f6971b 0x1c5c300823f0bed 0x220443f83090d3a 0x275c1fa887d152e) (w 0x181a3aec82707f2 0xc2443e426784ce 0x22025e5c3f910fe 0x16f42184bcd880a)) (q (w 0x2f4635e8bcf8b76 0x7cc402888107c2 0x20125e9c88f03ce 0x223c0b88b2f17a2) (w 0x2f4623a8588965f 0x2dce34384fd16e5 0x171a574c53115d1 0xbbc5af4bd596e2)))) (q (q (q (w 0x2f665748bc097af 0x144a5edc2030809 0x2f762ac855301d6 0x182c2fa4bdf887a) (w 0x2f7a5f1c43d17c3 0x13b42c54bdf884e 0x2f9e096825297cb 0x2fa6231845f0ca5)) (q (w 0x2fae32b84690ca9 0x19625f6c1270ab1 0x189c2184bef85ee 0x1a74199867c97e3) (w 0x2fce27e866e8667 0x2fca5fac24b0bf9 0xccc34b4bf38d0e 0x2fde1f084128667))) (q (q (w 0x2cf25fcc6890ce1 0x1a6a59ec1e703fa 0x1e34133c69704ce 0x1dec2d74bfb8846) (w 0xf6400545af8e82 0x2ff624f80ca8ef7 0x2a5a5ebc60d17ad 0x1abc32947af8f5e)) (q (w 0x300621e855297ff 0x182c57c83670bf9 0x10f45064c03887a 0x17fc23185f6980b) (w 0x30261db86bc980f 0x15625bcc3c516f1 0x277c0e64c0b888e 0x1c9417f8354981b)))))))) (q (q (q (q (q (q (q (w 0x21f41bc8354981f 0x4ac09088489823 0x305607f80f29827 0x305e2cf80ef0a21) (w 0x220441381e5080d 0x27da60cc3eb07f2 0x306e2ce867302da 0x151a60ec5f51121)) (q (w 0x4245df4c1f821a 0x16cc2184bbf8b16 0x1c3c14245b38b6e 0xf141d7470f8e02) (w 0x308e01682529843 0x17dc2fa83f91492 0x189c35b4c258c12 0x2f2e1fa8bca984f))) (q (q (w 0x308e2fb8c230be9 0x17dc5a786ab06be 0x30ae30984309853 0x30b62ba85710861) (w 0x302a617c60f0be9 0x15ec2184c0b826e 0x12844b34c318afa 0x305c2cc49678a62)) (q (w 0x30ce1cd86aa982f 0x1a9a61ac1890b39 0x1aea61bc68d070e 0x30ee3468c3987a2) (w 0x732386c70d0435 0xf9435e4bbf977e 0x30fe01d8168987b 0x31061f183e516bd)))) (q (q (q (w 0x2e7a621cb2f104d 0x1aea5cfc109026a 0x168c2d488051882 0x311e62086c0988b) (w 0x308a624c4cd0cb1 0x143433a4c4b969e 0x313e5068b5a989b 0x1aea628c2ef0cb5)) (q (w 0x42c0e64c538546 0x129c24e859898ab 0x315c2da8b5a98af 0x10c262cc507185a) (w 0xe3c3544c5b8942 0x317e03980c898bb 0x1ae25b7c1f316dd 0x189c5ad4c618c52))) (q (q (w 0x14045068c638862 0x19bc5c4867098cb 0x162423a87889713 0x1e263b289e10a82) (w 0x18dc52d86091121 0x7644394c679126 0x150427685a102da 0x1e1c3bf86fd0eca)) (q (w 0x17d2634c07d0b8e 0x259c35b4c6b8882 0x287650e8a5a98db 0x319c50e84db14b5) (w 0x2f24442888f185a 0x1f8c3138c30943b 0x171c52d8b710ca6 0x157444787890efe))))) (q (q (q (q (w 0x18dc60e4c6f98ce 0x10cc4498435183b 0x17143bf87650a82 0x13cc6338c6f099a) (w 0x2f244428a1d110e 0x28762ae88971116 0x21ce03e89cb10e5 0x171c3c386fd134a)) (q (w 0x5b45b885090a96 0x12044f687e30b32 0x30b42bc85710b6a 0x15745e48885111e) (w 0x31c62408c1698df 0x15f42bd8a0d0862 0x10cc60f882698e7 0x18dc44885f5184a))) (q (q (w 0x224c21a8c6714b6 0x171c3bf8765110e 0x307260fc55d16e2 0x10d425d862d0c96) (w 0x1aec2cc82a31126 0x10ac299852915d2 0x307c23389670b02 0x22246378c730fc6)) (q (w 0x2f24442888f143a 0x107c1224a1d9116 0x3643688ab90ea2 0x16242c58019009e) (w 0x266a027c5450a82 0x1bfc389441f84ba 0x26842ac471385b6 0x31ac44847518886)))) (q (q (q (w 0x224c21a8c670c6e 0x30765e488851343 0x10c260fc0950995 0x2f2c4134c258a5a) (w 0x26c04a884898df 0x2f562b28bd498e7 0x159410187690a81 0xe3c1c487e31102)) (q (w 0x22442fa8c4b0866 0x10d463386370d56 0x307444384f31126 0x307650e88971116) (w 0x2f2444289a1110d 0x2e8e2b28ba29343 0x312a63ac35f04a5 0x31ca625c6ab071e))) (q (q (w 0x131c60b85990a06 0x2ee65dc843098ef 0x2ee4638c42b18e1 0x30a43078609141a) (w 0x268429f8c29886a 0x28745e48885111e 0x1a924d0cc1d1112 0x2ef42184a1d8d5e)) (q (w 0x18dc4494bbd941a 0x26864d08c1d9122 0x27ac3a88bab0991 0x7444134bab8882) (w 0x31ee0b6887298f3 0x91263ec5b30b3d 0x31fe2a285410032 0x11045d580eb0ab1)))))) (q (q (q (q (q (w 0x5fc0e94bab9702 0x2dec1f486fd10fe 0x150444088270eda 0x10cc03e8b3f013a) (w 0x31e2640c4c3098e 0x31e603e810903b6 0x2f72027c4f3009d 0x131a641c427086e)) (q (w 0x16cc5964c8580ba 0x1efc4408c7713ae 0x10e46348b5d167e 0x223c26184c70866) (w 0x2cb64438bc9110a 0x15b42ac8c130fc5 0x191c2044c138aba 0x3bc59b4c698d3a))) (q (q (w 0x13b454d8bc4966f 0x10ac24e849b16ce 0x944cf848d04a6 0x13242ae846d00be) (w 0x22644478bab13d6 0x11042ff826f1342 0x2f24442843518d6 0x2cbc5df4bc59112)) (q (w 0x25fc3ae8ae916ba 0x1e0437e872513c2 0x222c2e287870efe 0x133444488971132) (w 0x10c427187bf0c96 0x2684220899f09b6 0x10d46358bc508d2 0x1d764478bc9110a)))) (q (q (q (w 0x15643f1800317cd 0x2cbe2ae856d1826 0x94c27d81310085 0x121c01284311092) (w 0x27ac264846d0902 0x9bc220888f1756 0x13ec5748b80977f 0x267c32584db0862)) (q (w 0x2cbc3ae8bbf08d2 0x110463585ff04de 0x268444c888b111e 0x1d765e48885086a) (w 0x123433c848f0845 0x180402f874f0d2e 0x642fa84c9048a 0x15042a2843308a2))) (q (q (w 0x11d42c4877513fe 0x13cc3c487a50bc6 0x2f146408b60978b 0x1e243bf85c70b8a) (w 0x2f244428883111a 0x31ba3c4c88909e6 0x94c1a7830b02fe 0x9bc012867b0e36)) (q (w 0x132c33086670d9e 0x11f406c85ff0bea 0x10cc00c84750c3e 0x15042a285890b16) (w 0x1dfc3b289e10f6a 0x13cc3c484cd0b8a 0x224c42388831112 0x2cb406ccbc9110a))))) (q (q (q (q (w 0xc2e44b8435110e 0x9459f8b4504a5 0x17fc2fa84c904de 0x198608080f28c3f) (w 0x2c4c0e787e302da 0x1bf44bf8881104e 0xd8c1f583f90e7e 0x1e1c3c0850306ce)) (q (w 0x171c218884904a6 0x9bc305807d004a 0x17fc2fa84c90c3e 0x187e5e48885111e) (w 0xc1414a804714f5 0xebc0d6840504c6 0x45c44083c516f2 0x1b640e681cf16f6))) (q (q (w 0x1e1c39f86fd0de6 0x21fc41381e70b8e 0x6240cb8191100a 0x140c506859d02da) (w 0x10e4424843101a6 0x121c52d861f088a 0x2234447830b0902 0x2f2444288471106)) (q (w 0x225c21a888701b2 0x1a5c5068a9a8617 0x187e44786010c96 0x1662379c88f1419) (w 0x150427686f30976 0x137c30f85f50866 0x1e043b2897f14b6 0xc2c26685c50efe)))) (q (q (q (w 0x1d744438a5d01b2 0x10d44d088991116 0x3665e48885112e 0x2242185c7a90b8d) (w 0x36460e46f38c6e 0xf7c1ed8b5e81b3 0x1d7621385be8e37 0xb4e16982d70da5)) (q (w 0x7423c4c65f06a9 0x188433347a98232 0xc324d0c4ed1123 0x94129430d8656) (w 0xfa45b788809627 0x2d1624d8ad2965b 0x1c5c5b7cb910d39 0xbfc18c887d152e))) (q (q (w 0x16e461a43199102 0x143441381e7100a 0x16725c8cc73013a 0x19ba5e2c67301da) (w 0x12743294be78d06 0x31be26d860913d6 0x2b6254cc4db1531 0x142c2ab4ad989be)) (q (w 0x1034576888098ef 0x195c35c82c5077e 0x1f8c26d862716e2 0x15744478579185a) (w 0x1ecc2e88b88881b 0x2bb6212842b171a 0x22044bdc97b0f0d 0xdac2078b7117aa))))))) (q (q (q (q (q (q (w 0x15f435382c50fc6 0x1962207c61314a6 0x2e363538b8984e2 0xcec2e88b5f0c12) (w 0x1aec339866f0c52 0x10c4298852915d2 0x10342ae888f15da 0x102c5e64bd58d02)) (q (w 0xefc39f86a706d6 0x1aec3c38b5d0c96 0x259c2e287bf16b6 0x103c5ea84cd09c6) (w 0x223c2ae840d110e 0x10365e488850d02 0x10343408c670d49 0x296c06c888b1132))) (q (q (w 0x27ac43b84c8881b 0x2dbc1ab440f8882 0x209c09a887d06f2 0x1104021810912ee) (w 0x1094215857e826b 0x1b1c12e870c90ef 0x11408d87170812 0xfc44e1887d152e)) (q (w 0x220417f88471106 0x22045f78b60808b 0x118423684c9167e 0xc661f483188e1b) (w 0x2dbe1fc8997104d 0x2e045d584fd1531 0x10dc43d4bcd911e 0xcec18f4bd5884a)))) (q (q (q (w 0x13b42d9859c98cf 0x15140b68889100a 0x2d2c43f89af1632 0x21f41f489d716f6) (w 0x19ca640c88f07d6 0xfc418c8a971586 0x2dec5d681d08633 0x189c62149d793ae)) (q (w 0x10c444489cb10e6 0x156c27e85070a16 0x171c3c386fd18f2 0x1324261805f1826) (w 0x2b0e5e48885111e 0x189c2e88bf30861 0x2b0c5d6c44115b6 0x1a4c5e48885111e))) (q (q (w 0xd9460887e29587 0x2e0402189870212 0x1c9433985d105fe 0x1e1c34384fd17e6) (w 0x133426d85c90862 0x2f24442888f1586 0x189c5838aec86cb 0x1a4c52e8bc9110a)) (q (w 0x5b407688729587 0x1404506859d0ce6 0x10c434384c910f6 0x16ec35d4b07911e) (w 0x2de41df88051823 0x114162887f080e 0x17b42f184450cb2 0x36c33786730ba2))))) (q (q (q (q (w 0x10cc2a0854709da 0x2b0c2188687160e 0x221444789d71102 0x1bf439f88871792) (w 0x1dfc3b287870e4a 0x29742e3878112fe 0x2dba561c69306ca 0x1ae45bf8889077e)) (q (w 0x2c1e440868716ea 0x8fc1b1871710f9 0x21fc583864b0bfa 0x1efc339831905fe) (w 0x1a1c5e4888509c6 0x2d2454b43199102 0x1aec44483bf080a 0xc64276852b0a02))) (q (q (w 0x1cfc4438c811102 0x1d943c387250dfa 0x171c3c0897f0efe 0x1334349836514ba) (w 0x2b0c26d84310d0e 0xc664478bc9110a 0x222420289970f5d 0x1cfc35d8599077e)) (q (w 0xd8e44085c70f0e 0x222440281771841 0x21fc1b18a0d0b76 0x36c33982ff008a) (w 0x11142a0854709da 0xc6444084330976 0x1a1c60e85e31902 0x1d9456184db0862)))) (q (q (q (w 0x1cfc37e87250db2 0x29742e387870efe 0x1a4c4478365110e 0x156a022cbc9110a) (w 0x1324639850b0242 0x36e271888f175a 0x21ec413862717a5 0x138c2648b91013a)) (q (w 0x2b6c3448bd68633 0x189c57686530cae 0xd8e52e84e3111e 0x2d7c402833b1821) (w 0x196431482f5167a 0x19cc33785ed0ca6 0x28845e843658d0e 0x31cc4448767098e))) (q (q (w 0x13b428285010a82 0x19bc1b285d08a0b 0xd8c21886870a0a 0x221c52e83190866) (w 0x1f8c3df84e301b6 0x223c0228b7116ba 0x1165e488850d26 0x31e457c850710f5)) (q (w 0x304c2e387870dfa 0x10dc26484c300be 0x221402284df084a 0xc5c33940db9792) (w 0x945af88490d12 0x194c2fe86291492 0x17c37983198c16 0x221426f84c90986)))))) (q (q (q (q (q (w 0x2eda1b1c8931792 0x21fc0bd8ac50c6e 0x209c08c887d07e2 0x15144e588730032) (w 0xd8c276850d0a82 0x132403e889310f6 0x113c21288471106 0x1e1c37e877f0eca)) (q (w 0x297402284df0b8e 0x221406d88870d26 0x10e460e40199792 0x2f2444280450032) (w 0xf45238c1c8033 0x1c345ae87e30f7e 0x11426f801916e2 0x2f244428a5b081a))) (q (q (w 0x2b9200cc0d91116 0xf345b540458936 0x278402740d9877e 0x13e2e3877f0eca) (w 0x31aa06dc7490f3d 0x183459743638c12 0x22642208c6b0bfe 0x115c5fd436586c6)) (q (w 0x1e942e583cd8d2e 0x140c2ce440d8efe 0x10c40e7884902da 0x17fc305807d004a) (w 0x141644785f50992 0x30d2386c25116a5 0x11142fe47af8a1a 0x2d5c2fe499784a2)))) (q (q (q (w 0x10c422284df0c16 0x121c24085011092 0x272e447859f0b3a 0x10c561c5290a25) (w 0x132402f88490046 0x2b1622089eb1756 0x11042ac80eb1701 0x2bb613585fc95cb)) (q (w 0x71c12980e516cd 0x2b1424f80250856 0x9bc4f584c9081e 0x110421a85f50bfe) (w 0x14b42998b80960f 0x192c21886c1165f 0x9bc6208b0709b6 0x17fc2fa836317c6))) (q (q (w 0x168c4478a5b086a 0x6444485a9100a 0x2f2444284411116 0x39c0214363910e) (w 0x12642464b0781de 0x21cc26580631693 0x13342e587870dfa 0xd8c0b68b07158a)) (q (w 0x2214443888b0882 0x1aa21b1cc1d1792 0x9bc014825306c2 0x2f742ac852d133e) (w 0x2f7c2ff85f506ca 0x157444784411702 0xd8c44984350de6 0x222c5e48885110e))))) (q (q (q (q (w 0x17d4236899e86c3 0xd965b485ca86c7 0x1c1e50a870718fd 0x21ce1df83e116d9) (w 0xa7c5af8c3704a5 0x133432c865304d6 0x15044ff87810b96 0x17d42fb8433088a)) (q (w 0x189c5e04ac58c12 0x183455f4b578856 0x19dc35d8c4510e6 0x1db43b2873f081a) (w 0x2d5c43d84330a82 0x20142d18883111a 0x2b1444c86430b52 0x169c2d285e314b6))) (q (q (w 0x222427984350032 0x22144458361112e 0x192c6234b679792 0x2a5c2ff85f50496) (w 0x1a7434b867716f6 0x1504383843308a6 0x1e043b2897f0a8a 0x223426685cb0efe)) (q (w 0x2b1444c85e31106 0x18a45af424b910a 0x311421886bd0d1e 0x223c306860b1882) (w 0x114e2d488050b46 0x2f2452d824b16cd 0x20142d285a70b46 0x13cc44580190b52)))) (q (q (q (w 0x10d4444889706c2 0x1aaa125c8930de6 0x296a5b3c611073a 0x307421a8c4b0c12) (w 0x157452e85650fc6 0x222c1b0853f0496 0x5b45cf82528497 0xd862ce804315a2)) (q (w 0x12044f68c7b0995 0xd8427d85090862 0x132a1b0c441111e 0x27b44248b6980b6) (w 0x156421880290902 0x172c2ae8baf15ca 0x11a41b086f50efe 0x17fc5df826f099a))) (q (q (w 0x223c220843518d6 0x92c00c85a31116 0x30ba1b0cbc9110a 0x292463a4b6b8872) (w 0x17dc35384450976 0x10c4304868b0bea 0xec25b6cb6b1772 0x197c1d74b6f878a)) (q (w 0xf142d6872b081a 0x21fc40286f70dea 0xfc40c481cf1102 0x94c424882707d6) (w 0x223403e802503b2 0x13bc2f1888b1106 0x28c444b8361110e 0x2db444c859d02da))))))))) (q (q (q (q (q (q (q (q (w 0x168c27685990902 0x296c321888f0032 0x17d42ff826f0496 0x76621a8bc9110a) (w 0x1324266898b0c3d 0x222c2fa860b03b2 0x16642408b6d1132 0x642d1843509da)) (q (w 0x22141258a5b111e 0xa0c53d41d99792 0xec4131832b0522 0xf142038405075e) (w 0x275c0e68881022e 0x1cfc37e86d90eca 0x220c44687870efe 0xa465e48885108e))) (q (q (w 0xebc1b5865f13e5 0x22041fe83c506d2 0x1bd4394876513ae 0x1c6c1fe498b90fe) (w 0x19dc1b586bb06d2 0x262c3d2840d0d3a 0x220c4468601064e 0xd8444384ef0bc6)) (q (w 0x2db444c816d112e 0x190c44784350902 0x2ecc2cc84bb14b6 0x16b407680e7032e) (w 0x11144248189100a 0x13b42ce8a3103b2 0x92c5e488850b46 0xf3238dc0191116)))) (q (q (q (w 0x1ca44bf83af0cbe 0xf1460c87370e76 0x308c16283eb1102 0x220c446871b0cb2) (w 0x2db444c84ef0bc6 0x190c44784350902 0xa442e585ad14b6 0x624402819710fe)) (q (w 0x2ecc4138a311092 0x16640ec84bb088a 0x168c276859d02da 0x225c44984f50032) (w 0x22141258361110e 0x17da148c88b1792 0x12ec148860d1492 0x166421a8a5b03b2))) (q (q (w 0x92c5e4888509da 0x1c1a0ecc0190b46 0x15042e584510926 0x10c44ff877f0a2e) (w 0x141430586f90dea 0x94c1fc882714b6 0x17fc2fa826f004a 0x222c441888d111e)) (q (w 0x221c2f180190b46 0x13240ec843506c2 0x22142618481090e 0x94a148c24b1792) (w 0x22441d643cd84d6 0xefc06c887f0612 0x4241b440d990fa 0x2d7c402833b1632))))) (q (q (q (q (w 0x1964193860d1882 0x101c20282c506d6 0xfac413887f1102 0xefc06c83f907e2) (w 0x19dc54d86bb0c52 0x2d5c2188517081a 0x18bc2498ac51132 0x1e543c085cb14b6)) (q (w 0x1d9439f86fd0db2 0x15043b6876713fe 0x223c14884330872 0x168c4458883111a) (w 0x2f2444285e30032 0x224c21a8361110e 0x17d206cc1d9112e 0x2b1426f88990c3e))) (q (q (w 0x25fc2a08a5b0866 0x172c3bf87810eca 0x92c44580d9099a 0xd844438bc9110a) (w 0x297206cc1d9086a 0xd8406c855d1852 0x2214125888b111e 0x128c21840d99792)) (q (w 0x36606c8c1c83b3 0x92e308838d0d4d 0x25fc598813510fd 0x1a1c27e86fd0e4a) (w 0x1f8c44c87870f02 0x261c61685cb0862 0x103c5e684cd09be 0x26745e48885111e)))) (q (q (q (w 0x222406c801914b6 0x27dc33941359116 0x1d942a084ed0b0e 0x21cc43f87370e52) (w 0x1a1c35d8b31077e 0x10cc21c82c50862 0x2214447887b0cb2 0x16a440285a31792)) (q (w 0x36452d899d08a6 0x221c44580191112 0x1fc3614291826a 0x25dc4dd81170226) (w 0x2a5c36583f9104e 0xdac353889906fa 0x3204440840505a2 0x1bf44238883111a))) (q (q (w 0xefc439825b10fe 0x1d9435d8c451662 0x1e1c3bf86870e7e 0x137c2e587bf0862) (w 0x221c14884cd09c6 0x296c4ce8453026a 0x168c5e48885111e 0x22242d4880501b2)) (q (w 0x2b6a09ac88b0032 0xa46218862716b6 0xc9e2e88bf317aa 0xa445ca842b0919) (w 0x1bca148c3271682 0x311209ac893026a 0x296a1b0c68115ee 0x15741b08a5d179a)))))) (q (q (q (q (q (w 0x4d400c80d91112 0xda65e488851116 0x2dcc4b68a99064d 0x29742b683690fc6) (w 0x221444783611132 0x201406c85a31792 0x222c00c88890b52 0x166209ac1350aba)) (q (w 0xc9e24089ed166e 0x2d7c22282511455 0x3b419d8849063e 0x28c42ce8673076e) (w 0x272c26f8b3684a3 0x944280850d0862 0x1adc35d86290c4e 0x19a418c4251911e))) (q (q (w 0x130c26485f5090e 0xc9c21884390c16 0x1a1c54c8687111e 0x168c4478a5b04a2) (w 0x2f2444281350032 0x132206ccc1d01b2 0x140c61a41358876 0x121c59142518862)) (q (w 0x151218cc4c70992 0x2ed42c7436189e6 0x131c26484750882 0x10364c38bec86d3) (w 0x3102277c18103b9 0x13d606680cb04e6 0x141658e806b038a 0x1af230fc4f30a81)))) (q (q (q (w 0x10c424e849f09ea 0x10dc22188491432 0x10cc282861f110e 0x13d644784c70992) (w 0x5fc413811d03b9 0x11141b4884902da 0x1d9c5108c1d0992 0x170c0ef84f50a0a)) (q (w 0x138c44b8b710fc6 0x201452d8b2d10fe 0x642d188890b52 0x222c06c8bc9110a) (w 0xe44552816286d3 0x104c05d80e70736 0xbdc35d81c90386 0x31cc44080ff07c2))) (q (q (w 0x2f244428369167e 0x16a440281df0b46 0x2dc43f180191112 0x2ee4458a5b01b2) (w 0x223c212899d0521 0x12321b4c8890b46 0xa4227ac4c70a0a 0x22045f7846308a6)) (q (w 0xda443d84f5167e 0x2d743df84e30176 0x22242d4880514b6 0x168c5e48885111e) (w 0x6406c85c303be 0x94418c40bb9116 0x946264888f0872 0x22040c480ff1761))))) (q (q (q (q (w 0x1bca148cb3f18e6 0x2f24442889304a2 0x1f8c0ef829084a3 0x94459e880516e2) (w 0x221452d84e3064e 0x2ec59e88051792 0x222c00c85a301b2 0x6606c888b16c2)) (q (w 0xec205dc3d9037d 0x118443d40d993ce 0x1a343544251884a 0xc664b386a48523) (w 0x1aea193c10b1609 0x129c32943698d12 0x9d430e44538862 0x127c03c44f588da))) (q (q (w 0x170e0bb858a8a0b 0x1bce01480eb0445 0x2282383c4430ab1 0xcc238dc8af0c72) (w 0x98c14a84950a42 0x2132198c1ad0356 0x7f445347bf8302 0x211e1c088b4900b)) (q (w 0x283c2b681270fc9 0x13742464849916a 0x14a44d248738996 0x21fe56f84430ab2) (w 0x1b423dfc1830f7d 0x1b2a444c17902f6 0x2de2445c2c70592 0xdec202488d8b52)))) (q (q (q (w 0x1394514437b8782 0xb1c164822a911f 0x34005884c858f 0x18e445742c99156) (w 0x22b415c85fc9123 0x294c31d863710fa 0x2266230846d115e 0x132431a82c110f9)) (q (w 0x18c445685fd1142 0x118423688991162 0xf32448c89108ce 0x17fa1e6c0250576) (w 0x18ec43e84c90582 0x18dc45686391142 0x21ea44cc435115e 0x14c42998529178a))) (q (q (w 0xaf432b498b8856 0x262c218849d133b 0x17c053884d1132 0x224445584c30992) (w 0x18bc458863b10fa 0x226645786391142 0xb224c5c5a91641 0x14a433749cb800e)) (q (w 0xfec41449d78a66 0x28ae1fd887c93ef 0x17d41d78b250869 0x2ba435d864b077e) (w 0x259c1f9889b02fe 0x18dc456863b10fa 0x136c21885290a66 0x1e1c36c88ab1122))))))) (q (q (q (q (q (q (w 0x138c3e081f10b96 0x18bc45888a70aba 0x133445786391142 0x85c0b04a5d9132) (w 0x21f452e89f6952f 0x28aa4fbc8af0c76 0x226a515c8af0c76 0xb0c1f9827d0766)) (q (w 0x213412785fd0ca2 0x12f40b680ed05fe 0x12f62cc859d0ce6 0x10d42fa864b15d1) (w 0x1b6431d887d097a 0x20a40f885cb0f0e 0x157427187c11456 0x27dc45284cd114e))) (q (q (w 0x136c21885330a52 0x22b444886391142 0x22bc31788b10c6e 0x12f6455889912ce) (w 0x121c44cc0a30995 0x22844fb88a5097a 0x22bc31d863910fa 0x10c42948a30897b)) (q (w 0x131c4b3889109b6 0x22ba4fbc8ab0146 0x27dc515c8b10c5e 0x2976294850e93ef) (w 0x19cc54dcc670d75 0x1e044ff861f1166 0xfcc414889d131e 0x110445183fb07da)))) (q (q (q (w 0x2425e84330aba 0x229c4b384cd114a 0x136c21885290a66 0x22ba562c8ab1122) (w 0x2c964568b238c6e 0x28c2638a2b158a 0xfcc54d49f793ee 0x21ba54dc4350ce6)) (q (w 0x22cc0bf861f09e6 0xfcc4eb88291136 0x12f4219855d07f6 0x14c423a80091536) (w 0x224421885290a66 0x22b422088a31156 0x120c45288af0c6e 0x21be25e89f7090e))) (q (q (w 0x21f44fbc63b115d 0x263a437c86f1537 0x19341614ac59422 0xd040b04b2d8be2) (w 0xba416482170082 0x2cb432c82e305ce 0x2ba435d8629051a 0x282441487850fca)) (q (w 0x16740b681910312 0x22c431d887d0866 0x213422088a30c5e 0x22bc31b88ad088a) (w 0x12ec26088a710de 0x14a42998535097a 0x22ac44884810862 0x12042188529155a))))) (q (q (q (q (w 0x111442688911156 0x12f44578637115a 0x3bc2cc478590de 0x111442687850b3e) (w 0x12f44578637115a 0x22444558a0d10de 0x129c5c1857e8f0b 0x22ac29889670862)) (q (w 0x110431788b11122 0x12f44578637115a 0x22b422088769413 0x2ab625e88af0c6e) (w 0xb24596c3e30d75 0x2cc62d488070c52 0x1d9430f89d71165 0x17b459885c70efe))) (q (q (w 0x101c16286590c1a 0x18bc45884330aba 0x22b422088a3088a 0x229425e88af0c6e) (w 0x2cc62998a090f0a 0xbfc18e83af1135 0x171c45985870ce6 0x1d943c1861f0a82)) (q (w 0x161e39b873d0e52 0x161c2038b311505 0x22c4219855d114e 0x213422088a30c5e) (w 0x22bc31b88ad088a 0x1e14452886f097a 0x224421885290a66 0x282435d45879156)))) (q (q (q (w 0x22ac44884310a66 0x22742c383bf1507 0x22bc31d887d07da 0x161c0f988a68b0f) (w 0x2b5c41483ed113a 0x21f44378aad091a 0x161e3c288af0c76 0xfcc2f9828d0585)) (q (w 0x1adc327862913ae 0xfbc41445f38a66 0x7c456bc89d155b 0x1dfc2e58b31840a) (w 0x17cc459861f0eca 0x138c21888a70f82 0x22ac26684bf09b6 0x21bc21988910aba))) (q (q (w 0x18bc458863b10fa 0x18dc45684411146 0x1e1445284bd115e 0xd0454145f39412) (w 0x2e0c313868d0d4e 0x12f422282e30592 0x22b4304865905be 0x21f42f985870c6e)) (q (w 0x22bc31788b10c76 0x12f612385f68593 0x1322164c2c90e35 0x168c2e345878152) (w 0x1e162948b868be7 0x21be2e389e30b11 0x22462c78a230a81 0x272a06dc0db0665)))))) (q (q (q (q (q (w 0x7b445343339156 0x3840e449cb9052 0x11c400d40e1838a 0x1af2504c0d104f6) (w 0x95a541c29b053e 0x2544264b3784de 0x270c6264b3d8136 0x1a143384b3f909a)) (q (w 0xa6c32b4315862a 0x70c15080789683 0x5c40e742a18382 0x2d8621c843096bb) (w 0x1e7c33e4b6d93da 0x2dc60fd88008f3f 0x2dee221809b0989 0x166a5bfca0d0b39))) (q (q (w 0x130c265896700b6 0x95c161459b890e 0x95e1f382310536 0x2e1e2a986f30ab1) (w 0x17fc300823f1519 0xb7c5254a8d8bea 0x12642744b918462 0x2e7e5498406972b)) (q (w 0x89a5d5c13310c9 0x14ac62d4bad81d2 0xc7a5d7c5a10b3e 0x2ec633a866f067e) (w 0x13225a4cb490991 0x118422549a39346 0x19d25d9c55b0aae 0xcfc33a4bb58a0e)))) (q (q (q (w 0x19d25dbc5070cde 0x2ede2838bb7063e 0x94a570caff15c1 0x2efe2fa85ff04de) (w 0x2f161e281f9080d 0x110c56f85290ab1 0x2a2e0c98a8a95bf 0x2b825e6c0a514cd)) (q (w 0x17f2570c55715f2 0x4bc3f04bd188da 0x11042ff4bd38fde 0x131c22f8bae97ab) (w 0x10f42184bd78996 0x2fee2208bbe97db 0x1aec35c84a70b7d 0x304e18486649823))) (q (q (w 0xd4a60cca51129d 0x31ac49f4c1d8612 0x10a610c5db0bba 0x268e2208acf1346) (w 0x30a6294854b1349 0x175620d85d514f5 0x156253dc4410bf9 0xd4a617c46d08c6)) (q (w 0xeb261ac73710ce 0xcec55442a98552 0x9401385fe9553 0x310e2dc859e9883) (w 0x2409f4c45830a 0x14ac2884c478006 0x2ade21d8ab69897 0x3136218850116fd))))) (q (q (q (q (w 0x109c2d88b9b16fd 0x31d630485f69737 0x6aa63cc4610899 0x194a07bc17301ee) (w 0x2343dd41738c26 0x20c3e44087810e 0x1512043c0871062 0x1d4068408d8232)) (q (w 0x20b40f887c498f7 0x5bc4074c8191ae 0x2072643c8bb1062 0x3226464884102de) (w 0x3202645c10b1479 0x32360ef80d1137e 0x1d4a647c1191609 0x32464a5800b000e))) (q (q (w 0x230c0058007109d 0x168c35e484f801a 0x164c29585129927 0x1c0058734992b) (w 0x325e41d800d1076 0x1c005800d10a5 0x158c46b4c9991b6 0xc2e185869a9937)) (q (w 0x1a4264ec52b0a1d 0xe40b14ac19582 0x314e62986b6993f 0x241a650c6291721) (w 0x1f72651c4d309ae 0x1fc2652c8210ada 0x2022653c92d0ada 0x1ae2654c8c10b52)))) (q (q (q (w 0x1da41b04cab8d02 0x33c252807a8ed3 0x1e4c0b04cad8192 0x129c316479382d2) (w 0x4e2657c6b90d76 0x1cd2658c557166a 0x316a659c0990126 0x9c432a4c5b8a6e)) (q (w 0x25404d8734996b 0x32e626885c8996f 0x32ee17782f5192d 0x84c65ec03d02c5) (w 0x18a41358c96997f 0x2a62660c6530cb2 0x316c35e4b2f965e 0x182432a4c5b8d72))) (q (q (w 0x2d063148b409987 0x20c416f8641104d 0x209e3148beb09be 0xd92662c6411061) (w 0x2cbc4198cc78ac6 0x1adc4228a4b0cee 0x136c26685b1177a 0x180441b883b1532)) (q (w 0x188c41f4b2f8caa 0x1b644f083b10b1a 0x5dc2e487870efe 0x20dc59788350b52) (w 0x8c43dd81f9146e 0x200414d83bf099a 0xf54415882d07ca 0x18a44138c5b07be)))))))) (q (q (q (q (q (q (q (w 0x18c0cd48279076 0x209c2718a36965f 0x1a341e886b8904f 0x20f431b883e9993) (w 0x16fc2988b551997 0x19643098a0d179e 0x30ec253868d1076 0x192c18c4ccd9992)) (q (w 0x25ec2e343199076 0xe4c3ef882d0406 0x1a9c2ae8c3106d6 0x168c346883b0d4a) (w 0xb143268837199f 0x33242538319199a 0x32d218cc68d1876 0x185457b86ab0d5e))) (q (q (w 0x2e2630a8b88996b 0x1a9a666c83b12ce 0x32d44b38ccd17fe 0x172a5ffc6151076) (w 0x101439e87831892 0xefc41687df0406 0xdac1cc839d04e2 0x157430a86a70d76)) (q (w 0x8fc2fb883c9893 0x1d941ab85470bd6 0x124c4cd45eb90ce 0x171c1498525066a) (w 0x101420481470b96 0x17ac39b86e70efe 0x113c1b9810f0406 0x30c421888330fbe)))) (q (q (q (w 0x20ec3138435185a 0x157441c882f1046 0x2f1c2e543359052 0x1952292c73d0f06) (w 0x7f42928407058a 0x1af41df83d71002 0x96c1f8855d066a 0x312434586810c2a)) (q (w 0xfa4416433597fe 0x28d219ac837066a 0x10d432c85f71532 0x1a04345826d04e2) (w 0x185419a8af70d56 0xc6641d8319192e 0xcd62fb86371079 0x1aac41f843504da))) (q (q (w 0x149657b86810c2a 0x13da2f5c68d0d49 0x125407c84550aca 0x6ac2e485c70612) (w 0xebc2e180f7035a 0x1ca44f086ef0f06 0x101439b87390e7a 0x20d440083c502ee)) (q (w 0x1aec2d18a0d179e 0x1f7c41488370406 0xe4c1ca8387105a 0x20bc41d836b0682) (w 0x1aa4309868d1072 0x149464b868d0bd6 0x332a07bc3191056 0xb1466740f98c12))))) (q (q (q (q (w 0x259c31388370cb2 0x20ec4b386531076 0xc645ff8c968633 0xcd218cc0f901ee) (w 0x2e3434084351982 0x27bc2e54335907e 0x316c1df8837040a 0x119c266855d1076)) (q (w 0xbcc32787bb105a 0x125619a82c51976 0x1cfc202836b0d4d 0x149610185cb0f0e) (w 0x149441683990d4d 0x20dc34586bb077e 0x189c61884310fbe 0x157441d84950caa))) (q (q (w 0x325c19a8467099a 0x3de18c80f901ee 0x1a9a19ac68d0d6d 0x3dc34686bb0682) (w 0x163207bc0f90632 0x11e42c640f98c46 0x125627384308633 0x2102292c6110bed)) (q (w 0x159c3d845eb8c6a 0x209e41386568f63 0x131a1b3c3670ab1 0xf94360499b813e) (w 0x11a430e49ef979e 0x158c2b387f2946b 0x1ffc2b2893a971b 0x15b43f74b8d971a)))) (q (q (q (w 0x3c41924bc7921e 0x2472192c33f0cda 0x2cea5e3cb8d178e 0x1e25ffc55308c6) (w 0x1af402a8c498956 0x325a65ac1c30392 0x25aa65dc2f305da 0x3152660c425091a)) (q (w 0x11940204c5583c2 0x1eec1028836999b 0x1a2459649bf937e 0x333e31a88b0965b) (w 0x102668c4a30d79 0x40c0b54cd3803a 0x335e1f68a9a99ab 0x2b72347c68f0861))) (q (q (w 0x259c62d86bb0946 0xe5466a4add88ce 0x48c4264cd99862 0x11c40b54cdb823a) (w 0x174a66ec61b08da 0x15343c245d3853e 0x32560778c948f0b 0x335a282c0590a09)) (q (w 0x27c6394cd787d6 0x2f2e1fd8bca98e7 0x32da4dfc9bf1901 0x49466d4c81813a) (w 0x2dd63438b74824b 0x1e8a5e4c6411791 0x137c0b947a3801a 0x328611c8ca082e7)))))) (q (q (q (q (q (w 0x9425b9c57316e5 0x8842ea425188ce 0x13de20c84f68443 0x2e6a2eac1cb1919) (w 0x8e44f74b9b885e 0x323611d8cd893df 0x2c23d9c4250f65 0x502057c0af0006)) (q (w 0x2dca058c13d000a 0x8e45c8413d8b76 0x1b24370808e8283 0x18c2ca848c8d93) (w 0x1b86461884e8b2b 0x66a427c0231785 0x2cda0cdc003000a 0xa32016c02d0be2))) (q (q (w 0x17c603282998532 0x230e2ee85df0ca9 0x1a9a225c44b0ab1 0x11d44484b378d02) (w 0x202a5b9c4c70866 0x301c30e4b9183ee 0x29455b461d8bee 0x301e1a486a69787)) (q (w 0x1c005800d0edd 0x18a44134cb7929e 0x33662968556904f 0x31820cec0e70339) (w 0x8a266dc6291582 0x176c003800b001a 0x3386006822299bf 0x19ba399c7030e65)))) (q (q (q (w 0x141c59a4ce38a0e 0x2b0656086b899cb 0x155c2ad846115a5 0x1a2c29886a899cf) (w 0x33ae184835499d3 0xe361c3838d19bd 0x2f4e29f813317a5 0x3400580070ef9)) (q (w 0x1c42c4ced9286 0x33be480800d0016 0x33c635386b10ca9 0x33ce3558add0cb1) (w 0x33d611a82f30c2a 0x33ce3498c1919e5 0x10c43138c5b0cad 0x33a42184cf78d16))) (q (q (w 0x33dc35c86bb0c4e 0x1a4c60c8cf30c26 0x1ae432686a69833 0x18fc31d895099d3) (w 0x33de0b7881299e7 0x306267cc1cf1376 0x18246114ce999d2 0xbb431d8b5e99f7)) (q (w 0xfb4674868d19da 0x306660c82ed19ea 0x18ec5afc3ed16bd 0x30641ed83df19da) (w 0xa040b7881a99d3 0x1bdc39583ad075e 0x18546784cf599f2 0x306667482f31832))))) (q (q (q (q (w 0x247a356cc310d59 0x33da674c8fd08f2 0x18a45af4cf182fe 0x18ec60c83990726) (w 0xe641c9862919da 0x18fc3a64cf79832 0x33fe31f893e99fb 0xe641c98cfd000e)) (q (w 0x33fc0054d019832 0x30641c983991a02 0x1774208865499ff 0xe6467b8cff001a) (w 0x178435c8c190726 0xe4c67b8cff001a 0xa9c67d8c190732 0xe4c1cc8cdf0712))) (q (q (w 0xe641c98b5f1832 0x1a8463043899832 0xf7c1768c190caa 0x1fba1c4ccf70712) (w 0x21821ccc1190216 0x10463b088650b52 0x2c006800710c9 0x5dc0bf880096bf)) (q (w 0x33de0b888089833 0xe643f2810d1145 0x7a40f687ce8733 0x3406005800e99ff) (w 0x1d325afc93116bd 0x24fc005800d000e 0x32460068c909a07 0x2b82682c4e30cb1)))) (q (q (q (w 0x11b44b24d078a0e 0x119c4b24d0988c6 0x121c5ff4d0b88be 0x19cc2f680e9044e) (w 0x14dc4128ce512ca 0x2b346848431168a 0x141c2ce8aff1a0e 0x343e08c83569a1b)) (q (w 0x1012688c16f18a9 0x4e2689c37303d6 0x240018395070e 0x345e31789369a2b) (w 0x13cc6094d19926a 0x17842ee86a49827 0x225416788e09a37 0x190431d8904859f))) (q (q (w 0x36606c858c912b 0x2e7268ec6e90f01 0x246268fc8a30732 0x18a4690c9170c5e) (w 0x349604181ce9a47 0x1cfc5ed4d2782fe 0x133e2b584ce9a53 0x86a5a9c24f16a5)) (q (w 0xdbc3694d2b802e 0x26c533436f86ee 0x1b2c385821a86ef 0x1bca696c0170437) (w 0x121c2634d2f890e 0x5ec3614d31812a 0x34d630486a69a67 0x243a292c2470a49))))))) (q (q (q (q (q (q (w 0x21ac2874d3783e6 0xe4c3544d398cea 0x18cc48c4d3b8d0a 0x34fe08a86c29a7b) (w 0x8fc6a0c27d0585 0x7441a883ad00fa 0x1cdc37a88670e52 0x351631789169a87)) (q (w 0x21726a3c2e31a41 0x24626a4c3e307ca 0x291c47c4d4b8c2a 0x2fac5e74d4d8c72) (w 0x34846a7c6290d7a 0x19dc53e4d519226 0x1adc32a891d1416 0x2f943394a7d96b6))) (q (q (w 0x10240bf873713c2 0x168c2dc836b121a 0x1a2408186bb069a 0x352416282df10ba) (w 0xa740df4be59a8e 0x146424884f69aa7 0x355654c865889ef 0x2d41748d3d011d)) (q (w 0x2fac506408f854e 0x287c30485d0816b 0x34f61b58a0b166e 0x24726abcd471a91) (w 0x1aec33b86810e62 0x25dc48685b91aae 0x1cdc39d86f512fe 0xb141b9890f0812)))) (q (q (q (w 0x34444b78bda9aaf 0x2f6e1e28373121e 0x234c45e8be51a41 0xfc6a64be59066) (w 0x245c31685d114a6 0x1adc338849d0862 0x12f448a4d4d9226 0x1a6448c86010c06)) (q (w 0x1ac4334891d14fa 0x14046a686770d02 0x5fc486859f0b3a 0x18dc48b460382da) (w 0x35361238a7d922a 0x73c1d8807d1a81 0x24326a0c7290dea 0x35040bf86030b72))) (q (q (w 0x101439b873b12fe 0x35246a683e511a6 0x184431889148c07 0x282c69e8b371232) (w 0x180e6a4860306d6 0x167433485f714f9 0x35040b6817f121a 0x217434c8d4d0c02)) (q (w 0x19dc3408689123a 0x44427b4a7d8d76 0x5fc4bb858b16ca 0x171c2e4890d089e) (w 0x29f42d185b9179e 0x1bd44f0897f0f06 0x101439b873b0e7a 0x354432e89131222))))) (q (q (q (q (w 0x1aec2be8bce89ef 0xdac50586810d52 0x228c489860309ee 0x11ec48a44f791a6) (w 0x245c30b86370cb2 0x180e48986270862 0x29f642e8d4d1a42 0x1aec35e86870d12)) (q (w 0x356e01e80ce9ab3 0x1f426687cb041a 0x10240e785c9016e 0x278439f86fd0efe) (w 0x2fac6904d5d8ef2 0x1aa450546af8d5e 0x162c2ae8d5d06d6 0x1abc33984ed1642))) (q (q (w 0x16e45e7890d02fe 0xefc6a88d590b46 0x243c469891309ee 0x5fc2cf890c89ef) (w 0x2f9427b46af82da 0x217227bc833117a 0x20ca5f2cd4906d2 0xa326abc8a31aae)) (q (w 0x1abc03e82c300ca 0x1cdc37a8d411392 0xf946a48d131a9a 0x228c3f788bd077e) (w 0x35466a88d589abb 0x355c6a88d5d121d 0x22f43f788330732 0x13b44e98bc69ab3)))) (q (q (q (w 0x28843bf858b0b8e 0x5fc4bb86f70dea 0x168c2dc890d121e 0x22f427b83991ab2) (w 0x2a5a27bc83311a6 0x132453384390082 0x21432788f90ba2 0x1b7c04787cb05fa)) (q (w 0x44408a804b0d8e 0xec41a083470212 0x1ca435d8b19039e 0x1a245fc8aaf0dea) (w 0x351c203885d0e6e 0x234c1e2885b11d2 0xb14419881102de 0x13dc4518a83057a))) (q (q (w 0x16a42e14085917a 0x182c6aa88f8811f 0x245c2e884310c72 0x23a17ec9130c4e) (w 0x140439b890d13c2 0x246469e82fd080a 0x19c435b84ed1a8a 0xbf646983c50ce6)) (q (w 0x285407d85ad0355 0xc0402586c30dc6 0xebc1d88111022a 0x1ca43778b19039e) (w 0x15a439b87390dea 0x282c4f984050ad6 0xbf433b8681123a 0x228c42d891111d2)))))) (q (q (w 0x5140b788d3078a 0x21445e8811121e 0x171a042c83309ee 0x1b8c48780fb0a42) (w 0x45402383010d86 0xebc0d681ab0222 0x1bbc3c18b19039e 0x1ce439e86f50e52)) (q (w 0x246469e84050e6e 0x228c42d88e91a8a 0x5140b788d3078a 0x204441980850b46) (w 0x42c8bd09ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1425454),(13,515043509127709532471063355532),(22,128106460790951),(33,1040449725517127830),(34,1026942225236975816),(39,1282437145588709876344517400990511179273355296),(66,330790021390722645594427799695350448177184),(67,927828394320977935),(70,12617969311018801094687),(71,12765583798204147130397),(87,927837191354318991),(88,963870386419859607),(90,8892393618399221735600),(93,58337349238422802915295372),(108,27808651491857247890653210),(109,62476170255734852596722090179832643650),(112,8117414157133615882380),(123,1121528809910419486),(124,12765628834750780497946),(146,716156463526002742),(154,936862535436583047),(158,1094492921246490777),(160,9150670557827942441133),(185,1121528814205788361),(205,837756402579759239),(206,8043492070650799120522),(207,981886983952629915),(208,7822338331537795268742),(222,121508719665298),(236,1067478470241165512),(269,2069053383298060412922936460328966),(272,29922832695026112912244742),(273,91819019944070),(274,95669055742090),(275,98416089710726),(276,124804368777350),(277,14905419600110310195234),(278,95117554827398),(279,99515601338502),(286,194620672491619),(290,12027736546106405347334),(293,1121530463137489065),(296,119861331747017),(297,819750800968704134),(298,1035929631336022183),(299,313091682872998208164800610350533086134406),(300,1035927981531652230),(307,931039717331005828323848421448),(315,900821639964467334),(322,10994736874783114616842),(325,1089973376620322962),(326,102266125508746),(328,136903694680245),(331,16375980203),(332,130304611541130),(336,544755278406032920444406988938),(340,94902890714777104454901799),(355,122105197422654854925770786),(356,14564114486),(359,8855301942176215605295),(361,123616834470152191827386402),(389,36574286124867380446691360),(390,282280554205729115229634494482),(391,11289920815357093109778),(392,1121529911972389045),(394,1121529913046163637),(396,12765628834750780792858),(399,837769598330101906),(400,1089973376620331187),(401,1089971177462849682),(402,134704335896755),(403,16926990841650492131713038),(408,212523165492200682788326650029407069528578917757329434),(409,819754099772031030),(410,136905037152437),(430,837771247530205330),(432,12618090910408166268950),(433,74962256293719262833090758),(434,36574286156395326617550880),(435,972895730301067431),(436,133605428265141),(439,123617129618052973334986786),(443,1040445877024596103),(445,11806208973589042167833),(452,16712081601),(454,1121521114201645228),(460,963870386016215063),(465,1116998273120780440),(466,11806208971939372072977),(486,100067437764751),(518,8412683683694915084441),(519,8523377664984039940300),(520,8043483057952845250653),(527,16617053857906804222948496783695994914),(529,14499591248083033849922),(538,1982691),(548,977398780709625990),(549,69521204589668203077222534),(553,72846340947973834312122568),(558,127243279833567804797796360),(571,2028466290842674116885172300431366),(573,127007620407462),(575,12175328513094859710474),(581,990912328639299788),(586,8892357580805304320145),(587,124523344331401877609070604),(606,1044962122311000233),(615,12987052816778052313120),(631,5903674262249538740366),(634,1117024664621359281),(635,330790021390722645594427799695350716612640),(636,12470512453668838203410),(642,111611974123661),(658,1121523315976298665),(682,68916704763853643288092819),(707,936862535235526815),(714,121509726740635),(717,68916852369334729495330955),(727,247616118703174372530829410332),(729,1026942225773822109),(737,12765561280206010277917),(743,1621353595046060072),(744,1884387),(745,15906513073),(746,62871226962395530910769183),(757,131951998918686),(760,130305752514731),(761,1585388571379564576),(769,596758735686526782717035855958),(771,13282160193960348811304),(780,1080992019110232232),(781,1117020816129196200),(782,9150666051479267508390),(783,12618090910408166268998),(790,131957301805228),(816,64383048328715367900954771),(830,1675403390463148084),(831,1675405039931916340),(839,1103507266723184821),(840,1117027414004367540),(854,75264635327079107953885337),(855,66498816195042559985442843),(865,14351864145614343323654),(866,8486466158039661658246),(867,14499438098204019736582),(868,1582191371073917348503010435743750),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,3514655),(876,3547451),(877,1860050425496748082),(880,837768498281513018),(884,3449113),(885,3514649),(886,3547417),(887,3416349),(888,3514653),(889,116009685147786),(890,3383583),(893,1116998272918749241),(894,3547423),(895,14499591230488700059682),(896,14647165183078376472610),(897,14794739135668052885538),(898,3187043),(899,972895730904776839),(900,136905506881720),(901,3186983),(902,1040455772629557383),(903,2150183021712667094620374800023562),(905,2271877479334687806636249575604240),(907,11437526296992653131814),(909,13825916982),(910,2892087),(912,1896046233139855382),(914,3547447),(915,11548112178695171801122),(916,3383611),(917,3416379),(920,13872496542762679066649),(921,11695686131284848214050),(922,711649014735487006),(927,3547457),(928,14647165200672710262850),(929,2028448957264014187361744988487686),(930,3318099),(931,3318105),(932,14942313105852063088706),(933,15052993570294320398402),(934,1035908187906162790),(936,972895730972352647),(937,1089951383434608754),(939,1080944184179867760),(942,995415378108162204),(944,702641815480746012),(946,3383639),(948,284755528881373903497283764246),(949,3514711),(951,1116972981198831736),(952,2842945),(953,2842911),(955,3514715),(957,68915893012521213693763723),(958,80273610948714),(961,3514721),(962,119861331779735),(964,93696068076206599713513494),(968,1292566082363998234),(969,455616342022563348727372857480),(970,3416435),(971,3449203),(975,1819518578539003956),(977,1026919683100868776),(980,10551929453568162258958),(981,11806208973589243494429),(983,1094495670428213395),(984,4464634531228745654297),(985,8486488679886492393677),(986,3383667),(990,86441553801710807428620317),(991,6715331001493094449206),(1008,684627416971264024),(1025,74962293182703809416765640),(1026,819690869933482013),(1042,133605831188693),(1043,1085464278830661662),(1059,9150404751430072582169),(1060,74960116147105199498666038),(1062,819735405792378934),(1063,118211594018951),(1065,864771402066083904),(1068,927821796849270862),(1070,963869287847886934),(1072,981864992377716826),(1074,80273610948704),(1075,3383607),(1077,133605831123122),(1079,29319845736440270149992480),(1081,65894168840374084862853258),(1083,136354006221005),(1085,981899081869263046),(1087,8412683685340961161351),(1092,123615100291544634567647238),(1093,117269494144196338226946082),(1094,29319808829428677921341469),(1095,132504909906065),(1096,27506309415048039130251290),(1098,1687599),(1100,932356186829086859),(1121,16175112368),(1202,1094495120471548102),(1203,125359158403281),(1204,113813010628689),(1205,113813011112078),(1206,16108011694),(1207,2629919),(1208,1445673074652561430),(1209,11437373169657520209951),(1210,1117024659184681049),(1211,10551947470165694996502),(1212,932357836364963985),(1213,1589806406348177440),(1214,1292568830941724704),(1215,3449209),(1216,36573843362462369216593952),(1217,36574286156377732283760672),(1218,837722313356206107),(1219,1026940026482163865),(1220,29319698112917294823981078),(1221,29319808829438021958082586),(1222,36574286124865180886564896),(1223,12986944725439260139551),(1224,2892063),(1225,3088695),(1226,9187577559523492823249),(1227,1044962121035997319),(1228,16309330098),(1229,936862535503962257),(1230,1085497266528444559),(1231,74962256293719262832951494),(1232,13651540937295543025707),(1233,8523422700980246069390),(1234,8412692695292820635790),(1235,1026937277300465809),(1236,8412670174545636294795),(1237,11806425149669892284448),(1238,8855419025868775497821),(1239,86441553801713007995387935),(1240,708131022280062442320593084447),(1241,8855139778499468304443),(1242,114363101405199),(1243,8412683683694915035271),(1244,16108011627),(1245,10551947470165694996494),(1246,86441775180659589822799886),(1247,105563720646689),(1248,7637848342013284106256),(1249,1094477525801844870),(1250,837771247731761298),(1251,118211527385238),(1252,10551974489564368805902),(1253,819741997224173593),(1254,2629947),(1255,8117436675131752792204),(1256,1044962122311065775),(1257,136905506832562),(1258,19647258394216945615552526),(1259,133605831155925),(1260,55314591967526261657600136),(1261,2892097),(1262,1445708812874547232),(1263,1292586425543950368),(1264,3383643),(1265,2892123),(1266,8117436675131752743052),(1267,2842939),(1268,2580767),(1269,1040449725382910154),(1270,120410416455834),(1271,1099008064873668765),(1272,125906967806108),(1273,36574286084320138514333728),(1274,2629943),(1275,12214255663),(1276,2810167),(1277,1292563883072208918),(1278,1876188),(1279,3449175),(1280,2810143),(1281,26599578080260235488083990),(1282,3088727),(1283,1292563883072307222),(1284,70427603630808318149271692),(1285,9150548936445525671993),(1286,125359158419656),(1287,1117010367546597430),(1288,2892119),(1289,75263602133733207933354120),(1290,14315123807345938333762),(1291,1876156),(1292,118211795427475),(1293,7084265876919165763648),(1294,1121526614914212056),(1295,136905506963634),(1296,3416411),(1297,2842967),(1298,136905507012824),(1299,9187528005075795230806),(1300,132505111470256),(1301,16107618358),(1302,1085494517078286505),(1303,62871780463815627174445190),(1304,990912328639307915),(1305,16107421726),(1306,1117024664621293736),(1307,13825720350),(1308,8486340029205837258813),(1309,113262583988288),(1310,19647110820264355939139598),(1311,116560246309013),(1312,981870487116439579),(1313,16309330130),(1314,923333041904107668),(1315,8892371093803075444872),(1316,132505111175335),(1317,74962293209726508034556072),(1318,1966183),(1319,8486340030308973068315),(1320,16711983288),(1321,132505715417264),(1322,8855414550312466382990),(1323,16107552880),(1324,1425521),(1325,1966254),(1326,981904030141407378),(1327,786479),(1328,1425504),(1329,134156526518476),(1330,131955691233424),(1331,1040445877024571527),(1332,3039547),(1333,6494024117452704669832),(1334,8080646800016091431062),(1335,1116998273120780461),(1336,7084382987553988771984),(1337,3039543),(1338,65289669010057027776749704),(1339,1855518784631537696),(1340,16616688732438838669006218255830958086),(1341,1044962121573064870),(1342,586848263974849864917576941654),(1343,13872496542212319518776),(1344,11806461178466844147744),(1345,14765400237),(1346,977373487780929670),(1347,1116998267818156087),(1348,936862532081139847),(1349,986375739971518560),(1350,571996609764109550677930729494),(1351,1116976274834137143),(1352,1418669620776599584),(1353,1445688469694529562),(1354,9150422825756194070571),(1356,1085492868750647503),(1357,12215238710),(1358,16376365117),(1359,14764908605),(1360,7084261359569871495198),(1361,1026941125658230984),(1362,1117027414004408500),(1363,1445686270402904086),(1364,14765433011),(1365,7852499005),(1366,106115086336030),(1367,15839494325),(1368,11585073225236054728730),(1369,1103514963975757970),(1370,58336906516558436010918024),(1371,1085481323139809415),(1372,262466865186225991416331452422),(1373,1085497268072218825),(1374,1044962122311188519),(1375,132506722107441),(1376,1117025764334076084),(1377,1089990971155439762),(1378,12654903332112488210463),(1379,136903963353276),(1380,9150449786876590481433),(1381,1040445877025054862),(1382,1094495120404332698),(1383,1040449725315760270),(1384,118211594215559),(1385,1026942225639637192),(1386,8412710711340798976150),(1387,100059853537310),(1388,1085485721589465289),(1389,74962293209726508034818248),(1390,125358889902268),(1391,968391031765778567),(1392,8412701704141543784598),(1393,1026940026280837319),(1394,1040450275608486035),(1395,13872496542762007986201),(1396,15839469781),(1397,990912329109119178),(1398,1044962120431968425),(1399,12987016787981636993041),(1400,932353984919879819),(1401,1094495120471548054),(1402,9187573055923462799573),(1403,136905573990569),(1404,118211594494102),(1405,1292586425544015904),(1406,29319845722898681519357974),(1407,120410617782426),(1408,10551929440923711389721),(1409,27808651491856696322809878),(1410,16926990841650492131688462),(1411,1040449725315375251),(1412,1121528813870252208),(1413,1544788004408262688),(1414,29319698144468883111936022),(1415,132505110650929),(1416,113647919311233919278841905),(1417,819750800968704143),(1418,26599578080272879938953242),(1419,29319698112917294823981070),(1420,10551803340134145040406),(1421,8966158070098450620623),(1422,114363102093451),(1423,1562802403186245664),(1424,29319845736440270149648410),(1425,12214657078),(1426,15436529718),(1427,64382089016960390979043464),(1428,16926990841650492131721238),(1429,1085494518957400233),(1430,133605428207773),(1431,7490215850328657715346),(1432,819708462119526417),(1433,55616491349509745386070151),(1434,118761685926023),(1435,136905507012792),(1436,932356186828890247),(1437,8486475169637500305608),(1438,7637771781922016583734),(1439,601707171482019217629267410998),(1440,132505111339181),(1441,29319845686869884500393998),(1442,1026942225639629000),(1443,1562802403186180128),(1444,8043712772873949134986),(1445,10551929453568162258970),(1446,289712427268365160154757873716),(1447,1121523315976634537),(1448,1121523315976364201),(1449,1040455772629491847),(1450,1121530463808970968),(1451,1117025764669882573),(1452,136905506963666),(1453,136905507045596),(1454,10551947455322220896270),(1455,98967590600800),(1456,8523422699330979070151),(1457,75263639121825537983979703),(1458,12765561280205473407007),(1459,1121523315305160857),(1460,932356186828923019),(1461,1121523315976560841),(1462,69823878784447326914666650),(1463,11584848044703789326362),(1464,5829873742162616893457),(1465,4219253764885110406635521900691482),(1466,133606502260949),(1467,1697892797673570336),(1468,29319845722916825340444701),(1469,7933036814230610911367),(1470,132506990280809),(1471,1026941125658214554),(1472,1040450275608510671),(1473,1121528814205984976),(1474,10551893412126692425745),(1475,972895730300936330),(1476,1121528812326559913),(1477,596758433233301074223644999712),(1478,136349643120727),(1479,134156726722611),(1480,7084252339176946802713),(1481,596756922519140291203741106320),(1482,941365585442832528),(1483,69521278372141998269890760),(1484,1292568831210225696),(1485,120410818969754),(1486,284744042757759830836367278102),(1487,19647258443765338347929626),(1488,134155184070813),(1489,12618009843415447429145),(1490,91819019985034),(1491,103673506144330821719752736),(1492,2271889873848535090615370251567138),(1493,7932816107058786025568),(1494,98416425255046),(1495,8412701700842472407194),(1496,8966135548799832473746),(1497,8486470663288824971398),(1498,1094498968963571890),(1499,73450582456316567458594962),(1500,9187559537977016811720),(1501,120960977616923),(1502,9187541523578440220872),(1503,8523413684433464967302),(1504,1117025764334338260),(1505,1085481323139948679),(1506,11806208973588706598929),(1507,136353804386393),(1508,1425487),(1509,87418892345390),(1510,1040445877024710791),(1511,125359158263965),(1512,1040450824424702118),(1513,7932816107608877383704),(1514,1040455773166624934),(1515,8412701699742960402574),(1516,1117025764334338265),(1517,529864331117606944382988296217),(1518,8929206035155875692742),(1519,8929264583050610270409),(1520,1085494518957547718),(1521,1085494518957662409),(1522,73450361072846044098961494),(1523,1121529913046376658),(1524,132506990485703),(1525,132506990485680),(1526,8523422700980582056135),(1527,1085495067505336465),(1528,1085497817626738888),(1529,133605831139541),(1530,1044962120432017577),(1531,869295894964732061),(1532,133605830860978),(1533,69823804979453883109982342),(1534,62871706699349633019265160),(1535,8597218685024632193230),(1536,1040450275608510665),(1537,8892371093253520957623),(1538,8523422704279586791623),(1539,1121523863249158325),(1540,129757137559707),(1541,1040450275608289415),(1542,29319845686869884500394006),(1543,1950157048700657686),(1544,1098998170074448028),(1545,111829918476942290041921591),(1546,63475173277808086433841299),(1547,8929215044004330766538),(1548,711654509138894875),(1549,777500098112323837167787278395),(1550,11437499272096421175334),(1551,932356186828841099),(1552,125908511481958),(1553,8560329705972183711912),(1554,1103507267192979656),(1555,134156593627341),(1556,8412692696942356586638),(1557,9187564044325960188108),(1558,1121521666105204940),(1559,128107534688406),(1560,1121521666105114777),(1561,1121523865061171353),(1562,1445686270402904102),(1563,136904768413877),(1564,134155184070837),(1565,136903963140277),(1566,129757137445021),(1567,65288783422205408773849233),(1568,127008760782983),(1569,120410080518298),(1570,120410080534685),(1571,963870386017198219),(1572,1067447679351627914),(1573,1089992620221554834),(1574,8966144560948097646746),(1575,9187573053174482428104),(1576,8892393620597372199057),(1577,16376365229),(1578,10551785325185745502233),(1579,130306826453197),(1580,9187573048775831920855),(1581,1062974870412394684),(1582,1121530462130856089),(1583,53199119357155448965939336),(1584,134156593365165),(1585,75264598474123358255087816),(1586,75264598474123358187970760),(1587,851282596369686674),(1588,931027628072796158036596424736),(1589,1044962122311327951),(1590,1099008066753077457),(1591,9187564043225576104141),(1592,8929215044004330725581),(1593,932325396946477102),(1594,1121528813870399654),(1595,1094493471136465043),(1596,1035947225669755014),(1597,62871706577752443885592712),(1598,8412701696994047139994),(1599,846849518089030855946956030024),(1600,932325396946477086),(1601,8929206035155875651785),(1602,936862535503929483),(1603,7600896314770914394139),(1604,8855274911783164182555),(1605,160949132097932079029763121166),(1606,75263159357832243644145800),(1607,26296202859679909463449614),(1608,8929251051358054056050),(1609,15839232093),(1610,133055739748507),(1611,810742502202261534),(1612,864790096045736000),(1613,864757654882017344),(1614,995415378779332754),(1615,65289410570967669760229511),(1616,1117025214175502509),(1617,1080977166776803345),(1618,9150287705671201398812),(1619,9150566928848098377817),(1620,837755298839748666),(1621,136905507045564),(1622,435806883542358030672054009992),(1623,134156526256300),(1624,65289927304997658451706002),(1625,6457072074813548388382),(1626,66497856829283426775498896),(1627,1116991675178483832),(1628,12987016787981905813536),(1629,8892199937224012447774),(1630,65289410570967669760229521),(1631,65289410719586457463455889),(1632,981898531710288010),(1633,1121528814205984944),(1634,113260301246494),(1635,36574286156395326550442016),(1636,136905036882101),(1637,15436333086),(1638,896308694488260742),(1639,131953609588783),(1640,120960306487484),(1641,900812294585450633),(1642,65288783476248604570755208),(1643,1581110),(1644,1103500670391722134),(1645,9150675064173530349741),(1646,614088687900872197106937569428),(1647,124806650757288),(1648,68915413320611904489603206),(1649,1099011914909573335),(1650,1094495120471548039),(1651,8412710711340798935190),(1652,981897975645864011),(1653,11437499272096421175318),(1654,98967590600810),(1655,927840490828922958),(1656,981870484633411611),(1657,1884207),(1658,4421951549024385426292226694307854),(1659,6862891406993494630427),(1660,86446239585456102966550542),(1661,75264524642109965081100456),(1662,1035908187906162735),(1663,79167052046361),(1664,564555065922452710034360025104),(1665,1035926881885814886),(1666,1085495067438088337),(1667,8966144560948835467414),(1668,1094502817254269129),(1669,1094495120404390089),(1670,8966167083895043580058),(1671,11437373169657520111647),(1672,10551803352778528759833),(1673,11806208974138932191257),(1674,9187311814154826997899),(1675,16107004000),(1676,1966176),(1677,16711983320),(1678,2892057),(1679,35560540662162895937369245264870891546),(1680,16107880534),(1681,130306490605654),(1682,10551749296938616569873),(1683,86441553675605619815735313),(1684,15975317252734481530905),(1685,10847144907794660253719),(1686,2069053383298060412922936460328983),(1687,8080624277619236724887),(1688,986402681496150155),(1689,963137300016918435382201303046),(1690,1121530463808970936),(1691,963817603619627039),(1692,8966135553199758000274),(1693,1121529912375124149),(1695,963137299869344482792256454666),(1696,8377070974098597536367892620369946),(1697,436951805691962506513655571898978661556246),(1698,14362222678),(1699,963867638781780054),(1700,963874235381686358),(1701,9187528005079620517974),(1702,963866538867482710),(1703,8892357567608949940381),(1704,601705357908826855251985539158),(1705,56826044448500371395133588),(1707,22198942544454306684557467528726489656165344157718),(1709,62871559003799853940744334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20440428bdb0fdd 0x234c45188bd09ee 0x188433140859066 0xbf628e867e81f7) (w 0x33ac2f282611a59 0x247450586990e2e 0x246c184885b1222 0x234c1e083c31146)) (q (w 0x17dc6a28a2689ef 0x173411f85e9122a 0xecc02581ce8a3b 0x44408a822102f6) (w 0x30741ac83710a43 0x19dc33184f70a3a 0x1ca43da897f153a 0x1cdc39d86f510ce))) (q (q (w 0xf0c451891b0612 0xd622b4c8d30782 0x1ed4331851d0a42 0xc2437a88670e52) (w 0x1574577451d9236 0xb8448c86ab0f96 0x148648782e304ea 0x2172327c2df1a41)) (q (w 0x14743bf864f0a42 0xdc435d86770d1a 0x15a4204836b1416 0xefc16282a71146) (w 0x147646983c10786 0x268448b45219066 0x5b40bf890d0b3a 0x1ed41d78569875a)))) (q (q (q (w 0xb1420387370e52 0xc2441988d30a42 0x1952290c8a31236 0x19fe6a486b10c2a) (w 0x1ca43da85691a81 0x352a2b4c91b0612 0xdac50586a71a8a 0x35342b48737080a)) (q (w 0x234c45186bb1a92 0x13b42ce890c8ad3 0xebc332816d02fe 0x180a36fc7290f6a) (w 0x1af46a7885d1a9a 0x1a2c6a289190cfe 0x1cdc2028a0b0d1a 0x244c2b486770dbe))) (q (q (w 0x228c48d830911a6 0x8f436d4569917a 0xb4c34c878b0f4a 0x247450584090c8e) (w 0x18bc469885b1222 0x18c411e46478c62 0x180c38289190c5e 0x217412d8d4d0d96)) (q (w 0x198c27b868d0d16 0x1cec43387b512fe 0xa9c42d89110e6e 0xf0c451891b0612) (w 0x13de33b88d30782 0x33ac00b825d0435 0xf041e183090e2e 0x17d425d86ae802f))))) (q (q (q (q (w 0x188430083b30cb2 0x1e543d286630d32 0x5c38f88670e56 0x18e431b88f9122a) (w 0x102448c8917086a 0x244448e8a0b0c8e 0x228c48d830910b6 0x1aec33b88d30782)) (q (w 0x1a2c53e4017877e 0x348c27b80170d1a 0x15a41df86bb0d7a 0x1aaa00bc2a7117a) (w 0xe7431386151862 0x22f429080168437 0x246200bc0851066 0x30c44c786270c92))) (q (q (w 0x1adc354890f0aba 0x18bc16d44bb9226 0x88438a807f122e 0x1af41f3828f0e02) (w 0x2172110c85b1222 0x86e489821b0c52 0x18c4169878b0479 0x88410d89190c5e)) (q (w 0x12ec33b868d0cc6 0xdc41b68111022a 0x2c640e7836b1416 0x216c4888405080e) (w 0x1cb43cb8783054e 0x1cbc36b87290e6e 0x228c48d8309075e 0x234c40883c502de)))) (q (q (q (w 0x20cc00b8221917a 0x351c5f24017810a 0x5bc40885210c9e 0x101c39b8729075e) (w 0xb6e41988d3058a 0x35443d783e3063d 0x1ca41d7817f121a 0x22f450584050e6e)) (q (w 0x348227bc2ff11a6 0x2d6c35d83e30436 0x86e2b484f70d02 0xdac50586810975) (w 0x1e0c39b8405080e 0x5bc1d7872f0e52 0xb6c10d88110442 0xbfc41988d3117a))) (q (q (w 0x834624421b802e 0xcfc0e181c70d82 0x2407680e3046e 0x3122110c28b0642) (w 0x70c0e3820d054a 0x2ec400480ed01c6 0x1aec35e866b064a 0xefc1e288110442)) (q (w 0x234c45e80170436 0xc24042891a802f 0x21645188bd05fe 0xe641628aa70801) (w 0x228c3f783731066 0xdcc6a18d1281c7 0x38c3f788a30732 0x355c28e40e39066)))))) (q (q (q (q (q (w 0x20443f788330732 0x86e46980e3078a 0xf1440883bf1aa1 0x5c10d88d301c6) (w 0x347a10dc8bd010a 0x1b5c4bb890d1776 0x19dc33284ed0e46 0xe64675871f0f2a)) (q (w 0x246c35d88bd1146 0xdcc07183bf0436 0x228c45e80170fde 0x5e042883311a6) (w 0x38e28c84910e85 0x17240888115009a 0x26ec5b2858b0b8e 0x1b5c3bb878312ee))) (q (q (w 0x243c0bf83af0e5e 0x16e45e7890d089e 0x216c489891111d2 0xeba10dc5a31066) (w 0x8860b787370e52 0x44408a80470d85 0x1b2c0b78b19039e 0x1bc436b81ad052a)) (q (w 0xdc41b683af0e5e 0x24444748407080a 0x168c46988a310b6 0x86c408822102de) (w 0x38a023c8331146 0x172408881150096 0xecc5b2858b0b8e 0x27843c181cd039e)))) (q (q (q (w 0x1cdc39e86f50e52 0x279c5b240e382fe 0x1b0c025804d0766 0x7340e78111022a) (w 0x13c42b7421b82fe 0x28843bf858b0b8e 0x246c10d86f70dea 0x1b2c11587470e12)) (q (w 0x282c1ba83710afa 0x216c48888e906d6 0x5fc22781451146 0x139c6ad422191a6) (w 0xb5c3e58919041a 0x86c03e86cb05aa 0x216c48888e9039e 0x136210dc2c502fe))) (q (q (w 0x1d6414282d508f2 0x108c388822b05a6 0x146424887490e96 0x162c2e385c900a2) (w 0x28843bf83b316ca 0x86c37b86f50e56 0x5fc07182210812 0x2f3c486844f121e)) (q (w 0xf141e088110b72 0x244447480470786 0xa9c451885b1226 0x11e2d1883311a6) (w 0x171c1e18519083d 0x1024248858b06a2 0x1b543bf8d1306f6 0x1bd40718c0d1442))))) (q (q (q (q (w 0x25dc58186f70df2 0x2434227890f02fe 0x244447485b9179e 0xdcc2d1885b1226) (w 0x5bc3c88d1081c7 0xe640718811078a 0x21400b80470fde 0x20cc46988a3117a)) (q (w 0x5e46988331a6e 0x5a023c6810d75 0x1ca4558401787f6 0xfb400b40858e6e) (w 0x1e1c36c8ab0802f 0x294c253843081c7 0x5e4699421b8cae 0xa160888d3e8443))) (q (q (w 0x221c145c63b122d 0x2a6200bc017052b 0xbf433342db8d16 0x1c143d0823d0cc6) (w 0x2aea11ec6cb0da6 0x283435d42fd88f6 0xc96078831e8643 0x20ca19fc6870d75)) (q (w 0x14c410d43518732 0x19643158c2a8437 0x139424a437b8cae 0xc321bdc37b0803) (w 0x3761d883ad01ba 0x1ae2186c0730199 0x2f3a20fc3450682 0x1c2459b804708da)))) (q (q (q (w 0x5c1fb88868923 0x12ee2738aba892b 0x1a6434e851f0cf9 0x182c273865889e3) (w 0xa2e145849489ef 0x32ba24acbcf158d 0xe1466a451d8d1a 0x26e452689508a3f)) (q (w 0x256c31c89088a43 0x15be1ba88068ad3 0x3412301c4f30cc9 0x10642a446218c1a) (w 0xb542044415882a 0x2d2a323c3710c57 0xf2a327c119140e 0x20c4ea43cb8e66))) (q (q (w 0x19963b2808c8cc7 0x19ae151829b1985 0x198a33ecafb0f51 0x4a443246638596) (w 0x1abe32088fc8cff 0x241a36fc62f1251 0x102371c6390c5e 0x13443eb46f188e2)) (q (w 0x240a268cca30f92 0x2bf2380c6410c7e 0x18442fe470582e2 0x14c423685808e23) (w 0x196238ac6a90d4e 0x1cce271861505ea 0x1d1e54788470fc9 0x1d665478ac90fd1))))))) (q (q (q (q (q (q (w 0x14fc1cc810f0fbd 0x1a341ca86a88f17 0x1ef42d48afa8f23 0xf541e88b5e8f43) (w 0x1f2e1358c228f7b 0x20fa3f7c63b11bd 0x10cc30f48478c76 0x1c162d4870490b7)) (q (w 0x324242eca431295 0x18d448348879296 0xdd43e048a38c82 0x101416589118fb6) (w 0x24842d7491d880e 0x16b42d5874a9243 0x157433e82c89343 0xd6415983b28cfb))) (q (q (w 0xec4156840693ab 0x1bdc37a872b0e6e 0x23ec0bb880e855b 0x17642eb869693cf) (w 0x101c15583b08bb3 0x1aaa155c73d0e5e 0x4644524a078c12 0x27d46874a0b921a)) (q (w 0xc36177830c944f 0x289e0f98a270811 0x1c8637c82af0e41 0x32253ec0730389) (w 0x346804a8f8076 0x140d24a97800e 0x138c1864a9d8006 0x2b1e03a81c0954f)))) (q (q (q (w 0x58253ec3e514f9 0xf8c0e14ac98206 0x2a544ae4afb8206 0x2bf63068658952b) (w 0x18821c5c38b187d 0x185c682462185ea 0x133457e4bb185ea 0x62c0c388649777)) (q (w 0x2f9603580ca97b7 0x1ee2615c03b02c1 0x1a7261fc1fd040a 0x58a624c3750ac6) (w 0x2082648c5310a72 0xdd4485456f8ade 0xdd465b4ca39142 0x18443534caf8666))) (q (q (w 0x343ab439d873a 0x203a680c00b000e 0x3c44e24d1183fa 0x347e337867101e3) (w 0x202a1c1c7270705 0x16a4405472783ce 0x348e3138b829a43 0x1f52696c3df19b5)) (q (w 0x349e463883f1a4e 0x34ce2d489df16b9 0x1ee60f381f10f71 0x1eea69ec7a31a71) (w 0x2c623dcc7b916e2 0x78c40a4b7183ce 0x349e69389269a7f 0x1be439586d513a9))))) (q (q (q (q (w 0x79c3d049d58dee 0x7cc0f687e88f43 0x7cc10187de9a83 0x3466f8d3c9a87) (w 0x2c00388609a7b 0x79c3ee4861801a 0x7dc4004d4583da 0x34020fbcd450fbe)) (q (w 0x15b44854d01928e 0x248c4304d458fda 0x1f463e88a9690c3 0x2a5e31f82450a8d) (w 0x351e17582f71a01 0x35260f882010fbd 0x35243dd81ed0f6d 0x84417584129a93))) (q (q (w 0x35361ec88869a97 0x34b26a8c7a3143d 0x28044bb4d2d846e 0x126c0334d5586c2) (w 0x352e1ee8d4a9aaf 0x103c4f5849d0cad 0x356e1b185589ab3 0x20c3e6817f0f85)) (q (w 0x160a6aec1d1039a 0xf743bd45838856 0x11046108d5a8ef7 0x2f7c69789ea9ab7) (w 0xd8c4cf8a351702 0x178c2208c2118d6 0x178c6ad43638c3a 0x2e042968bdc8c3b)))) (q (q (q (w 0x11042ac499f8882 0x2c0038ce09a5f 0x356e22089a499c3 0x1a42654cca9117d) (w 0x70a66ccaa519b2 0x1dec20942118422 0x25dc409477b841e 0x159448c4d5f9632)) (q (w 0x126c2ca4d618ff6 0xb3e15382ce8b2b 0x34325e9c12717a5 0xd3c3c54d0d8bba) (w 0x351e1788d468f17 0x292a696c3891a59 0x8dc66d4a4b9186 0x2486475892099b7))) (q (q (w 0x29e20f7c1ef0cc5 0x8e41bd421f843e 0x198e11c8d4e86f7 0x36a53cc641152d) (w 0x230c10d40db8bb2 0xdee177837a8437 0x34ca382c1e70e09 0xf943314a9783ce)) (q (w 0x262e0bb898a8cc7 0x2492699c3d90825 0x23026a7c81902ee 0x255245ec8bd0ac6) (w 0x23f26b1c95b0c6e 0x20da6b2c9330c7a 0x1ee63dc87cf1a7e 0x34fe46386371189)))))) (q (q (q (q (q (w 0x359e40c86371035 0x35a64928637124d 0x20526b5c0830fa9 0x2e3c2e14d6d83c2) (w 0x35be39489e1075e 0x2f5430e826f06c5 0x141c2cc436398d6 0x35c60b783ae8c3b)) (q (w 0x240a600cc010861 0x18c449949038c72 0x158c49b4d73926e 0x23326bac9611232) (w 0x16a44964d77917a 0x32e44f183189af3 0x20d24f1c1770b52 0x2bba65ccc1919e2))) (q (q (w 0xbc42094aef83e2 0x35046a1882c9af7 0x80610087c49afb 0x35fe45b82030fcd) (w 0x10c26c0c18d18f9 0x1fa26c1c43713da 0x8340b042018402 0x2f3c35f4d8581fe)) (q (w 0x1c9e393882c8d7f 0x19ca6c3c03b0015 0x8340df4d8989fa 0x1cfc4bf8c689b17) (w 0x2602634c7870f02 0x31a42e586490c8a 0x31a669088d49303 0x1c9c0fe81f31001)))) (q (q (q (w 0x23440f988308e4f 0x36362dc859c9a43 0x363e46e81f31079 0x2a160b28a8502c1) (w 0x364642981f30e69 0x71a6c9c03d0195 0x14a4225433d867a 0x237a225c513084e)) (q (w 0x32126cac8dd0c6e 0x18dc3be406580ca 0x33cc00c4c858e9a 0x112e2258bb29b2f) (w 0x10c2315c37f0c55 0xfdc6cb48039006 0x366631f88c49767 0x2b6a6cdc63b0ff1))) (q (q (w 0x130c212842d093a 0x136c401442d90f6 0xe045734d9d8856 0x367e1fb801895cf) (w 0x2d26d0c63f0031 0x8340b240b58d6a 0x240e48189509b47 0x24126d2ca990985)) (q (w 0x240e48186370c7a 0x19d26d3c3fb0031 0x1eda6d4c0ed01de 0x20c23dbc2050406) (w 0x1d8218cc83f0632 0x14a42184dab83fa 0x202c0fd87c49b5b 0xf422641fb987e))))) (q (q (q (q (w 0x20ec0f988da987f 0x36c627184c89b5f 0x3622698c4e31a61 0x17c2644d898d0e) (w 0x36d624285989b67 0x177e2ee85df0ca5 0x2b945c3822917a9 0x36d42454ae58882)) (q (w 0x29a65348ab09b6b 0x10a1a8c78b06a1 0x7c129478b8212 0x17f42398a490572) (w 0x103a00fc60b0cb2 0x7726dbc9eb0936 0x4bc63b4db98142 0x36ee5f6896498ef))) (q (q (w 0x12226dec7591139 0x18cc4ac4dbf8936 0x8c2ac4dc18dc6 0x5fc2c54027804e) (w 0x37164bb87731b87 0x35243f98cff106d 0x348669088fc99ff 0x352649a81f311bd)) (q (w 0x1f226e3c1f311a9 0x372647e88d1040a 0x20d26e5c2050fa9 0x352441f4dc79b8e) (w 0x11e460c80d89b9b 0x1fa40f0882c9b9f 0x7ac3ee41e19016 0x237c10187f88fbb)))) (q (q (q (w 0x373e1408dce9ba3 0x25c6689810b12e1 0x1f3a6e5cdcb1269 0x7fe3db87f303fe) (w 0x1ede468863911bd 0x374e493863911f5 0x1ddc37e82ab1375 0xaae0bf8dc30ef2)) (q (w 0x2e123bbcdc7123d 0x23724efc4d313be 0x371e4688b858c7a 0x34846eac6391a91) (w 0x37661f680189baf 0x2412600ca431801 0xd72371c6e31b82 0x2bc0334dc181d2))) (q (q (w 0x12842548a08815f 0x1a942f6866e9413 0x2d1c5b24ddb8aa6 0x7943ee4b4783e6) (w 0x377644a8dd88fbb 0x2c7e0f98b1f16c9 0xe041408a910761 0x1fb448283c503ea)) (q (w 0x234448589e7101e 0x25c41fb88a09523 0x20c454883c50032 0x23444f3880f0fda) (w 0x17f41b3801e93cf 0x20c2548c60b087a 0x26da6efc8fb1b8a 0x17746114de1887e)))))))) (q (q (q (q (q (q (q (w 0x24d2611c5db046a 0x225400c4dd19ba2 0x3626f2c3fb1bc7 0x33a41408177078a) (w 0xaaa674c935102a 0x4b400c855709da 0x3e41d842ab87ee 0x101439b872913c2)) (q (w 0xf144f382ab1946 0x203c48288311a42 0x29da07ccc1911a2 0x14dc6b742ab878a) (w 0x101444787370b7e 0x22bc3ea837505d2 0x35241fb83c513be 0x6449a881b12ba))) (q (q (w 0x1edc44a8a370c72 0x374c2d18c1901f2 0x79441b40f99bca 0x1c9e39388d7102a) (w 0x2f3a07cc0f90dc5 0x2f3a4efca910bbe 0x17240848931138e 0x375c26685a3039a)) (q (w 0x1de44f086fd0efe 0x277c0bf84ed1b86 0x168c4818a371802 0x3e42dd85bd1bca) (w 0x24d207cc6e31ba6 0x7324efc8fd0c72 0x4840b149e793f6 0x10943ae49fb81fe)))) (q (q (q (w 0x29de1be86ca8ebb 0x2a4646a81fd1025 0x1cdc1fd87270809 0x5dc1e280191ade) (w 0x247c46b881519d2 0x49c1cf4c018d02 0x17b460885590682 0xfe44e28a1f1b12)) (q (w 0x1a0457b86a50e12 0x27143384ce998ee 0x31dc67485d107f2 0x8b263bc7090d02) (w 0x302c1fb8a09015e 0x2be2548215073e 0x200441f89e31081 0x33c460649e39b8a))) (q (q (w 0x34426889e3106a 0x4240a981511bbe 0x271450f85ed0ab2 0xa6c14b80af071e) (w 0x1284254834107ce 0x142c29585bf1822 0x2bdc3048ddb09da 0x1c241b58c011b7e)) (q (w 0x67c2d186810d4a 0x2be1d380f918ee 0x20d44188dcf107d 0xa6c00d808719ea) (w 0xfdc1f382150032 0x128425483bf071e 0x304417f89c50672 0x2fcc338850b0b7e))))) (q (q (q (q (w 0x168c05785d11676 0x31dc3408af70e12 0x1c9c1d380f90eba 0x6e07c83a718ee) (w 0x2ffc338850b06b9 0x2f3c3078c2f0ba2 0x346c38483a70036 0x6e07c86810d4a)) (q (w 0x21e0ff820111ad 0xeba00dcddd0035 0x223440740af9832 0x163467c87b7096e) (w 0x1dfc37e89e10632 0x1c9c4ef85c70f0e 0xdd45c540f99832 0x3e449688d5114a))) (q (q (w 0xfdc10d82c50e4e 0x259c2ae85a307f6 0x16fc25383a713e2 0x344446840f98a62) (w 0x6c07c8de282a3 0x240431c894281f3 0x17f415c80188403 0x259c48188950436)) (q (w 0x8045e7846d08c2 0x238207cc0f90036 0x3e437142019366 0x24dc31988fc81f3) (w 0x23ec3198928842b 0xc663a38408852f 0x86a07ccddd01f1 0x287c19d83e70536)))) (q (q (q (w 0x30441d38b830ba2 0x16fc25384a10d02 0xd7600d80f90a62 0x30640578b8f0b15) (w 0x1dfc4f087870db2 0xd761ae86e2815f 0x1b8a1c7c1771add 0xd7607c835d0712)) (q (w 0x162446d8d290ef1 0xdac23c83bf07c2 0x250c3fa8a1709da 0x248c4808a4314a2) (w 0x168c1ae8bcf1262 0x6c07c85750af2 0x1f7c0fa88008037 0x1c4207cc1e10fba))) (q (q (w 0x93c2ff41e1848e 0x8941de424f888e 0xd7631c88c6844b 0x6e00d84a99176) (w 0x2212268c14d037d 0x15d600d889507e6 0x225431c83f31125 0x22c200dc5750036)) (q (w 0x54447e45758c66 0x20740fe89368b13 0x24ec0f988448b17 0x229c0f988288e23) (w 0x1f7e66f8d508fbb 0x242c3fac63912b9 0x12dc2578b429127 0x73c25985c8895f)))))) (q (q (q (q (q (w 0x1de44f086fd0efe 0xb0a257c4af0b1a 0xd5c162807d047e 0x1bf4392840903a2) (w 0x27f463148db8e7e 0xe641a888289367 0x278e500854886a3 0x23e44508c8f1061)) (q (w 0x20f464788ac91f3 0x22b44628309122a 0x12340048cb093e3 0x282626484c7089a) (w 0x290e0e6897719ed 0x27aa59dc08303a1 0x9c5724b438902 0x300603581c0971f))) (q (q (w 0xe7a605c68b16a9 0xfbc4714c63868a 0x32c63138cc298ef 0x2f14674c96f039d) (w 0x2542644bc582de 0x4de09b870699eb 0x1aac35486131849 0x186661786188e0f)) (q (w 0x73a612c0e5038d 0x2409d4cf782de 0x37c3a14cf98006 0x142402147438a36) (w 0x34a615181c49a23 0x2c226a8c6130cb1 0x73214fcb83053e 0x24226b7c2210dae)))) (q (q (q (w 0x6040ee809d0c82 0x8143ec83fb112e 0x210c0ef81fd103e 0x2443a94dbf83e6) (w 0x259c0654dcf812e 0x6de0db81b302c6 0x6bc6ebc4010195 0xd1435d4ddb820a)) (q (w 0x32c17a81b5110e 0x3226efc0cf061a 0x2b7457481b50ba6 0x58c0b08ddf0802) (w 0x6de4a581b71bb6 0x6dc6edc63512bd 0x7740c18753006a 0xfec44b8dbf1b9e))) (q (q (w 0x7f440f82050fb2 0x7cc42182030ffa 0x376c44b41b783be 0x52c0828dd69b7f) (w 0x2f3c2008d929baf 0x375c0e08ddf8b76 0x1ac0c183fb1b7e 0x4740918dcf0ea6)) (q (w 0x1ff440f87d9036e 0x80c0fe82051086 0x6de0ef894b03e6 0xf640da8ab5110d) (w 0x18d444b4ab587ba 0x31de0db8c769b7f 0x221a6e7c3ed11c5 0x40c0648d4b05e2))))) (q (q (q (q (w 0x376a0a5c14b029a 0x1dea6ebc8e305ee 0x375c064803b02a6 0x1ac02d8dcf112e) (w 0x1f643fe88e31296 0x1dee1c8888682a7 0x259c17582f102d6 0x52c06580c90392)) (q (w 0x18c44aa48979296 0x32340b584f50bfa 0xbc44af88870722 0x6bc03a807305ee) (w 0xe5c3bd44f5903e 0x1cc27a84130ef7 0x740158ab5112e 0x54c3a980230052))) (q (q (w 0x1f643fe88e301ce 0x1dec5fb4153903e 0x242244bc07309eb 0x118426489098c66) (w 0x335410885310862 0x257c443810307b2 0xbdc17880c50186 0x1cc03a877b112e)) (q (w 0x2a3a108c81f1296 0xf741ec888705e2 0x207c108814b037e 0x7044b3816a8297) (w 0x221c08180ba8423 0x2ee27a80bd05e2 0x1cc1ee84d11a95 0x207c0a9814b0176)))) (q (q (q (w 0x7c40f387fd0fb2 0x77c63b884303da 0x242205dc1b711c6 0x1004218895f09c2) (w 0x14e40ac80d10942 0xf746a581c5037e 0x52e4a582eb00e6 0x40c44382f117ed)) (q (w 0x35320a9c14b0ef6 0x54c0b081bf0076 0x221a0a9c14b0ef6 0x1dec08181b91af6) (w 0x30c69988868373 0x54c0dc81610076 0x1f6440f814b0ef6 0xfbc42181f103ce))) (q (q (w 0x2ec0db88e303be 0x104c06181608297 0x36fa0a9c1b5035e 0x32402d87530132) (w 0x6e64af815901fe 0x13460b1896701a1 0x134427ac03d179d 0x3423a9c94b0392)) (q (w 0x56408281b90802 0x1cc1ee8d4b0ea6 0x221a0dcc94b05d6 0x1dec1ec81b11856) (w 0x58427a81c88363 0x104c17888870206 0x6e43bd81530362 0x7c40f387d9103e))))))) (q (q (q (q (q (q (w 0x6dc47181df1296 0x210a05dc14b0176 0x238c05d814b87de 0x7b40a540bb836e) (w 0x6dc47180bb0ffa 0x31606281c88177 0x2f9205dc0bb1271 0x60c0e0414b812a)) (q (w 0x1bf40e8415380d6 0x256a0dbc76d0363 0x2d2426541b98c76 0x93612685fe89eb) (w 0x1d4e099812f10a5 0x193a0e9c9e303a5 0x187a3bdc30902de 0x13cc2c7481f8ed6))) (q (q (w 0x225e1a086ba910f 0x2112484ca691825 0x1dcc2c7493981ee 0x189c3098b968ee7) (w 0x255632b8b090cb2 0x255432686a10d71 0x29a64f48b4a8d43 0x28340b986131439)) (q (w 0x30942ce4a1d9a36 0xcec69e4a8f8312 0x9b402386730cd6 0x18242fa85fd086a) (w 0x28042a24ab59a6a 0xf9c00482a0972f 0x22725fbc31f01da 0x36f2612c7e9021e)))) (q (q (q (w 0x28040e64c2b8e8e 0x167c276816d0a8a 0x62500c49d18ae 0xfcc00c49d193a2) (w 0x7741fd80ac98ef 0x2d545ff86a4815b 0x34ce4ca86b697ff 0x30f26a6c68b1329)) (q (w 0x10d45a74c3d8c52 0x26ea5a7c615144a 0x17226bdc17f0ee6 0xe9439e87831926) (w 0x23f46e482df110a 0x19ac66184cd0f92 0x33bc314829f06f6 0x1a345a78c0b11a2))) (q (q (w 0xdee503836b16aa 0x1c3138b6b0341 0x2e0c66f800d0016 0x1a341bd8a99053e) (w 0x2d546058b4f0bc2 0x2c0038c8486f7 0x2e243468885801a 0x194c35586a50c52)) (q (w 0x18a44424b898bbe 0x302e5c486150bbe 0x2e2430a85df1109 0x195c16f8d96910b) (w 0x892442cc0b110a 0x339c1fa8d15033a 0x304429583f312aa 0x28745e786270c9a))))) (q (q (q (q (w 0x184c2ef8c3b1992 0xd0419c82371712 0x676442868d0d52 0x34fc6b382ab1b29) (w 0x282403e81d10dea 0x365a07cc0f701f2 0x42407c822587f6 0x2f3c295895519ce)) (q (w 0xdac11b86bb143a 0x1a3435483870682 0x184c31384310c9a 0x22143c8819d0bbe) (w 0x1a843a8841f1712 0x1a3435483410642 0x177c5c48613110a 0x6764f483b081f3))) (q (q (w 0xd1c11785030a79 0x3e61bd80f88557 0x1a406a86371571 0x6ac5b2801300fe) (w 0x23045218b5d035a 0x205441b87cf1482 0x218c3de891f1266 0x278437787830b92)) (q (w 0x1cdc39c873d0dea 0xefc4df8d95080a 0x137c2668d1b177a 0xdec07c84e309b6) (w 0x192c35886a481ab 0x2d7c4ee84048357 0x133406a83e51932 0x138c4df81ab077e)))) (q (q (q (w 0x1a2c35440d581f2 0xb1446181ab9532 0x138c4df8c99080e 0x8e40d541ad877e) (w 0x17243c3873f035a 0x6b627189bf099a 0xdac0d689310355 0x205206ac0f901aa)) (q (w 0x6ae46b88c10f56 0x285c62d8d4d1531 0x125454c41ad89be 0x3540d6434789be) (w 0x1a2c57b40d581f2 0x3e406a82351532 0x6b652188be81ab 0x125634683410d51))) (q (q (w 0x33220d6cd5f0359 0x1bf434681ad132a 0x14f626685c90f0e 0x1a860848ad506a1) (w 0x1ac649986371269 0xe541c386a10a7a 0xc8435d86a90a56 0x3dc54c8495068e)) (q (w 0x35411b823b0d1a 0xdec27189bf09be 0x178416d40d581f2 0x3542d18d3305b7) (w 0x18fc46e40d581f2 0xdec11280d481f3 0x25c21a3c37b1206 0x328c468437b83d6)))))) (q (q (q (q (q (w 0x14f60f58b00892b 0x33a350c4e30cad 0x20ca3dec099006a 0x20ce69b828b07ea) (w 0x234c1f483eb002d 0x4a44ec48339066 0xd141d04885806e 0x8c0b146a38d46)) (q (w 0x34406781af11a7 0x3fc0e04955806a 0x11ce015847292e3 0xf2a00bc3f3002d) (w 0xd0460343cb84ba 0x1a9463186aa932b 0x1c24618871493b3 0x13242408b608e2b))) (q (q (w 0x1722504c9a7098e 0x13845654a1d89ae 0x147611b851c9483 0x260a521c2651751) (w 0x195c32982c50c02 0x5e00b82949307 0x3324253864d0d59 0x132214acc3b0d1a)) (q (w 0x1ab62fc83cd879a 0x1672565c09d0991 0x143a56ac66d0776 0x2c06295859301de) (w 0x14a432a8a5317e1 0x2cdc512867304e2 0x304a5aec6810c2a 0x4640468ceb0d2a)))) (q (q (q (w 0x1e5c4ff87790e4a 0x130a34ac4f30eea 0x14345d247758936 0x1de65d785a108f6) (w 0x2ac3398537134d 0x2efc114819101da 0x132c61187790b26 0xeec3394b618986)) (q (w 0x16cc218819b0a6e 0x2d84052802508f6 0x128426587790b26 0x296a012cc230986) (w 0x9402d8baf09be 0x9626584c31846 0x66e2af85610e95 0x15942e58a1106c1))) (q (q (w 0xb4416a8a768abf 0x2d122b0c407080a 0x1de626384c908c2 0x29de2cc8b2f0b39) (w 0x24da597c1e50f55 0x282c41a4b4583e6 0x22da30fc61f0a8e 0x1ea25b0c8cd06ea)) (q (w 0x2d9645988430176 0x2e26494817f1191 0x16725d2cd4111ad 0x197466d4ba98d66) (w 0x8c43148a4a977b 0x151c4fc8cea9497 0xb0c032829897e3 0x152428c84f880cb))))) (q (q (q (q (w 0xfb452c42998a8e 0x301e25c85468a33 0xfec0dcc1b90031 0x30464d1891a9817) (w 0x26ec4d7810900fa 0x210c05d894b12ee 0x18bc4ad4c239816 0x324e4f181cc98c7)) (q (w 0x192651c3c10455 0x341435084c9005a 0x138c1fb82e9013e 0x318c4af81b9005b) (w 0x332631d801880cb 0x1ff44b18c31140d 0x252c1b5837306ea 0x42408c8c108ffb))) (q (q (w 0x136c5c14c119296 0xdd43fe89630c4e 0x358c6088a3d1707 0x336e60588430176) (w 0x1ff44b184db1611 0x13c44b14d1586ea 0x1e74278c6010c12 0xf0411f87030bee)) (q (w 0x1cdc68a840506ae 0x1be437a897f0daa 0x21d44a48c1103a2 0x358c60588430176) (w 0x336c16282d505a2 0x10224b1c43512be 0x246a5c1c0bb1706 0x17fc5ea84330532)))) (q (q (q (w 0x12043fe8357047e 0x5e44448bd70ec6 0x308c0e6892b02da 0x23d437a88670eca) (w 0x304405d894b10ea 0x1b2a14ccc0b1086 0xd541e087231ade 0xb4468a821f080a)) (q (w 0x1cdc3238b83058a 0x1fc6b18c110532 0x252447a89630102 0x302c42180bb10ea) (w 0x17da14cc43512be 0x8840e744f189e2 0x13c46b14763822a 0xb441e087030f3a))) (q (q (w 0x21d44a48409080a 0x13c605d8647086a 0x236a3cecd151ac5 0x1eb436586fd0ec6) (w 0x101427882d10782 0x23d4323879d0812 0x210c05d88751292 0x2ee1fb88b31816)) (q (w 0x2d946b18bd51235 0xb0405d87370dea 0xa6403e82bd057e 0x256c66483f71166) (w 0x257c4658c0b086a 0x19603287d918c6 0x98c1a983a90809 0x1942b440bb84ba))))))))) (q (q (q (q (q (q (q (q (w 0x238c1f681b880cb 0x33a4203406580ca 0xafe029807a8533 0xb0637e81090399) (w 0x59a1d4c49917f9 0x83465e44f18072 0x191e10680788ad3 0x322a3b1c4251bc1)) (q (w 0x7ac193479d86e6 0x11bc569432786e6 0x6fa237c16102ca 0x31c06247d9830e) (w 0x1a2c57186aa818b 0x84c06840c78d4e 0x4644f187a88ffb 0x86e4b3821a9087))) (q (q (w 0x1fcc41b81eb1749 0x358449b48759afa 0x22ce29685129113 0x2f52465cdaf1261) (w 0x1f40d848e3886a 0xe1c3428d348363 0x14cc5298580870f 0x151a299cd35140e)) (q (w 0x246e2b288f5821e 0x24ae26584990991 0x15024a4c09f0991 0x4c42ad454189da) (w 0x31c24a5c4410a16 0x16d45ab495b8b6a 0x258e4bf8c4892bf 0x171a4d5cc351355)))) (q (q (q (w 0x158c2e54ad38ac6 0x109c27d8b7e95c7 0x185630a865896cb 0x2e0e34385010ce5) (w 0x1c9a5d2ccf5145d 0x36343934bfd8b72 0x199627686649817 0x304617883970825)) (q (w 0x30421a3c389068d 0x8240a942138426 0x28c65188db482a7 0x86a3cec1eb0f39) (w 0x10bc5b2421b9186 0x177e2ef8ada885f 0x1c3a56dca1718b5 0x7945e2421d843a))) (q (q (w 0x175e2eb8a428e1f 0x2e924aac20d12a9 0x189c35e4a438006 0xaae1a482aa96cb) (w 0x187a1a4c4190e85 0x8346ef461f8a7e 0x2e9619d8bf68e87 0x1d8a500c4a71401)) (q (w 0xe5414a44298852 0x1d8e11a8b5c852b 0xa6604182cb0531 0xb2e1cb8391000d) (w 0x7725aec4330a91 0x15125e2cc4500be 0x158c1854bf7974e 0xf541e88cde9823))))) (q (q (q (q (w 0x1aec2538caa9847 0x2a865508828986b 0x10144edc9db15a5 0x1aea622c82d106e) (w 0xedc5d44c5b9846 0xc6ad8b86876f 0x2fec5ea8c410882 0x25ac0ec84c69753)) (q (w 0x318e0bb881483b3 0x12221b4c3db06d1 0x17c5d744898932 0x190447d4baf80b6) (w 0x322e6e0867298e3 0x1fca65ecd7f1181 0x1e8a66dc1f71ada 0xfb46a44ce99552))) (q (q (w 0x5fc1f988c69a2b 0x6431c8dd3095e 0x198c40d4d338c82 0xb7c68a8d330b52) (w 0x374c37186410032 0x72268ac9df0c72 0x67e0d2819f00aa 0x20c447d817f1175)) (q (w 0x142c18e86749a67 0x350602d81a49a6f 0x11c5ad82a30f45 0x7143934d4d943e) (w 0x1c444724d5f83be 0x2a8655088448e23 0x25825b0cb611135 0x358e45888e106ea)))) (q (q (q (w 0x189c200845f09d1 0x2d6a274c6550cb2 0x36126b6c0470546 0x261c4fd4d6f8242) (w 0x1e4e10b879293f7 0x70a079c12101e5 0xd1444b419f833e 0x167c62585a0912f)) (q (w 0xaec2f786589897 0x17be2438d808577 0x35f61ac89f90a91 0x23726bfc3f9137d) (w 0x20f26c0c8e10c62 0x114a6dac8ad0232 0x1f3a229c53112ce 0x7ec40a88d703f2))) (q (q (w 0x7ee2bc855683f3 0x18526dec3ed137d 0x82c0b1461585c6 0x3b44e94dbf806a) (w 0x36b43394dc181de 0x6826d6c6891552 0x1c66f800d10d6 0x21ae6d6800b0f46)) (q (w 0x2b62198c4550661 0x115621b8a991b66 0x2d965e78b650861 0x1f626d6c3ed10e9) (w 0x1dc42c647d981fe 0x232431788c68ee3 0x22bc540895c9b67 0xdd44c14a8191be)))))) (q (q (q (q (q (w 0x5a41a181629b9f 0x375e31c881a8687 0x22fc0b88c191011 0xafc067417199e2) (w 0x30663148aba857f 0x203a57bc68115ed 0xf144684cf19bae 0xbcc57e4dd7901e)) (q (w 0x2ac454f8c129bb7 0x33b254fc7950e56 0x2bdc3ef4ddf8c72 0x24b457387f09bc3) (w 0x2072486c90d11aa 0x2b92573c84103ca 0x1d444f584c900be 0x151c258898e8ea3))) (q (q (w 0x1bd43bf86f913fe 0x172419885c68963 0x1cdc3bf8407080a 0xf1437b86f50dde) (w 0xd8451185c28663 0x7f449d45c389e6 0x219c3c485448ddf 0x2a646a8498f8eca)) (q (w 0x1c3c4604a238862 0x1c3e40a883711ae 0x2bdc68d83410fbd 0x2cba6a8c0470e12) (w 0x155a549c3c51526 0xcfa6f1c4fd0ae6 0x27ac00d433f8b76 0x189c35e85b50936)))) (q (q (q (w 0x379e207801a8937 0x141c5688c0304a5 0x337c34486bb1bce 0x30642fe8a490572) (w 0x10f43058be314a6 0x285c56e849b0862 0x300e68f86a88937 0x20da0fac1f51029)) (q (w 0x214a60cc8a70c9e 0x28ea68fc1210256 0x141c4274de787f6 0x35466b68d509bd3) (w 0x31d4661826b19f5 0x1c56340871484d7 0x370a378c27b0de1 0x3626e1c4f30d2a))) (q (q (w 0x48c0ee40d988f2 0x14b45314479812e 0x37b63f780189bd7 0x37c61f58def87ee) (w 0x33a26f9c52902c5 0x2b8c4994ce993fa 0x21026fac91512ae 0x1a0461a4b45968a)) (q (w 0x37de3048996986b 0x37dc6fcc3f714b5 0xfac1fc88749bef 0x37f61fb8a589bf7) (w 0xfdc00c8df719e5 0x2a260118a889bef 0x2dea6ffc63f1265 0x110c4db89a70752))))) (q (q (q (q (w 0xfe446580350136 0x4a456f81df07d6 0x26de1f58d7e8753 0x3121c2c3851591) (w 0x269c08281630a62 0x317c039829b0196 0x41421d857e818b 0x924442838b005e)) (q (w 0x232c1c280c5000e 0xd41d483f90e4e 0xfac0ef89b70136 0x10b2062c1291bee) (w 0x14bc6f942499532 0x3160628dfa870b 0xe2e35d8c5307cd 0x1c1c29684831b49))) (q (q (w 0x1c9a1d4ca510aa6 0x2440ee442d87d6 0x2744d1457f8306 0x257454a80d8910b) (w 0xb6446f40d9919a 0x30b451249b78faa 0x294630488c31962 0x2b266708cdf18e9)) (q (w 0x31ac5ea86510799 0xa443f43cd8882 0x2b7e5ea8bfb1626 0x6a589c92b0861) (w 0x259c58d4b7b9b6e 0x2c6e00d8b7b1532 0x1a0c2ab8c8b0d51 0x42c4bb468389fa)))) (q (q (q (w 0xc7c633833c96f7 0x319e104857e867b 0x2c4e2208c211625 0x2c4a047c08f1035) (w 0x32645cb8109fa 0x2f52658c3d907ba 0xfcc0324d7f847e 0x78e0f18d2480cb)) (q (w 0x34961ea86290d79 0x6e26f9c2b7144d 0x159c47a406580ca 0x9d613a8aec8373) (w 0x159e1f583f71101 0x1152440c1771015 0x11043a84455884e 0x1f8e6cd87e291eb))) (q (q (w 0x169c50a4aed87f6 0x30d40324dfb8b4a 0x10c421b8aca986b 0x2bb46a14acb934e) (w 0xaa460e4aed8fe6 0x16e44e742a98612 0x2ed65da8064939f 0x1f9a6a1c3930699)) (q (w 0x19d40324e018216 0x1a2634480648ceb 0x186c21384630491 0x186e356865888c7) (w 0x1ab632b8beb15b5 0xeba3e5c7cb0bed 0x2a7a182c3c7060a 0x274c03243c78b46))))))) (q (q (q (q (q (q (w 0xa46616829093a7 0x17d426486511469 0x1d9460387a88ca3 0x4643c3877f0dfa) (w 0x43c5768c24946b 0x2bb657687e8953f 0x301e4298205001d 0x40c2358cd302c9)) (q (w 0x2c32235c23319aa 0x12c40e884b90966 0x141e28380648973 0x19218bc31700c9) (w 0x19c403246858d0a 0x19be33780648ce3 0x1a42339c67300c9 0x270c03246918cba))) (q (q (w 0x10d632e84349387 0xc8a334c66900c9 0x197428943238cba 0x1a0634080648a27) (w 0x192343c68700c9 0x140403244fd89fa 0x144632e85108a03 0x19228ac65d0a29)) (q (w 0x142c032450d8a1a 0x19b633680648a17 0x19218ec31d00c9 0x2b34032431b8636) (w 0x2ace32e8ab2959b 0x192552c65d1549 0xc440324b5b96b6 0x2f0632e8bc08623)))) (q (q (q (w 0x1925eec65d17b9 0x2fcc0324af595ea 0x4f609e806497e7 0x192412c82500c9) (w 0x19745ef4b7596ea 0x25964b2806497bf 0x192612cc5900c9 0x197460b4c1b9836)) (q (w 0x31666328064982f 0x2f62632c65d1905 0x19745ab4bd98cba 0x275e4eb806496af) (w 0x1923d7c7af00c9 0xc540324bb7976e 0x31366268064862b 0x325259fcb3f00c9))) (q (q (w 0x287c0324c838cba 0x32566728064943f 0x192669cce300c9 0x2fe40324cab9956) (w 0x2b0632e8ac097f3 0x19259bcb3700c9 0x34340324c4f989e 0x3396685806499c7)) (q (w 0x192683cd0700c9 0x11c0324d099a12 0x1c263848064808f 0x192248c49100c9) (w 0x19741b14d0b9a72 0x336632e8cd886c7 0x34b24cfc65d133d 0x36240324d0d8cba))))) (q (q (q (q (w 0x257e32e895e9a5b 0x192225c65d0895 0x6c0324d399b52 0x187630e80648037) (w 0x192057c0af00c9 0x36ec032438f871e 0x34f669e80649b13 0x1925accb5900c9)) (q (w 0x26cc0324a25944a 0x34ee69d80649367 0x1923b1c76300c9 0x2b540324025804a) (w 0xe1e1c3806495ab 0x2b0a4adc65d12b5 0x2e0c0324ac38cba 0x238e32e88e29707))) (q (q (w 0x22ca4ccc99900c9 0x252c03248b38cba 0x2f9e5f380649297 0x19232ec65d1895) (w 0x37040324c4b9ada 0x1f7e3ef80649adb 0x1926d4cde100c9 0x2cb4032436986d2)) (q (w 0x35366a68064965b 0x19257bcaf700c9 0x21ac0324d379a6e 0x2c6e58d806490d7) (w 0x19224dc49b00c9 0x1c54032433f867e 0x322e64580648e2b 0x1926a8cd5100c9)))) (q (q (q (w 0x2bcc03246838d06 0x36ee6f1806495e7 0x192528ca5100c9 0x37a40324c039806) (w 0x1f1648887c480cb 0x24ea100c2011191 0x182448149119af2 0xb740054d798dc6)) (q (w 0x219c67542dd85c2 0x189c34742e18e6e 0x1a3e11d86bd0d76 0x370648f85631259) (w 0x249a6f0c7171259 0x6940e246df8dbe 0x18cc45d4de381c2 0x79c41f4de99192))) (q (q (w 0x10942c14e039036 0x2bae5758c168b07 0x1ff20adc15b0195 0x2f7400d4e058076) (w 0x7b41018ad69c0f 0x229a56bc7e5114e 0x201444e8aad03ce 0x2ab659888a6900b)) (q (w 0x15fc2b480ff1099 0x1ac3a18cce8aff 0x21f42bf81250122 0x15fe4558bcf07f6) (w 0x11e409181b30ad1 0x6ce4558bcf0afe 0x774065806b0249 0x6ce16481b28aff)))))) (q (q (q (q (q (w 0x1f763ee8cd71139 0x201c55687c10366 0x6ce0ef8ad7100a 0x25c3df89711099) (w 0x15d205fc0bf0122 0x4144d388a10802 0x9c40b045759156 0xf8c1f281250666)) (q (w 0x3242ba81c902a6 0x2b746df4153817e 0x7743df81af036a 0x2fc0a9806b024a) (w 0x9c435140bf9156 0x4946df81610d76 0x1ac3df81af036a 0xfbc06780cb0afe))) (q (q (w 0x18f445640bf817e 0x261c22485fd02a7 0x58c136827900ea 0x3fc6c283330382) (w 0x1efc4268a7d15f6 0x24404b88a1024a 0x2fe45580bf013a 0x1efc53e8afb0665)) (q (w 0x1f7405f80350076 0x201a05fc1b303be 0x229a05fc0bf100a 0x1f941f7889d0406) (w 0x2fc3f289cb017e 0x2fc55687c0817f 0x4961df8404817f 0x2aa435d83b5063d)))) (q (q (q (w 0x374c2d48cf0835f 0x25746e788de8367 0x645e781f90c76 0xbbc17682df1576) (w 0x178433b86ad1532 0x6d634086b30d0e 0x312c655829b0169 0x15d631482390893)) (q (w 0x15fe6848ce50ca5 0xd9424a84d30f89 0x260a1b2c5631822 0x18041b288d70df6) (w 0xdd46f643658ca6 0x2572269ca611822 0x1ae433b84d31992 0xbb416f829b03f2))) (q (q (w 0x16e42d1862905de 0x18a41a7801717d6 0x28342bf8239141a 0x292a269c6290472) (w 0x331c449457f8536 0x7e430e801713be 0x2a642008b950c02 0x2fac5a08655099a)) (q (w 0x314c1ef829b0cee 0xd3c26986bd187a 0x11243148b750472 0x3142224c6290472) (w 0x19041a344d389ce 0x194c16f89670032 0x8e4506861317d6 0x1a7c1a344e78c52))))) (q (q (q (q (w 0x17864818655095a 0x18a435e866b0536 0x2302273c4e718a6 0x15fc5de469f83fa) (w 0x100a2bfc44909ce 0x6454a83750552 0x1b641d687250e7e 0xfec39342a98612)) (q (w 0x2ac453480168807 0x29dc245816d160e 0xfec413834f16fe 0x2f0429686a38806) (w 0x343411c8a0d18a6 0xf941ea83bf12be 0x15fc14d862917d6 0x1ace22484e7177a))) (q (q (w 0xdd462986770d31 0x33243d6895d016a 0xefc11c86b30552 0x18a432a860107aa) (w 0x11242738bbd0536 0x14b435180188553 0x2d4218863b18a6 0x343411c82a911be)) (q (w 0xf941ea83bf12be 0xa6c314857f17d6 0xaa622484e7177a 0x2e0433b8d7713e5) (w 0x314c5ec852d0806 0x2d42188cc90952 0x233445b8b61118e 0x343411c834f0552)))) (q (q (q (w 0xf941ea83bf12be 0x15fc14d862917d6 0x2d622484e7177a 0xaa600c86410929) (w 0x33aa201c6410b11 0x374c2548c1314e6 0x7402082ef0d42 0x5c0b2816b0212)) (q (w 0x8c41a782370742 0x1e941b0890c803b 0x33ac39188670ed6 0x7465e8bc7153e) (w 0x761a7801703be 0x6fc2ca8da51129 0xa740fc80190d82 0x2fa417782df0536))) (q (q (w 0x3434314823917d6 0x1d7214ec42703be 0x1a4414e436187ca 0x18a411b801d084e) (w 0x2f0200ecd0d016a 0x109c3148bbd06c2 0x195a1b0c0b5053b 0x27bc0fc84e505de)) (q (w 0x8e411b86910862 0x20821d0cd0d0c52 0x2252272c8e50dde 0x139e1fd80190d42) (w 0xa6c2bfc1f90e4e 0x14ec36089ef0b13 0x741b083a10a72 0x139a00ecd0d0c52)))))))) (q (q (q (q (q (q (q (w 0x27bc0fc872705de 0x7433b8d0d0c52 0x2ef200ec0b5053a 0xa6c5de429d87ca) (w 0x21dc218846d0cb6 0x18a411c89670a62 0x8dc00e8aa518a6 0x8dc1ea8ac0803b)) (q (w 0x7e4350840286c3 0xd8400e43a18032 0xb7c5e4401d8c52 0x2a6455d80f88807) (w 0x1ae434382050862 0x2a6455d8dfe88db 0x18fc3e944e78862 0x11b42188a991576))) (q (q (w 0x8e42018dc909ce 0x7431486b90d0e 0x16f417682df0032 0x1ab200ec6290d7a) (w 0x7600e846d8c52 0x139e31482ed0d59 0x76273801d03f1 0x74236c2ef08d9)) (q (w 0xe861fd83a0803b 0x741f283df0b11 0x18a42bf401d8c52 0x15fe1ef829b07ca) (w 0x30bc5f481db0991 0x2a642ef89bf0ca6 0x6c58d868705de 0x2ef435e86b90d5a)))) (q (q (q (w 0x139c2c4c6290472 0x7605a801d0afe 0xbf45de85d11a15 0x1bc18f81c5179e) (w 0x8e411b83f50306 0x11b40fc457f8c52 0x8b41fd82530afe 0x139c05a85890462)) (q (w 0xaa2236c34f03be 0x18a417786a107f6 0xaa61a784e7003a 0x604522846f0385) (w 0x8e415481f901fe 0x139c00e875906d6 0x2f0c51d42a983be 0x7e41028c3d179e))) (q (q (w 0xfec37d82390f8a 0x15fe00e834f09ce 0xd462f83f50345 0x15fc1778479012e) (w 0x2d4154846d0006 0x740ef84e70eb2 0x33401e8ada8347 0xbbc048806d0192)) (q (w 0xbf407c406d8c52 0x60c03781c5179e 0x1b43e281f9040a 0x8b41fd801904a6) (w 0x8c40d18123023a 0x1bec3ac86290472 0xd3c0ef84e7003a 0x1a840f987b680db))))) (q (q (q (q (w 0x18a44df8aa105de 0xd3c273801d0df6 0x1a846f3406d80da 0x13940fc872706ea) (w 0xf7c14d83e50c52 0x202200ec06d003a 0xe82036c8b70d3e 0xa6c1f283890c52)) (q (w 0xe241f28727003a 0x330c481406f803a 0xe240fc82ef0d42 0x134a0d1c629003a) (w 0x2f3c61e42538c26 0x94e314823904a6 0x1782154c63b1b4d 0xd1c35c84031986))) (q (q (w 0xbf661e85bd1862 0x18a411c820315da 0x741c481a300de 0xe8415488de8743) (w 0xe240d18253137e 0xbf40ff43a1803a 0x68c12983a111ae 0x18a403783890472)) (q (w 0xb7c67d406f803a 0x240a0d1c2311986 0x68a0ffc347095a 0xd3c0ff81a3886a) (w 0x7fe1f286291956 0xa7c5e781731205 0x8e461e81ff12ce 0x94e14e81ff8c52)))) (q (q (q (w 0x7fe0ff8ca11b2d 0xa7655d8a991129 0x198c14e82df0031 0xcfc11c81ff16ca) (w 0x7fe31483e504a6 0x230445e87a11055 0xd3c00b8809117e 0xa761ef84e684a7)) (q (w 0x31da17ec2df1991 0xf7e46283a199e6 0x18fc00c83f31a7d 0x31b41a343df87be) (w 0xb7c0a085e10cae 0x8e431e863f0032 0x2ba454c41418c52 0x195c31c83471af2))) (q (q (w 0xb1411e89570caa 0x101c1b6837106ea 0x1ca43cb87370f56 0x24f41e28ab10e5a) (w 0x353c40c88dd10d2 0x18a414782390282 0x2d414e81ff00de 0x6aa0a0c3df0612)) (q (w 0x220446a436d8df6 0x68e31481a287bf 0x1adc2d185c91181 0x25fc3c186990cee) (w 0x22dc202873b0e7a 0x195430088cd16c2 0x11b6631891e8807 0x1ca43c18ab10b92)))))) (q (q (q (q (q (w 0x38a269c7370e7a 0x235440585c902ee 0x38e26984050356 0xdd4269c1771259) (w 0x1b6455883df0ade 0x38c37d85c90f0e 0x133420185a3069e 0x2ef41df829b1682)) (q (w 0x2d40ff81a306c2 0x18a4037829d0282 0x2ddc34c40e3869e 0x125448588d109cb) (w 0xfec68a88268aff 0xa6c25686410032 0x2d40a081a3177a 0x258c48f4589869e))) (q (q (w 0x2424396892d11aa 0xacc6f045959562 0x1ca43da83ad0c06 0x6448e873710ce) (w 0x165465c83df07f6 0x15fc4cf86a1002e 0x2f6462986770b12 0x1804201830901c6)) (q (w 0xa6c5a08655099a 0x68c5de8361077e 0x2d4314834f0282 0x38e14e81ff00de) (w 0x20820a0c37509c9 0xd1a0d1c14109a6 0xd86625821b0c7a 0x17241fd8687015d)))) (q (q (q (w 0x2444057ccc91532 0x2084496895d1126 0x31a405743ad899a 0x50446a87b711be) (w 0x1bc05a8239075a 0x1954300829d03fe 0x38c3148657099a 0x24ec0a088d6815f)) (q (w 0x18a432a8601015e 0x32aa057c29d00de 0x300a201c6291682 0x1a0420189670ba2) (w 0xd3c0578cc31896 0xe9c07186290472 0x31c41b280d8815f 0x180400c83a70afe))) (q (q (w 0xbbc03781b50ca6 0x5c2d1829d05be 0x32ac25085df1636 0x16fc11c80e30eba) (w 0x1af405a86b90a6e 0x7fc31480af0536 0x68c1ef40d9869e 0x1bc329860101b2)) (q (w 0x12840718cab053a 0x2d435c85370b7e 0x2bc14d86bd03fe 0x2df40a040af8c52) (w 0x349435e88cd0536 0x2df206cc06f0c52 0x2334463814105fa 0x33240a0895c8347))))) (q (q (q (q (w 0x12841f986530c02 0xf5435c85370b7e 0x1bc05a86290346 0x36605780d903fe) (w 0x36445b83f31bd9 0x231206cc0af053a 0x19ac1ea829b06c2 0x2bc06c8cab0283)) (q (w 0x2772057c0e30c52 0x2d8432b8405099a 0x18a445b88c10282 0xf7a06cc29b07aa) (w 0x1b644bf83af1892 0x17243c38781075a 0x1bc14e85a301b2 0x14ac33982ff099a))) (q (q (w 0x2c6c00b86550c02 0x195c25085bf1496 0x1adc630829b03fe 0x19dc11c80b50c52) (w 0x5061a780e3015e 0x30640d1c2a91269 0x5c0a086fb08da 0x19cc17f8a4b1636)) (q (w 0x195c25085bf0a56 0x2d406c829b0472 0x18a435b85a303fe 0x38c057867718c2) (w 0x5061a7806f053a 0x259c0d5836b0e11 0x20541c784030e6e 0x168c06c8239123e)))) (q (q (q (w 0x31841ea86290d6e 0x13343bf85c88357 0x20644928b41071e 0x50433581ab06c2) (w 0x31842d1829b01b2 0xd3c05786770d6e 0x7fc03780b50c52 0x2a1a057c0e3053a)) (q (w 0x195c16f829d1992 0x1ae429b85bf0942 0x32ac0ff86bd016a 0x38c31480af077e) (w 0x3324608895c81b3 0xd3c58d801714c2 0x6406c8cf30b46 0x16fc250865705be))) (q (q (w 0x1ae465586770a6e 0x38c05783bf0d7a 0x18a405a806f03fe 0x34ac1a940af8472) (w 0xfec6c740d986aa 0x2a6451440e39266 0x1fdc1a3857b1862 0x24fc1ba837312ae)) (q (w 0x38e1ff80e28283 0x6ae31384db0cad 0x5040dac3f71159 0x1cfc09283208283) (w 0x172c2af8787124a 0x26d45f84125927e 0x30ec1fd88c513e2 0x49426686151a06))))))) (q (q (q (q (q (w 0xfdc45680af021e 0x14a4499814116b2 0x288c3fb89150d16 0x86c5298c31185a) (w 0x38c2e8893f0356 0xd1c2ae89031992 0x20f2092c9510c72 0x2fe20a0c10b07f6)) (q (w 0x5041aa8ceb05fe 0x23144a88cc90ba2 0x171c2d18c3b036a 0x1cdc39e88670f06) (w 0x18e41a3855d0812 0xb8c68182c501c6 0xe2446e812505be 0x6d2071c9511992))) (q (q (w 0x14841c488dd06e6 0x24ca0a0c9511992 0x38e290814101c6 0x223440c83e30d7d) (w 0x189c3d988c5124a 0x15e414a8a991266 0x1fdc2bd857d1862 0xb7c681868d01c6)) (q (w 0x157409282c505c6 0x24fc1c4834711ba 0x332431c85211206 0x375451b40e392a2) (w 0x2f432c41259a42 0x39c0df86c508c6 0x32341288343148e 0x18a435a848d001a)))) (q (q (q (w 0x10042dc8009000a 0xf44fd80ff0b76 0x2f65e78bb10b7a 0xbbc66e841f0019) (w 0x12ec350865302e6 0x2f3c0ef8bb1017a 0x16ec4df88cb0802 0x2f6092887501fe)) (q (w 0x506177807301a1 0x11c423180b3019d 0x100427b8bef0c2e 0xbdc1f688c316ca) (w 0xf841c48009000a 0xe441cb800c82e7 0x39c50b81ab88de 0x33fc03c80ff037e))) (q (q (w 0xf8405f801d02e6 0x16f405e83eb0712 0x240ef85bb0b72 0x20ec0f38816817b) (w 0xf43fe41739262 0x6d617b84010862 0x20240ffcdc30ce5 0x484075881107d2)) (q (w 0x20840048005175a 0x4040d542958712 0x14dc2d88813052a 0x242d1807b036a) (w 0xa7617b888e852b 0x20cc1f481ff04a5 0x24ec0d58bad0242 0x14ac29b85b1123e))))) (q (q (q (q (w 0xa540da81e70202 0x5cc00285a319b6 0x77c3dc829d00f6 0x2fc1c4801d0012) (w 0x7fe05e872707d6 0x94c2b185c30ce5 0x2eb4090883307d2 0x16c40d588350212)) (q (w 0x6d4080852b0a6e 0x24e441b880103ee 0x5cc14e807b03fe 0xfac1c480bf003a) (w 0x2405e87270f72 0x2f62d181df000a 0x406165803502d5 0x6ae1c883970015))) (q (q (w 0x104c0b583db1b0d 0x14e408087350356 0xf415f41018a62 0x4042008431036a) (w 0x5cc05e883703ee 0x77c3dc829d05ee 0xfac05f8389003a 0x9ec0b541018e4e)) (q (w 0xf6c10d86550016 0x6ac20986b5037a 0x21940f38760837b 0x32440118cac83ef) (w 0x1ec0fb8035036a 0x740808cdb037a 0xe2417b829d017e 0x1c9c3dc817307d6)))) (q (q (q (w 0x1df203dc0bd03be 0x104c00c82cb0c76 0x3a080c2f707da 0x104a0b9c86503e2) (w 0x5cc165800705e6 0x40403c81bf0206 0x16e405e81df034a 0x1ec1f483e10b7a)) (q (w 0xfac05f8389003a 0x6c2328bdc8203 0x50c4c3845502d6 0xbcc005810308de) (w 0xc0d581bd0862 0x16ec05e81df0202 0x7403d85bd0b72 0x4061f580bf0712))) (q (w 0x16ec21884f719e5 0xbdc1f680190b7a 0x4040d2c07b19fe 0x26c5c28d208203) (w 0x1754067806b1b22 0x1ec05e81df09ee 0x7cc4df8875007a 0x36b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,14362787926),(12,1425454),(13,995415378846400626),(14,1117025210349314081),(15,72846304000435343800713398),(18,4685783854137226491796772124737650),(19,118761685377159),(22,1085481322133446801),(33,1040449725517127830),(34,1026942225236975816),(35,136903963148402),(39,1282437145588709876344517400990511179273355296),(50,986406525491798130),(54,864793393505976353),(55,132502761431073),(61,1085489016835637281),(66,11843327642267988451354),(67,105563317993505),(70,12617969311018801094687),(71,104577839258251313914986555),(86,510079659085119510680716787846),(87,16174653495),(88,963870386419859607),(90,132505849405495),(93,6491138615640113003696900110884896),(94,1085489016835563553),(95,12214255649),(98,113811735502881),(99,9187523509178924064952),(106,75264524574545525981036622),(108,767611684168065468537604784168),(109,7626485626920758319577906935300162),(110,52174511276858908223245567086349860904),(112,8117414157133615882380),(113,16711991398),(120,950361788373188787),(121,64987511238522682488291475),(123,1121528809910419486),(124,126456722620463),(125,13651113095330942828587),(128,72846193342480650456014879),(146,113262583857185),(154,936862535436583047),(155,972895730905047175),(158,968391028410359922),(160,72845455256526777952116872),(165,62871780292669494613074056),(168,7600923335265207566369),(169,126456051654710),(173,537328847096122236276697055372),(184,8043618172539943247899),(185,5387097863744825597983),(205,123314123386405015691821122),(206,1292566082363932698),(207,4462669911486872350414054800654482),(208,7822338331537795268742),(209,1302624),(210,72846193342480650456989729),(213,8412584594056007590027),(214,86446239720617418101612566),(215,1098999267572736146),(216,1950137255880548374),(217,981897978934206557),(218,40047476300586809639887154214357704735),(219,1544752266454679566),(220,12618117929805699014681),(222,40047618309638057781046956080200040587),(233,26297162157915291007500302),(236,8744783628215493673102),(240,1121523314097250473),(241,10551749296388726538257),(247,2398346971400487747601),(250,702614322790277145),(252,105563586428961),(253,1121514518809354390),(256,8855301948774091194429),(264,37887237359087562859652910133361606792),(265,869298093518168209),(266,16107815008),(269,132505983983792),(270,262473513392659557448776220682),(271,2028404386284037923462673126735878),(272,117570471193471488694116358),(273,91819019944070),(274,1884319),(275,98416089710726),(276,124804368777350),(277,14905419600110310195234),(278,95117554827398),(279,99515601338502),(286,503637843795665278203456558679590902759458),(290,12027736546106405347334),(292,614091105752709612240172081350),(293,1121530463137489065),(294,1040455772025577647),(295,1040455773166362759),(296,119861331747017),(297,539806541522675632447970295863),(298,1035929631336022183),(299,313091682872998208164800610350533086134406),(300,1035927981531652230),(307,931039717331005828323848421448),(309,75264524664630714949877934),(314,127006882013353),(315,900821639964467334),(322,117570471175457090184601610),(325,14362820694),(326,102266125508746),(328,9187505487633588879541),(331,131956026753114),(332,19647258389713345988214801),(335,1121528813870252205),(336,544755278406032920444406988938),(340,1302635),(341,544759813944144032382082695302),(342,86742825904327641916506138),(349,72846304049974937956704399),(352,1950141653927059482),(355,122105197422654854925770786),(356,14564114486),(357,8412584594056007590023),(359,1080969473349263407),(361,123616834470152191827386402),(365,1121531013564604623),(366,8412526042863006523531),(368,11843327641718031310870),(386,11585073224685896048666),(389,36574286124867380446691360),(390,72845455256526777952116878),(391,11289920815357093109778),(392,1121511768218574962),(394,1121520564580032626),(395,99517816004722),(396,96723215973969593341706272),(397,100617327632498),(398,102816350888050),(399,837769598330101906),(400,1099003668102447292),(401,819754100241612915),(402,950361788171845811),(403,2398324455051618361358),(408,390660774542806199975480254115423709274138),(409,819754099772031030),(410,136905037152437),(414,544749839051600474697813344396),(415,117110606110834),(417,7969808679346279465096),(419,136905372663886),(420,2028471242300489109506482273075206),(424,963870386419859479),(430,12482895930),(433,74962256293718162583183475),(435,972895730301067431),(436,120959232548978),(438,792356585627846976845457915936),(439,123617129618052973334986786),(443,1040445877024596103),(445,2398346975798534291481),(449,2434136759790973803798492227059736),(450,7859263322892843270280),(451,9187564043223428407410),(452,16712081601),(453,9003002005453882687644),(454,1121521114201645228),(460,963870386016215063),(462,1121530463137374361),(464,1884347),(465,1116998273120780440),(466,11806208971939372072977),(468,5050926654774266365506549070626955),(475,1103502319323422907),(483,1032476752812825342963425402906),(485,2028392006581302925284625262854172),(486,72846304045475188767637681),(512,1085492868750647441),(518,8412683683694915084441),(519,8523377664984039940300),(520,8043483057952845250653),(522,188022327369750),(527,15839207605),(529,14499591248083033849922),(532,118210990121095),(534,100615918420001),(535,120410953392282),(538,1859699),(548,1085487918330298423),(549,569518312461471699435135221875),(553,8892375604000712237256),(554,8892357582454437519499),(558,127243279833567804797796360),(565,534853270134576201759936684176),(567,564567458592767445992035500180),(569,70125667467947568205463687),(571,2028466290842674116885172300431366),(572,5903674260600472608903),(573,127007620407462),(575,12175328513094859710474),(580,119860794867915),(581,990912328639299788),(584,9187505472788839506034),(586,9150512907648506642489),(587,124523344331401877609070604),(589,72846304004942792456896626),(596,13825949754),(599,29319845736435318991872026),(600,710606902247952746125117874198),(604,240186967199484584104573526038),(606,1044962122311000233),(615,12987052816778052313120),(616,37887480728195765903539943364824760456),(627,132504104698029),(628,72846340947968886107070640),(631,5903674262249538740366),(632,65289410679054060817121415),(634,981898531508961418),(636,12470512453668838203410),(638,118211795902578),(640,120410819158130),(642,111611974123661),(643,120410953375858),(645,118211661160562),(646,120410684416114),(648,963886882650996851),(649,981901281160478835),(650,981902380672106611),(652,1581169),(654,136905305325749),(655,65288746582760457151651976),(656,1966310),(658,1121523315976298665),(665,75264524642103368145567896),(670,10551929459065653248025),(672,1540347076943732806),(682,68916704763853643288092819),(688,7870367244415686452791706793541649),(691,12281446446),(692,65289410557456870878118033),(695,9150404801458388541468),(698,1121528813064659058),(705,136354006147224),(707,936862535235526815),(709,1080949679992610849),(717,68916852369334729495330955),(727,247616118703174372530829410332),(729,1026942225773822109),(743,1621353595046060072),(744,1884387),(745,15906513073),(746,62871226962395530910769183),(747,277330306866150144393750085666),(748,206716307021912),(757,131951998918686),(759,8412701699742826209419),(760,130305752514731),(761,1585388571379564576),(771,13282160193960348811304),(780,8855486620552029077654),(781,596757225156504630926211858614),(782,990912328974811250),(783,846816880043695580120248672326),(784,1085494517682217105),(789,11806461178465904492561),(790,131957301805228),(803,61661563205473305934012554),(807,26296202859679909463449626),(808,614088083290492036487918715022),(814,8080637785666051260531),(816,64383048328715367900954771),(818,15237960912789815353375),(820,134705409843314),(821,1121528813870096557),(822,134704335839346),(823,134155586912370),(824,134155586650226),(825,134154512908402),(826,124258908258418),(830,537320986753730234229943689230),(831,6752197464743610499168),(832,16712114290),(833,9187451444438664429682),(834,136905640812658),(835,16443416690),(836,16443154546),(839,1085488469898657973),(840,1117027411990839411),(842,859166961513258265664530341919),(855,13825212463),(856,1884256),(865,14351864145614343323654),(867,14499438098204019736582),(868,1582191371073917348503010435743750),(869,14315123789751604543522),(870,2312442300355490579888528234397714),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,3514655),(876,3547451),(877,1860050425496748082),(879,16107913306),(880,837768498281513018),(881,1966286),(884,3449113),(885,3514649),(886,3547417),(888,128102769434758),(889,116009685147786),(890,3383583),(893,1116998272918749241),(894,3547423),(895,14499591230488700059682),(896,15436726319),(897,14794739135668052885538),(898,3579078226246335963158),(899,75264524628593670587252920),(900,136903694680178),(901,3186983),(902,1040455772629557383),(903,475425195966071847431755145230),(904,1116998271308333089),(905,2271877479334687806636249575604240),(906,75264044981721456765763698),(907,11437526296992653131814),(909,13825916982),(910,2892087),(912,10588683330128273858582),(914,3547447),(915,105563720744993),(916,3383611),(917,3416379),(920,13872496542762679066649),(921,1121528812259319953),(922,711649014735487006),(927,3547457),(928,14647165200672710262850),(929,596756015861439356207826583692),(930,3318099),(931,1116992773347090489),(932,14942313105852063088706),(933,15052993570294320398402),(934,1035908187906162790),(936,8523368657784785199302),(937,7932964730244871307328),(939,1080944184179867760),(944,702641815480746012),(945,1121528810313162866),(946,3383639),(948,284755528881373903497283764246),(949,3514711),(951,1116972981198831736),(952,1445706064028319770),(953,1292583126337929242),(954,995409880751382726),(955,981890282486972449),(956,8412710712440176369806),(957,284752505349182113926925770781),(958,80273610948714),(961,3514721),(962,119861331779735),(964,93696068076206599713513494),(965,1040449725517127703),(968,136903694655641),(969,31905204307911225325734336770589458568),(970,3416435),(974,2398324453952106733582),(975,1819518578539003956),(976,29319808829440772280672285),(977,1026919683100868776),(980,10551929453568162258958),(981,11806208973589243494429),(983,990912325082046578),(984,4464634531228745654297),(987,13825998912),(988,86871888756769),(990,62870636662092568835793031),(994,9150449851753615007760),(997,8560329705972183736494),(1000,810742502202146832),(1004,56826413324833400894414988),(1007,9187505468389987778674),(1008,684627416971264024),(1009,11678187544),(1015,12885426223),(1018,16643981391),(1022,62871263855890825760309384),(1025,74962293182703809685225672),(1039,15827824379233628250182),(1042,124259646742642),(1049,14362001441),(1057,26297162157928485549760526),(1059,10603585566),(1060,74960116147105199498666038),(1062,819735405792378934),(1063,118211594018951),(1065,864771402066083904),(1068,927821796849270862),(1069,12618469225971206258775),(1070,15369650290),(1072,981883686357368922),(1074,80273610948704),(1075,3383607),(1077,564567156841017982235245346930),(1079,29319845736440270149992480),(1081,65894168840374084862853258),(1082,105563720712225),(1085,981899081869263046),(1087,8412683685340961161351),(1090,69823878766430176404488337),(1091,12765664862997775466522),(1092,1080981568514555993),(1093,117269494144196338226946082),(1094,29319808829428677921341469),(1096,27506309415048039130251290),(1097,16644685944),(1098,1687599),(1099,14765465781),(1100,932356186829086859),(1105,16107814959),(1113,1103501769634365555),(1121,16175112368),(1125,125906967576609),(1129,65287897906425678936473735),(1133,8782716688776668839248514517295126),(1137,1040449725315465331),(1146,1040450275608494287),(1148,4340945741489597362302450498011150),(1153,1884366),(1165,12618009843414642122777),(1168,65889888668765151050661916),(1173,113813212414094),(1180,1085462078800461854),(1188,936862535235526801),(1189,8523364149785433104498),(1194,534852967607865303783185719431),(1197,986405980031524979),(1199,1117025213437550707),(1202,986407080079966322),(1203,125359158403281),(1204,113813010628689),(1205,113813011112078),(1206,16108011694),(1207,2629919),(1208,66496823744058005826723980),(1209,11437373169657520209951),(1210,1117024659184681049),(1211,10551947470165694996502),(1212,932357836364963985),(1213,1589806406348177440),(1214,1292568830941724704),(1215,3449209),(1216,36574175444400737622622240),(1218,837722313356206107),(1219,1026940026482163865),(1220,29319698112917294823981078),(1221,29319808829438023770046493),(1222,36574286124865180886564896),(1223,1022573837773095336522956595222),(1224,2892063),(1225,3088695),(1226,136904768463029),(1227,1044962121035997319),(1228,15369388146),(1229,936862535503962257),(1230,1085497266528444559),(1232,123314123386407213708361757),(1233,8523422700980246069390),(1234,8412692695292820635790),(1235,1026937277300465809),(1236,8412670174545636294795),(1237,279794095989347741577211330592),(1238,8855419025868775497821),(1239,86441553801713007995387935),(1240,708131022280062442320593084447),(1241,9187564037178060767346),(1243,864770300876505137),(1244,16108011627),(1245,10551947470165694996494),(1246,86441775180659589822799886),(1247,105563720646689),(1248,7637848342013284106256),(1249,842271545871089778),(1250,837771247731761298),(1251,118211527385238),(1252,10551974489564368805902),(1254,2629947),(1255,8080543186984333688972),(1256,1044962122311065646),(1257,136903291977842),(1258,86742604520875811462660118),(1259,124259378307186),(1260,75264192533143952200892568),(1261,11843354684208932642848),(1263,1687648),(1264,3383643),(1265,1292580927314640918),(1266,8117436675131752743052),(1267,16926990787607296603275286),(1268,2580767),(1269,1040449725382910154),(1270,120410416455834),(1273,36574286084320138514333728),(1274,2629943),(1275,12214255663),(1276,2810167),(1277,564565645203929936007949082760),(1278,1876188),(1279,3449175),(1280,586849774873455586068528357398),(1281,26599578080260235488083990),(1282,3088727),(1283,1121528813870317752),(1284,69823878784447326914224270),(1285,8043744286519219970071),(1286,125359158419656),(1287,1117010367546597430),(1288,2892119),(1289,75263602133733207933354120),(1290,14315123807345938333762),(1291,1876156),(1292,118211795427475),(1293,7084265876919165763648),(1294,12987016787981905428497),(1295,136904365719666),(1296,3416411),(1298,136904768684146),(1299,240186664156269352916145717279),(1301,16107618358),(1302,1085494517078286505),(1303,62871780463815627174445190),(1304,120960977617035),(1305,16107421726),(1306,106690950599804599530684447),(1307,13825720350),(1308,8486340029205837258813),(1310,19647110820264355939139598),(1311,116560246309013),(1312,1040445326866129038),(1313,7674777888649368551563),(1316,132505111175335),(1318,1966183),(1319,8486340030308973068315),(1320,9187564043225575850098),(1321,132505715417264),(1322,8855414550312466382990),(1323,16107552880),(1324,1425521),(1325,1966254),(1326,981904030141407378),(1327,786479),(1328,1425504),(1329,134156526518476),(1330,131955691233424),(1331,1040445877024571527),(1333,6494024117452704669832),(1334,8080646800016091431062),(1335,1116998273120780461),(1336,7084382987553988771984),(1338,65289669010057027776749704),(1339,66499000698567076326113426),(1340,846849517572517510034774736902),(1341,1044962121573064870),(1343,13872496542212319518776),(1344,96723216019022085041291296),(1345,14765400237),(1346,455612715245090992391564951686),(1347,1116998267818156087),(1348,114363102060679),(1349,986375739971518560),(1350,571996609764109550677930729494),(1351,8117553784115227156620),(1352,8043645193034236903457),(1353,19647221536763092773609498),(1355,3579078221848289452046),(1356,1085492868750647503),(1357,12215238710),(1358,981886983952621703),(1360,9150449851754554531870),(1361,1026941125658230984),(1363,72845418363038630533013646),(1364,14765433011),(1365,7852499005),(1367,15839494325),(1368,11585073225236054728730),(1369,1103499570611110003),(1370,41377170873505720366056684607464161478),(1371,1085481323139809415),(1372,262466865186225991416331452422),(1374,1044962122311188519),(1375,132506722107441),(1376,1117022462577901683),(1377,981904029939548275),(1378,12654903332112488210463),(1379,66498483964537087903039633),(1380,75264524642111064458494120),(1381,68916704772862492212977809),(1382,986406529451376754),(1383,1040449725315760270),(1384,118211594215559),(1385,12987052816778924843040),(1386,9039895508444775866482),(1388,1085485721589465289),(1389,129756399468732),(1390,125358889902268),(1391,571997215260460429914624344232),(1392,8412701704141543784598),(1393,12987052816778589241376),(1394,8523368657784717525126),(1395,8855148809891133005857),(1396,15839469781),(1397,8117553800061971415155),(1398,105563317084184),(1399,12987016787981636984849),(1400,932353984919879819),(1401,986407080079573106),(1402,9187564043225643262066),(1403,136903694557298),(1404,118211594494102),(1405,8117382631936224346265),(1406,1085494517749383337),(1407,120410617782426),(1408,121510397894811),(1409,27808651491856696322809878),(1410,16926990841650492131688462),(1411,1040449725315375251),(1412,1121528813870252208),(1413,1544788004408262688),(1414,29319698144468883111936022),(1415,132505110650929),(1416,113647919311233919278841905),(1417,69823399137573463825432678),(1418,26599578080272879938953242),(1419,29319698112917294823981070),(1420,10551803340134145040406),(1421,72846304054485687295729778),(1422,114363102093451),(1423,240188176272918688670088126495),(1424,29319845736440270149648410),(1425,12214657078),(1426,15436529718),(1427,64382089016960390979043464),(1428,16926990841650492131721238),(1429,1085494518957400233),(1430,120958427046002),(1431,11806208973589243486237),(1433,55616491349509745386070151),(1434,118761685926023),(1435,136904768422002),(1436,932356186828890247),(1437,10551749296938616537105),(1438,7637771781922016583734),(1439,559615093345517799776568885302),(1440,132505111339181),(1441,8523382168583667310797),(1442,1080950779504238625),(1443,240188176272882659873069162527),(1444,8043712772873949134986),(1445,10551929453568162258970),(1446,289712427268365160154757873716),(1447,1121528813870317737),(1448,1121523315976364201),(1449,1040455772629491847),(1450,1121530463808970968),(1451,1117025213504659571),(1452,136904365981810),(1453,136905037152370),(1454,1540340479806816278),(1455,98967590600800),(1456,9150449853955188408377),(1457,75263639121825537983979703),(1458,8892357580804700209309),(1459,1121523315305160857),(1460,932356186828923019),(1461,1121523315976560841),(1462,69823878784447326914666650),(1463,11584848044703789326362),(1464,10551974491763392094230),(1465,4219253764885110406635521900691482),(1468,29319845722916825340444701),(1469,86441553675610017862246425),(1471,1026941125658214554),(1472,1040450275608510671),(1473,120410818887794),(1475,972895730300936330),(1476,8855419042361449373723),(1477,596758433233301074223644999712),(1478,136349643120727),(1479,8523368657784717566090),(1480,7084252339176946802713),(1481,596756922519140291203741106320),(1483,1292581477406097430),(1484,1292568831210225696),(1485,120410818969754),(1486,284744042757759830836367278102),(1487,19647258443765338347929626),(1488,134155184070813),(1489,12618009843415447429145),(1490,299482382099009004660265329923766229303440),(1491,103673506144330821719752736),(1492,571997215260460432665081200814),(1493,7932816107058786025568),(1495,8412701700842337722507),(1497,1884343),(1498,1017933926738837618),(1499,68312389450507019835555954),(1500,9187559537977016811720),(1501,1085494515601842257),(1502,1117025211356913779),(1503,8523413684433464967302),(1506,66194592298163197122363531),(1507,136353804386393),(1508,1425487),(1509,87418892345390),(1510,1040445877024710791),(1511,125359158263965),(1512,1040450824424702118),(1513,968361341193633816),(1514,1040455773166624934),(1515,8412701699742960402574),(1517,842259452384034912),(1518,8043753311868605218931),(1519,8523377665534265466995),(1520,1085494518957547718),(1521,1085494518957662409),(1522,62870046285209169762017416),(1523,1121520566325100658),(1526,8523422700980582056135),(1528,284752808613717738307371589654),(1529,124259244089458),(1530,1044962120432017577),(1531,4462429720892452689616495507144726),(1533,69823804979453883109982342),(1534,995415927058317345),(1535,75264635367604908268863694),(1536,66496823744058005491163275),(1538,8523422704279586791623),(1539,58033826439365945212018721),(1540,129757137559707),(1541,8080619765770252140577),(1542,29319845686869884500394006),(1543,1950157048700657686),(1544,36574286124867380379582496),(1546,63475173277808086433841299),(1547,8117553798412569755763),(1548,450657930411919904025178538010),(1549,777500097263769101223275757627),(1550,11437499272096421175334),(1551,932356186828841099),(1552,125908511481958),(1553,124807254859944),(1554,9187505489833484804210),(1555,134156593627341),(1556,8412692696942356586638),(1557,1116998272919207993),(1558,1121521666105204940),(1560,1121521666105114777),(1561,1121523865061171353),(1562,136902956515442),(1563,136904768413877),(1564,134155184070837),(1566,132505916514461),(1567,69521130730605173451858054),(1568,127008760782983),(1569,120410080518298),(1570,3894613869526935537662992150954014),(1571,963870386017198219),(1572,113643491624268673533354039),(1573,136903963025522),(1574,8412701698093558743154),(1575,9187541523578440188018),(1577,16376365229),(1578,10551785325185745502233),(1579,130306826453197),(1580,75264524628595319854661746),(1581,1099003118413635752),(1582,1121530462130856089),(1583,53199119357155448965939336),(1584,134156593365165),(1586,8043753311868269699187),(1587,716158662482206859),(1589,1044962122311327951),(1591,9187564043225576104141),(1593,932325396946477102),(1594,1121528813870399654),(1595,1531950),(1596,1035947225669755014),(1597,62871706577752443885592712),(1598,8412701696994047139994),(1599,846849518089030855946956030024),(1600,932325396946477086),(1601,121510196109427),(1602,126453636219014),(1603,7600896314770914394139),(1604,8855274911783164182555),(1605,571993588077137183757495582822),(1607,26296202859679909463449614),(1609,26297162157915841098891286),(1610,986407080079450226),(1611,810742502202261534),(1612,864790096045736000),(1613,864757654882017344),(1614,995415378779332754),(1615,65289410570967669760229511),(1616,1117025214175502509),(1617,1000285777286429109445917474850),(1618,9150287705671201398812),(1619,9150566928848098377817),(1620,981886983817895994),(1621,136905036890226),(1623,74960116241692341310070841),(1624,8412584596254762442899),(1625,6457072074813548388382),(1626,66497856829283426775498896),(1627,1116991675178483832),(1629,8892199937224012447774),(1631,65289410719586457463455889),(1632,981898531710288010),(1633,1121528814205984944),(1634,113260301246494),(1636,1425515),(1637,15436333086),(1638,896308694488260742),(1640,120960306487484),(1641,1099002568590942322),(1642,65288783476248604570755208),(1644,9150688560678224183411),(1647,124806650757288),(1648,1026919682631073959),(1649,1049459124130234482),(1650,986406529921523826),(1651,8412710711340798935190),(1652,120958292951208),(1653,11437499272096421175318),(1654,98967590600810),(1655,927840490828922958),(1657,1884207),(1658,936862535235281035),(1659,10551803340134145040398),(1660,963857191877664907),(1661,75264524642109965081100456),(1662,1035908187906162735),(1664,1080962878159519856),(1665,1035926881885814886),(1666,1085495067438088337),(1667,8412701704137785655410),(1671,11437373169657520111647),(1672,8523382168583599734931),(1673,11806208974138932191257),(1674,981897980074909727),(1675,16107004000),(1676,1966176),(1677,16711983320),(1678,2892057),(1679,7932964726946336424000),(1680,927847086958428193),(1681,1121528813870252237),(1683,708167595791306957865349406752),(1684,71636972158769917806723212),(1686,118211795632242),(1687,1040450275608486038),(1688,1085487920612253835),(1689,8043708259925788049435),(1690,1121530463808970936),(1691,1017931725836279922),(1692,124255217016946),(1693,1121515067424546930),(1694,68916815462319288170643570),(1695,15436562490),(1696,8043618172539877081231),(1697,75264635151416730710327444),(1698,9150512885652569923662),(1699,869293696008462448),(1700,105560230076447),(1701,869295894763380881),(1702,75264045004242751826755698),(1704,136903963377778),(1705,56826044448500371395133588),(1706,284753715345052498618726211606),(1707,66800715464475091397607563),(1708,72846304009446391815987376),(1709,69823878775441777262977166),(1710,708167595791243854139286085654),(1711,66498004475292510776819745),(1712,8855401009271242760281),(1713,9150666030035837517881),(1714,15436726368),(1715,15436316700),(1716,15436824666),(1717,648576623611994127),(1718,136899600736370),(1719,64986551913254707258335368),(1720,11584825526706189361181),(1721,16108011616),(1722,1117024663345430617),(1723,1117010367815032890),(1724,16712016078),(1725,27506087995559712257204238),(1726,26297162157928486757777430),(1727,1040455773166624807),(1728,131956831944768),(1729,68916852360328629752225946),(1732,571997215002210520882378014834),(1733,56825306493165181198278796),(1734,120410617389210),(1735,8486367051903113371681),(1736,58034269170230913495998497),(1737,62871558931738411075223692),(1738,15436611648),(1739,1884334),(1740,126456319918127),(1741,10200932376),(1742,74962293182703809349656776),(1743,1499182),(1744,1425511),(1745,65288783368158364753363089),(1746,8892357580805170086086),(1747,1302574),(1748,9187505488181733982322),(1749,47153494035810483368894497),(1750,96217871876129),(1751,1031429878388105249),(1752,1085481322938507406),(1753,16107651130),(1754,8486322015906839584791),(1755,8523391177432659263695),(1756,7637672709877644050571),(1757,968391028141899890),(1758,96217871810593),(1760,1117012560395837527),(1762,27808651527885493341773846),(1763,126457663193152),(1764,927847086018904097),(1765,79171951271969),(1766,105563720335393),(1768,105563317682209),(1769,14631419994),(1771,7600923335263932358715),(1772,1581102),(1773,1085494517749522601),(1774,1687745),(1775,98967590600783),(1777,4462669911486872350414054800588938),(1778,1687711),(1780,131955221282874),(1781,1080984871143891148),(1782,12886327360),(1783,12886401088),(1784,1499200),(1785,1967609152768158539089066319929359),(1786,106394622747093496196890656),(1787,136903090692231),(1788,1966263),(1789,117269494288334069109948482),(1790,1499249),(1792,6862873374452841963543),(1793,711654510145839137),(1794,62871263855899622390243468),(1795,66801195287020130507800774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc0da82e91bd9 0x4ac43241b5937e 0x7de0dd806b02c6 0x6fc0958bdb1a81) (w 0x2d7c1f181030686 0x7dc2ea874305ea 0x21d401e81410b72 0x26fc20081b503be)) (q (w 0x16ec2de80bd0862 0x11ca0fbc10100f6 0x335420f81430c9a 0xbd45af851f0686) (w 0x1ec01e8141017a 0x8c432414183be 0x33c0dd806b02c6 0x77c0fb81410baa))) (q (q (w 0x10040da8875007a 0x16f405e8431137e 0x506080807b0b76 0x50452982e914c1) (w 0x26fc2188401036a 0x1ec2de85bb0202 0x26fc1748cc88203 0x16f42188a53107e)) (q (w 0x506080807b0b76 0x320465988d30165 0x34406781bb00d6 0x7de4238018836b) (w 0xf40a081b505d2 0x77c4df88750802 0x16f40808431017a 0x381a0a0c07b0b76)))) (q (q (q (w 0xe42328143145e 0xe4466a846f08d6 0xb9c17b8cbb0206 0x1cd20dac3eb0862) (w 0x6f60de84130596 0x6f40da8251146d 0xf840d280bf003a 0x10c40a083eb0712)) (q (w 0x16ec05e81df0202 0x7603d85bd0b72 0x24c46d783e1142d 0x2efa00ec07b003a) (w 0x2f4203dc00317da 0x146449b40bd88c2 0x5061fc80be8203 0x7d20d2c12f1755))) (q (q (w 0x2e4446b41b58406 0x20620dacaed036a 0x6f649988dd03fa 0x132a0facb9703a1) (w 0x7fe05382c30be2 0x2ed469c80e91a0d 0x2b546694295976e 0xa764558295176a)) (q (w 0x16d43c382c119cd 0x32542ae88a70b8e 0x6640ca8b3f1052 0x22ac14a8507017e) (w 0x17ec59241958b46 0x341c6718ad10056 0x2c9215fc5071156 0xafc42683f300f6))))) (q (q (q (q (w 0x2ed418e850715fe 0x1ee41288ab052a 0xa7403d816d0329 0x6561648c9480f7) (w 0x213407382c915e5 0x18742ce8063032a 0x54c45041958a0e 0x22ac60285d082a7)) (q (w 0xb244b2819500f6 0x6560878bf080f7 0x214a14ecdab10a5 0xafe0078865040a) (w 0x224a01bc03702c1 0x2b22160c9df0ac6 0xb7c5038b55068a 0x377c67742df85c6))) (q (q (w 0x1012173c6e305c6 0x18bc3fc42fd86ea 0x276c17e43458ff6 0xd962dc83e686c3) (w 0x21721c7ccc91285 0xeb611d8999064a 0x18dc49f82b90bed 0x17742ed838f1286)) (q (w 0x18d44e843d59186 0x251c2ee85db0a42 0x26021d6c3ad07aa 0x27f21edc3750ac6) (w 0x8e411d8a1706ca 0x3084319890086cb 0xf7e1ea89470c62 0x244a201c3fb1195)))) (q (q (q (w 0x46464b43df87be 0x15742d183fb0ed2 0xf6c4a78d1b13fa 0x8e411d82351932) (w 0x100c1ea89471262 0x248c1d683f71156 0xfcc1c783df06ca 0x8d61ea894714b2)) (q (w 0x8d611a83ed071d 0x25411ccd9110c9 0xfdc0fb423b937e 0x1514502869c86cb) (w 0x11544d48da4871f 0x269c26243ad846a 0x2b9467e43d5812a 0x3ac265809518e6))) (q (q (w 0x37e21efc54d026e 0x2982201c2351b4a 0x3324493881b152e 0x13341f582190382) (w 0x16c029812d0986 0x100c27d852f0a56 0x1f41b2889907be 0x2ae1fb80aa80a7)) (q (w 0xf7c2a6813700a6 0x5fc3b940538996 0x1f343e18d5d025b 0x238c23d8c8a87bf) (w 0x132467983670bc6 0x4b44bb43678a9a 0xd9e1b38d9e825b 0x4dc1b3805f0155)))))) (q (q (q (q (q (w 0x22da055c0530a9a 0x298a1b3c8d5025a 0x269c271852d0a56 0x120c05580950992) (w 0x2eca029c23500a6 0x153409b805315ca 0x231c0bf898880a7 0x33245308bc7124e)) (q (w 0xfdc24684c5099a 0xfc46fb850f0856 0x10c2055c5ff0452 0x24ac21a847b0a02) (w 0x8d401185ff1512 0x8c09480ab026f 0x4245d985ff0452 0x1bcc029836501d6))) (q (q (w 0x7cc33f88748157 0xfac0758df10156 0x8ec26540ab86ca 0x4a600183eb090e) (w 0x26fc0358af10381 0x1c9c0ef80030476 0x18c0e0440387d6 0x14bc201441f80b2)) (q (w 0x4a60948c9d0a1e 0x100e48f812d1181 0x22fc409828116dd 0x28842c788d5124e) (w 0x6b40b886f70e56 0xf7c0f7836688c7 0x107c0e3820d077e 0x18c1fb801908c6)))) (q (q (q (w 0x13b4084847500b2 0xd9467c812907d6 0xfc4287852f193a 0xd9e07580530156) (w 0x237c0f783bf067d 0x7be44c80191992 0xfac0f78cc90fa9 0xab20f7cc1f1132)) (q (w 0x237c463881b078a 0x6b40b883df9992 0xd9c44c801903de 0x424287851507e2) (w 0x14c055812907d6 0x1f3a0f7c0eb06ca 0x133403e85c90e1e 0x641678a430996))) (q (q (w 0xb3e11a8da51132 0x132a1b3c23507a9 0x168c16787870362 0x121c1b38b690b3e) (w 0xb3e0c68c428363 0xfac08485010362 0x3ac1f883650252 0x2ac0f7848700a6)) (q (w 0x29842b181f48363 0x3324265895d00fa 0x1444559852918ba 0x4a427681090362) (w 0x121c44c836519f2 0x2ac0f783f10516 0x6da029c05301d6 0x13b45eb854900fa))))) (q (q (q (q (w 0x164c14584870866 0x52c4df40ab846a 0x10b42f7845f08ca 0x8d41f580ab03be) (w 0x6343938c928157 0x13b4055859f02da 0xa2c243843307d6 0x646648d6a8157)) (q (w 0x4241f880aa8253 0x2ae029855106ca 0x6b20a5c20d1801 0x7340b6814b07e2) (w 0x6c61f8828a835b 0x6b41fb8cc91a91 0xfac2a4876d0dfa 0x6de0f988e0835b))) (q (q (w 0x10cc27681ad0361 0x6b6287852f193a 0xa2c00c89e31ab9 0x26fc21984ed07ee) (w 0x2ac0d683f107d6 0xac09d83650212 0x2ae029855101d6 0xfdc09dccc90ef9)) (q (w 0x3ac029802b0156 0x12b41a384ea80a7 0x24ac0588c311512 0x14c0a1802b0046) (w 0x8d40758511084e 0x2ac2718bb88157 0x16445448511084e 0xac011892b0996)))) (q (q (q (w 0x8d402980eb0286 0x20fc59d87d48157 0x30c40558d50835b 0x132c2c8892b0162) (w 0x3ac0a180230056 0x1482055c23500a6 0x50c54485011532 0x6c611a805301d6)) (q (w 0x174c66483f303fd 0xa40d88ab30d6e 0xac26585911512 0x14c07581430046) (w 0x158c58585448363 0x6c40f7c95d126a 0x5c2768109137e 0x3ac0a18a89099a))) (q (q (w 0x37620d8c0ab00a6 0x1f3c041c1d10106 0x1bf408481b1106e 0x20c3ed41ff8f0e) (w 0x15140ff8563108a 0x1e1c3bf86fd0eca 0x14c00b80ab0362 0x37d2041c10909da)) (q (w 0x4240f780830c6e 0x2a24266801709da 0x2ac02980eb0286 0x1e454184128107) (w 0xa840a689cf07c2 0x6c404181df0f72 0x165c49580030162 0x8c01584cb0b22))))))) (q (q (q (q (q (q (w 0x1e602980eb0286 0x1e42718deb134d 0x132c2c88a891256 0x3ac0a180230056) (w 0xa409b823500a6 0x14c07581430056 0x20e2b1886e80f3 0xac001848d0995)) (q (w 0x10ac02981430046 0x1e607580790a1e 0x24da055cac50a89 0x5c460640b18c62) (w 0x83c0e041b18806 0x5ce0b9873483ff 0xd963798bd50a41 0x13ec6d28507086a))) (q (q (w 0xf5611a80790aa2 0x36941ea889914b5 0x8d403c84fb0aa2 0xf54243836487ab) (w 0xd9603c8507086a 0xd9454c8a891909 0x1bcc5ea84fb01d6 0x141c21a83d5090e)) (q (w 0x13d21b2c23500f2 0x11ec58940238046 0x1d442f186f3171e 0x28ca1eac5510a9a) (w 0x15343a884fd1532 0x8d403c8ccb0aa2 0x31945dc83628807 0x10b611a842b086a)))) (q (q (q (w 0x10b422fc64b0d6d 0x22cc21a852b0bea 0x332c3a8840317ba 0x1e42a8854d01d6) (w 0x117c2fa440386ca 0x4b46b4442d886a 0x11d46de845f9a7e 0x10b412c83f31132)) (q (w 0x10ac43d8b8709c6 0x4b436f442d97ba 0x9620d8c1b11952 0xa41f9825997f6) (w 0x6c41f6872688c7 0x18c0a5825908c6 0x299404a84cb08ea 0x4e443d84cd085a))) (q (q (w 0x13b40848b870052 0x3ac459840300a6 0x14ac297842b086a 0x1e42a6855117ba) (w 0x107c393402986ca 0x11d422f814b83be 0x4246cb889907da 0x14ac297840309da)) (q (w 0xd942a6855117ba 0x10d403c802917aa 0x123459c8c848363 0x2f7421580eb0362) (w 0x2f541b2854d0aa2 0xe8421a80790052 0x1e421a802917aa 0x6c61f98a5a8053))))) (q (q (q (q (w 0x1e42a884fd075a 0x364c02242598052 0x2541b3806b041a 0x36ca1d0c235134e) (w 0x13b42d186df1b8a 0x1482216c4fd075a 0x19a4531445f91ea 0x2c4c495846918d6)) (q (w 0xeb429085e30146 0x10b422f8a5b09fa 0xd942a6810904b2 0xa427e83ad0806) (w 0x104a12cc0790aa2 0x67c35e814d0ba6 0x269c4df87b907c2 0x1e401484fd06ca))) (q (q (w 0x77c07580030272 0x100e11a805304b2 0x10b64df83ed1485 0x120c02c8d930861) (w 0x10b404ac09506ce 0x154401484fd0806 0x3ac001813900f2 0x8d4029825903be)) (q (w 0xe8424185be8807 0xfb452d436786ce 0xd9c4df83ad0743 0xa427e83650806) (w 0xc09c80790aa2 0xd9e12c80eb00a6 0x252201c3e9137d 0xd9a04ac235134e)))) (q (q (q (w 0x9640ef80950806 0x14c07580030272 0x1e401484fd0aa2 0x8d454c8a8880a7) (w 0x3ac0118c8484b3 0x14c1ea83650aa2 0x8e03c802909fa 0x150a014c42b1bd5)) (q (w 0x8a029c5cb1422 0x1894560407987f2 0x6a405c8497061e 0x3f40198069078a) (w 0x1b9438c86dd0e96 0x1c0c37f86d3069a 0x3d429382ff01ae 0xefc149833708b6))) (q (q (w 0x5240a3835504ca 0x1bb4392831905fa 0x1db43b286770e7e 0x24ec2a287b1071e) (w 0x13b40848b8d0746 0xdcc49788ed10c6 0x4445387f311ae 0x46075853f027e)) (q (w 0x1644294834714c5 0x12b428a851112b6 0x96429483468067 0x164464e4069895a) (w 0xce55980328173 0x1a0435b849d14c5 0x3ac05c80690066 0x3ac29f813f0022)))))) (q (q (q (q (q (w 0x2efa008c07908ea 0x13f421a86b107f6 0x24d43178937075a 0x5c0998551034a) (w 0x4603c80230022 0x8c09983fb17f5 0x1334585403380f2 0x3d6544854501af)) (q (w 0x42400b813f178e 0x3f603c80eb09da 0x329c2d481c71949 0x10142e585c9077e) (w 0x2f2a0d2c7370efe 0x694433835519e6 0x13ec246806300b2 0x2a6426d852f0a56))) (q (q (w 0x365a0d2c235099a 0x10d401981a50b0e 0x8c07e85510212 0xeb447a8c848067) (w 0x154401984fd1532 0x3ac07e81330a9a 0xd1a019c2350046 0x4401984ad0a9a)) (q (w 0x14b45aa822481fb 0x3f409f82590a52 0x1e401180eb0066 0xd1c42440338022) (w 0x369a07ec7830b96 0x1f0407e873d074a 0x28426484cd09c6 0x4cc2a68551109a)))) (q (q (q (w 0x1e401180eb095a 0x4fc2b280f481fb 0xcc3f280fd002e 0x1e407584ed0212) (w 0x1a409f40338022 0x1f82034c07901d6 0x1aa41d4884d06e6 0x1a4099854d0aa2)) (q (w 0x3ac019836b1856 0x30aa019c0790046 0x1a611a836b0e0e 0x23942b68a8d1b29) (w 0x13f421a8069068e 0x15443a9892b075a 0x286c00881090a9a 0x1fa401180eb095a))) (q (q (w 0x1a603c8033113a 0x15945d180d71511 0x22740348017027e 0x3ac27680330fd2) (w 0x296a008c01100f2 0x44011803387f6 0x10ac240850e8023 0x23040bb858e80d3)) (q (w 0x4206bc91f102a 0x20a008c02307de 0x249c40d895d0b52 0x107c6a88a611992) (w 0x123429783fb03aa 0x13b43c285150a1e 0x2e403c801708ea 0x8c008812700d2))))) (q (q (q (q (w 0xfec09d406981d6 0x48c03484870107 0x4601180eb0022 0x8c0eb81db17ad) (w 0x2e60088069846a 0x10cc2a88549002d 0x25a207ac4ed0212 0x2bd43be81ef0142)) (q (w 0x4241fd8a5b1992 0x1e14008802309da 0x109c2268515002e 0x154407580b90a1e) (w 0x132a05cc0790056 0x8c00880b903b6 0x3ac04180228023 0x1bcc09b848c8107))) (q (q (w 0x294015892b0996 0x25b2015c0230106 0xfec1f7808709c6 0xac01180110246) (w 0x107a015c0831512 0x138456580450a5e 0x24ac1f78087036a 0x311c2a884cb0992)) (q (w 0x28400881df00f2 0x11611a80230056 0x237a041c4e30065 0xfbc1fd8cc91b96) (w 0x20e00880230106 0x2a42034c48700d1 0x288406b8cc9011e 0xfbc1fa876700da)))) (q (q (q (w 0x11d420f83fb01ea 0x20c29784c70992 0x49c034850f193a 0x13b401580a1008a) (w 0x440ef802301d6 0x15cc4d2401180f2 0x365a011c2350a9e 0x50c00883ed1702)) (q (w 0x25b2015c3eb0006 0x120c107821113d6 0x8a022c23500e2 0x15cc1d6804500b6) (w 0x53c0ab8155130e 0x50c1f6802b0a9e 0x8d41f580030272 0x116289801a8057))) (q (q (w 0x712034c8a30031 0x3772036c0711aae 0x2f2442c402b8056 0xfb4015812b00e3) (w 0x20e1ee84e680f3 0xfac03c81430596 0x18fc6814079846a 0x338466f814317aa)) (q (w 0x8d41c883eb000e 0x1e41f680190106 0x10ac2db804480f3 0x23e11a84308107) (w 0x2832050c235130d 0x8d42aa40b9846a 0x3d611a89a481af 0x2a006c2350019)))))))) (q (q (q (q (q (q (q (w 0x8d4003400b846a 0x3f611a8c2c800f 0x3092091c2351771 0x8d44b34137846a) (w 0x4fe11a8c588277 0x30c20a7c2350b65 0x8d45704155846a 0x5de11a840c82af)) (q (w 0x166a0d2c235179d 0x8d443f41d5846a 0x76e11a89a283af 0x1e8a0f7c23517ad) (w 0x8d46264225846a 0x99611a8aa284b3 0x30a2187c23516fd 0x8d45b64319846a))) (q (q (w 0xd9e11a8a9886cb 0x339a1d1c23515b9 0x8d462743a9846a 0x100e11a8d0687ab) (w 0x356a206c2350921 0x8d463e441f846a 0x10c611a8802885b 0x3672226c2351b49)) (q (w 0x8d46c1445f846a 0x11ae11a8d8888c7 0xc82200c2350801 0x8d42684321846a) (w 0x11be11a8d3c88db 0x2ad2108c2350421 0x8d43bc4473846a 0x124611a89a68907)))) (q (q (q (w 0x338224bc2351411 0x8d406344a1846a 0x12ee11a8bae818f 0x762268c2351751) (w 0x8d416541d9846a 0x134e11a87de8597 0x3532270c2351b51 0x8d45b244e5846a)) (q (w 0x114e11a845289cf 0x21aa274c23509d1 0x8d458d44eb846a 0x13de11a871489eb) (w 0x2b2227ec23515bd 0x8d4124450f846a 0x145611a8cb08493 0x115228fc2351109))) (q (q (w 0x8d41484455846a 0xb7611a82dc8523 0x6aa293c23513f5 0x8d414a41ab846a) (w 0x8d611a82de852b 0x2cbc16fc96f1631 0x20da0f2c1e50232 0x13b44e945378346)) (q (w 0x4344f388a68a73 0x2f43f9838d047e 0x5fc1b5890f16d6 0x13d400e845302aa) (w 0x20dc69a860918c2 0x18e40d18937068e 0x32ac25389df0c5e 0x24d448f8681008e))))) (q (q (q (q (w 0x7841cf410d9182 0x15f42308cc907da 0x8645d241e1926a 0x55429a87630e66) (w 0x19ac61389b316be 0x68c1f6893708a6 0x24d466489df0c5e 0x1a940f086810d4a)) (q (w 0xe361a083a70d02 0x24d41c686091a2d 0x235c0f28536871b 0x183c35281e10726) (w 0x4342dc80b9102a 0x229c340838d008e 0x19c2086c3a706d6 0x4342e8866f01e2))) (q (q (w 0x31e2078c681074e 0x44697410d8a96 0xfb466441e19702 0xe4e31c88e6871b) (w 0x31bc1cfc0fd03c1 0x129e1f98cc8874f 0x46429bc3fb105d 0x199c3cc876b082a)) (q (w 0x106e20c841b0612 0x344c29e83ab12e5 0xeac202453d86e6 0x25cc47681f31696) (w 0x182459b43ab919e 0xeac1b5837511ee 0x1db439f86fd0e4a 0xaa44178119082a)))) (q (q (q (w 0x22e41c688cf0836 0x23aa154c4a71992 0x7cc5a1807d1af6 0x28447684db1256) (w 0x7842208419082e 0x25fc34e88f68757 0xb4437c8a510bae 0x1f1c1808309058a)) (q (w 0x27c193879d1392 0x190c20e885500fa 0x7842ae8cc90bc6 0x23a41d587eb06e6) (w 0xe4c25388b90552 0x203220ac38d119e 0x8640b6816f0542 0x14d426684e31312))) (q (q (w 0x24ac26481d50a62 0x23b420a831901ea 0x72c0f0855d0882 0x105c085812d11d6) (w 0xeac3f581eb0832 0x129c45c82a911d2 0x14dc1c688cf0726 0x6240e141eb9992)) (q (w 0x7ac4784219829e 0x23bc31b88f083d7 0x18bc47841eb83d6 0x23c20f5c1eb11e6) (w 0x16c409142a19992 0xc662808be68553 0x7ae0f583f7113d 0x3f21c9c3f71991)))))) (q (q (q (q (q (w 0xeae3408d51184e 0x220a20ac3c51ae1 0xa9c15041eb83d6 0x5f40e741eb83d6) (w 0x6c1d5417d8116 0x105e5cc81cc8543 0x175a20cc97d039d 0x106e34e869b0cf6)) (q (w 0x23a0abc50902ad 0x13fc330441d89f6 0x6760ce81cc894f 0x25ec50e44ff82fe) (w 0x16945a64531840a 0x344229ac1eb0b4e 0x1c8451e41318262 0xa9c52d453783a2))) (q (q (w 0x82610484ee8a7f 0x2b3a277c3bf075d 0x2d1447045439692 0x7842bc83628a93) (w 0x153e345808e8a9b 0x207442081e7126d 0x1b8c68885208aa3 0x2384100837a8aab)) (q (w 0x358a2afc84107da 0x2d2c597891903f6 0x1cbc39486d70e6e 0xfb44708ae7082a) (w 0x39c0b6855f0ff6 0x20740c8884101de 0x65c46483090312 0x2d2c48c41fb9162)))) (q (q (q (w 0xad615a8b9e8acb 0xab467b857b8562 0x2074464884102da 0x238457381970402) (w 0x15fe00c81890322 0x2584470820105f9 0x6240cb8d6d07da 0x1bd439b83f71162)) (q (w 0xfdc48c88b11696 0x39c0b68a5b0aaa 0x7ea2aac1911082 0x27545a541fb87ee) (w 0x22c448c83090232 0x15fc45183eb1a22 0x39c0b681fb0032 0x65c46481911082))) (q (q (w 0x6242a885550a42 0x98c06e41978322 0x1cfc36c8407080a 0x24dc4ba830a81bb) (w 0x25841bc85a312c2 0x7b449b41fb8ff6 0x274c0fd42639082 0x1fec339867704c6)) (q (w 0x100c097812101d2 0x7ee28681970b3a 0x2382074c0e913a5 0x1bf439f853d0742) (w 0x210229ec7870e4a 0x35842e3853d0066 0x65c2ce85a30ff6 0x7ec48c88c90a1a))))) (q (q (q (q (w 0x10e4290453d9162 0x12cc0a789070992 0x2d2c3d48c8900fa 0x13da2aac4cd1082) (w 0x322419888e10736 0x168c4a28871103a 0x36340f589371192 0x30346c68c888aff)) (q (w 0x15522c3c8410b46 0x210408c85870afe 0x2bfc49b853d0066 0x246428681970b3a) (w 0x284a29ec8b103f6 0x7cc3eb88e1007a 0x24dc0aa80ff03e2 0x1544131814f0ff6))) (q (q (w 0x14f40ef80331082 0x14340cb859d15fe 0x14340cb8d8c84c7 0x2c644c88ad28a7b) (w 0x24dc29e881d0aa2 0x14340cb859d0b46 0x210408c89611192 0x80229ec1fb1232)) (q (w 0x22c447083611b1a 0x16742d183ef12c2 0x14f448c850d032e 0x98c45881fb126e) (w 0x14f61f7853c83f7 0x65c6c6858b03f5 0x14f41a788e10a1a 0x6c46fc88b104c6)))) (q (q (q (w 0x98e28689d283f7 0x254a034c3f700d1 0x17342f3823f0bf2 0x59c33383590de2) (w 0x10cc2ae87950daa 0x210c0fa86f70df2 0x24da29ec1190f52 0x1429e855583e2)) (q (w 0x246407284ed03f6 0x3ac1fd88410a12 0x22240fa40e58fae 0x3ae48c87fb03d2) (w 0x3941b58555191d 0x46427687d701d6 0x142448c83fb1082 0x27c24b852081cb))) (q (q (w 0x39628180e501d7 0x2af20f4c59103dd 0x9142648d7d08d2 0x1204047844f0872) (w 0x29343a781e90b3e 0x1fc36384350a42 0x1f5c072807d0102 0x7ec43880d301d6)) (q (w 0x46428184ed095a 0x24640cb83fb1082 0x22c2072c1eb0a12 0x2322072c0e507ee) (w 0xfdc458830907e6 0x363452d81fb01ca 0xfec52b40e5832e 0x65e644855e81d7))))))) (q (q (q (q (q (q (w 0x1cbc2a686d70ac9 0xfb447084150a42 0x154464481970ff6 0x3ac42080e5103a) (w 0x23240fd84350612 0x37e445840e594ae 0x4841d440e581ca 0x296c1f980e481d7)) (q (w 0x10520cbc6e301cb 0x34020f4cb7113d2 0x1eaa0fdc3970722 0x2740ee424585c2) (w 0x76c290420b8416 0x23245c48b9c85c3 0x23417f85388753 0xefc2ae88c9075e))) (q (q (w 0x1a040238d511742 0x1bdc39585a3135a 0x1b32240c6f913fe 0xcb412e84ed1b8a) (w 0xbfc202840913a6 0x343c32788e1051e 0x1e441b5839b1a02 0x25144388af70e12)) (q (w 0x1cdc37c86d50232 0x15744448b4b0dea 0x1bd43bf84810b8e 0x246449b89291696) (w 0x34ec01d8d00851f 0x350a0b5c39b02d6 0x145468083170d0a 0xcb41788e04865b)))) (q (q (q (w 0x5ac0aa807509ba 0x3fc1f680191146 0x1f5c40e839b1a96 0x7c40f388e10ff6) (w 0xa3c0ef81f303da 0x22c449b819701a6 0x5ae01988411bf2 0x32d2178c3e10425)) (q (w 0x1dfc2e385a307c2 0x1f5c0f88b4b0dea 0xd32196c7a1103a 0x145468083170d12) (w 0x83c07f832d05e2 0x5ac6ba87a1103a 0x22c40cb8929126e 0xcc42089191bf2))) (q (q (w 0x104c0738d52862f 0x8c46a583dd150a 0x83c07f8005062e 0x5ac6ba87a1103a) (w 0x22c40cb8929126e 0xcc42089191bf2 0x171c1978534862f 0x11444bf877f0d36)) (q (w 0x262432786f90dea 0xcb608c8b4b162a 0x39c236803d0349 0xbac03981c9037e) (w 0x145419681f10fae 0xc5c1b5839703f6 0x3fc4b08945041e 0x5ac6ba87a1103a))))) (q (q (q (q (w 0x22c40cb8929126e 0xcc42089191bf2 0x358c0f9832c83f7 0x2584458894511c2) (w 0x7b41bc832c862f 0x35d418b81fb0ff6 0x251448c816b12c2 0xcc42081971252)) (q (w 0x5ae6fc88b1126e 0x171c19784570a69 0x25fc3bf869b0d3a 0x262459486f90dea) (w 0xebc46441fb839a 0x14d417f89c3066e 0x172c33b84570ce6 0x25fc3bf869b0d3a))) (q (q (w 0x1bdc37c86f50e56 0x142c4a28009000a 0x24a449b896102d6 0x1fc26c432d832e) (w 0x1d04142875b02fa 0x5f60f585a51bf6 0x5f426782e1120d 0x24a44a288710b96)) (q (w 0x5f603e848f0212 0x17943718b1312a5 0x19dc33982ff06a6 0x1c944bf869b0d3a) (w 0x1f40be87870f02 0x28457c832d039e 0x142c08485570ae6 0x25840fd810b0ff6)))) (q (q (q (w 0x25140cb8929126e 0x37e445880331082 0x123c23f417d82d6 0x1b4405089b90eaa) (w 0x1342ab80430ff6 0x1634084810b022a 0x278448381cd039e 0x1e1c3bf84af0dfa)) (q (w 0x24a443880d30b8e 0x65c49b80331082 0x12ac05042e183d6 0x48410785571bc6) (w 0xf8435e87fb07d2 0x26b40be8d6306f2 0x65c00482e10b46 0x142c45889370066))) (q (q (w 0x5f66fc896102d6 0x1f5c03a85bd13c9 0x4842ab80a103e2 0x1fec07f816b0a16) (w 0x23840f3881d03da 0x24dc019884103e6 0x155a0bec17d03be 0x15744ba81e78242)) (q (w 0x5f60b5850b02fa 0x142c2ae80e90aad 0x2382074c17d02d6 0x11c1df83e106f6) (w 0x20743bf85c70b46 0x42c0e687050dea 0x15e40f342e183da 0x5f407482e10ff6)))))) (q (q (q (q (q (w 0x37e4458816b0a16 0xcc42081971252 0x142c0794033926e 0x60f5800081d3) (w 0x16ba079c1eb0d9d 0x7ac3a4416b83d6 0x79e0f58a1482fb 0x108a170c1eb0e95)) (q (w 0x7ac361432d83d6 0xcde0f586c6865f 0x36a027c1eb009d 0x7ac14240db83d6) (w 0x87e0f5821e850b 0x2682110c1eb0441 0x7ac0cd434d83d6 0x108e0f586c88337))) (q (q (w 0x37ea198c1eb0661 0xe6c38441eb83d6 0x1e1c607867288ff 0x6a42e344818cee) (w 0x1bd4374877f028e 0x42c1bd8c550df2 0x296a247c1f306e6 0x142c3ab84978146)) (q (w 0x1d5a267c1db0086 0xfcc01644d98146 0x5c60e58170805b 0x3272015c0090055) (w 0x12b468a4045808a 0xab42bd81ce8a2b 0x1f5c2488b1c8a6b 0x238442082010532)))) (q (q (q (w 0xfdc00c816d07d6 0x6341f587270c6a 0x641f883f90a02 0xd9c263420187ee) (w 0x1404243805b0402 0x14041b2844c8403 0x33da226c4870b42 0x14e60b783c5055a)) (q (w 0x366229ec63f1031 0x3e40fb853d0a72 0x11342dc80190e4e 0xfac0f7807d0146) (w 0x121c2cf83f907e2 0x113624381ee81f3 0x25aa07cc0f9092e 0x125e07c805b090e))) (q (q (w 0x20fc3ea829911bd 0x80424b82648a73 0x75207cc48701f2 0x11040f083ad0a52) (w 0x8060c985ea83ab 0x5b414c86350fad 0x271c26142018402 0x10bc00880b908c6)) (q (w 0x2432e85a10b3e 0x154a14cc0f9090e 0x2e421b84c908ce 0x18d447043ad9906) (w 0x124456d83bf0402 0x2c744b581d906ce 0xeb42cc84fb0e4e 0xfe407c83eb090e))))) (q (q (q (q (w 0xa6402d818d0032 0xeb666485388403 0xefc5318d310e4e 0x641fc83eb0d76) (w 0x14b44ad818d02da 0x3e41008599182e 0x2e207cc299090e 0xa6402d80f912d6)) (q (w 0x1af207cc3f7090e 0x13ec0ec8aaf04ae 0xfcc4b582650172 0x3e403083ed031a) (w 0x28c0018487159e 0x806051848703de 0x1e4c1cc8b8d1405 0x4644f18b4a84af))) (q (q (w 0x4fc57580d48533 0x256c1ea4399895a 0x2e41cc81230946 0x28c263896b04ca) (w 0xfb40c98201090e 0x29bc02082568733 0x1af451983e70462 0x25ac0ec8491155e)) (q (w 0xa400b8143098e 0x14c50188368053 0x8cc5428351171a 0x14bc35d838b0682) (w 0x34c41b382170a5a 0x99405c84ed0052 0x133444c843312d6 0x5b424380a3098e)))) (q (q (q (w 0xc00481430332 0x6340c983ed0e4e 0x3e410080170732 0xe1413b81648053) (w 0x2112020c5290a5e 0x28aa029caa1188a 0x206a0a1ca330232 0xa40f741998c5e)) (q (w 0x12ea014c4870146 0x121c00884c3138e 0x168427d8463089a 0xa46cb41ef890e) (w 0x8041b280248403 0x2432e802901f2 0x16842cf852b03de 0x34c43dc4025890e))) (q (q (w 0x7be0128193031a 0x640f786350aa1 0x940c9818d0052 0x64c01481f683df) (w 0xa6454d4231804a 0x5b4014826509da 0x7bc265843312d6 0x80456780170462)) (q (w 0x9407c805b090e 0xa6283859c804b 0x3e61ba87890d35 0xecc1e083c30439) (w 0x73c37b872b1562 0x21420341ef8612 0xdcc08583a8810b 0x1cac31183b28403))))))))) (q (q (q (q (q (q (q (q (w 0x13cc118c6f7025a 0x153400b81191696 0xc241a78959086a 0x4240ed828a84af) (w 0x876025821c84ef 0x10d4290854d0dc5 0x193c14582010ff6 0x80646483091712)) (q (w 0x186214cc07f0509 0x1b2a1a0ca2515ee 0xfec6d64385865e 0xfbc0fb4399828a) (w 0x37440f6839903ef 0xe661cc8cc9028a 0x1f520fbc3ed03ed 0x33240fbc1f703e2))) (q (q (w 0x10e400f43a987da 0x6de0db884087ab 0xf9e45b81f31055 0xfce03983e50391) (w 0xc241bc810b1651 0x2ac44e682fc889b 0x121e14281ea88cf 0x125e1f181a50d1d)) (q (w 0x367a251c2f515f9 0x5fc45b42c7858e 0x15dc0d244bb91aa 0x4ac01a834289f7) (w 0x14ae2b481a48687 0x1f8a296c5710d05 0x298229ec39907da 0x14f629e855187da)))) (q (q (q (w 0x271c0d042f185e2 0x33c0d582cb00ea 0x5640a68c5f0192 0x686209819f020a) (w 0xfce07f83f30019 0x1ac04784370165 0x35042ac81c500ea 0x4140ae814d004e)) (q (w 0xe441f9819f0342 0x2ce1f083ed0826 0x8b40e4815d004d 0x1e466c414d80e6) (w 0x18d42dc87570d76 0x1c14a83ed0032 0xbc41f581ab19be 0xf8420983910736))) (q (q (w 0x5320d0c53d03be 0xd42148c5f029e 0x271c068414d845a 0x7140df814f02b2) (w 0x1cc0a6802b031a 0xf84209853d0342 0x15dc65f414d83be 0x53409080ff0432)) (q (w 0x5360ef853d07c2 0x11b4077815f0aad 0x340398de31b16 0x686004812101fe) (w 0x31ea0d5c52b033d 0x6ac050815f0276 0x124406841ab833e 0x155c05981bb008a))))) (q (q (q (q (w 0x6ac082815d02b2 0x11620983910342 0x1e411685191a01 0x684022812b0056) (w 0x77c29e84130722 0xfa41f0814d05e2 0x1e60958b32808b 0x30c05085bd01c1)) (q (w 0x40c0908d6f02ca 0x59427d81c88167 0x2cc117802b00d6 0x1e61c8810300f2) (w 0x14f403c86351a8d 0x114172801903be 0x2e453b404587c2 0x2594579843d0242))) (q (q (w 0x380c49a40798a0e 0x1141f680190c76 0x76c01181e0808b 0xbec00e8cb48047) (w 0x104c08182370466 0xe4402287b907b2 0x2ce1f681df0a7a 0x4ac1658037000d)) (q (w 0x4840158172806f 0xae02287b90a7a 0x104a061c3e91539 0x5361cb816104e6) (w 0x1dc2938ccd01ad 0x5cc077814d001a 0x72402a80c30056 0x1ee429e81df0386)))) (q (q (q (w 0x1ee41f080b3008a 0x6240b94055808a 0x10b2061c7b9031a 0xfc06181ff0a0a) (w 0xac2058a8502c2 0x14f40ef83dd006e 0x15405980450f72 0x84536808e807f)) (q (w 0x1dc05081630072 0x724061812b006e 0x77c02a803f0386 0x2cc02287b90a7a) (w 0x15dc0958c9e8043 0x15dc2328558806f 0x1143dc853d034a 0x58a01fc02b0042))) (q (q (w 0x77c015803f09f6 0x8402287b90a7a 0xac01b81a48057 0x1ee429e81df0042) (w 0x7c45af4021808a 0xbcc1768cbb0fa2 0x1c00581728057 0xf840378413072e)) (q (w 0x1ee41f580bf03be 0x8407f80b30056 0x40402287b90a7a 0x282010c0450752) (w 0xae579850718ae 0x3722010c3ef0041 0x29401bc0210c82 0xfe1fd8019012e)))))) (q (q (q (q (q (w 0x1162ac8ac30ab5 0x23743e982051265 0xfec01b801880ab 0x33c25280c8806f) (w 0xfc0eb8de480df 0x10fc53a403f8266 0x1d4039808f000e 0xd401380ca80ef)) (q (w 0xfc01089bf03be 0x29601f802110ea 0x2ce01f802110e9 0x5a40b1810500ed) (w 0x4ac4df80350686 0x840ef80a50166 0xfc0108727007e 0x2966c7893280ef))) (q (q (w 0x2f22059c3e71181 0x32c04d8d210132 0x28403a81df006a 0x1dc01089bf0e4e) (w 0xfc0108875007e 0x26601089be80ef 0xd443a40c3807e 0x30e01f80210186)) (q (w 0x9c4003829b19a1 0x23c037834302d2 0x58c08280270852 0x1c9c43a80c30256) (w 0x77c01089bf00ee 0x2cd40478083007e 0x41424880050852 0x30c0ef812b02c6)))) (q (q (q (w 0xfc4df872710ea 0x1522002c0770042 0x348420080078c66 0x21d400285730922) (w 0xfc0108077137e 0x14240c48c0a800b 0x8e2013c0210e4e 0x1c9c0028027059e)) (q (w 0xb745e4403f8042 0x3484047803d0192 0x17c2428103020a 0x16e4035814b004a) (w 0x140ef80270472 0x844df872710ea 0x6440ab4027807e 0x82c038403f825e))) (q (q (w 0x3c5768bd307f6 0x219442982050406 0x9c01f80050042 0x77c0938bc4801f) (w 0x2bb41cc86ae80df 0x1bc01283fb0032 0x3e0138021001e 0x774048829d10c9)) (q (w 0x3c0da81f9024e 0x77c01f80050042 0xa74545400f804e 0xfc0078193030a) (w 0x3e0028021004e 0x18fc0a8851f0379 0x7e41fd80190c82 0x297c01081b5024e))))) (q (q (q (q (w 0x782013c3fb0032 0xe64576403f8aba 0x1be0d18021024e 0x8241fd8da10e99) (w 0x2740378c670a3e 0x1be01380051bca 0x36e2038c18112e1 0x10d428540778306)) (q (w 0x18fc02a804317f6 0x640108005069e 0x1443281410107 0x21c093807707f6) (w 0x301a04ec1df0042 0x2741fc80bf0106 0x140ef83fb00ee 0x20e0108087024e))) (q (q (w 0x140ef81810159 0x21c0938005057e 0x10f40d2409d8042 0x274004844b008a) (w 0x49c00280830036 0xda022c021010e 0x18fc02a403780de 0x10dc020808e80ab)) (q (w 0x140ef81770aae 0x152020c0a1024e 0x1c424f84a513d6 0x1dc00c8041057e) (w 0x49c022803707f6 0x77c013806f010e 0x9e00780050042 0xde1f283e30015)))) (q (q (q (w 0x10601080270249 0x9c01086391a41 0x3542022c0211b9a 0x97c1c140558af2) (w 0x29431881b680df 0x294058802103c2 0x137427180a103c2 0x9c0108875137e)) (q (w 0x27c00c40418082 0x1de016801880e3 0x264318863f0a92 0x20e0108027014a) (w 0x84690863d0149 0xda041c083004e 0x2b1a01bc0cb0076 0x28642ab808f01de))) (q (q (w 0x15a2043c12101fe 0x2c1c02240998aee 0x23c0d280750382 0x48401381df0132) (w 0x26fc07f80831432 0x8439380270042 0x2f7c0d24045804e 0x8400787270036)) (q (w 0x266013808303c2 0x78401080071a41 0x3482003c0270106 0x3504694409d8c66) (w 0x2b6177830d0cae 0x350406682e91791 0x128c00540b18382 0x1c05680b10206))))))) (q (q (q (q (q (q (w 0x784690804103be 0x14022823900d6 0x8401389bf0e4e 0x1e041800f0132) (w 0x357c0e48d4102b5 0x6944df872703be 0x1ac00785770082 0x1c9c00280450472)) (q (w 0x840138007137e 0x24c5e48d20800f 0x1402282390476 0xdc0108027137e) (w 0x26fc11c806b000e 0x840ef80450e4e 0x21d40208027000a 0x2f92003c021004e))) (q (q (w 0x8e401e8ce500be 0x2b3457f80eb029e 0x77c0c785070052 0x26fc3938875000a) (w 0x3a2007c0070042 0x8e44e1818701fe 0x1c9c43a8007000a 0xf5c6af40278042)) (q (w 0x19c11d80378036 0x62c0078009000a 0x1c4df802700d6 0x6fa01ec0210e4e) (w 0xda020c103079e 0x9c410881050922 0x2c01d8a6b0196 0x104007828700ba)))) (q (q (q (w 0x9c0c589bf00d6 0x1c01088750e4e 0x414108403783be 0x32424482710922) (w 0x23a022c03b0196 0x6c0828095086e 0xf4c0e281bf00da 0xf402f80450016)) (q (w 0x62c0358041006e 0x1c0ef800f004e 0x844df872710ea 0xfc419183bc8017) (w 0x8e40c58287001f 0x8dc03983d30fb2 0x21d4003800503be 0x2c01089bf0e4e))) (q (q (w 0x1c020800e804f 0x2400583d703be 0x8443a87270316 0x18ec6e6400b800e) (w 0x1c00582890032 0x9c4236400b8042 0x704006803b1ade 0x61c09080ff0082)) (q (w 0x140ef800b0472 0x26fc3938875000e 0x129a005c0270042 0xec047800d0626) (w 0x61c09080ff0ad2 0x1d411c80a10a4e 0x26fc013800b00d6 0x840ef88750e4e))))) (q (q (q (q (w 0x1c1fa8007000a 0x1e32088a0800b 0xb141668d0512b1 0x366f28dcc8017) (w 0xc1bb844510e5 0x61467988950007 0xfec00c809708f2 0x237c6e581fd1036)) (q (w 0x3e6e681df1ba2 0x1884553849719d9 0x77c6798a5b1482 0x2441fd800d0032) (w 0x206c6e6800f0efa 0x3646f8dcb03fa 0x4740c0820b1129 0x206c1fd8019001a))) (q (q (w 0x37346e88dcb03fa 0x3e1f0800d91be 0x104c17282f714b5 0x1cc67683910043) (w 0x34007821303be 0x3c0ef8020804f 0x57c3fe4037801a 0x16c3be403b8276)) (q (w 0x19ca01ec0cd12aa 0x231c4e2811919d6 0x22bc0c1818b107e 0x234c62f404186d6) (w 0x19dc020877d006a 0x1e04392897f0d36 0xf426685c50f0e 0x7242d18b010076)))) (q (q (q (w 0x9c1f581df1b16 0xe6c4ae856306d6 0x33b417580051066 0x3c10980370722) (w 0x10043714035801a 0x4140ac80d10922 0xe4467682eb006a 0x3c10981df006e)) (q (w 0x14aa01ac027001a 0xe4467682eb0076 0x362c07380210426 0x9c01a80ff01c2) (w 0x3e00681df001e 0x7b4010c3ef107d 0x7dc006800f0ff2 0xfbc701400f801a))) (q (q (w 0x33b2007c00d001e 0xfa44634027815e 0x7841c48520806b 0xde2bc8c331af2) (w 0x377201dccf31bb1 0x225201ec03b03c2 0xfac1f6801909a2 0x10601e8573086a)) (q (w 0x15dc050803708bd 0x1044818041007a 0xde0208951149a 0xf64a883ed1b41) (w 0x22bc057836919d9 0x8a2020cddb07d6 0x10c0ea80650242 0xfb400c88950046)))))) (q (q (q (q (q (w 0xfac14a83a10a0e 0x28426d8040808b 0xf401b84f503c2 0xdc02283a11bba) (w 0x99a01bc3e9007a 0x257433b80db0c8a 0xf843c780470d76 0x146c2d185a702fa)) (q (w 0x1dfc22885450b8e 0x262458a897f13fe 0x26bc0bf86f90dea 0x1c1440d83e9118e) (w 0x245c08c800f1282 0x20fc1f588af006e 0x257201ec92707de 0x1574022c56308fe))) (q (q (w 0xdc48b85e3007a 0xf1c37b403b8076 0x231c4d7817f1b8a 0x249c01d84f307d2) (w 0xdc48b8119001e 0xfbc41f83eb115e 0xd641598dd88077 0x1be439586d50766)) (q (w 0x4640078b4b0dee 0xfbc41f8037122e 0xfac45788c70612 0x1a441c4862c807b) (w 0x1aec08282a50956 0x2bec0e181c50d7a 0x5bc40d820f07c2 0xfbc41f803d02da)))) (q (q (q (w 0xf24037403d918e 0x2ac4182835915a6 0x1bd439586d50efe 0x2dc43bd86f70df2) (w 0x168c2dc881b02de 0x3c4a0886d007a 0x245c08c814507fe 0xec1f7883f006e)) (q (w 0xfac45788c70612 0x13242198bf0807b 0xd2202dc4cd0b82 0x2342e58451002a) (w 0x323c024811917e2 0x1c8c3c1876b0c9e 0xf202ec30912e6 0x1334020403d87d2))) (q (q (w 0x2624020ca5b19e6 0xdc48b8119001e 0xfbc41f83eb115e 0x17e00c85a3007a) (w 0x296c6798c41156d 0x17c0b68d8d0cd2 0x190448280250efa 0x643d78a01011e)) (q (w 0xfac4578119001e 0x1aec35e83ef107e 0x25742b1833f0076 0x168c01e83e1008e) (w 0x1961f68037122e 0x19440d816f00bd 0xfbc41f83e9118e 0x35444ae405f87da))))) (q (q (q (q (w 0x168c02f855d0ac6 0x17e01e8037122e 0x10841f68a790031 0x43a7875f09f2) (w 0x12400a80df066e 0x1ea45a585450a8e 0x1e1c3bf86fd0eca 0x464007886d0b8e)) (q (w 0xfac4578037122e 0xf42c283ef107e 0x245a000c05f0076 0x157401e8037008a) (w 0x120460840018002 0x110c3be40378b8e 0x942ab85590a12 0xfb41c48a5a8077))) (q (q (w 0x11637e81ac807b 0x5aa024c49302d5 0x1cc422c84930a46 0x1e940a485cb0b8e) (w 0x15b41bc86e70efe 0xadc4e4802080bf 0x17c37a886706ae 0x6400789410b0a)) (q (w 0xf44ae837907da 0xfac45780010ff2 0x1bd45bd802080bf 0x22bc00087f9001e) (w 0x19602f892707d6 0x19e0be878f0b9d 0x116c24985a504d2 0x5242e585c70d3a)))) (q (q (q (w 0x194373877f0f4a 0x3c4a0805f124e 0x22bc1bc83ed0032 0xf44ae856d07d6) (w 0x17e01a80010ff2 0x17c010c10b0041 0x43fc83eb115e 0xfac01088ae80bf)) (q (w 0x522010c0010ff2 0x115c22d85cb1a3a 0x1884022406580ce 0x33cc44a87ad07de) (w 0x96c032869d14b6 0x6433b8c5319da 0x842b6837907da 0x43fc803d12ba))) (q (q (w 0x250400783eb115e 0x168c1b485ad0b56 0x1044c6404580be 0xfb400c85a3008a) (w 0xf44ae856d06f2 0xfac45780010ff2 0x10cc0dc4041801e 0x180453d85fd122e)) (q (w 0x25fc1ab869d047e 0x1dfc3c087250eca 0x171c67988950f0e 0xde41f680190082) (w 0xf44ae80210ada 0xfac45780010ff2 0x35fc48b4041801e 0x1dfc392898f06ae)))))))) (q (q (q (q (q (w 0xc2c67988950f0e 0xde41f680190b8e 0xf44ae80210ada 0xfac45780010ff2) (w 0x1160208435001e 0x51c0d381a91561 0x1c8c38f86eb0e56 0x104022803519d6)) (q (w 0xde42b6805f0042 0x43fc803d12ba 0x600783eb115e 0x8635d83bf05f9) (w 0x26343c386770e7e 0x19dc5d040358b96 0xa4c18183ca807b 0x1c94540835506ae))) (q (q (w 0x27cc34d87ad0e7e 0x250443688c7007a 0x3c34985a3069e 0xf640d800111be) (w 0x2a0434e84cd161d 0x1e0c39b87a50b96 0xd3c675872310ce 0x3c4c089590d26)) (q (w 0x2a02020c00111be 0x3c39b87a51622 0x31da022c6930002 0x1144338357055e) (w 0x1e3c303405f869e 0x115c13085e502fa 0x102439d897f0d3a 0x114433835700be)))) (q (q (q (w 0x16ac2d68035099a 0x250402088c7007a 0x26044ac85a3069e 0xf600088df001e) (w 0x96c17185cf0031 0x9842f2860680bf 0x33b461c88c7183a 0x2bc3c7865900be)) (q (w 0x115c266849302fa 0x29fc2e586770c02 0x25fc3c1869b0d3a 0x1cdc39d873d10ce) (w 0x26044ac85a31282 0x17e00088df001e 0x1e0c02284cd0b95 0x196007872310ce))) (q (q (w 0x19dc2f486db0089 0xd435d80d9099a 0xabc12e86cb0e16 0x25044368309183a) (w 0x3c4c0895900ca 0xca41a7800111be 0x1fe4085883e808b 0x33cc0b3801907f6)) (q (w 0x294c32c860b08e2 0x225c347834b099a 0x1144638c39006a 0x237c007898112b2) (w 0x168c16281090002 0xbf414983bf007a 0xd3c02f8a8111be 0x116000800f0d26))))) (q (q (q (q (w 0x3c4c0802712b1 0x9e022800111be 0x28435d853b02cd 0x1fe448b86270862) (w 0xfec41f810b0232 0x9ec13c8cf30032 0x19645c58afd0c2e 0x2a0416281090b46)) (q (w 0xbf41df8693069e 0x11600088df001e 0x114032c4cd0069 0x26044ac85a3004e) (w 0x237c007805f007a 0x183c05c40278002 0x6ca01ecd51144a 0x1762022c5a3165a))) (q (q (w 0x5fc37c81fb12fe 0x12cc2e5405f92ee 0x12c451a81d100cf 0x27fc07c854480d7) (w 0x247a036c97f0daa 0x10cc586406f930a 0x2b8c05b842280e7 0x540bc817b0812)) (q (w 0x2fc4594873b0f02 0x242c24a88f900da 0x5c08c806b10ae 0x264c60e40158612) (w 0x3552035c6010d3a 0x18dc4ae40838232 0x464591409192ae 0x17a049cccb1b6a)))) (q (q (q (w 0x4642b788210ac6 0x24b41ba81e4812b 0x207204bc8a51026 0x1a2433940998332) (w 0xdc332877e815b 0x114428d8048806f 0xf142d480528093 0x3052029c837105a)) (q (w 0x143418d811f0312 0x30e19785608163 0x367a064c5d91299 0x22c6bd40cb8c82) (w 0x7ac2ab828509da 0xa2c2ae856b08ee 0x9c0848111022a 0xdd42d28b290c9e))) (q (q (w 0x250438d84af0612 0x18e425689df10da 0x12b43fa87b702fe 0x74a045c0cb06ba) (w 0x1a542c784b7096a 0x5fc1fb80bf0232 0x20cc059871109e6 0x640e5808b000a)) (w 0x8b8c82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12952879201),(1,8523377660581765038215),(2,1761313),(3,113261911916591),(5,70125335142775232334798895),(6,105560230600737),(7,7114334241),(8,14161666199),(10,1520395729169335519788673708044132294180405912271587639327),(11,14362787926),(12,1425454),(13,995415378846400626),(14,132505983500321),(15,72846304000435343800713398),(16,96723068571136747075199008),(17,1040449725315358862),(18,14698537099),(19,299616250035522591037837475895),(20,990912328974418034),(21,8744743097464490475634),(22,132505044115601),(25,1080944732324888602),(26,4462429723612572668230359314784288),(27,3936246243149711280171542755869999340584165398),(29,8080646800015688384618),(30,1121523315506872434),(31,127008023109721),(32,2454456320291001043248023547076630),(33,1040449725517127830),(34,8043708257174056345693),(35,136903963148402),(36,30226576990133040976551964),(39,156547503123621811077211596800599508926496),(41,41209962542634223408191881677080084509),(42,1121517267923968114),(45,281777395940179522902717084389051325669398),(46,10505658187620803681588654651823965248114730991647),(47,164715609056293214607369159134857245483030),(50,4462647608313373890268640399777824),(51,12986944725439192760335),(52,16107815095),(53,576916632556178036795283791910),(54,1042382087327481035551121268758),(55,981886979790856219),(56,113809185431598),(57,60147638590542702428028950),(59,132505043869742),(60,4685778901470670061390293984551026),(61,986406528108871734),(65,284753715345052498620269723679),(66,284745856294081232413839851546),(67,4462664967887481000125215976611985),(69,74960485203564072016666655),(70,12617969311018801094687),(71,14228750536),(72,16644882552),(73,1035927980457254935),(74,22655304958797201944087593847696721516894896775196),(75,5030577378574623272927198748041247),(76,16107405340),(78,927847086958714913),(80,119311441690777),(82,1035933478015516705),(85,240186967199498103152007438358),(86,115460869079154),(87,16174653495),(88,8080498149338524049522),(89,864793393640194081),(90,132505849405495),(92,14832853192),(93,6491138615640113003696900110884896),(94,127008157278374),(95,12214255649),(97,435581536260639390791113126366446757167110),(98,113811735502881),(99,1121523864255914168),(100,206724829847640),(106,75264524574545525981036622),(110,71946777714161043026866710741162213408),(113,16711991398),(114,1080984320984899696),(120,75262458386035749446934587),(121,1823976541990764550),(122,977397681265098894),(123,1121528809910419486),(125,13651113095330942828587),(126,136903762043084),(134,1035947225468428422),(145,1121528263376208072),(146,113262583857185),(148,95667175546895),(150,27506087995559712257204246),(152,8523382168583600005267),(154,936862535436583047),(155,1121516718302879858),(157,14832836817),(158,968391028410359922),(159,9187564036628237844594),(161,1080963976730959895),(169,126457663111222),(170,136903761952921),(181,30226576990133590396829724),(184,981886983817388059),(190,1824012830304206920),(202,284752808613717738307371589657),(203,131956093378672),(205,15052993577442018517068),(206,18136064199188913963876374),(207,4462669911486872350414054800654482),(210,14832697501),(215,1098999267572736146),(216,1966267),(217,981897978934206557),(219,8855301933377975492641),(220,12618117929805699014681),(233,26297162157915291007500302),(236,1067469673812541582),(237,1040449725315334286),(240,127008090284239),(241,10551749296388726538257),(242,26296534919090934823247901),(243,1747451636638908488),(244,29318849468124207614500886),(245,14315123814493904920648),(247,10505725093935134790254977878926677041500148318218),(250,26599578134303431016497166),(256,39881261899389527615105452437173174303),(266,16107815008),(269,132505983983792),(270,262473513392659557448776220687),(271,247605841542286926641138581510),(272,14351832620417824284678),(273,91819019944070),(274,98968060395688),(275,98416089710726),(276,124804368777350),(277,14905419600110310195234),(280,47688224791941319975341748846529298454),(282,9187564043225642967215),(284,7084261373319203307553),(286,503637843795665278203456558679590902759458),(290,284745856257174233466464870422),(292,74962293182698312127078598),(293,1121530463137489065),(294,1040455772025577647),(295,1040455773166362759),(296,119861331747017),(297,539806541522675632447970295863),(298,1035929631336022183),(299,2676403879127587608488645583975778824306810906),(300,986400482003206258),(305,1121516715685077106),(306,120410617757896),(309,75264524664630714949877934),(314,127006882013353),(315,8523328109440790085655),(322,14351814606019314769930),(325,14362820694),(326,102266125508746),(327,338961118715223423477104695797023345164306),(328,1121514518406955189),(330,8338914727845095194738),(331,131956026753114),(332,117570065252510226595323919),(335,1121528813870252205),(336,9187564036078750515314),(340,9187559533028744724680),(341,544759813944144032382082695302),(342,86742825904327641916506138),(346,160950341171325654495018565647),(349,72846304049974937956704399),(352,136353266999383),(355,122108259739804224696229922),(356,14564114486),(361,123616834470152191827386402),(365,1121531013564604623),(367,11843075425293813653526),(368,1837523629186318408),(371,927840491164524716),(382,11806461178467179749408),(391,120410617741466),(392,1121511768218574962),(394,1121520564580032626),(395,2765619107595204950145381918234197714673066010),(396,1121520566727778418),(397,100617327632498),(398,102816350888050),(399,837769598330101906),(400,134155117068476),(402,950361788171845811),(403,2398324455051618361358),(406,1769969634775760968),(407,1751918947952836614),(408,47688082829932397421023843468236267546),(409,819754099772031030),(410,136905037152437),(414,544749839051600474697813344396),(415,117110606110834),(416,75264487744112722690883698),(418,16107372568),(419,136905372663886),(422,15052993577442286829597),(424,963870386419859479),(430,12482895930),(432,299610809352780439751368302624),(433,74962256293718162583183475),(434,8523382166934332694682),(435,132505379938511),(438,792356585627846976845457915936),(439,123617129618052973334986786),(443,1040445877024596103),(445,2398346975798534291481),(450,247603725516224686323537100806),(451,9187564043223428407410),(453,9003002005453882687644),(454,1581163),(455,36573843362474465589395478),(457,1499243),(462,1121530463137374361),(463,1121523315238363340),(465,14564335804),(466,11806208971939372072977),(467,1121528813870309583),(469,1121528813132111986),(470,475421569188558940557426294810),(475,1103502319323422907),(486,72846304045475188767637681),(490,72846304000435344203391158),(493,36574175444400187866800160),(495,710635617852122287512660213786),(513,986406526230118514),(518,1121499673657581682),(519,8523377664984039940300),(520,8043483057952845250653),(522,11584848044704326213661),(523,19647258430245742634549270),(524,19647110820264355939172366),(525,511804786755282129721090455014657052999714),(526,986406530055766216),(527,8523373161384681005198),(529,193132550029904561722414415878),(535,120410953392282),(536,9150670554528199868616),(538,1859699),(548,1085487918330298423),(550,299616248301339463385859964953),(553,1085495068377948360),(554,1085485721589457035),(558,127243279833567804797796360),(559,9150670554527864299720),(561,8080642294766793973914),(563,299616248522722925113529073690),(565,69823546729544850863652978),(567,8043744285425212391538),(569,5050924178894741219592257083687110),(573,127007620407462),(577,995414828620832910),(579,16617317571327355649384538369299767306),(581,990912328639299788),(583,240186966387719739778397323289),(584,116562259992721),(586,9150512907648506642489),(587,132504574402717),(589,72846304004942792456896626),(592,98967590600871),(596,13825949754),(599,29319845736435318991872026),(604,240186967199484584104573526038),(605,8043645209524696244251),(606,1044962122311000233),(615,594281042256097556076757401712),(617,1121495274805854322),(620,72543186917134474973069424),(624,1121515066552057970),(626,9187496483181502464114),(627,1085484071852146845),(628,8892375595203612434608),(629,66498926884576881244700786),(631,1414234190802993178),(632,65289410679054060817121415),(634,8892371096552592826482),(635,9187473961886441472114),(636,12470512453668838203410),(638,69823804979453883109982376),(639,27505276271257128777539606),(640,120410819158130),(643,120410953375858),(646,120410684416114),(647,9187564043223227007144),(648,963886882650996851),(649,981901281160478835),(650,119858377908255),(654,136905305325749),(656,1966310),(658,1121523315976298665),(662,1121514519010951282),(664,34155733486830477442940945),(665,75264524642103368145567896),(666,19647258443764787921018906),(667,160949132097927575430135726094),(668,475416732968600511191019946010),(671,1966127),(672,1540347076943732806),(673,69823509831548704830636170),(676,1080969474289303585),(678,72544072590571531473723507),(679,136905641001160),(680,1581152),(688,7870367244415686452791706793541649),(691,12281446446),(698,1121528813064659058),(705,136354006147224),(743,1621353595046060072),(744,1884387),(745,15906513073),(747,277330306866150144393750085666),(761,1585388571379564576),(781,596757225156504630926211858614),(783,846816880043695580120248672326),(784,1085494517682217105),(789,11806461178465904492561),(803,61661563205473305934012554),(807,26296202859679909463449626),(808,614088083290492036487918715022),(821,1121528813870096557),(822,134704335839346),(823,134155586912370),(824,134155586650226),(825,134154512908402),(826,124258908258418),(830,537320986753730234229943689230),(832,16712114290),(834,136905640812658),(835,16443416690),(836,16443154546),(839,1085488469898657973),(842,859166961513258265664530341919),(856,1884256),(869,14315123789751604543522),(873,15089887040847405711394),(874,3449143),(875,3514655),(876,3547451),(879,16107913306),(880,837768498281513018),(881,1966286),(890,3383583),(893,1116998272918749241),(894,3547423),(895,14499591230488700059682),(896,15436726319),(898,3579078226246335963158),(900,136903694680178),(902,1040455772629557383),(904,1116998271308333089),(905,2271877479334687806636249575604240),(907,11437526296992653131814),(909,13825916982),(910,2892087),(915,105563720744993),(916,3383611),(917,3416379),(922,711649014735487006),(927,3547457),(930,3318099),(931,1116992773347090489),(939,1080944184179867760),(944,702641815480746012),(945,1121528810313162866),(946,3383639),(949,3514711),(951,1116972981198831736),(952,1445706064028319770),(954,995409880751382726),(955,981890282486972449),(957,284752505349182113926925770781),(958,80273610948714),(961,3514721),(965,1040449725517127703),(970,3416435),(975,1819518578539003956),(976,29319808829440772280672285),(981,11806208973589243494429),(983,990912325082046578),(987,13825998912),(990,62870636662092568835793031),(994,9150449851753615007760),(997,8560329705972183736494),(1015,12885426223),(1018,16643981391),(1039,15827824379233628250182),(1049,14362001441),(1059,10603585566),(1062,819735405792378934),(1063,118211594018951),(1065,864771402066083904),(1069,12618469225971206258775),(1072,981883686357368922),(1074,80273610948704),(1075,3383607),(1082,105563720712225),(1085,981899081869263046),(1091,12765664862997775466522),(1092,1080981568514555993),(1093,117269494144196338226946082),(1094,29319808829428677921341469),(1096,27506309415048039130251290),(1097,16644685944),(1098,1687599),(1105,16107814959),(1133,8782716688776668839248514517295126),(1153,1884366),(1165,12618009843414642122777),(1168,65889888668765151050661916),(1180,1085462078800461854),(1188,936862535235526801),(1189,8523364149785433104498),(1197,986405980031524979),(1199,1117025213437550707),(1209,11437373169657520209951),(1211,10551947470165694996502),(1212,932357836364963985),(1215,3449209),(1216,36574175444400737622622240),(1220,29319698112917294823981078),(1221,29319808829438023770046493),(1226,136904768463029),(1227,1044962121035997319),(1229,936862535503962257),(1230,1085497266528444559),(1237,279794095989347741577211330592),(1239,86441553801713007995387935),(1240,708131022280062442320593084447),(1241,9187564037178060767346),(1243,864770300876505137),(1245,10551947470165694996494),(1246,86441775180659589822799886),(1247,105563720646689),(1248,7637848342013284106256),(1249,842271545871089778),(1257,136903291977842),(1259,124259378307186),(1260,75264192533143952200892568),(1263,1687648),(1264,3383643),(1267,16926990787607296603275286),(1270,120410416455834),(1273,36574286084320138514333728),(1274,2629943),(1275,12214255663),(1276,2810167),(1279,3449175),(1283,1121528813870317752),(1285,8043744286519219970071),(1287,1117010367546597430),(1292,118211795427475),(1295,136904365719666),(1298,136904768684146),(1299,240186664156269352916145717279),(1301,16107618358),(1302,1085494517078286505),(1303,62871780463815627174445190),(1304,120960977617035),(1305,16107421726),(1307,13825720350),(1308,8486340029205837258813),(1311,116560246309013),(1312,1040445326866129038),(1313,7674777888649368551563),(1316,132505111175335),(1319,8486340030308973068315),(1322,8855414550312466382990),(1325,1966254),(1326,981904030141407378),(1327,786479),(1328,1425504),(1329,134156526518476),(1331,1040445877024571527),(1336,7084382987553988771984),(1341,1044962121573064870),(1347,1116998267818156087),(1348,114363102060679),(1350,571996609764109550677930729494),(1351,8117553784115227156620),(1353,19647221536763092773609498),(1360,9150449851754554531870),(1364,14765433011),(1365,7852499005),(1367,15839494325),(1368,11585073225236054728730),(1369,1103499570611110003),(1372,262466865186225991416331452422),(1375,132506722107441),(1385,12987052816778924843040),(1388,1085485721589465289),(1393,12987052816778589241376),(1396,15839469781),(1399,12987016787981636984849),(1404,118211594494102),(1405,8117382631936224346265),(1406,1085494517749383337),(1409,27808651491856696322809878),(1410,16926990841650492131688462),(1411,1040449725315375251),(1412,1121528813870252208),(1414,29319698144468883111936022),(1417,69823399137573463825432678),(1418,26599578080272879938953242),(1419,29319698112917294823981070),(1423,240188176272918688670088126495),(1424,29319845736440270149648410),(1426,15436529718),(1427,64382089016960390979043464),(1428,16926990841650492131721238),(1429,1085494518957400233),(1430,120958427046002),(1431,11806208973589243486237),(1435,136904768422002),(1438,7637771781922016583734),(1439,559615093345517799776568885302),(1440,132505111339181),(1441,8523382168583667310797),(1443,240188176272882659873069162527),(1445,10551929453568162258970),(1447,1121528813870317737),(1448,1121523315976364201),(1449,1040455772629491847),(1450,1121530463808970968),(1451,1117025213504659571),(1452,136904365981810),(1453,136905037152370),(1454,1540340479806816278),(1455,98967590600800),(1456,9150449853955188408377),(1457,75263639121825537983979703),(1459,1121523315305160857),(1461,1121523315976560841),(1464,10551974491763392094230),(1465,4219253764885110406635521900691482),(1468,29319845722916825340444701),(1473,120410818887794),(1476,8855419042361449373723),(1477,596758433233301074223644999712),(1481,596756922519140291203741106320),(1485,120410818969754),(1486,284744042757759830836367278102),(1487,19647258443765338347929626),(1491,103673506144330821719752736),(1497,1884343),(1498,1017933926738837618),(1501,1085494515601842257),(1502,1117025211356913779),(1510,1040445877024710791),(1514,1040455773166624934),(1519,8523377665534265466995),(1520,1085494518957547718),(1521,1085494518957662409),(1529,124259244089458),(1530,1044962120432017577),(1531,4462429720892452689616495507144726),(1533,69823804979453883109982342),(1534,995415927058317345),(1535,75264635367604908268863694),(1540,129757137559707),(1548,450657930411919904025178538010),(1549,777500097263769101223275757627),(1550,11437499272096421175334),(1553,124807254859944),(1555,134156593627341),(1557,1116998272919207993),(1562,136902956515442),(1563,136904768413877),(1566,132505916514461),(1567,69521130730605173451858054),(1568,127008760782983),(1572,113643491624268673533354039),(1573,136903963025522),(1581,1099003118413635752),(1589,1044962122311327951),(1594,1121528813870399654),(1595,1531950),(1599,846849518089030855946956030024),(1602,126453636219014),(1603,7600896314770914394139),(1607,26296202859679909463449614),(1611,810742502202261534),(1612,864790096045736000),(1613,864757654882017344),(1614,995415378779332754),(1616,1117025214175502509),(1617,1000285777286429109445917474850),(1620,981886983817895994),(1623,74960116241692341310070841),(1627,1116991675178483832),(1632,981898531710288010),(1633,1121528814205984944),(1634,113260301246494),(1636,1425515),(1637,15436333086),(1644,9150688560678224183411),(1647,124806650757288),(1649,1049459124130234482),(1650,986406529921523826),(1652,120958292951208),(1653,11437499272096421175318),(1654,98967590600810),(1655,927840490828922958),(1657,1884207),(1658,936862535235281035),(1659,10551803340134145040398),(1661,75264524642109965081100456),(1671,11437373169657520111647),(1672,8523382168583599734931),(1675,16107004000),(1676,1966176),(1679,7932964726946336424000),(1680,927847086958428193),(1681,1121528813870252237),(1683,708167595791306957865349406752),(1686,118211795632242),(1689,8043708259925788049435),(1690,1121530463808970936),(1691,1017931725836279922),(1695,15436562490),(1698,9150512885652569923662),(1704,136903963377778),(1706,284753715345052498618726211606),(1708,72846304009446391815987376),(1713,9150666030035837517881),(1714,15436726368),(1715,15436316700),(1716,15436824666),(1721,16108011616),(1722,1117024663345430617),(1723,1117010367815032890),(1725,27506087995559712257204238),(1728,131956831944768),(1734,120410617389210),(1736,58034269170230913495998497),(1738,15436611648),(1739,1884334),(1741,10200932376),(1743,1499182),(1745,65288783368158364753363089),(1747,1302574),(1752,1085481322938507406),(1753,16107651130),(1755,8523391177432659263695),(1757,968391028141899890),(1760,1117012560395837527),(1763,126457663193152),(1766,105563720335393),(1769,14631419994),(1771,7600923335263932358715),(1777,4462669911486872350414054800588938),(1780,131955221282874),(1782,12886327360),(1783,12886401088),(1785,1967609152768158539089066319929359),(1787,136903090692231),(1788,1966263),(1790,1499249),(1792,6862873374452841963543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c3fc81091b75 0xefc160856d082e 0x13a4266833f006a 0xb9c3068a2d15fa) (w 0x168c0d9804519da 0x1edc38d84af150e 0x18e43fa851513be 0x19040458d9f0032)) (q (w 0x1161ae817f095a 0x18e4022800d1269 0x22e0e58776808b 0x11625680451ba5) (w 0x33d403a80c11bc5 0x103c6ac8db70ca2 0xa2a03ac4e30882 0x22546cf403f807e))) (q (q (w 0x32e1c988c68183 0x13341df8075145d 0x72c4dd8b17055a 0x7842ae844102fe) (w 0x36c409440758032 0x1d41ef40cd80fa 0x332446f80cd1376 0x1104126801914c2)) (q (w 0x1d60bf870d1656 0x13344ff885b0985 0x35ec58b86f908ea 0x346279817f1376) (w 0x33455c84331121 0x45c2d380d10112 0x158c6aa8b210226 0x2984664895d10da)))) (q (q (q (w 0xa2c27983f70032 0x10d4065817f00ea 0x349a03ac0c1008a 0x2ec1c2408987be) (w 0x1b5439b83b30506 0x1bdc37c86f50e56 0x45408889bb0832 0x125c66c40bb9652)) (q (w 0x10d45f181a50d76 0xefc6eb828b0212 0xc24233864f1652 0x34cc48588a1092a) (w 0x1140e588d11176 0x136c05087e681af 0x15745468d590216 0x23340f08441079a))) (q (q (w 0x2afc20440d99136 0xe3c39d84cd0c02 0x23046bb806d0156 0x13cc1458119119a) (w 0x226c5b080d90516 0x10d403a80d7116e 0x128410d8aae8157 0x356430680af0c96)) (q (w 0xf345ea8c6b0592 0x8c206dc43503c2 0x25744d883090232 0x5fc49d88e5116a) (w 0xdd460c40df89e6 0x38650785630612 0x328a073cb730991 0x3cc2b0862b0786))))) (q (q (q (q (w 0x1e1c03f873f065e 0x13342718ae30f82 0x45c068807d01ce 0x229c454884b0226) (w 0x72c07080831aaa 0x20a074c4f302fe 0x227446b80eb8ac6 0x36c14580df01d2)) (q (w 0x1d603a80d70156 0x337a055c07d04ed 0x1dc206bcc3d165a 0x203c5498b2f0c46) (w 0x351206dc9050366 0x13342748035027a 0x33bc57e860d145a 0x23f406d8b2d05ce))) (q (q (w 0x2bc4828cc91216 0x11ec32c40db8036 0xcfc27382c50c16 0x1cdc11f83bf0812) (w 0x1bd44f38417101e 0xa2c4d7811903ca 0x367c450849501b6 0x234445d8d33112a)) (q (w 0x36e03a80450396 0x1b8206fc60d17e9 0x1e2a074cc3d165a 0x2024590870509da) (w 0x37c07481711952 0x157427a84411182 0x189c55740ef83c2 0x2bc06c8cdf09d6)))) (q (q (q (w 0xff444d8b61145a 0x110427a825101de 0x36c03a81cb03c2 0xd9c12883d481b3) (w 0x192077c5bb034a 0xb8c32c88c11aee 0x233407780e90c1a 0x226c5b082531136)) (q (w 0x233406c80cb07fa 0x36c03a81cb116e 0x10445bc876081b3 0x2e4c04d82c510ca) (w 0x103c52184c91ab2 0x3a60f0855d0882 0xe8c27582a315d1 0x2f5207cc4db06ce))) (q (q (w 0x2e4c04d80d70446 0x103c52184c901d2 0x252c1fb84f501f2 0x110406f81e104a2) (w 0x2e4c04d885281d3 0x3e42078a430992 0x94406f84f501d2 0xfdc0f084411296)) (q (w 0x3a63ba887a8137 0x158c4de82b11119 0x29841ef895d1036 0x10e40d281018c76) (w 0xa2c00c817f01d2 0x2abc177846e8207 0x21ec3138b930cae 0x40208ec3f701be)))))) (q (q (q (q (q (w 0xfdc145801902fe 0x36c0e580d90136 0xa0429c410180ea 0x23c19f83bf173e) (w 0x188457e8b93058a 0x40424b8c3d08de 0x5fc081811d0872 0x36404d83f70032)) (q (w 0x26e03a80db0396 0x72c0d2863b0111 0xeb2044c01902fe 0x1a1c04486bb077e) (w 0x26c26f84e306ce 0x3641fb801902fe 0x37b403a80db0396 0xaf46ac408987ee))) (q (q (w 0x94451680f90992 0x26e0f0844109ea 0x22bc49a85631629 0xf1404a40f992ba) (w 0x1cdc311836d0762 0x1bdc37a8b030e56 0x4060bf89af0232 0x188c3c382d101b9)) (q (w 0x171c1e2888d01bb 0x283c3e08807163e 0x3e408088a71152 0x168c07780e90866) (w 0xa2c01680d902fe 0x2240e583fd0136 0x1e82081c07501b6 0x22bc49a881b0ac6)))) (q (q (q (w 0x189c4ce411d92ba 0x25208fc87b0992 0x1bd439b836d0b52 0x2c7a04ac9af0202) (w 0xf144468ad301ba 0x283c3e088070b52 0x25445388a9116a 0xb8c57e40958516)) (q (w 0x5fc04a80f881bb 0x26c01680d90516 0x2241fe811f0866 0x3e603a80db0396) (w 0x3e424b8c3d08dd 0x40c08f843901ba 0x2240e583fd0136 0x47207cc07501b6))) (q (q (w 0x150204ac28b012a 0x464339876b141e 0x13fc004833d0e5e 0xa3403080570762) (w 0x10cc25f82c304fa 0xefc2e98247145a 0x30f419f86b708de 0x1a1c04a80ef092e)) (q (w 0x5fc07c84df06ce 0x26c145802d01b2 0x36c04481cb07fa 0x326c58a405780ea) (w 0x235a030c11f0866 0x1dfc03084cd15c6 0x227447289af0dea 0xff404d828b00ae))))) (q (q (q (q (w 0x36c06c817f0112 0x249a02bc0750396 0x18602b83f71992 0x31ac2ae823f00d5) (w 0x106a035c1e117aa 0x37046248ae308ae 0x24b41ba885f123e 0x1e9417e84090786)) (q (w 0x1c8c43387830e6e 0x10d4035828b12e6 0x11447d86430bc6 0xc2446a892d06ea) (w 0x15c45f8061114a 0x247c6e08b0c80eb 0xb8c57e8433099a 0x3bc5968861145a))) (q (q (w 0x26c1458a0b012e 0x23ec0e580af07fa 0x229446a88bf008a 0x15e03a805700c2) (w 0x2982030c1cb1a41 0x15c0f9807587ee 0x235c31d800c8113 0x15c04483f70032)) (q (w 0x2cb461e8b5e801b 0x3262044c621003a 0x188400e8b2d187a 0x298423a899a803b) (w 0x1c440378695110e 0x26fc271808b0166 0x2fc02280610396 0x7cc0028833001a)))) (q (q (q (w 0x10cc0e9409580ae 0x11d426384c300fa 0x22dc4728695110e 0x22c27980950976) (w 0x26fc022806109c6 0x3405f81190396 0x3602b80051066 0x7cc044c0890e4d)) (q (w 0x26fc0228061001a 0x1c9c00e80570396 0x15c4df8061001a 0x1a4006c1cb008a) (w 0x144c297819e808b 0x8342ab8bdf010e 0x22c46b1820080af 0x1a63198061801a))) (q (q (w 0x1064298807f090d 0x69402b87c905b2 0x15742b5810917be 0x1fb41df8dd70516) (w 0x119c1ed89811652 0x228424a8309089a 0x241c47f88571216 0x37a40bf81cb00d2)) (q (w 0x3410a800d008a 0x35da022c00d052e 0xa2a02bc55d03c2 0x1a62ae856303c2) (w 0x184043c00d1bf1 0x2d844c088c080c3 0x25da045c057119a 0x1e6c37e89bb0532))))))) (q (q (q (q (q (q (w 0x25618486cb047a 0x193c59480ab0831 0xf0c1e0809506e2 0x5fc2f182d9010a) (w 0x18bc4ae40858612 0x221a04bc061012b 0x44c2d389e11572 0x13c3bf808100fe)) (q (w 0x283c57180d11aaa 0xb2426b81e10516 0xdd437d87c51096 0x22c0bf84ad0bc6) (w 0xfe01f89808137 0x2ae3e087cf07b6 0x38408c8aef114d 0x25dc08481db0516))) (q (q (w 0x1cf403e86f50f06 0xb6420484190e6e 0x5fc0e5809b0156 0x4146d1409b8116) (w 0x262c0848491100e 0x283c2798d5501ce 0x1bec16480230516 0x5fc1b583750e8e)) (q (w 0xb240848b9c8157 0x229a068c1e103b6 0xa2c07080831302 0x26c04f80ab01a2) (w 0x64045817f012e 0x72c03086350c5e 0xfa030c087008a 0x247c45283db06ea)))) (q (q (q (w 0x34030892d1252 0x152201fc087008a 0x11601f800d0396 0x11401f81cb0139) (w 0x7cc6fe8936808b 0x27c5ae84ca80c3 0x1c8c00c84750ed6 0x1a5467586350b1e)) (q (w 0x18405f86fb0232 0x26fc037893709e6 0x72c05987110eee 0x140f98833001a) (w 0x237a01fc045007e 0xfc022c8e10c5e 0x34371403f801a 0x150c004813880c3))) (q (q (w 0x27c00181db0046 0x3404588c88007 0x2602004c08700c2 0x133a037c8a7141e) (w 0x17c52a8109014e 0x784220855d0006 0x22c449b89610396 0xc5a001c53f0032)) (q (w 0x358c001828b1aea 0x18401f800d126e 0xe004817f010e 0x24d2004c3751455) (w 0x244c0803f8c5e 0xfa045c1e10aba 0xa2c004806f07b6 0x3400180950116))))) (q (q (q (q (w 0x1362001c08700c2 0xc36f4009814e 0xe0068045001a 0x72c49b862f1b99) (w 0x114001800d03e6 0x4640364003801a 0x22541608014801b 0x72c145871b13be)) (q (w 0x1845f180b880c3 0x30400184350952 0x2b4c46040618dc6 0x2ff4030406d919a) (w 0x122a030c0030396 0x10d45f1895f083a 0xa2c2b1801480df 0x30438d806f0396))) (q (q (w 0x224c4ef84a9112a 0x49403080030dc6 0x88a00ac7b70396 0x1c340128bd50262) (w 0xb241ba806a80c3 0xe4c4ae406f83c2 0x1a5c22785ce810f 0x33b433b878d092e)) (q (w 0x2ef435d86ff1036 0x22e1df83c3078a 0x145c047836517c1 0x161440d816b0312) (w 0x1bd415a8cf6812b 0x25e0b784070e6e 0x2542d5817d058e 0x26e012870d0efa)))) (q (q (q (w 0x73c40d82b1012d 0xc3c0b68189055a 0x26c227808f0a06 0x2b8c2d184930116) (w 0x2cac3c387ad15a6 0x10d4386877d0ac6 0x882045c95f004a 0xac40e781d1022e)) (q (w 0x191c57d409b9116 0x33b40c485b9151e 0xefc1e28bbd1036 0x1cfc37e809b080e) (w 0x1df4595895f0116 0x1fe401284350e1a 0xdf41fb80191992 0x184145837f0702))) (q (q (w 0xf1404b408b886a 0x115c32c8095058a 0x1a7426684930c02 0x1e1c3d68ad315c6) (w 0xf0404d40958ac6 0x1cfc37e84050812 0x33243be895f012a 0x9404583f70032)) (q (w 0x18414580cb0e1a 0x2502030c087086a 0xe4c436408b8726 0x37e403a808b00c2) (w 0x1424583830e80c3 0x2f8c5ea824f0446 0x182c30d408b804a 0x140c1b3808f06ca)))))) (q (q (q (q (q (w 0x1dba04ac1891b1a 0x10d44af809516a6 0x4640f48821004a 0x3324184808b0516) (w 0x233449d895d116a 0xc00a8061086a 0x2847008a8c8117 0x1a6a04dc1e10882)) (q (w 0x1eb417e806d1556 0x3446d873b0f02 0xa3404d828b0232 0x9421a895f016a) (w 0x226c5b08cc900ae 0xc00a8061118e 0x2d4c42640578116 0x10d41e28807012a))) (q (q (w 0x33da036c95f004a 0x8ac0798b710026 0x1cdc13f82830dea 0x4e0b78407173e) (w 0x32bc04782ab0d1d 0x195c32c86290c16 0x2b8c2d184cd01ba 0x108a04dc02515a6)) (q (w 0xec408b804b0186 0x1bf436c8b7119ee 0xb1404d87870e7e 0x254403816f0026) (w 0x94256884d01a6 0x212c454837d06fe 0x33240368b5306ea 0xdd445782c90c76)))) (q (q (q (w 0x15c037828b0df6 0x10d400a808b00c2 0x102025c00312be 0x24d445785630232) (w 0x1d3c32f8c7e8137 0x124c0b5832d082a 0x1a745698ae308ae 0x1ca43b2897f0f06)) (q (w 0x1cdc39d873d0cf2 0x22a4036840513e6 0x158c25685850bc6 0x1b621a806f0516) (w 0x1f4569805b15c5 0x4640068c8f0f02 0xa2c2b1806d0612 0x82006c43500de))) (q (q (w 0x2546c687371566 0x20540b688670b72 0xc243bd8c1912e6 0x8603781cb114e) (w 0x26c010800d1991 0x1bc145895f0096 0x22c001806100ae 0x2582006c435002a)) (q (w 0x1d5a010c95d0c5e 0xdd404d862f01ca 0x296c1458b530042 0x3451583631b66) (w 0x54012843500c2 0xb4664400d8006 0x72c6e689bf002a 0x37340f98d17001a))))) (q (q (q (q (w 0x159a006c1cb001a 0x13345a1402d8c76 0x347c615404b8142 0x2394012806b1a22) (w 0xdbc1a64057913a 0x1dfc5588ad30792 0x1bdc37a84510e56 0x1dec5b88b151312)) (q (w 0x16e08c856302de 0x202c030c95f0129 0x214c02b828b00b6 0x37bc44e8cc916a6) (w 0xc00a8025086a 0x239445b88d910a2 0x15e00688d711be 0xddc6c8802d00c1))) (q (q (w 0x15c39389bf09c6 0x5401284350396 0x3446b88df0006 0x5431788e0802b) (w 0x1ffa006c00d11be 0x5bc24789890096 0x35a00ac1e10aba 0xb62dc83fd145a)) (q (w 0x10c08480151042 0x72c14a84410a0e 0x5645a8003119a 0x1d140cd84f903e9) (w 0x87c11586d30102 0x4c2d685ab0e26 0xcc41b8827f0506 0x67431d83070602)))) (q (q (q (w 0xf140f48b7103ca 0x28b2009c11902de 0x32dc3b7804b888a 0x16e459683fd0f5e) (w 0x208401288b50892 0x190c00a828b0026 0x21e44a685850396 0xc45a895d119a)) (q (w 0x24ec04388930042 0x5600681cb0e22 0x28c411382291769 0x8628385b90f5e) (w 0x10f4672849b003d 0x33dc2ae806680af 0x1fe437a878300f2 0x1eac1bd87370e7a))) (q (q (w 0x72c40d816f078a 0xb202dc63906ea 0x8614a8021088e 0x2845c5849904c9) (w 0x1e40158af90aba 0xdec20b87ed0212 0x141c0e58c871bae 0x72c010805b06ea)) (q (w 0x2eec677402b80f6 0x16e4596803505ce 0x11240f284b9101e 0x158c38d83750232) (w 0x304254802b0516 0xff400a8003001a 0x1b8c4ef80c10396 0x1f52015c1cb024a)))))))) (q (q (q (q (q (q (q (w 0xcc40f1800b8016 0x182c0b783c5012e 0x168c2dc80b91036 0x1df2016c86d1282) (w 0x964286860b132e 0x16e01289ed0b3a 0x23c676843901bd 0x189c31486890d0e)) (q (w 0x14d2033c6bd0d76 0x16c0b68067077e 0xfdc00c8cc9005a 0x3403a80030196) (w 0x8e2016cdf90056 0x21d439380c50162 0x9400681cb005a 0x32ba016c0030056))) (q (q (w 0x1af435d86290d12 0x1e1c2f98aa880b7 0x42434488db0ce6 0x11240218cdf051a) (w 0x141c2ae8a2d06ea 0xa540f0844100f6 0x33a43394067804a 0x13b42d18677145a)) (q (w 0x15142e3869b0866 0x1db43c387ad0a8e 0x112408c828d11b6 0xc1fe889b16c2) (w 0x7a035c5630396 0x139a00fc43909be 0xf1435d88070d0e 0x309c047406d877e)))) (q (q (q (w 0x33a46578b830d12 0x2e406e805b1682 0x1a1c07681ae80b7 0x136c1b382591706) (w 0x140460d40758172 0x19dc3138729011e 0x10144f98b8b0e6e 0x2e4036807500b6)) (q (w 0x12202dc2c9003e 0x151c2e585c70192 0x1db43c387ad011a 0x4640f2828d11b6) (w 0x1ac02d83750892 0xff4033828b0ac6 0xc01281cb0b0a 0x8a42668a888093))) (q (q (w 0x15740b68b071312 0x2b4a02dc10903c2 0xde08c8563006e 0x5401680490055) (w 0x42416f4049801a 0x84021836d102a 0x3400181cb0a0e 0x124460802d0056)) (q (w 0x21940258b5e8043 0x20542dc87af165a 0xff4010828b03ca 0x9400681cb0892) (w 0x229c46080030056 0x8601680490df6 0x8fc2e3871d06ad 0x338c0148a7b0b46))))) (q (q (q (q (w 0xdd4021810900b6 0x78403d85070aba 0x28aa024c025052a 0x299a025c02d0042) (w 0x3943ab800900ca 0xdc2d18a5b07b6 0xa2c2b1804b06ea 0xb401580250092)) (q (w 0x84001800d002a 0x26fa00ac0211a32 0x345c0f981cb0112 0xac00a8dcd03e6) (w 0x37bc00ac1cb001a 0xae00a87b68043 0x29ec09d82bb0905 0x156c02d8ce30052))) (q (q (w 0xa540f084410a0e 0x18bc4708cc9004a 0x3446b80210056 0xa600a88df0006) (w 0x7c07a807d0cf9 0x168c05c85b10872 0x33a40568c98803f 0x5b458a8433145a)) (q (w 0x299a016c4490b3a 0x7d4429836700fa 0x94276850d0a02 0x227400f802c8093) (w 0xa2c2b181190092 0x332431788e10052 0x235c46f88e5001a 0xac00a8021113a)))) (q (q (q (w 0x740db40038006 0xc39389bf0c5e 0x5446f88d70056 0x240c001c1cb001a) (w 0x560018d3e801b 0x2eca00ec0030121 0x7e0018b250006 0x28c0538a190ef9)) (q (w 0x1fc16a84188043 0x7ac17082850da6 0x1f542d380270ad6 0x131c26684e3168e) (w 0x117c04785170042 0xc241ba8b2915b2 0x250423383c30782 0x5fc22687f910da))) (q (q (w 0x8426082488053 0xecc120821c8057 0xb643387290e2e 0x1640318105038d) (w 0x117c0d2848d011e 0x12422a8cc08093 0x1fe4014802b0093 0x5fc23383bf089a)) (q (w 0x181422e873a8053 0x1b2c2b580310c56 0x270403f828503d6 0x13342718433168e) (w 0x12403e84c70996 0x24f443480bb00fa 0x3ac01486370fee 0x2ca42268cf30032)))))) (q (q (q (q (q (w 0xf041df830906ea 0x119c1e28d670786 0xeca014cd6902fe 0xb5439581ef00a2) (w 0xc244dd84190dee 0x18ac365402b82fe 0xb40268737050a 0x131c27187d50056)) (q (w 0x25443fc808f0042 0xdd4184894110da 0x119c1e183c10032 0x8623a8ad902fe) (w 0x1b2c21187370c55 0xecc14280bb0e52 0x188c23e893d10d2 0x2b6422f80210c6e))) (q (q (w 0x454088802908ea 0x2ca414583c10786 0x5fc075844d08ce 0x741ba8d6919e6) (w 0xc2400684ad0006 0xc3588015003e 0x14240538c84803f 0xd9c2318d8d0992)) (q (w 0x5b40b7842f1ace 0xea010cd97004a 0x2ca43fc81090142 0x26c1458021089a) (w 0xa659283750612 0x1cac3ca80fb0765 0x1a642b585d68057 0x1ce43d384090d36)))) (q (q (q (w 0x16e435d86770056 0xefc1e083c31472 0x21a41ba830908ce 0x158c5fb402b8c6e) (w 0xa2c2dc84ed0232 0x5b40108a4f1b1a 0xdd401486370056 0x72c6cb83f7164a)) (q (w 0x744af86430006 0x1ac40068015003e 0xb64298401d8006 0xc00e8520803f) (w 0xa60018d94803b 0xd9c264401d803a 0x92421b84308057 0xb62e88bf306ce))) (q (q (w 0x89c34381350861 0x240a018c6750cde 0xee001801d005a 0x24c2b1837500bd) (w 0xa2c3588d69164a 0x545d981cb0076 0x148201dc003003a 0xc048803b0006)) (q (w 0x13b433b86728077 0x2cb45fb869b063e 0x168c6b387ad0f5e 0x158c01b81e511b6) (w 0xa541ba828b0126 0x17440e58bb3164a 0x365c650828d0d62 0x54048800d004a))))) (q (q (q (q (w 0x148400e803b0006 0x2522006c0290006 0x27c06787bd187e 0x359400c82e909c6) (w 0x21d44df863f1ae6 0x77c00181cb014a 0x1600681f3000a 0x371c31f8077137d)) (q (w 0x3400288dd1b02 0xbe2002c1cb0006 0xa7c5848a490572 0x2f422984ea801b) (w 0x2c24691800d04e2 0x182459b8a25053e 0x1a141ca86a6801b 0x7616b8408802b))) (q (q (w 0x7200dc01b00a9 0x92c287401d86e2 0xa61c386810aea 0xeba01bc1370079) (w 0x1bdc169872b0656 0x26240e684170336 0x1a0409b8bfe8077 0x18a419940498a0e)) (q (w 0x8d44ec83951986 0x18241648b4f140e 0x7842b88b128097 0xe34000404d8bc6) (w 0x3c53040018aa2 0x3c49a40519992 0x1561b58972801f 0x16650f832516b1)))) (q (q (q (w 0x16e4ae81b90ff1 0x6202fc2a707f9 0xa9c12a40638152 0x19e1538a7080cb) (w 0x2e4a035c9790031 0xa9c5fd406d854e 0x1fe1538cfa80f3 0x62040c5250031)) (q (w 0xa9c1354087897a 0x22e15384fc8113 0x62048c2a70f95 0xa9c028409396a6) (w 0x26004801880a3 0x33204ac0dd0031 0x12c00c4097854e 0x183c2a786a88033))) (q (q (w 0x26e000805e8097 0x27620289f512e5 0x20b204fcda71055 0x27e41ab40a39b4e) (w 0x7600e823c814b 0x12e0aa804b0d55 0x281c5b383950a1d 0x109c15440a782aa)) (q (w 0x11600080448153 0x48a055c47500d5 0x369c51940ad92b6 0x148400080030163) (w 0x28cc19383448007 0x1534026807d00c6 0x13621a86e316d6 0xf0c3ca87370039))))))) (q (q (q (q (q (q (w 0x27438f88670782 0x1f5200ec30912e6 0x13cc042812d0156 0x1a4c371895b0dbe) (w 0x13400b81431466 0x1146d983090006 0x21b44a0834f0a42 0x12c3fc40638c5e)) (q (w 0x741b5806306e6 0x178c317894110da 0xc02680170d26 0x14840228db30612) (w 0x222200eca33069e 0x1b7c5c4808304ae 0x7a404c81a5015a 0x28cc0a1801d126e))) (q (q (w 0x5c21a86e316d6 0x36cc1848003009a 0x369c1a78521008a 0x28cc0f98d18803b) (w 0x76022801d1b4e 0x18bc49b8da7036d 0x14fc00e404d801e 0x2e44f68122803b)) (q (w 0x14bc07f851080c7 0x2162dc8d8d0386 0x2760008005013d 0x287c02c833b0a39) (w 0x5a04fc01d069e 0x30d41cf84f700aa 0x28a02ac34f008e 0xa051c001000a)))) (q (q (q (w 0x127403540038a7e 0x29040d28a630d6e 0x12740ec406b80e2 0x35442ae8aee80e3) (w 0x7c39e85a30f06 0xf8c676401f8812 0x2cdc206861107ca 0x1f544db801f06d6)) (q (w 0x1a04000806b0c5e 0x7e00e809f0ba2 0xea035c57903c1 0x1cdc2d684070c92) (w 0x4645a586f50662 0xdec3fc806b002e 0x2504436816f078a 0x1b8c00f862f0132))) (q (q (w 0x27c2e88db3069e 0x2c401f80450006 0x2e240198008803f 0x14b401b81e1083e) (w 0x1c2019cda71082 0x245ad8a631706 0x1a040cb85b9035e 0x1b5427780548013)) (q (w 0x1bdc37c83070e56 0x1b7c5c489af051e 0x1b8c01980171b66 0x174400f8da71082) (w 0xd3c00e8003013e 0x24009881c806f 0x21c46d980370b0a 0xcc00b8959128a))))) (q (q (q (q (w 0x447089370dc6 0x174400f8da71082 0xd3c00e8003013e 0xe29f8001009a) (w 0x446f863b0145 0x1a7422b81e68013 0x5d44bf8035065e 0x46c2d185ad0a46)) (q (w 0xd8423389f30e76 0x20041e287ab048a 0x24c39a80d300c2 0x208c5508003004a) (w 0x1bc00b80691072 0x144228009086a 0x4e1a7809d0002 0x187c266843310f5))) (q (q (w 0x3bc5d3803516ae 0x5c0348aa10006 0x2114004843500de 0xd3c04e8001000a) (w 0x1451b8ccb0026 0x20d402988010002 0x5c03b89bf0026 0x211451b8ccb00de)) (q (w 0x4002834f106e 0x27421a80030012 0x133404a40139b4e 0x2bc5968035192e) (w 0x7e2dc80ee803b 0x1e7a00ec34f003a 0x13541c5817d0652 0x172c2d185230b5a)))) (q (q (q (w 0x1cf433b87830b8e 0x20041e287ab13e6 0x1dc03487bb003a 0x211441c8a371996) (w 0xd3c41588371542 0xc0048001000a 0x28da009cda70026 0x4c6d389bf00ee)) (q (w 0x4e0018001000a 0x4009834f00bd 0x81c0c28084803b 0x13c3fc83bf124e) (w 0x1bc00b810f06c2 0xd3c21a8041004e 0x424593403390da 0x16c2a3808f040e))) (q (q (w 0x29ec2198439002e 0x1b4033827504e6 0x18843068afd1492 0x2e9c01a8ced099a) (w 0xd3c019801f165a 0x7e4ae8a87015e 0x9460d850d0ef9 0x9c2668927179a)) (q (w 0x171c2e585a30b52 0x1cf433b87290f06 0xf143d589f30e6e 0x2574034801f1036) (w 0x297c32088c7150e 0x33cc31d88950c7e 0x4c00480030002 0x260098051003a)))))) (q (q (q (q (q (w 0x2aa461a829109ed 0x287c02c83390676 0x12c07e85328027 0x2443138b4f04da) (w 0x18242fb808900fe 0xe9c02482a0803b 0x9e6d380f6803f 0x1a3460e836b1a69)) (q (w 0x2042fb850f047e 0xce30480af086a 0x42c00b85790ff1 0xc241a78ceb12e6) (w 0x5c0108d68806b 0x2dc02e81cf137a 0x171c2e584090926 0x219c36b87830e6e))) (q (q (w 0x46ca80350e46 0x1f5443689411a7e 0x1574679890300ee 0x18dc009863d068e) (w 0xc00485d101c6 0x33cc0578027069e 0x9a010c0030012 0x5c4ad89270106)) (q (w 0xdcc3fc857902aa 0xd1c2ae80130042 0x34fc481863d0c6e 0x365467980e30d62) (w 0x2bc1a780010ba2 0x246a009c0090006 0x23043f3810f014a 0x1c8c40f87f08043)))) (q (q (q (w 0x5c0108033032a 0x114c19a862701fa 0x11841b583950642 0x26545aa8d350aba) (w 0x8fc219850f0d1a 0x17dc00e85f5010e 0x1824057834f086a 0x11ca010c0030012)) (q (w 0x464294807500e6 0x13341b384df0276 0x369c00680171056 0x12a431d8077074e) (w 0xd3c00088c71182 0x84512855d0d02 0xc00480130c12 0x262403a84ba804f))) (q (q (w 0x5c26684df0232 0x1edc03b83a7001a 0x15741a7800111ae 0x369c49c8609144a) (w 0xc05780130042 0x26ca006c0090d26 0x274c05e852908a6 0x25cc68782ff047e)) (q (w 0x182459b836b144a 0xce1a7801f002e 0x168c249859d1241 0x5b4276851b08a2) (w 0x2342a385c70b96 0x1dac3c189af1696 0x79401987230dae 0x369c49c800d0232))))) (q (q (q (q (w 0x28942ae8693015e 0x7c00b80f106d6 0x8459b8027069e 0x2400180130c12) (w 0x29c48d8d9a801b 0x114c39b8c270eca 0x17f405e84090866 0x1a04057823f055e)) (q (w 0x182459b836b144a 0xd61a7801f002e 0x1fe43b1839509a5 0xd5c1a9810f05fe) (w 0x2a01bc36b015e 0x219c39b8409074a 0x225446f8035006e 0x5c078800d0c76))) (q (q (w 0x2cdc1b58027003e 0x400986090042 0x2e0048003069e 0x24007863701c5) (w 0x3e010800d8016 0x4e2128453184d 0x29c0288da710e9 0x3c3408a250026)) (q (w 0x24005800d0c12 0xe0018001015e 0x140018d9f1051 0x369c41440098002) (w 0x3600883408017 0x3e6cf80031455 0xd1a010c42b0151 0x400280030592)))) (q (q (q (w 0xc005800f095a 0x14423800b9b3e 0x18ec00540278002 0xd61fc8003115e) (w 0x26c0054027804e 0xee18d8262806f 0xfe52e8c9d1aa1 0xec11482270ce1)) (q (w 0xee3408df7004a 0x312c2f6813b01d1 0xd6c1128709166e 0xec5ac89d30622) (w 0x2a020c6810496 0x33cc00540458a7e 0x17d41af80c68017 0x18244ad843518ea))) (q (q (w 0xb6c3604049874e 0x1284314829f0cd6 0x114c21a8c7516a2 0x35461b804904a2) (w 0x40058609095a 0x2e0228037004e 0x4344d9836701d1 0x9442e88b5913ae)) (q (w 0x12b400080d50076 0x11401380371bee 0x14a45b1403b8016 0x3540208b3704a2) (w 0xa41d38609095a 0xdc000800b0076 0x2e01a8027008a 0x3e00588a3001d))))))))) (q (q (q (q (q (q (w 0x9e005800302a5 0x1e0058003000d 0x1441886410011 0x9a002c00b0002) (w 0x2600587011b3e 0xc0008d9f0031 0x140048895001e 0x19ac1d140038016)) (q (w 0x182407b8a25053e 0x1c6d38002800b 0x2d62001c00307f2 0xf440014007807e) (w 0x2e4e180028013 0xa007c3b90005 0xfc4001401987ae 0xa663b8002804f))) (q (q (w 0xa01ac3f50005 0xed400140378776 0xfe18e80028077 0xa020cc090005) (w 0x2cfc0014045862a 0x12e1db80028093 0xa026cc230005 0x34dc001404f98b6)) (q (w 0xe0d8800280a7 0x2d640078593008d 0x33cc014400f943e 0x5c513893480ab) (w 0x237c00e8441150e 0xac444a853f012e 0x154014863b056e 0x1e202cc001086a)))) (q (q (q (w 0x1fe400b80231882 0x2a1c29b810b0232 0x431d889511be 0xa402c8003003a) (w 0xa4423843500aa 0x22a00ec02913ee 0x8e5ea8c6b04de 0x18ec46f8a870a6d)) (q (w 0x16e5438a2680b3 0x72004c0090a39 0x144014401d804e 0x7601a801d00a3) (w 0xa2027c04f09c9 0xec696405d912a 0x1863f7802880bf 0x42442380970a6d))) (q (q (w 0xa403d85070086 0x10e220801d004e 0x741b3805f0745 0x184021840e80bf) (w 0x9c1d38c2b0b06 0x17400181e100be 0x4dc2a580e88087 0x12b406a83ab16b2)) (q (w 0x19e00e8bf306ce 0x2ed4018884f0015 0x19c01680250a0e 0x17445f9805306ce) (w 0x17400e80030086 0xefc5cd80f4805b 0x101403e816d0866 0x1cdc0e881cd0a8e))))) (q (q (q (q (w 0x1c8c43386d70ed6 0xcc16440318aba 0x34d41b580270062 0x9c00b80610d02) (w 0x274a018c01d00ba 0x114c29480470076 0x1401882510b02 0xb41a880d50c12)) (q (w 0xc00e84ad004e 0xdc5c1403180ba 0xce00e808f04b2 0xcc313804113d9) (w 0xac46f940338172 0x27dc0148a5f0a6e 0x18442380270052 0x30ac1a880170052))) (q (q (w 0x154013802d0062 0xb6000803510ea 0x13141b5807d1609 0xbfc33685910d52) (w 0xe742da804e8063 0x2401e868102aa 0x552004c02d003a 0x7401e86810026)) (q (w 0xc2009c609005a 0x4fa018ca2508d2 0x2d45ac84e10afa 0xf600e8045005a) (w 0x42408c8403002d 0x2600980088083 0x15f4531843b0061 0x9403189ed0016)))) (q (q (q (w 0x240c00e8681005a 0x287c5ac800f0082 0xf400485d1003a 0x85a005c0090ba2) (w 0x1940b1802f167a 0x15f4278843b0072 0x9403180110092 0x190401f8a3f1142)) (q (w 0xa450f8b59001e 0x742e88319005a 0x642dc80468027 0x4e00e80130033) (w 0x4fc2be86131449 0x4c016801d16b2 0x2600580090ba2 0x7c057839d08dd))) (q (q (w 0x7430480150d02 0x2e0048003005a 0x1c2bc800d0035 0x7450f8b59007e) (w 0x2c2e88007805a 0x15e452e400d8012 0x287c5ac84e1007e 0x74022802d015e)) (q (w 0x2400585d1001a 0x244fb80288013 0x740028a330013 0xdac4d540058012) (w 0x41c031857d09e2 0xbfc01f80110e6a 0x940108019001e 0x33140038a1f16b2)))))) (q (q (q (w 0x1744022882d005a 0xa441e8243003a 0x2bc07b40079082 0x244148005000e) (w 0x10bc02b830e800b 0x7428380370076 0x189c2da86bc800f 0x19cc025849b08d6)) (q (w 0x7428380071706 0x109c21c802a800f 0x16403e805d0066 0xa400380170232) (w 0x1b2003c003000a 0x17c6ac804d05ea 0x78405085730936 0x13d401680290046))) (q (w 0x1c001805d003a 0xadc158805a8007 0x46402c863b14be 0xa40308003002e) (w 0x15401489f7000a 0x1440138029108e 0x1006a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h95 h97 h112 h117 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3940,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z795,(R Z1627 u31 31),Z2647⟩,⟨⟨Z305,Z4019,Z305,Z305⟩,Z1038,Z1880,(R u126 Z2992 126)⟩,⟨⟨Z489,Z4107,Z489,Z489⟩,Z1236,Z2096,Z3489⟩,⟨Z645,Z1413,(R Z2271 u112 112),Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1720 34),(R u55 Z2713 55)⟩,⟨⟨Z341,Z4038,Z341,Z341⟩,(R u82 Z1119 82),(R u98 Z1942 98),Z3112⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1283,(R u34 Z2132 34),Z3575⟩,⟨Z668,Z1442,(R (R Z2328 u111 111) u125 125),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3977,(R Z190 u66 66),(R Z190 u66 66)⟩,Z926,Z1789,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z387,(R Z4056 u112 112),Z387,Z387⟩,(R u95 Z1172 95),Z1997,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z563,(R Z4143 u117 117),Z563,Z563⟩,(R u82 Z1325 82),(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨Z719,Z1501,Z2446,Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z974 18),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2044,Z3385⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,Z1375,Z2228,Z3704⟩,⟨Z778,(R u126 Z1542 126),(R u98 (R u82 Z2587 82) 98),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z805,(R (R Z1631 u31 31) u64 64),Z2678⟩,⟨⟨Z314,Z4024,Z314,Z314⟩,Z1063,(R (R Z1899 u97 97) u117 117),(R u126 Z2998 126)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,Z1248,Z2103,Z3496⟩,⟨Z651,Z1427,(R (R Z2297 u47 47) u61 61),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3964,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),(R u126 Z2794 126)⟩,⟨⟨Z346,Z4042,Z346,Z346⟩,Z1130,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1288,(R u98 Z2145 98),Z3589⟩,⟨Z690,Z1452,Z2333,Z3860⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,Z951,(R Z1794 u97 97),(R u55 Z2869 55)⟩,⟨⟨Z400,Z4061,Z400,Z400⟩,Z1187,(R (R Z2009 u111 111) u119 119),Z3321⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨Z723,Z1508,(R (R Z2459 u47 47) u64 64),Z3906⟩⟩,⟨⟨⟨Z262,Z4005,Z262,Z262⟩,(R u18 Z986 18),(R u98 Z1837 98),Z2946⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R Z2059 u112 112),Z3434⟩,⟨Z616,(R Z1391 u123 123),Z2235,Z3719⟩,⟨Z782,(R u127 (R u95 Z1583 95) 127),(R u55 Z2607 55),Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z817,Z1643,Z2682⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z3015⟩,⟨⟨Z524,Z4116,Z524,Z524⟩,Z1265,(R Z2114 u97 97),Z3524⟩,⟨Z657,Z1432,Z2307,Z3823⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z351,Z4046,Z351,Z351⟩,(R u55 Z1139 55),(R u55 Z1964 55),(R u126 Z3221 126)⟩,⟨⟨Z554,(R Z4134 u112 112),Z554,Z554⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3596⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),(R u126 Z2361 126),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3987,(R u1 Z213 1),(R u1 Z213 1)⟩,Z963,(R u34 Z1800 34),Z2904⟩,⟨⟨Z405,Z4067,Z405,Z405⟩,Z1196,Z2019,Z3327⟩,⟨⟨Z597,(R Z4153 u117 117),Z597,Z597⟩,(R Z1362 u31 31),Z2211,Z3651⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1533 126),(R (R Z2537 u97 97) u117 117),Z3911⟩⟩,⟨⟨⟨Z282,Z4009,Z282,Z282⟩,(R u82 Z1007 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z4093 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1225,Z2070,Z3456⟩,⟨Z622,Z1399,Z2252,Z3733⟩,⟨Z786,(R u127 (R u95 Z1592 95) 127),Z2630,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z828 u112 112),(R u34 (R u1 Z1668 1) 34),Z2696⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R u82 Z1109 82),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1274,(R u34 Z2119 34),Z3559⟩,⟨Z664,Z1438,(R (R Z2323 u111 111) u125 125),Z3840⟩⟩,⟨⟨⟨Z176,Z3973,Z176,Z176⟩,(R u82 Z912 82),Z1778,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z372,Z4051,Z372,Z372⟩,(R u95 Z1160 95),(R u55 Z1977 55),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z559,(R Z4138 u112 112),Z559,Z559⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3615⟩,⟨Z714,Z1479,(R u126 Z2365 126),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,Z969,(R u34 Z1812 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2034,Z3339⟩,⟨⟨Z605,(R Z4158 u117 117),Z605,Z605⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3690⟩,⟨(R u95 Z764 95),Z1538,(R u34 (R u18 Z2561 18) 34),Z3915⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4013,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1011 82),Z1866,Z2968⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,Z1229,Z2089,Z3463⟩,⟨Z630,Z1404,Z2259,Z3741⟩,⟨Z791,(R u127 (R u95 Z1598 95) 127),(R Z2643 u119 119),(R Z3935 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3942,(R u65 Z24 65),(R u65 Z24 65)⟩,Z796,(R (R Z1628 u31 31) u64 64),Z2652⟩,⟨⟨Z308,Z4020,Z308,Z308⟩,Z1043,Z1882,Z2994⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1239,Z2097,Z3491⟩,⟨Z646,Z1420,(R Z2275 u112 112),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3961,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R u55 Z2716 55)⟩,⟨⟨Z342,Z4039,Z342,Z342⟩,(R u82 Z1120 82),(R u98 Z1943 98),Z3113⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,Z1285,(R u34 Z2134 34),Z3578⟩,⟨Z669,Z1443,Z2329,Z3854⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3978,(R Z191 u66 66),(R Z191 u66 66)⟩,Z935,Z1790,Z2859⟩,⟨⟨Z391,Z4058,Z391,Z391⟩,(R Z1178 u119 119),(R (R Z2005 u111 111) u119 119),Z3317⟩,⟨⟨Z564,(R Z4144 u117 117),Z564,Z564⟩,(R u82 Z1328 82),(R Z2192 u47 47),Z3632⟩,⟨Z720,Z1502,Z2448,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3999 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z981 18),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2047,Z3412⟩,⟨⟨Z613,Z4165,Z613,Z613⟩,(R u95 Z1378 95),Z2229,Z3706⟩,⟨Z779,(R u126 Z1545 126),Z2594,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3946,(R u65 Z29 65),(R u65 Z29 65)⟩,Z808,(R u95 Z1633 95),Z2679⟩,⟨⟨Z315,(R Z4025 u112 112),Z315,Z315⟩,(R Z1072 u117 117),(R (R Z1901 u97 97) u117 117),(R u126 Z3003 126)⟩,⟨⟨Z518,Z4112,Z518,Z518⟩,Z1256,Z2106,Z3498⟩,⟨Z652,Z1428,(R (R Z2299 u47 47) u61 61),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3965,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2795⟩,⟨⟨Z347,Z4043,Z347,Z347⟩,Z1132,(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3591⟩,⟨Z694,Z1453,Z2342,Z3861⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3983,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,(R Z1795 u97 97),Z2897⟩,⟨⟨Z401,Z4062,Z401,Z401⟩,Z1190,(R (R Z2010 u111 111) u119 119),Z3323⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R u82 Z1334 82),Z2198,Z3641⟩,⟨Z724,(R Z1525 u62 62),(R (R Z2460 u47 47) u64 64),Z3907⟩⟩,⟨⟨⟨Z275,Z4006,Z275,Z275⟩,(R u82 Z997 82),(R u98 Z1838 98),Z2947⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R Z2063 u112 112),Z3437⟩,⟨Z617,Z1394,Z2240,Z3722⟩,⟨Z783,(R u127 (R u95 Z1586 95) 127),(R u55 Z2613 55),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3951,(R u1 Z99 1),(R u1 Z99 1)⟩,Z820,(R Z1658 u128 128),Z2690⟩,⟨⟨Z329,(R Z4029 u117 117),Z329,Z329⟩,(R u18 Z1087 18),(R u34 Z1916 34),Z3071⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,Z1267,(R Z2115 u97 97),Z3546⟩,⟨Z659,Z1433,Z2309,Z3833⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3970,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z907 82),Z1746,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z352,Z4047,Z352,Z352⟩,(R u55 Z1142 55),(R u55 Z1968 55),(R u126 Z3222 126)⟩,⟨⟨Z556,(R Z4135 u112 112),Z556,Z556⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3602⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),Z2362,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3988,(R u65 Z221 65),(R u65 Z221 65)⟩,Z964,(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4068,Z406,Z406⟩,Z1197,Z2020,Z3328⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3654⟩,⟨(R (R Z750 u31 31) u47 47),Z1534,(R (R Z2539 u97 97) u117 117),Z3912⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R u82 Z1008 82),Z1850,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1226,Z2076,Z3458⟩,⟨Z625,Z1400,Z2253,Z3735⟩,⟨Z787,(R u127 (R u95 Z1594 95) 127),Z2636,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3956 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2697⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R u82 Z1113 82),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1277,(R u34 Z2122 34),Z3560⟩,⟨Z665,Z1439,(R Z2324 u111 111),Z3841⟩⟩,⟨⟨⟨Z184,Z3974,Z184,Z184⟩,(R u82 Z914 82),Z1779,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z380,Z4053,Z380,Z380⟩,Z1161,Z1985,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z560,(R Z4139 u112 112),Z560,Z560⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3616⟩,⟨Z715,(R u95 Z1485 95),(R u126 Z2374 126),Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,Z970,(R u34 Z1815 34),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,Z2040,Z3341⟩,⟨⟨Z606,(R Z4159 u117 117),Z606,Z606⟩,(R u95 Z1368 95),(R (R Z2222 u111 111) u123 123),Z3691⟩,⟨(R u95 Z767 95),(R u126 Z1539 126),(R u98 (R u82 Z2577 82) 98),Z3916⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4014,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1012 82),Z1867,Z2969⟩,⟨⟨(R Z483 u2 2),Z4104,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1231,Z2091,Z3465⟩,⟨Z632,Z1406,Z2265,Z3745⟩,⟨Z792,(R u127 (R u95 Z1599 95) 127),(R Z2644 u123 123),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,(R (R Z1629 u31 31) u64 64),Z2667⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,Z1046,Z1887,Z2995⟩,⟨⟨Z498,(R Z4109 u117 117),Z498,Z498⟩,Z1242,Z2100,Z3493⟩,⟨Z648,Z1423,Z2276,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3962,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),Z2753⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R u82 Z1121 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,Z1286,(R u34 Z2135 34),Z3579⟩,⟨Z670,Z1445,Z2330,Z3858⟩⟩,⟨⟨⟨Z194,Z3979,Z194,Z194⟩,Z940,Z1791,(R u55 Z2865 55)⟩,⟨⟨Z395,Z4059,Z395,Z395⟩,Z1182,(R Z2006 u111 111),Z3318⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R u82 Z1329 82),(R (R Z2193 u47 47) u59 59),Z3633⟩,⟨Z721,Z1503,(R (R Z2456 u47 47) u64 64),Z3903⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4000 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2053,Z3417⟩,⟨Z614,(R u95 Z1379 95),Z2230,Z3716⟩,⟨Z780,(R u126 Z1546 126),(R u55 Z2601 55),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z814,(R u95 Z1634 95),Z2680⟩,⟨⟨Z320,Z4026,Z320,Z320⟩,(R Z1074 u117 117),(R (R Z1903 u97 97) u117 117),(R u126 Z3004 126)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,Z1259,Z2109,Z3500⟩,⟨Z653,Z1429,(R (R Z2300 u47 47) u61 61),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z902 82),(R u98 Z1740 98),(R Z2802 u117 117)⟩,⟨⟨Z349,Z4044,Z349,Z349⟩,(R u55 Z1133 55),Z1958,(R Z3123 u128 128)⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3593⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),Z2344,Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3984,(R u1 Z207 1),(R u1 Z207 1)⟩,Z961,(R Z1796 u97 97),Z2898⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,Z1191,Z2011,Z3324⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,Z1337,Z2200,Z3642⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1530 126),Z2488,Z3908⟩⟩,⟨⟨⟨Z276,(R Z4007 u117 117),Z276,Z276⟩,(R u82 Z998 82),(R u98 Z1839 98),Z2948⟩,⟨⟨(R u65 Z449 65),(R Z4085 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,Z2064,Z3439⟩,⟨Z618,Z1395,Z2242,Z3724⟩,⟨Z784,(R u127 (R u95 Z1588 95) 127),Z2623,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3952 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z826 u112 112),(R u34 (R u1 Z1663 1) 34),Z2691⟩,⟨⟨Z330,Z4030,Z330,Z330⟩,(R u18 Z1088 18),(R u34 Z1918 34),Z3087⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1268,(R Z2116 u97 97),Z3547⟩,⟨Z660,Z1436,Z2311,Z3835⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,(R u82 Z909 82),Z1769,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R u55 Z1145 55),(R u55 Z1970 55),(R u126 Z3223 126)⟩,⟨⟨Z557,(R (R Z4136 u112 112) u117 117),Z557,Z557⟩,(R u18 Z1305 18),(R u98 Z2158 98),Z3613⟩,⟨Z705,(R u95 Z1474 95),(R u126 Z2363 126),Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3989,(R u65 Z225 65),(R u65 Z225 65)⟩,Z965,(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,Z2029,Z3333⟩,⟨⟨Z600,Z4155,Z600,Z600⟩,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3670⟩,⟨(R u95 Z756 95),(R u126 Z1535 126),(R u34 (R u18 Z2551 18) 34),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,(R u82 Z1009 82),Z1852,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,Z1227,Z2080,Z3460⟩,⟨Z626,Z1401,Z2257,Z3737⟩,⟨Z789,(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1714 34),Z2699⟩,⟨⟨Z335,Z4035,Z335,Z335⟩,(R u82 Z1114 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,Z1280,(R u34 Z2125 34),Z3572⟩,⟨Z666,Z1440,(R (R Z2325 u111 111) u125 125),Z3847⟩⟩,⟨⟨⟨Z185,Z3975,Z185,Z185⟩,(R u82 (R Z916 u66 66) 82),Z1780,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,(R u95 Z1163 95),Z1988,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z561,Z4141,Z561,Z561⟩,(R u82 Z1322 82),Z2166,Z3618⟩,⟨Z716,(R Z1498 u125 125),(R u126 Z2375 126),Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z971 18),Z1824,Z2912⟩,⟨⟨(R u1 Z423 1),Z4073,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1211,Z2041,Z3352⟩,⟨⟨Z607,(R Z4160 u117 117),Z607,Z607⟩,Z1370,Z2223,Z3697⟩,⟨(R Z772 u111 111),Z1540,(R u98 (R u82 Z2583 82) 98),Z3918⟩⟩,⟨⟨⟨Z300,Z4017,Z300,Z300⟩,Z1023,Z1872,(R Z2990 u62 62)⟩,⟨⟨(R Z484 u2 2),(R Z4105 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1234,Z2093,Z3467⟩,⟨Z633,Z1407,Z2269,Z3756⟩,⟨Z793,(R u95 Z1600 95),(R (R Z2645 u119 119) u123 123),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,(R (R Z1630 u31 31) u64 64),Z2670⟩,⟨⟨Z310,Z4023,Z310,Z310⟩,Z1057,Z1893,(R u126 Z2997 126)⟩,⟨⟨(R Z510 u66 66),Z4110,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1247,Z2102,Z3495⟩,⟨Z650,Z1424,Z2283,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R u126 Z2793 126)⟩,⟨⟨Z345,(R Z4041 u112 112),Z345,Z345⟩,Z1129,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z545,(R Z4128 u117 117),Z545,Z545⟩,Z1287,(R u34 Z2137 34),Z3582⟩,⟨Z678,Z1447,Z2331,Z3859⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3981,(R u1 Z195 1),(R u1 Z195 1)⟩,Z950,Z1792,(R u55 Z2866 55)⟩,⟨⟨Z399,(R Z4060 u117 117),Z399,Z399⟩,Z1184,(R (R Z2008 u111 111) u119 119),Z3319⟩,⟨⟨Z588,Z4146,Z588,Z588⟩,(R u82 Z1331 82),(R (R Z2195 u47 47) u59 59),Z3635⟩,⟨Z722,Z1506,(R (R Z2458 u47 47) u64 64),Z3904⟩⟩,⟨⟨⟨Z244,Z4004,Z244,Z244⟩,(R u18 Z985 18),(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2056,Z3432⟩,⟨Z615,(R u95 Z1384 95),Z2233,Z3718⟩,⟨Z781,Z1547,(R u55 Z2606 55),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3949,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z815,(R u95 Z1637 95),Z2681⟩,⟨⟨Z323,Z4027,Z323,Z323⟩,Z1076,Z1905,(R u126 Z3010 126)⟩,⟨⟨Z522,(R Z4115 u112 112),Z522,Z522⟩,Z1260,(R Z2112 u97 97),Z3521⟩,⟨Z654,Z1430,(R (R Z2302 u47 47) u61 61),Z3799⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,(R u82 Z903 82),(R u98 Z1742 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z350,(R Z4045 u117 117),Z350,Z350⟩,(R u55 Z1136 55),(R u55 Z1961 55),(R u126 Z3220 126)⟩,⟨⟨Z551,(R Z4133 u112 112),Z551,Z551⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3595⟩,⟨Z702,(R (R Z1470 u31 31) u61 61),(R Z2354 u62 62),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z962,Z1799,Z2901⟩,⟨⟨Z404,Z4065,Z404,Z404⟩,Z1192,Z2016,Z3325⟩,⟨⟨Z595,Z4150,Z595,Z595⟩,Z1341,Z2205,Z3644⟩,⟨(R (R Z748 u31 31) u47 47),Z1532,Z2511,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4008 u117 117),Z281,Z281⟩,(R u82 Z1000 82),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,Z2067,Z3452⟩,⟨Z621,Z1398,Z2247,Z3730⟩,⟨Z785,(R u127 (R u95 Z1589 95) 127),Z2624,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),(R u34 (R u1 Z1666 1) 34),Z2692⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,(R u82 Z1107 82),Z1929,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z530,(R Z4119 u117 117),Z530,Z530⟩,Z1271,Z2117,Z3553⟩,⟨Z663,Z1437,Z2320,Z3837⟩⟩,⟨⟨⟨Z175,(R Z3972 u112 112),Z175,Z175⟩,(R u82 Z910 82),Z1777,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z363,Z4050,Z363,Z363⟩,(R u55 Z1148 55),(R u55 Z1974 55),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z558,(R Z4137 u112 112),Z558,Z558⟩,(R u18 Z1306 18),(R u98 Z2160 98),Z3614⟩,⟨Z706,(R u95 Z1476 95),Z2364,Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,Z967,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4070 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,Z2031,Z3337⟩,⟨⟨Z601,Z4156,Z601,Z601⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3671⟩,⟨(R u95 Z762 95),(R u126 Z1536 126),(R u34 (R u18 Z2557 18) 34),Z3914⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R u82 Z1010 82),Z1854,Z2965⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,Z1228,Z2088,Z3462⟩,⟨Z628,Z1403,Z2258,Z3739⟩,⟨Z790,(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1719 34),(R u55 Z2712 55)⟩,⟨⟨Z336,Z4036,Z336,Z336⟩,(R u82 Z1115 82),(R u98 Z1938 98),Z3111⟩,⟨⟨Z541,(R Z4124 u112 112),Z541,Z541⟩,Z1282,(R u34 Z2131 34),Z3574⟩,⟨Z667,Z1441,(R (R Z2326 u111 111) u125 125),Z3848⟩⟩,⟨⟨⟨Z187,(R Z3976 u117 117),Z187,Z187⟩,Z917,Z1781,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z383,Z4055,Z383,Z383⟩,(R u95 Z1169 95),Z1991,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z562,Z4142,Z562,Z562⟩,(R u82 Z1323 82),Z2170,Z3619⟩,⟨Z718,Z1500,(R Z2377 u112 112),Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3997,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z972 18),(R u98 Z1826 98),Z2922⟩,⟨⟨(R u1 Z424 1),(R Z4074 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1212,Z2043,Z3384⟩,⟨⟨Z611,Z4162,Z611,Z611⟩,(R u95 Z1372 95),Z2224,Z3703⟩,⟨Z777,(R u126 Z1541 126),(R u98 (R u82 Z2586 82) 98),Z3919⟩⟩,⟨⟨⟨Z302,Z4018,Z302,Z302⟩,Z1032,Z1875,(R Z2991 u62 62)⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1235,Z2094,Z3488⟩,⟨Z634,Z1412,(R Z2270 u112 112),Z3758⟩,⟨Z794,Z1606,(R (R Z2646 u119 119) u123 123),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
