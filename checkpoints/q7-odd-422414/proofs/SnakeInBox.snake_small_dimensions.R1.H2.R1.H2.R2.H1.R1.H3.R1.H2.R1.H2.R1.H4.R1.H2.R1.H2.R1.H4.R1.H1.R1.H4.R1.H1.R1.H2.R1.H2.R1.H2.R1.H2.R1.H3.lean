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
private def s2512264 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7046766601) (lf 1744981) (lf 3490145)) (node (lf 113809185431691) (lf 8929061900174174208146) (lf 120960977617050) (lf 105563585773596)) (node (lf 118207768879239) (lf 1548349) (lf 1990771) (lf 113261912113206)) (node (lf 1288047087694561294) (lf 14564335817) (lf 3408159) (lf 16643981413))) (node (node (lf 10134560903) (lf 837765199679471754) (lf 9003002018649834406036) (lf 3342709)) (node (lf 114908697059469) (lf 9002857885867424759956) (lf 1585320401323098144) (lf 117658348077086)) (node (lf 6789122479188201341064) (lf 1532087) (lf 13724904574675183108148) (lf 126456320278586)) (node (lf 53330676293663) (lf 6241787981) (lf 3162419) (lf 53330676293663))) (node (node (lf 900812294115631238) (lf 792729753094504590) (lf 118211594469526) (lf 102264245534736)) (node (lf 14161191059) (lf 35737953558553) (lf 128108608643271) (lf 1335363)) (node (lf 120407194837147) (lf 680003) (lf 1693419987324829752) (lf 14630469699)) (node (lf 106113677861009) (lf 113813011087502) (lf 3506497) (lf 106113677861009))) (node (node (lf 11476885643) (lf 1466419) (lf 136903762026649) (lf 102264782405656)) (node (lf 1237015) (lf 136901614280857) (lf 136355079848104) (lf 100067235512366)) (node (lf 8043618172539877081226) (lf 127008023044231) (lf 3449251) (lf 14362214486)) (node (lf 88859811084653856798556166) (lf 102157552558725185994768402) (lf 3359063) (lf 88859811084653856798556166)))) (node (node (node (lf 1204363) (lf 11342766217) (lf 5973385237) (lf 3309923)) (node (lf 113811198713999) (lf 3825639445) (lf 53332555817045) (lf 10469769244)) (node (lf 118209782145159) (lf 33539064438813) (lf 1666395641519685682) (lf 12214640694)) (node (lf 10671546511) (lf 14564270217) (lf 3178789) (lf 16241279088))) (node (node (lf 11208351879) (lf 3288702989) (lf 1540279456911474758) (lf 3449251)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 13060754226330580041762) (lf 126454441230366)) (node (lf 7969822190145161576584) (lf 1499295) (lf 136905641320629) (lf 12885450816)) (node (lf 53328528777233) (lf 5436465227) (lf 3424567) (lf 53328528777233))) (node (node (lf 1812062219) (lf 35737416622097) (lf 66526963769431) (lf 117657408552976)) (node (lf 12013756563) (lf 66524816023605) (lf 127558852821158) (lf 14362632278)) (node (lf 120407060603019) (lf 1745097) (lf 136905574121656) (lf 117661569302606)) (node (lf 811043) (lf 62128917192781) (lf 3195205) (lf 811043))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 1117012018962530456) (lf 117657945423896)) (node (lf 47832447000599) (lf 136901614182553) (lf 15235375275) (lf 113261375242286)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 3211529) (lf 14630559834)) (node (lf 127004935774343) (lf 118211795902611) (lf 3539287) (lf 127004935774343)))) (node (node (node (lf 1105927) (lf 15637815465) (lf 14832804051) (lf 3285391)) (node (lf 113811198697607) (lf 12416622771) (lf 12839366271999003951132) (lf 136349911810076)) (node (lf 7896026202252887867526) (lf 106115557138589) (lf 134706483585203) (lf 136351656640566)) (node (lf 18144022470673) (lf 12175202411205714526218) (lf 3309861) (lf 18144022470673))) (node (node (lf 13356032135) (lf 3288719375) (lf 119311441748167) (lf 3219847)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 860261) (lf 11677319203)) (node (lf 50029859676187) (lf 11806208974138999439392) (lf 16712114357) (lf 12885688384)) (node (lf 53330676293657) (lf 5302214671) (lf 3391803) (lf 53330676293657))) (node (node (lf 5033517067) (lf 35737416572945) (lf 66526963769417) (lf 9664593936)) (node (lf 10182981059645284720658) (lf 101717107974297) (lf 1908841) (lf 1335392)) (node (lf 102815008776331) (lf 118211393167559) (lf 2007229) (lf 126457662455886)) (node (lf 1859747) (lf 114912858284177) (lf 3162439) (lf 1859747))) (node (node (lf 17043571204107) (lf 102816485367955) (lf 1558296054712647754) (lf 10201464856)) (node (lf 47830836371463) (lf 1414163272303001642) (lf 925743) (lf 11677769774)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 3178773) (lf 136354072559706)) (node (lf 8486285992611741450374) (lf 133605361377491) (lf 3440987) (lf 8486285992611741450374)))) (node (node (node (lf 4764852231) (lf 1400875) (lf 16443449557) (lf 3506547)) (node (lf 44533509398543) (lf 12685090997) (lf 14832803997) (lf 102265185058846)) (node (lf 48932092911641) (lf 1581243) (lf 134156727763122) (lf 117660227125306)) (node (lf 35736342749209) (lf 14698504331) (lf 3309863) (lf 35736342749209))) (node (node (lf 84122371432583) (lf 11879702695) (lf 118761685926086) (lf 85771570872336)) (node (lf 1812127763) (lf 828762948696850582) (lf 7047274535) (lf 12482723875)) (node (lf 50029859659787) (lf 12953559217) (lf 66528305946681) (lf 133053792796736)) (node (lf 88521357598865) (lf 113813078204559) (lf 3350935) (lf 88521357598865))) (node (node (lf 13624254603) (lf 106114751783057) (lf 119311441764505) (lf 86871619387416)) (node (lf 117108525670547) (lf 136901614297257) (lf 136904835915945) (lf 1335408)) (node (lf 6862900449933387776138) (lf 118210990497927) (lf 3227907) (lf 119861129461846)) (node (lf 1482921) (lf 50033618231379) (lf 3260747) (lf 1482921))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 121510733439179) (lf 10940022812)) (node (lf 118207768879251) (lf 12685107379) (lf 1648379043114500142) (lf 136351119769646)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3522841) (lf 16241279072)) (node (lf 7046766631) (lf 981902380739747986) (lf 3318163) (lf 7046766631))))) (node (node (node (node (lf 1138823) (lf 89464347826477860678582280) (lf 5973385299) (lf 3514795)) (node (lf 87420906365063) (lf 8929061901273685835922) (lf 120960977551514) (lf 113260167282716)) (node (lf 118208171532435) (lf 35738222026805) (lf 64329148424243) (lf 117659958689846)) (node (lf 1288046537603203086) (lf 15638077641) (lf 3440927) (lf 15435956326))) (node (node (lf 11208302727) (lf 4094009387) (lf 1761367) (lf 3252619)) (node (lf 114909770817679) (lf 1499191) (lf 1585320401323032608) (lf 119857371365406)) (node (lf 7969714099905612644488) (lf 1532079) (lf 13724918087123332661300) (lf 12483166266)) (node (lf 35736342732825) (lf 5436448781) (lf 3309875) (lf 35736342732825))) (node (node (lf 900812294652502150) (lf 1450033) (lf 1777753) (lf 105562780467216)) (node (lf 10403111059) (lf 66524816023607) (lf 128108608643239) (lf 13825064995)) (node (lf 102814874558611) (lf 811075) (lf 136905641238745) (lf 786499)) (node (lf 319523) (lf 1712209) (lf 3522881) (lf 319523))) (node (node (lf 13624369291) (lf 32439284441139) (lf 136903761928345) (lf 105563317338136)) (node (lf 17044108140563) (lf 106115288604825) (lf 1859787) (lf 102266258800686)) (node (lf 1286173) (lf 963883583378350214) (lf 3514795) (lf 133055269191766)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 3408215) (lf 127005338443943)))) (node (node (node (lf 1335435) (lf 15637749927) (lf 6241820693) (lf 3342691)) (node (lf 113810124955787) (lf 7852204085) (lf 53332555817037) (lf 126454307012636)) (node (lf 6715326495144419672198) (lf 35738221912093) (lf 1666395090623021106) (lf 126456051843126)) (node (lf 720663361889681550) (lf 15638012041) (lf 3195173) (lf 16643981424))) (node (node (lf 13355835527) (lf 1433647) (lf 1540279456911474710) (lf 3506553)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 16309346531) (lf 10604118046)) (node (lf 7969822190145161560200) (lf 1433759) (lf 16443662549) (lf 113262583201856)) (node (lf 53330676293661) (lf 5436465223) (lf 3506487) (lf 53330676293661))) (node (node (lf 2885804043) (lf 62126769446959) (lf 53332287348761) (lf 119856431841296)) (node (lf 14161240211) (lf 66524816023593) (lf 1044962122311188646) (lf 14630469667)) (node (lf 120409073885339) (lf 1736904) (lf 136905573990584) (lf 119860592590926)) (node (lf 1368227) (lf 53331750395921) (lf 3260741) (lf 1368227))) (node (node (lf 9664831626) (lf 92487031301390908245950482) (lf 1117012018962432152) (lf 119856968712216)) (node (lf 30238650327059) (lf 7084382990303170461848) (lf 15168258218) (lf 117659421818926)) (node (lf 103914386186389) (lf 5436416071) (lf 3326217) (lf 126458467762266)) (node (lf 127005338427527) (lf 133605361361107) (lf 3293529) (lf 127005338427527)))) (node (node (node (lf 1006706695) (lf 12416524425) (lf 16443416787) (lf 3359091)) (node (lf 113811198828687) (lf 12685058227) (lf 14832853205) (lf 10940039198)) (node (lf 7896026205551489900678) (lf 12953559197) (lf 133605898215603) (lf 105565599039546)) (node (lf 35736342749213) (lf 14698537163) (lf 3326245) (lf 35736342749213))) (node (node (lf 7305658333200028598407) (lf 3154468903) (lf 119311441748119) (lf 3416479)) (node (lf 1204243) (lf 101717107957911) (lf 958565) (lf 11678277678)) (node (lf 50031738724379) (lf 1441187618913452064) (lf 16443416757) (lf 12885729344)) (node (lf 53330676293649) (lf 5302181903) (lf 3440955) (lf 53330676293649))) (node (node (lf 9597722763) (lf 62126769446953) (lf 66526963769369) (lf 133050571571216)) (node (lf 10182981059645553156114) (lf 136901614297269) (lf 66528037642313) (lf 15435874339)) (node (lf 120407194820747) (lf 127007486189767) (lf 16376365244) (lf 13825343566)) (node (lf 10773348927599370633250) (lf 14027440328) (lf 3211591) (lf 10773348927599370633250))) (node (node (lf 17043571204103) (lf 133603213615283) (lf 1558296054712647706) (lf 133051108442136)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 843855) (lf 126455514972206)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 3277077) (lf 827488)) (node (lf 1384489) (lf 120410953375891) (lf 3490139) (lf 1384489)))) (node (node (node (lf 2617434119) (lf 10994466657705893576714) (lf 14564368533) (lf 3539315)) (node (lf 44533509398537) (lf 12416622741) (lf 121510666338460) (lf 105563719991326)) (node (lf 84628054252200188107210772) (lf 1581239) (lf 133605831098546) (lf 119859250413626)) (node (lf 53328528793625) (lf 119860593516682) (lf 3408169) (lf 53328528793625))) (node (node (lf 92919001325703) (lf 11745452199) (lf 972895731106496662) (lf 86871082516496)) (node (lf 3422773267) (lf 1515577) (lf 6913024071) (lf 12483584058)) (node (lf 50031738740763) (lf 869298094524989600) (lf 1693419988130267224) (lf 136352327729216)) (node (lf 106113677910161) (lf 114363102478534) (lf 3375425) (lf 106113677910161))) (node (node (lf 10403045515) (lf 106114751733905) (lf 136903762043081) (lf 10939990040)) (node (lf 99516339658901) (lf 136901614297241) (lf 136904835670185) (lf 16241680498)) (node (lf 8043618172539944263826) (lf 127008023109831) (lf 3293443) (lf 14362083414)) (node (lf 12080971938) (lf 63227757764691) (lf 3342667) (lf 12080971938))) (node (node (lf 25840603750407) (lf 6863008549520194945170) (lf 121510733439131) (lf 95667980976156)) (node (lf 87421443301511) (lf 12550824107) (lf 7584161873) (lf 102266795671606)) (node (lf 1302559) (lf 14564270279) (lf 3391773) (lf 16643981408)) (node (lf 3825606697) (lf 1089988771796639890) (lf 3375457) (lf 3825606697))))) (node (node (node (node (lf 1204359) (lf 11879653543) (lf 7852433491) (lf 3539297)) (node (lf 113809185431687) (lf 1482805) (lf 120410617757850) (lf 117658213859356)) (node (lf 118209782145171) (lf 35738222026797) (lf 1666395641519816786) (lf 119858981978166)) (node (lf 10671579287) (lf 14027399305) (lf 3490079) (lf 133056342933606))) (node (node (lf 13355786375) (lf 3020251149) (lf 48934106587159) (lf 3375481)) (node (lf 114910844559501) (lf 11437233557518980268054) (lf 1585320401054597152) (lf 10603986974)) (node (lf 7969822190145161576596) (lf 1532063) (lf 16712114419) (lf 133053390143546)) (node (lf 53328528777241) (lf 12249052440094493458444) (lf 3359031) (lf 53328528777241))) (node (node (lf 1006739467) (lf 35737416622125) (lf 53332287348821) (lf 9664225296)) (node (lf 12013723795) (lf 66524279136281) (lf 127008828350631) (lf 13825761358)) (node (lf 120407060603027) (lf 630857) (lf 136904835801273) (lf 15435874371)) (node (lf 352291) (lf 62128917192783) (lf 3547567) (lf 352291))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 1117012018962530504) (lf 10201096216)) (node (lf 30238650343447) (lf 136902151184553) (lf 1859755) (lf 105564793733166)) (node (lf 51131384569877) (lf 1035941177416278150) (lf 3547567) (lf 136353804124246)) (node (lf 100616656707719) (lf 120410953392339) (lf 3424599) (lf 100616656707719)))) (node (node (node (lf 1335443) (lf 12416589993) (lf 7852433429) (lf 3309929)) (node (lf 113811198697611) (lf 4094074901) (lf 53332555816989) (lf 10469900316)) (node (lf 7895918115861830975622) (lf 103916399665309) (lf 134706483716307) (lf 12214730806)) (node (lf 1318945) (lf 8560262142083443769480) (lf 3227941) (lf 136355683172466))) (node (node (lf 11208417415) (lf 3288719403) (lf 1540279456911376406) (lf 3539321)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 133056343859362) (lf 133051511095326)) (node (lf 1269787) (lf 864793395251757214) (lf 16443662517) (lf 117660629778496)) (node (lf 35736342700049) (lf 5436465167) (lf 3522871) (lf 35736342700049))) (node (node (lf 5033287691) (lf 62125695688721) (lf 66526426882073) (lf 9664462864)) (node (lf 14161436819) (lf 66524816023577) (lf 127558852591782) (lf 14631067738)) (node (lf 102815008776339) (lf 1630279) (lf 136904768684216) (lf 13825212494)) (node (lf 1400995) (lf 62128917192777) (lf 3293509) (lf 1400995))) (node (node (lf 10470137994) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 10201333784)) (node (lf 47830836371475) (lf 9150449853405433594024) (lf 925799) (lf 119858445107246)) (node (lf 103914386186381) (lf 7047028807) (lf 3244303) (lf 14630649946)) (node (lf 127005875298439) (lf 120410819158163) (lf 3359067) (lf 127005875298439)))) (node (node (node (lf 2617319431) (lf 15637881001) (lf 14295916693) (lf 3391859)) (node (lf 6420178585566483398790) (lf 12148170901) (lf 121510733455517) (lf 95668115193886)) (node (lf 7896026205551422750854) (lf 12685058205) (lf 134156727894226) (lf 12482797626)) (node (lf 53328528793629) (lf 120410416439435) (lf 3162407) (lf 53328528793629))) (node (node (lf 9740205152083120300038) (lf 3154468879) (lf 119311441649815) (lf 3383707)) (node (lf 1812111379) (lf 12416639143) (lf 1892455) (lf 12214255651)) (node (lf 32437673615379) (lf 1441187618913386528) (lf 1117027414004367540) (lf 126456722931776)) (node (lf 88521357631641) (lf 114912858300615) (lf 3506491) (lf 88521357631641))) (node (node (lf 10403029131) (lf 62126769446929) (lf 103972048106303450790821912) (lf 136349106503696)) (node (lf 86321931657363) (lf 136902151184567) (lf 108807456308923179341512744) (lf 15436374118)) (node (lf 120409073868947) (lf 113812943986823) (lf 3162371) (lf 133054732320846)) (node (lf 1384611) (lf 14027391120) (lf 3342663) (lf 1384611))) (node (node (lf 25840603766799) (lf 133602810945683) (lf 1558296054712582170) (lf 136349643374616)) (node (lf 87421443301523) (lf 1414163272302936090) (lf 843823) (lf 11677859886)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 3375385) (lf 15435874400)) (node (lf 3288670247) (lf 133605092909203) (lf 3539291) (lf 3288670247)))) (node (node (node (lf 4764917767) (lf 11745452171) (lf 16443482325) (lf 3277173)) (node (lf 82209907429036952849072136) (lf 16443187381) (lf 53332555800609) (lf 10603749406)) (node (lf 84628054252200188107210760) (lf 1581231) (lf 2007157) (lf 12483035194)) (node (lf 35736342749201) (lf 5436448843) (lf 3309867) (lf 35736342749201))) (node (node (lf 92919001391241) (lf 11745452175) (lf 118761685926038) (lf 95667175669776)) (node (lf 5570453523) (lf 35737953558581) (lf 6913024039) (lf 12885426211)) (node (lf 87421711769747) (lf 581699) (lf 1693419988130267192) (lf 13825065027)) (node (lf 88521223381137) (lf 114363102478478) (lf 3408193) (lf 88521223381137))) (node (node (lf 11476787339) (lf 105564995961000) (lf 119311441666201) (lf 95667712540696)) (node (lf 117108525703317) (lf 106115288703129) (lf 136355080093864) (lf 16643981347)) (node (lf 8043618172539944263818) (lf 118211393151111) (lf 3326211) (lf 14362124374)) (node (lf 1368103) (lf 63228026200147) (lf 3375437) (lf 1368103))) (node (node (lf 81605370723237347941498886) (lf 8929061901273753084066) (lf 120410684874907) (lf 100066027552796)) (node (lf 118208171548823) (lf 12550758555) (lf 7584161841) (lf 105565330604086)) (node (lf 1288047087694594070) (lf 15638012103) (lf 3490077) (lf 15435874405)) (node (lf 3288670217) (lf 1089990970819895442) (lf 3408225) (lf 3288670217))))) (node (node (node (node (lf 1335431) (lf 12416524455) (lf 7852466261) (lf 3162467)) (node (lf 113810124972175) (lf 7852171315) (lf 1810525) (lf 119857237147676)) (node (lf 118208171532423) (lf 35738222026781) (lf 1666395641519816754) (lf 12214599734)) (node (lf 10671579279) (lf 15638143177) (lf 3522847) (lf 136354877866086))) (node (node (lf 10134610055) (lf 4094042157) (lf 47834326425623) (lf 3424633)) (node (lf 114910844690577) (lf 1396146674501828646) (lf 1859683) (lf 10604027934)) (node (lf 7969822186296669536392) (lf 1499311) (lf 136905641320661) (lf 136351925076026)) (node (lf 35736342732817) (lf 1695823) (lf 3408183) (lf 35736342732817))) (node (node (lf 2885787659) (lf 35737416622121) (lf 53332287348809) (lf 113259361976336)) (node (lf 14161207443) (lf 35737953542169) (lf 127558852821190) (lf 14362001443)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 136905574121688) (lf 917571)) (node (lf 417827) (lf 53331750412305) (lf 3178821) (lf 417827))) (node (node (lf 42333143965709) (lf 63225878470707) (lf 977398781112287384) (lf 113259898847256)) (node (lf 47830836387863) (lf 136902151184537) (lf 1663147) (lf 11677491246)) (node (lf 85837127663781805736280084) (lf 1035945575462789254) (lf 3383707) (lf 14630518874)) (node (lf 127005875314855) (lf 133605092925651) (lf 3490135) (lf 127005875314855)))) (node (node (node (lf 89070240874630) (lf 11879653513) (lf 14564368595) (lf 3244399)) (node (lf 113810124955783) (lf 7852236853) (lf 53332555702301) (lf 133051376877596)) (node (lf 7896026205551489900690) (lf 12685107357) (lf 134706483716275) (lf 133053121708086)) (node (lf 18144022470681) (lf 1663051) (lf 3260709) (lf 18144022470681))) (node (node (lf 13355901063) (lf 3288719399) (lf 1540278906820018198) (lf 3187075)) (node (lf 7674638256168252850312) (lf 12416639155) (lf 827491) (lf 136350046027806)) (node (lf 32437673631771) (lf 1581121) (lf 16712114389) (lf 119859653066816)) (node (lf 53328528744465) (lf 5302214727) (lf 3359035) (lf 53328528744465))) (node (node (lf 5033385995) (lf 62126769446957) (lf 66526963769429) (lf 126453501706256)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 127008761233574) (lf 786467)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 2007261) (lf 13825253454)) (node (lf 1466531) (lf 62128917192721) (lf 3342661) (lf 1466531))) (node (node (lf 1171471) (lf 133602945179827) (lf 1794139) (lf 126454038577176)) (node (lf 30238650327047) (lf 1531963) (lf 925775) (lf 11677728814)) (node (lf 6936696433977169445004) (lf 4899528713) (lf 3522833) (lf 133055537627226)) (node (lf 6715398561535624495238) (lf 133604958691475) (lf 3391835) (lf 6715398561535624495238)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 14832836821) (lf 3424627)) (node (lf 7600842271574514024582) (lf 16443154611) (lf 14832853149) (lf 100066161770526)) (node (lf 1253401) (lf 864795044787683484) (lf 134156727894194) (lf 113262180548666)) (node (lf 18144022437905) (lf 13893197963) (lf 3211559) (lf 18144022437905))) (node (node (lf 9740205152083657170950) (lf 3154436111) (lf 118211661586583) (lf 83572547584016)) (node (lf 3422724115) (lf 12282290327) (lf 7047274567) (lf 12215148598)) (node (lf 32437673615371) (lf 1441187618644951072) (lf 2039929) (lf 12885819456)) (node (lf 88521357631633) (lf 114912858300559) (lf 3522875) (lf 88521357631633))) (node (node (lf 11476770955) (lf 97318524493969) (lf 136903762043093) (lf 85772107743256)) (node (lf 117108257235091) (lf 101717107875993) (lf 136904835915977) (lf 917539)) (node (lf 120409073868939) (lf 127008023060679) (lf 3187075) (lf 136353267253326)) (node (lf 1482915) (lf 1728595) (lf 3162443) (lf 1482915))) (node (node (lf 43432789811215) (lf 133602945163411) (lf 1558295504352788506) (lf 86871887822876)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 647215) (lf 133052584837166)) (node (lf 8117414155484147122316) (lf 7047028745) (lf 3490073) (lf 917600)) (node (lf 3825541159) (lf 133605361344659) (lf 3277149) (lf 3825541159)))) (node (node (node (lf 4765048839) (lf 12550758539) (lf 16443416725) (lf 3309941)) (node (lf 79724190736521) (lf 12685058197) (lf 1585320401323098192) (lf 113260301500446)) (node (lf 119307817394325) (lf 1581215) (lf 66528306159701) (lf 12483076154)) (node (lf 53328528793617) (lf 6241755211) (lf 3326251) (lf 53328528793617))) (node (node (lf 110511187435657) (lf 11745419407) (lf 118761685827734) (lf 100065222246416)) (node (lf 12013707411) (lf 35737953558569) (lf 6912794663) (lf 12886237248)) (node (lf 87421711769739) (lf 614467) (lf 1693419988130136120) (lf 14362001475)) (node (lf 106113677893785) (lf 114363102445710) (lf 3440961) (lf 106113677893785))) (node (node (lf 13624270987) (lf 105564995911824) (lf 136903762043033) (lf 100065759117336)) (node (lf 954862087250813074) (lf 136902151184565) (lf 128108541313192) (lf 16644333688)) (node (lf 8043618171440365453450) (lf 127007486173319) (lf 3350935) (lf 126458199326806)) (node (lf 56628540203047) (lf 63228026216531) (lf 3162451) (lf 56628540203047))) (node (node (lf 87420906365067) (lf 8929043885775664726162) (lf 120960977617098) (lf 102265050841116)) (node (lf 100615582834823) (lf 846779546229620890) (lf 7583965233) (lf 12214362166)) (node (lf 1288047087694594062) (lf 13490512009) (lf 3359007) (lf 917605)) (node (lf 7046832169) (lf 1089990970954113170) (lf 3440993) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b923c7c3f10871 0x190a126c24d04aa 0x1e46126863d0496 0x1e4e27684ef0ea1) (w 0x13c437980890c9d 0xe041a5479589da 0xf041bc83bc8f2f 0x1e0c27886f28f33)) (q (w 0x13b427a86f48de7 0x15fa379c6f30f37 0x1e762dd857f8c6a 0x114c337479f82fa) (w 0x1ddc22986708f43 0x4ec0be47a38f16 0x1abc39381a10f4b 0x17404a47a78ee2))) (q (q (w 0x170e2b285c28f53 0x1e843ba47ab866e 0x158c2e047a18f0e 0x189a3d6c585066e) (w 0x1ec62df87af8c52 0x11b23d9c13b0e39 0x12ac26347b58702 0x1ee622e834a8f6f)) (q (w 0x189e31386290bfd 0x1c823ddc1a10949 0x17ea3dec76b0276 0x1f060c087bf8afe) (w 0x16ba3e1c6350c49 0x1f162fd85af8c6a 0x74c2e685f90b21 0x16923e4c3470f8f)))) (q (q (q (w 0xe4c23f47c38f86 0x1f3610584e08f97 0xefa3e7c027077d 0xf441a547d18f2e) (w 0x161e2b285868fa7 0x1f563b6848d0d19 0x1e923ebc34d0781 0xc1c34647d981e6)) (q (w 0xf3c0d784a48fb7 0x1f7e080843e8fbb 0x6843f0c13b02fd 0x6840ce864c8fc7) (w 0x73c13c800e8fcb 0x168631785a084f3 0x9ae0e9826b0b12 0x10fa3f3c2c3054d))) (q (q (w 0x6023f4c3790702 0x9ea3f5c19b01ca 0x16bc2dd47ed8522 0x1fc629285188fdf) (w 0x1fce19a879d0301 0x1fd618f831d0d29 0x18023fbc2d70241 0x1fe62e086018c06)) (q (w 0xaac2b0c5610b51 0x1fee3df84a28b53 0x17ec2f6c6350bd9 0x1ffe2b185b48ffb) (w 0x16042d8c6330b61 0x1ffe3ff85f29003 0x3a366c6cd001d 0x1b4400746bf8d7e))))) (q (q (q (q (w 0x1aee35d800e8da3 0x1ee2401c35b0775 0x1fe419a47b988b2 0x574004815a900b) (w 0x57631a85a482b7 0x16ea2d2c7b10a7d 0x2026155880782ba 0xaac405c5630b55)) (q (w 0x18a42f2480d8b0a 0x10b4407c5830bcb 0x204e31a85e09023 0x15842c148158c4a) (w 0x1ade35b800e902f 0x1cb438182c30ec9 0x1c0c22487109033 0x204c2fd481b8e0e))) (q (q (w 0x207e173812a903b 0x152a2b1c5630b09 0xb0c3bd458588be 0x76a410c7070e62) (w 0x171c1a346c98d92 0x1aac277869e9047 0x209e277872a904b 0x157e0e9855f0b25)) (q (w 0xa261a382890f8d 0x1afa2c9c5250a95 0x145a3e3c72b0116 0x18cc2f748298a4a) (w 0x11cc416c5e31057 0x20c61a883be905f 0x252419c5250a8d 0x20d61df83bb00be)))) (q (q (q (w 0x1a2a41bc3df0ed5 0x1c9241cc721060e 0x1caa41dc68f060e 0x60241ec6e509ee) (w 0x1acc007483f8f5a 0x1d24279875e9083 0x1b16362800e9087 0x211622c83e90879)) (q (w 0xf520f8c1cb03e1 0x1be2423c3bf0702 0xf52424c6eb0892 0xd7c1df484b8692) (w 0x213e1248336909b 0x184a30bc6290c2d 0x18cc2d346298c6a 0xf02429c61510a3))) (q (q (w 0x8541c6485586ba 0x41c081800e90af 0x216e1e183be90b3 0x162442ec62f0aa9) (w 0x14f242fc1d30002 0x147c29f486189a2 0x2196229853e90c7 0x141a30ac6330c29)) (q (w 0x22b3c5670c26 0xd9a2aac5570aaa 0xbc1df455786f2 0xaac3e185408c27) (w 0xf042ab83bc8f87 0xb0416186748aaf 0x21a63f782f490cf 0x21ae37082c30dc9)))))) (q (q (q (q (q (w 0x21922b2c5650b6d 0x74425645b7858a 0x18403184ea895b 0x21b61c983c090cb) (w 0x21be02e805f09d5 0x1474438c3010aa5 0x21d6161869a90e7 0xd2a43bc2670a15)) (q (w 0x21ee23f88798926 0xaa229ac4190a69 0x3e421d487d900e 0xa5c2a9443b8f72) (w 0x220628e855290ff 0x177a441c26705e5 0x22162e385df8c5e 0x21022ebc62f0bad))) (q (q (w 0x1212443c08f0126 0x134426548898726 0x223629785529117 0x223e37a82490ca1) (w 0x223a448c22b0496 0xb1439d488f8f22 0x22561a983be9127 0xf0244bc3f10909)) (q (w 0x105c1a5489986b6 0x22763f4843d1137 0x1f1e395808f0f8d 0x120244fc35d0881) (w 0xd2a450c34b082e 0x21442f748a386f6 0x2296208834a90a3 0x137a453c44d0a7d)))) (q (q (q (w 0x22a62a3854b042a 0x171a32dc65b001d 0x171e1a3800110ba 0x12820eac1d5001d) (w 0xf3c2524805900a 0x62c03183c090bb 0xfc421e48ab8116 0x1f7e3dc87de915b)) (q (w 0x152a457c3930775 0x10f2458c547042a 0x1282459c44106f6 0x22de0be88b58f7e) (w 0x12b245cc0e702f9 0x18cc2c048bb898a 0xe0c1bc84cc917b 0x23062558514917f))) (q (q (w 0x230e15488170301 0x152c458829903b5 0x16962d28332918b 0x10a463c3df0e05) (w 0x1292012c02506fe 0x232e21688c9903a 0x1e942f7c8bd0bdd 0x129245ec13b08ea)) (q (w 0x233e0bf88cd8f7e 0x5f2468c077078e 0x112c40848d3825e 0xe6a46ac8b901ce) (w 0x11021cdc34b07ca 0x16c1de48d786b6 0x1ff425048d980c6 0x84c02048db88e6))))) (q (q (q (q (w 0x15742dc85da8427 0x179a46ec0010722 0x205c154480b9016 0x5f246fc17d102f) (w 0x20440be48cd919a 0x1452470c0f31023 0x239625588e38a56 0x1972473c1950cf5)) (q (w 0xc3c33d48e98336 0x173e2e7834691d7 0x179a476c0390241 0x87c13c45e78c06) (w 0x16b62e285ac91df 0x23c621c802f0879 0xd34479c3c30775 0xef401583ba91eb))) (q (q (w 0xd7401383c091ef 0x16b415648f9913e 0x239647286f291f7 0x23c647883650871) (w 0x1a5247ec7f50dc9 0xd9a47fc63d010e 0x5fa480c3bb11ee 0x67c481c4a30f7e)) (q (w 0x1a5431e813b079e 0x1bc007808b0102 0x1b8c35983bd11ee 0x241e18d86e4920b) (w 0x242602e88ef0441 0x128a472c8e50695 0x68434a47fd8ffa 0x18f40cf86949217)))) (q (q (q (w 0x243e079817c921b 0x14842e685f90c3d 0x17942154911868e 0x81c2a649138bfe) (w 0x145a48ac4d90992 0x79c26442af855e 0x145a48cc4d9122f 0x154a48dc52904de)) (q (w 0xd2c2078411118a 0x231635988e50a4a 0x24760f388ef04f5 0x1324137835f03dd) (w 0x247e27081db098e 0x131c264835f1239 0x127a48ec1d90956 0x241431a83c30bf6))) (q (q (w 0xd7c21488ef0bc2 0x247410584cf069a 0x13ac37a86b3123e 0x13bc37448ef8956) (w 0x24861af84ce920b 0x248e1cb800f03d2 0xf5c482891f11de 0x145c42486eb0dea)) (q (w 0xd2c1f783e70826 0x1bcc25588c511ca 0x63425248ef8d66 0x18d41e181710bf6) (w 0x17841de806100ae 0xd7c2148909001e 0x247410584cf069a 0x247c49184ab09d6))))))) (q (q (q (q (q (q (w 0x123433d89050956 0x1bac424851711de 0xf9c20a84130822 0xf5c359834b07de) (w 0x1bd437984ab11ca 0x1f342674057918a 0xfac1a545e1898e 0x1bbc47280570dda)) (q (w 0x18d601483be80af 0x3e43e6c8e90d29 0x1ace359800f10b2 0x21660cf81b311f9) (w 0x82c26f48c58c7a 0x239609d847489bf 0x23fa2e6c5cd068d 0x1b8a474c1a10366))) (q (q (w 0x23ae09d813111d6 0x1b92442c885068d 0x180c2f948ef866a 0x23fe19286948be7) (w 0x3cc15449058dc6 0x66c0d888fc9213 0x4c40998904923b 0x248e06e8420923f)) (q (w 0x1b823e2c7c505e5 0xd6c21c492581e6 0xa060e78280924f 0x9fa0f7c1cb03dd) (w 0x734110427f839e 0xa0e0e782828443 0x9ea13ec1cf04f9 0x1e543c9427b839e)))) (q (q (q (w 0x1fb60e787ec8f2b 0x221a447c32f111d 0x71410d48878116 0x86e25884d4838b) (w 0xe4226ac4b30a41 0x12cc2914391867e 0x9b60e3826c8a43 0xf8a1f0c34107c1)) (q (w 0x70c0f043e38682 0xd3e19e834e83c3 0x2112254c1c90951 0x71c135452381f2) (w 0x211619f88dc84d7 0x22adc55b0001 0x1564000455d8aba 0x15662c481d28003))) (q (q (w 0x74a2c4c58b03a5 0x163c0e9458b8b1a 0x74e2c881d28b1b 0xd1a101c59b0405) (w 0x172c1a3458f8b92 0xe962ee83a4868f 0x15ea27cc60f09f1 0x180c2bb457b8c66)) (q (w 0x15f6301857c8aef 0x15e22b7c5c50add 0x18bc30345798b8a 0x166e31785d08b23) (w 0x16222cac62f0b29 0x18c42c745898c62 0x631180008b1f 0x17622c5c6230b15))))) (q (q (q (q (w 0x18442c645c58c22 0xd1e30883468b1b 0x156a2e4c5f90bd5 0x17e42e6455b8bf2) (w 0x15ae2dc856a8b97 0x15722cfc5b90b3d 0x72c007455d8b72 0x75e0eb800e8397)) (q (w 0x3a0e8c1d1001d 0x73c00741cd839a 0x16e6360800e839f 0x3a2e6c693001d) (w 0x1b6c00745d18daa 0x177636c800e8bb3 0x3a2f5c679001d 0x1c0ed400f8dbe))) (q (q (w 0x2e00581da800f 0x12a2006c00d03b5 0x23420edc4af0686 0x66c46a44a9833e) (w 0x180e1a683ba8bf3 0x1fb2303c5b105e5 0x1c0e742b38566 0xc1c199460f8016)) (q (w 0x188e2f7817e8c23 0x10aa2d1c55b0b45 0x1602317c53f102a 0x16b415446078c0e) (w 0x18ce098890e8c63 0x19e628b84130a35 0x1782349c17f0d29 0x3341fc46c1869a)))) (q (q (q (w 0xcdc3d885408dab 0x3400388408db3 0xc6c49246db8016 0x42442046df8fea) (w 0x3a431747b1820a 0xb7c17286da8c5f 0x23463ce833285cb 0x154c33d841f02e5)) (q (w 0x235609688eb0262 0x154a46ec26711bd 0x3a42154925861e 0x18be162862e9253) (w 0x24ae253851d0a09 0x2102496c05f1081 0x11f623e88d911ee 0x1baa497c31302e5))) (q (q (w 0xa6436d493187be 0x24ce458854b0aa6 0x4b424049358a5e 0x24e627786f4926f) (w 0xf8a402c1ab1009 0x21ac2a043e3910a 0x221607e843c90d7 0x142a49dc4990695)) (q (w 0xf9c491493d894e 0x247425049238a56 0x25060d8865c927f 0xff24a1c1b10665) (w 0x251621f8439018e 0x131a4a3c34906ae 0xd5c21f494986ae 0x253607e843e9297)))))) (q (q (q (q (q (w 0x253e2a0828b09a9 0x254629583e70a29 0x13324a7c94f0a75 0x14b428b495386ae) (w 0x23f2137c26f12ab 0x1b6a47ec1950356 0x2f41f04957862a 0x1f3205ec5070a0a)) (q (w 0xf8635981070202 0x10e2359c3570871 0x15c1ab87b7070e 0x25662cc81e08f9b) (w 0x3ec0a080830315 0x6cc32e867b0c7a 0x1a540c6891d0356 0x13224adc7f50dca))) (q (q (w 0x1b824aec4cf06fa 0x244c250495f8642 0x201618388049227 0x5f24b0c361087d) (w 0x3e442049638ff6 0x32c1fd49658202 0xde44a249678906 0x12541a549698692)) (q (w 0x25ae0838960892b 0x1324263803103dd 0x25be22184a492db 0x25c61ab845b087d) (w 0x25b24b9c1031081 0x132448a854d056a 0x25de22b834a92eb 0x184110497988b6)))) (q (q (q (w 0x25f626b84c692f7 0xd2a4a4c4d71291 0x2606231897f88c2 0x25ea3cbc4170f2d) (w 0x259c23f497b85fa 0x120c4bd84ea92cf 0x260e173854c92f7 0x12024c2c54f0a8d)) (q (w 0x22c44ab4987828a 0xf409449898aa6 0x263629886da9317 0x154a4a0c9410dc9) (w 0x121c246867b12ae 0x263e182855892af 0x1b924c8c3f70a35 0x3940be49938356))) (q (q (w 0x112c0d884a4932b 0xb6c16a865d0dca 0xb94170894085ab 0x68447f42e58db6) (w 0x145436a851691ff 0x250625589488dab 0x10a4238838f0c05 0x1a4a301c8130bda)) (q (w 0xf5c242812d030e 0x17ec2c388130852 0x265e03784a10c0a 0x265c48e897f0cb9) (w 0xeec1de834d06f6 0x1bac22189390dd2 0x26661ad84c692ff 0x19724cdc40f0f95))))) (q (q (q (q (w 0x17ec250891d1302 0xd3a4cec4430c06 0x175442283450f36 0x7402780b90aba) (w 0x10a4215847108e6 0x127c2fd88130bda 0x1bac1ef899d0786 0x1ba435886e712f2)) (q (w 0x110c37b86ef1272 0x1bc4438692933b 0x1ba41c9897e8d27 0x266c233497f9272) (w 0x26044bf83810f2e 0x1ba44ce86ed12f2 0xd3a4bfc6ef1272 0x157442285d5068a))) (q (q (w 0x11cc00e804f0172 0x13e215842908e2 0x127c2fd88130bda 0xd164b986948173) (w 0x42a4b9c1f50f91 0x9c0c489650f62 0xd2c21f83bf07d2 0x1ec6493894706b6)) (q (w 0x1f3e1ae87cf087d 0xd2c454c52f1151 0x26761dd880306a2 0xd2c4cfc4991269) (w 0x22a61a488a89343 0x26741cb87b10de5 0x1ec623789390dd2 0x24d24cec0810781)))) (q (q (q (w 0x249c1ad89450822 0x21404088409347 0x11c41f087fc934b 0x26941e0838f072e) (w 0x251421f83e91096 0x1bbc493835b07ae 0x1ec437983c308de 0xf8649c86e912fe)) (q (w 0x175e41185d70721 0x141428582870a41 0x99c0d089048f63 0xb5417386e10dca) (w 0x1414285851d0a96 0x19ec1a989a085ab 0x11cc1c7891f0776 0x1ba42f687fd88e2))) (q (q (w 0x1ff63fe86e8920b 0xd2c29782e50a95 0x129c48a897509ae 0x1ff42f8861705aa) (w 0x17ec251891d0cba 0xd2a48ac3df120a 0x112c49f49a786a6 0x18240ed87b0927f)) (q (w 0x26a61a385cb0c3a 0xefc4d5c8e90dc9 0x10a4215834d0dbe 0x185c4d484450942) (w 0xf343fe85f10bca 0x24142fd89150792 0x1ba437386f10dea 0x12d41ef85371272)))))))) (q (q (q (q (q (q (q (w 0x151c49589748ffb 0x19ec4cf834b09ae 0x17b43148473123e 0x260c4d5490587be) (w 0xd2c1a984d70782 0xe3c48f867b133e 0x2456374847108e6 0x152c33d82e71325)) (q (w 0xe0c1a5852f133e 0x185c16a84a712ea 0x24fc32e89150be2 0xf0c48285fb0946) (w 0x1bac37b83df0ffa 0x1bbc4bf893907c2 0x1f0425142d58de6 0x62431e8695033e))) (q (q (w 0xf041e1806f134a 0x24e437483930776 0xfcc21f83e181c2 0x1bac3e0c92706b6) (w 0x259a3fec9390dd2 0x1f2a482c879126a 0x241220ec41d0826 0x24561c983bb06a6)) (q (w 0x7ba48fc44b1251 0x15340148207056a 0xd4c45f84d70782 0x1ba41c98915120a) (w 0x1bb43fe84231272 0xad6377897f05aa 0x259c23f83ed1349 0xbf424247fd877a)))) (q (q (q (w 0x174420822107e6 0x151a17ec7cf077a 0x21e448ac54f0706 0xe4c27582fd12f6) (w 0x1bb449c86e90dd6 0xdf44c2896685fb 0xe4c48083bb0692 0x25ec48a89049203)) (q (w 0x108c25683931202 0x1bb415a84ad05fa 0x25fc49c86e905aa 0x1f3c49683be856b) (w 0x1a5216ac35b1006 0x4b434942fd8302 0x241624a84829203 0xd1230ec61d0f61))) (q (q (w 0x110407080270302 0x161c2f6847107ae 0x247425086050bf6 0xe5c03787b90cba) (w 0xd6c40183bf071e 0xd1622189390dd2 0x1b7c2c388d50305 0x1b9434a85e9082e)) (q (w 0x23a4043842908ca 0xef41a6837b00de 0x1bac22186ef0776 0x741a747b1831a) (w 0x179448ac42b0852 0x24a61c784710be2 0x147c2c785d30f62 0xf2427d863d0a76))))) (q (q (q (q (w 0x128424f83cf079a 0xf7c30185fb0c4a 0x1bc422183450dd6 0xad437c86ef0dce) (w 0x12d437b89390dd2 0xb54063843e868b 0x60a16ac92706b6 0xc642c386e30276)) (q (w 0x1b9434a85e90dbe 0x1bc47480870852 0x24a41dd83bd069a 0x14ec28f858f0ba6) (w 0xf341e484fb0c7a 0x1894250849f079e 0x21241ef86030bf6 0x1bc41a282d50dd6))) (q (q (w 0xad437c86ef0dce 0x12d437b89390dd2 0x3840c482fc868b 0x24741e082fd80de) (w 0x116432e844109c6 0xf26207835b0bc2 0x1bac027c3df009d 0x204c2f6834b0792)) (q (w 0x127c30285fb0b0e 0x1ac437384430702 0x12d437b89390dd2 0x138c1e043c98786) (w 0x178442583e9134a 0x249c1ad8947128a 0x21241ef80b88a3f 0xf0c1e4851f0dd6)))) (q (q (q (w 0x1ac437384b5068a 0xad437789390dd2 0x1bcc37a86f70dda 0xd241a889448173) (w 0x13ac02e83bc868b 0x1f0437443c9872e 0x103c1a5451f9272 0x163e1c087970f96)) (q (w 0x12b41a8887912f5 0x174e1c988030776 0x1fa421c80c707c1 0x12b44bd887906a2) (w 0xe4c2e9858f0a3e 0x266a1f0c9390dd2 0x1254473451f882e 0x18f437287fd0fea))) (q (q (w 0xd4c4cb885911d2 0x1ba41dd83bd069a 0x1f5a2e9c6eb1272 0x32c4258429134a) (w 0x1f2c241834b07ae 0x1a52301c39310f2 0x109c2428181030e 0xda0c3c06f07ae)) (q (w 0x2742b582cd0596 0x1b9412685d5066e 0x10ac00e86df069e 0x1bc42c8997030e) (w 0xd4c1e883c10c7a 0x15bc409860306d2 0x18142fd85c30b0e 0x12d42e983c3093e)))))) (q (q (q (q (q (w 0xe4c42486eb0dea 0xad437c89390dd2 0x1bbc1f086f30dde 0x2694425401d8172) (w 0xd6c493894507d2 0x235c0708180806f 0x21c1a583e90d2a 0x197204ec06f134a)) (q (w 0x110c229843f12ca 0x150427e83368173 0xf243e78840830f 0x120c1f98900849b) (w 0x11f215ac3930f96 0xe4c3e584830196 0x10a434987d6869f 0x120c1eb812d0196))) (q (q (w 0x7ba1f0c3930f96 0x82c01488e9120e 0x109e26784c7077e 0x128223ec0d7019d) (w 0xd2424d456b8c4e 0x93c129855e8adf 0x1a54096817e8ba7 0x189e28182a88c07)) (q (w 0x154a358c0f30301 0x19ec24b87b18626 0x1f5e1a980568f83 0xc6c194890b0dc9) (w 0x21664a080568ffb 0x1edc473c4d700ad 0x21643758429069a 0x1bcc29288c107ae)))) (q (q (q (w 0xb92480c5fb1026 0x15a172c54b1162 0x247432e82e508c6 0xb9629289010942) (w 0x235c22b82fd0fa1 0x1b9217ec35b124e 0xcb247fc31911fe 0x1f060bd81950f82)) (q (w 0x7437782e50df1 0xe0c1c3824c85cb 0x1f343db85e107ea 0x14dc126c35b0956) (w 0x24e4374801d05ca 0xd2436084288f9b 0x1b0628a86d507ae 0x14ec26887d70f6d))) (q (q (w 0x204c3d786c10a3a 0x24e437485fb0bfe 0x12ac23785370dd6 0xf0c3eb84268d83) (w 0x12ac36084a1093e 0xeea213c9390dd2 0x15c1a987b70706 0x1f3421386ed0726)) (q (w 0xb9437789390dd2 0xa9a172c6f3003a 0xe5c1de44278576 0x1b064d28841093f) (w 0x1bca3e6c5270a29 0x74292854711ce 0x239e37c82e50886 0x14dc480c24d1091))))) (q (q (q (q (w 0x239c37989390dd2 0x7600e86ef05ca 0x1812172c0f50cb9 0xa4c13d47ab8f56) (w 0x241e4af86e291cf 0x17ec40985ed009d 0x172c30f404f8942 0x24a61a6885a9217)) (q (w 0xf82495c35f0781 0x18142fd85871026 0xd3c1e186ef094a 0x24e4374801d090e) (w 0x24b60f6892087c3 0x133249fc3f7130d 0xff24a0c1ed06be 0x9c46b895f881e))) (q (q (w 0xb541df805f1082 0xff24b2c35b1006 0xbf64d182fd08ae 0x5dc0ba811f08d9) (w 0x14c1c088eb1096 0xf0401b8693134a 0x25941ad86ed072e 0x25d627185e0823f)) (q (w 0x25fe1ad83c10702 0xf044bf834512e9 0x18142c382fd12ca 0x260e49c86e906b6) (w 0xedc42583fd11f1 0x47c4208983134a 0x18142c382fd12ca 0x74243848d0cf6)))) (q (q (q (w 0x24e437486ef0dda 0x258420787b4823f 0x210408387df11ae 0x1a5444383c1072e) (w 0xd6c4b282fd023e 0x18142c389390dd2 0x1f843f58906823f 0xe1c271899885fb)) (q (w 0x40c46b840f0696 0x1bc32e82fd0d2a 0x200c16a83bf0f72 0x24e4374835b0dde) (w 0x23e64bc89a28f6b 0xd6c21f80c7124d 0x274425834a920f 0x23e4483838112fe))) (q (q (w 0x18142c3811f0f6a 0x1bb449c86e90dd6 0x1b9418d86e0813b 0x13ec2a082cd058a) (w 0x197417e85830f5e 0x1a544bc87b90df2 0xb541df808700de 0x129442e83c30c7a)) (q (w 0x1bac1ad86f5013a 0x1bbc37689390dd2 0x32c06188d6813b 0x249c4bc897e823f) (w 0xf041c7847707ae 0x17ec2c385ed0d26 0x25941e184a50c0a 0xd6c04e812d023e))))))) (q (q (q (q (q (q (w 0x1ba437586ef0dda 0x6f40b9409d9272 0x5fc32e88eb01aa 0x1bc043869505fa) (w 0x18f622b899e85fb 0x2e204ec09d0de5 0x18f41e086f9072e 0xd6c16a8945006e)) (q (w 0x19ec37984430dde 0x7437786ed091a 0x1bac04e89390dd2 0x13642a18956806f) (w 0x27427184c6813b 0x1b6c10484cc813b 0xd2c29884d7071a 0x121c04e899f1312))) (q (q (w 0x178205cc48d0cf6 0x14ea104c4c7070e 0x255c409851d0c4a 0x166c268820b122a) (w 0x138c41184cf098e 0x1b9c378834b06d2 0x1bdc1ef84890916 0x25d216ac6f9096a)) (q (w 0x1bbc00e82d50692 0xb5649c86ed006e 0x24e437483bb0172 0x2e6377801d0dda) (w 0x24d420d860302e1 0xd2c05180a1010e 0x121c1e0806f07aa 0x286377848d0cf6)))) (q (q (q (w 0xda4050809d1341 0x1b9c37885371352 0x123433d84890916 0x24e437486ef003a) (w 0x180c17e409d896a 0x28603789a5010e 0x28e411859b1229 0x212c05082d50781)) (q (w 0x123433d84870696 0x204c05183690dd2 0x742458489096a 0x27437886e71272) (w 0x18142c385fb0c52 0x1bdc376803707be 0x1bbc05c83c3094a 0xc0418988ee813b))) (q (q (w 0x26a429d851d0aa6 0x12941e684fb09fe 0x170c30a85ff0c4a 0x17a42f185e51026) (w 0x1bc404e834d0852 0x122424584870dce 0x1bbc00e848d0cf6 0x1bb437b803707be)) (q (w 0x186204ec6f5096a 0x27437940a18bce 0x2e6174854c813b 0x26344ab42d589b2) (w 0x1bcc377801d05aa 0x110c424844b0cba 0x1bb401b8423013a 0x25bc4b040378dde))))) (q (q (q (q (w 0x21042bf80270bf6 0x120c1e0805b056a 0x1f2c1c983c307e6 0x7424386ef069e) (w 0xdc49c86e906b6 0x110c49a8848813b 0x1bbc1c983e112ce 0x24e4374801d090e)) (q (w 0x27604e86eb006e 0x25ea15ac35312f9 0x24e437484870726 0x7404e84ad006e) (w 0x27642c824c806f 0xa5c263820b0db5 0x146c28a835312ba 0x15a126c4ab00ae))) (q (q (w 0x129217ec4ab056a 0x17fc312894f09f6 0x172c2f288130c3e 0xda402b40a38146) (w 0xf5c17e86f90146 0x1bd404e86eb049a 0x1ba437386f1096a 0x122424585011272)) (q (w 0xdc37786ed003a 0xbf4480409d8de6 0x1ba43778037013a 0x1f2a04ec6f31272) (w 0xdc00e848707e2 0x28e49c86e9013a 0x27405183e10dd5 0x21242928932813b)))) (q (q (q (w 0xdc051809d0886 0xde00e84870dde 0x2764d288871219 0x11da051c3df0855) (w 0xefc1c7835b1262 0xd7c36042fd877a 0x1bbc01b809d077e 0xb921e6c9390dd2)) (q (w 0x235434a818b123a 0x178c41582fd025a 0x1bac1a583df0852 0xefc1a6835b06a6) (w 0xb7429a42e5831a 0x27c09181211302 0x3540b981790186 0xc4c0cd85530cba))) (q (q (w 0x23a404386e50d2a 0x24e437483cd05ca 0xdc24e818d090e 0x74376848d0cf6) (w 0xdc46286f70dde 0x1a40b0409f8dde 0x374189817302f2 0x66c0d0865d0dca)) (q (w 0x2532172c18d02f6 0xf361ad82fd8f72 0x4840ee85ad084d 0x11dc01c80330bea) (w 0x22ac1c7812d1082 0xd3407083c10316 0x21aa1f0c4290856 0x26042e586f909a6)))))) (q (q (q (q (q (w 0x14740ed84210c12 0x185431285090a16 0xf7c1f085e31026 0x1fd41e686eb07fe) (w 0xb9406e82670d2a 0x23fc370865d0dc6 0x1bc404e87fd123a 0x122c24e818d0dce)) (q (w 0x121c37b86f50912 0x27c1e8834b096a 0x74376848d0cf6 0x24e437486ef006e) (w 0xb9609e818a813b 0xf3607086df065a 0x129c26783b509d5 0x1854156850b03ba))) (q (q (w 0x10ac2f485e30b5a 0x1b7c4d583cc87c3 0x1bac1ef822107c2 0x1974371852304ce) (w 0x1ff448e88ff0dc2 0x12740c6809d0012 0x27c1e8834b0dee 0x74376848d0cf6)) (q (w 0x24e437486ef006e 0x2763778037118a 0x1bca04fc3df0851 0x1f5c1df409d813a) (w 0x15a1e6c9390dd2 0x32c126405787a2 0x1b9406a831302e6 0x19741e688e9134a)))) (q (q (q (w 0x15c01b818d123a 0x121c377848d0cf6 0x1bcc49c86e9003a 0x1bb401b809d118a) (w 0x121c1a740578dde 0x15c49c86e9003a 0x1fd420e87c0813b 0x2102126c34b0ffa)) (q (w 0x256c24180f5072a 0xcb40d081410316 0x2741e8824d0dca 0x197447f87fd031a) (w 0x15c49c86e9123a 0x1bbc01b801d090e 0x51406a892e813b 0x27447489a50dca))) (q (q (w 0x19740c6801d090e 0x1bbc02b8037123a 0x23f433d89390dd2 0x1bbc46286ef006e) (w 0xd4421c401d806e 0x14c42a5403787e2 0x27607288c280af 0x11ca126c52d0aa5)) (q (w 0x31c0e5434f8266 0xd7421f43cd805a 0xe8c204828887c3 0x5a40b381fb0452) (w 0xa26166871083f7 0x1c1a1d1c4ab09d5 0x103c3e84409891a 0xd74269c43f084f))))) (q (q (q (q (w 0x4dc2ae4535913e 0x91c2ac4543826a 0x12344024245848a 0xc0c1638332848f) (w 0x157624c888c858f 0x166e006800b0d6d 0x1b82301c4ef0e19 0x1c041df84f1047e)) (q (w 0x1c34276870b099a 0x180c1c0837b070e 0x18f624688da8c3f 0x14522cdc0070b35) (w 0x133a33dc419081e 0x13b4385823f09c6 0xeec1df84f10dc2 0x1a4e38684ef0e02))) (q (q (w 0x1b82360c32b0d2d 0x1b6e38684f10656 0xd2a371c4ab0cf5 0x147c1a546e98c3e) (w 0x1bb630187010c3e 0x38423b88d7118d 0x4ec2fd88cd0bda 0x1bec0d087bb071e)) (q (w 0xc8c38786fd0782 0x1b84371831d0112 0xf5427684f10e16 0xf0c30f84430e1a) (w 0x1c143748707081e 0x1c0436d86970dda 0xf02349c6930c06 0x163c1de46e9811a)))) (q (q (q (w 0x103c1fc458f811a 0x1c1c2fd87ba8ddb 0x27c34b86fd1026 0x12ac387832b063a) (w 0x1c0c1e1834d0886 0x874275869306b6 0x1c1438684ed0e16 0xe5c04683bd0b1e)) (q (w 0x1bbe278870c8b1f 0x163e2c786e18dc2 0x1bc604f83df105d 0x124237ac81d0f75) (w 0x3c42fb87a50342 0x1441c888450b8a 0x1bc423b82f5073e 0xc4c37d86fd0276))) (q (q (w 0xf7c35a8163061e 0x20ac2f485650b0e 0x1246180809f0bc6 0x19f409884090de1) (w 0xd7c35b80b30922 0x154c38684ed0e16 0x1a4c1a684430e06 0x105c200858f074e)) (q (w 0xd2c28f87050832 0x1c32200c70f0c3e 0xd6c204c70b09da 0x1b8436086930802) (w 0x100437184088803 0x22ea200c61f0696 0x32c23f44918a02 0xc542a9458f8906))))))))) (q (q (q (q (q (q (q (q (w 0x17de30187008b8b 0x20b421444018802 0xd24235460388ee 0x242c4a7446988d2) (w 0x2b4107802488d7 0xe1c1a540258156 0x1a4e098817e8c3f 0xefa0d4c1a90ced)) (q (w 0x1202360c35d010a 0x214c15546f190f2 0x153428e82bb0a0a 0xf3421f45058a8e) (w 0x21a419a46f98872 0x1f0640483368f6b 0x73a3ebc1070da1 0x229424147fd818a))) (q (q (w 0xa5c13d4805890a 0xd92404c51b0a2a 0x110421e836586f6 0x20be1f8851a903b) (w 0xfc428a82970a35 0x210413d851a9083 0xb043e0484187e2 0x133c10581ee8f83)) (q (w 0x69c19a41ef898e 0x35409241a7860e 0x227c207843e9093 0x23c426485986ba) (w 0x10f445988a090d3 0x221e24b868890d7 0x13aa446c35703dd 0x40c32d48ab8442)))) (q (q (q (w 0xd6c267465b8cd2 0xef41bc88049167 0xd6c0f748bb8782 0x231e1338508918b) (w 0xa9a46ac24b0f81 0x134c46b48e984ce 0x10c43e844d386b6 0x12bc42f4431881e)) (q (w 0xdf421f44af8686 0xa4c43f437d870e 0x10f4015836490ff 0xac26743658882) (w 0xd5c45048eb8052 0x22aa450c441087a 0x125c24143b98772 0xc004811091df))) (q (q (w 0xfee20883fa91f3 0x152c45882910c1d 0x11e44bc86d491fb 0xbec17c84eb0aa6) (w 0xbee29285150a2e 0xbec3f6861f0a91 0x145c28a80cd11fa 0x33447e867b0a4a)) (q (w 0xbee29285170a2a 0x190a30fc0f30855 0x19ee398869b033e 0x1c8c355812f0d19) (w 0x23f6072883e8dab 0x176247fc0f31185 0x1aea480c00b000e 0x1aee006800b000e))))) (q (q (q (q (w 0x242e23d841107f9 0x34003800b0b99 0x2c00686be921b 0x15ac29f491d800e) (w 0x5340a886be8ad7 0xa4415882ec925f 0x25741b14291840e 0xd8e25584ce8563)) (q (w 0xfe2498c4ab0991 0xf3c3a949338822 0xfd440e43c7878e 0x1b603680a8903b) (w 0x15242a5838709bd 0xe640a4848289bf 0x25361e284a2926b 0xbea4a7c03f0245))) (q (q (w 0x1382157c4ab055e 0x15162a28215070e 0x255e1c3837b0f6d 0x1aaa4adc4d90991) (w 0x25be34a896589e2 0x17341cb84eb043a 0xd2c47184ab07de 0x2094255835f06a6)) (q (w 0x18be226862e91c7 0x8740f7826f1219 0x12ac267820b0006 0x8824bac8e30f6e) (w 0x33413985cd03d6 0x243429685150a2e 0x1edc25584cf0416 0x2092110c97511c6)))) (q (q (q (w 0x1a540f585cd072e 0x238c26786ab09e2 0x886255822109d6 0x133c10582751219) (w 0x88425588e30f6e 0x145c296890c8443 0x1edc267820b0442 0x10fa110c4ab11c6)) (q (w 0xe4c1de4273856e 0x1a561c184e0856f 0x238e224844d0cd9 0x238c33a844b0ef5) (w 0x1d6c229866891c7 0x1444066828092eb 0x25d43b24511852e 0x112c3a4497591c6))) (q (q (w 0x112c3bc497b8cce 0x154035497d8ce6 0x1ab24bfc17302f2 0x28428549838442) (w 0x26524c2c3df0146 0x167c2ed418f831e 0x18ec0d986a48b3f 0xc7437045db8fca)) (q (w 0x1f9606d812a8dc3 0xd2a4c3c4970cf9 0x242a4c4c5530a66 0xc6c370490b8196) (w 0x1b7e18e86de8dc3 0x19ea4c6c0891349 0x13dc49c45db8bb6 0x183e006860e8cf7)))))) (q (q (q (q (q (w 0x25a2491c4591245 0x72425749398702 0xf8e1a083e28393 0x44a257c33f0bad) (w 0x248a087c10f000a 0x116c1a241138932 0x6ec0e0810e88b7 0x42b6807c8377)) (q (w 0x1f61c988ba8003 0x137a2b6c5250a91 0xe3c30144df8a4a 0x1a022ebc3bd069a) (w 0x25742704923834a 0xac426749698992 0xc1cb85568563 0x1d9c051875a9327))) (q (q (w 0x2c00681d0932b 0x340e54997800e 0x24ae048892a9337 0x10f4220837b1135) (w 0x222e1a6888a9137 0x267e1c183810a99 0x1aa24d0c6150a0d 0x3a43e149a389da)) (q (w 0xaa23e1c2c5089a 0xb644cb49a584ce 0x41c32d42d385a6 0x1c0e642d98846) (w 0x1c362465b801a 0x1a1a4d4c00d0016 0x185c2c149ab825e 0x26ae09d89aa935b)))) (q (q (q (w 0x19a24d7c4f50ba1 0x1b424d8c0f301ca 0x26ce005800d000e 0x26d6099813b0ced) (w 0x1c0a4dbc1310cfd 0x26c64d8865f01ce 0x26e60cb819b0c99 0x21aa480c00d1201)) (q (w 0xe043c7486b87e2 0x3cc155478f86f2 0x63e097818e9377 0x26f616081990665) (w 0x26fe07c81010399 0x1cda463c3df118d 0x9723c8c8910f22 0x97605680ab041e))) (q (q (w 0x224638189b111b9 0x7824e0c3931085 0x7ac49041f583ea 0x270e00d81e09243) (w 0x1d7a4e2c8790f95 0x21442649c78956 0x272e2ca81e09393 0x163a00dc01b0ab2)) (q (w 0xe541e649cd8726 0x23de1c988f6939f 0x1d6a4adc1e312b5 0x19e41fc49d18342) (w 0xb7c2a549d38a36 0x21f44de42df8a52 0x1c0c33489b10582 0x275607785548a53))))) (q (q (q (q (w 0x7744ebc2190481 0x60415282f100de 0x16ec2bf815d0b5e 0x13b4498875e93b3) (w 0x81610882050ec2 0x21824edc3150d91 0xe741f148618a3a 0x12ac4ae43e38806)) (q (w 0x276a4eec75f03c6 0x16dc3b249df840a 0x277c2a9851d0a4a 0x1ebc3d28759092e) (w 0xcdc2dd85bf0afe 0x277e12182c10eb6 0x1d6c0c7879d1285 0x25a24a1c3070582))) (q (q (w 0x13b43af84ab1052 0x8e611c82050ec2 0x120c2a884e30a2d 0x1546096813b0eb2) (w 0x78c3af84ed0ec1 0xbd403789d693c3 0x275e2d7857f02fe 0x4ec2a884970eb1)) (q (w 0x1cb419985bb13ae 0x1d7a2a8c9db13c2 0x15b43b084d909da 0x276c2a882bb1032) (w 0x143426489c08aa3 0x4ec3ac84830902 0x278426889d7025a 0x14b43b286c90a7a)))) (q (q (q (w 0x14362a9851d0a4a 0x11cc47280eb07c5 0x1d641b4813b0f4a 0x125c49d84a10946) (w 0x1ebc300850d090e 0x16fc2e0857f0bda 0x14043ae83330b76 0x154c231893a87c7)) (q (w 0xaec40c85250a96 0x1cb4381855107c6 0x13b44ee834a87c7 0x14ac29686c90ec2) (w 0xfc057450d8aa6 0x1bc1e18649037a 0xcdc0bf84a30132 0x17b42e185870bf6))) (q (q (w 0x152c40c45518bea 0x11cc22185510576 0x153c28c83d711b6 0x125c49d87590276) (w 0xf8c180850d090e 0x1d621f1c75b0e5a 0x1546096813b0906 0x1a8438c823907c5)) (q (w 0x276c12686c88473 0x1c0c4ef86a0849b 0x78425a89c087c7 0x5c3ac855b0b32) (w 0x1e9415581370aa2 0x15fc0ae89d70fd6 0x7cc4f085bb04ca 0xc044ed89bd0a52))))))) (q (q (q (q (q (q (w 0x8ac38c86c70e7e 0x1c0c33482c11362 0x26c41f1850d0eb6 0x99638c86690d42) (w 0x12841eb87f112e9 0x15fc41585fb08e6 0x1d6c09d87a50b02 0x99424384970eb2)) (q (w 0x1cb438c82391362 0x12341a742398d42 0xd3e27689c684cb 0x59a1f1c5170ec2) (w 0x15c441180d1091e 0x3bc131804b0aaa 0x5fc17982f501d6 0x15fc2d7857b11a6))) (q (q (w 0x114422785bb0b7a 0x1d9440c85a50666 0x1cfc1f1851d0a4a 0xc1c38186c70eba) (w 0x1d6c08b812f0e5a 0x1a8411c87190d0a 0x59e2ce81c481a3 0x1a1406889430cd1)) (q (w 0x1cb438187190472 0x101429040d18d42 0x12e40fc801a8473 0x206429e87e7134a) (w 0x99c363875d0eca 0xc0c18287030ec6 0x844364401b8e5a 0x77425e875f0992)))) (q (q (q (w 0x12c0bf41f9894e 0x3bc0e4813705ee 0xab415f81c981d6 0x6c29881f911d2) (w 0x1ebc438851d0a0e 0x15fc0ae85af0c52 0x1d8c13385bb0b7e 0x1cb418183050e06)) (q (w 0x7e40e482ac84c7 0x5742d786290a0e 0x7263b182670afe 0x1534324844310b9) (w 0x1d6c10882570ec2 0x14c40e485fb0d92 0x206415f85530a3a 0x1c0c13183370576))) (q (q (w 0xc1418082430456 0x1d820e4c72d0606 0x72435041f989de 0x15441c987588393) (w 0x16ec2d782f30276 0x90c0fc83350e92 0x99c350872d0392 0x1b220e4c7030ec6)) (q (w 0x1d7c3dd844305aa 0x210a0fcc4ed09fe 0x18241c981db096a 0x60428580ef0ab6) (w 0x904240806f07ae 0x4dc2a882190eb2 0xbc409681350276 0x15fc2d7862913ae))))) (q (q (q (q (w 0x1d8c13386c70e7e 0x7e60fc87608423 0x17ec19983351032 0x276c4f082110b76) (w 0x1cb438185c50aa6 0xf5c24087588423 0xbcc284812d0276 0x7e2131c5af0c52)) (q (w 0xccc19a88190a62 0x147413185bb0bf6 0x1d8c133872d0422 0x7e63ad87190e06) (w 0x182c31281db0acd 0xcdc27e85d30a7a 0x1b1c3ae87651032 0x76a108c4ed0e5a))) (q (q (w 0x15642c8876109da 0x6c29886c903e6 0x57431487af0a0e 0x1b1c3ae85bb0b7e) (w 0x1c0c3b182670456 0x14743968303060a 0x99c10887608037 0x1cb418187030ec6)) (q (w 0x84618085530a3a 0x1d7c131c98105a9 0x14c4364876109da 0xc042a9801b0422) (w 0x1c640e4871903f2 0x152a00dc0d10d42 0x182c0ed42119302 0x141c3b084ed0ba6)))) (q (q (q (w 0x206415e82110a3a 0x1d7419983350576 0x16ec2d986170d8e 0x1d8c13382f30b5e) (w 0x1a14183812f0e06 0x6c1f1c7190e5a 0x93200dc0d10d42 0x4bc34281c9040a)) (q (w 0xcd42dd85af05e6 0x726350872d0486 0x143449f831504f5 0x16bc179813b0eb2) (w 0x1c6440c83330b76 0x1452102c2610e5a 0x9ec0668761069e 0x8142928553062a))) (q (q (w 0x149410841f983f2 0xccc15d8819040b 0x4bc17985af0b76 0x7240fc868507c6) (w 0x984350872d0e32 0x6f403541c98036 0x32405f817302ee 0x2fe141806b8012)) (q (w 0x143c288806b1011 0xc1c34280bf0aa6 0x1c6400d81c90602 0x3443b1401b8e5a) (w 0x1c0c38c826104ce 0x90c43e833080d7 0x19a416086a11362 0x27644de40bf8e06)))))) (q (q (q (q (q (w 0x19a438189b10582 0x143205fc6a1017e 0x6c39680bf0602 0x2242068c71900d6) (w 0x158c3d28759126e 0x147428483d70b56 0x26c44d285a70c2a 0x1d8c2a987190e06)) (q (w 0xb0405f830101a2 0x1c0c38c801b0cd2 0x6e03586a10e5a 0x2fe201839d0b8d) (w 0x128c07580ef009a 0x1f8447284730942 0x158c2f986010f4a 0x1d6c09d82f30b6a))) (q (q (w 0x125c49d875906d2 0x1a84363875d0e7e 0x16bc17940d1890e 0x15520e4c12f0b76) (w 0x5fc07580ef008a 0x8a42ac812f11a6 0x16d42be856302d2 0xccc15f82bd05e6)) (q (w 0x1b1c3ae873f066a 0x4bc243872d0e06 0x1c0c06886850392 0x12c05f40458d42) (w 0x128425180eb01de 0x5fc17b88e508e6 0x16bc2f6860102fa 0x4ec2dd85c10afe)))) (q (q (q (w 0xbdc3ff88e4817f 0x3bc2aa804b009a 0x4ec0be817f01d6 0x12841ee84548097) (w 0x15fc41585fb08e6 0x164c3b1804b0b02 0x118c2ac81d30b92 0xaec40c82c3057e)) (q (w 0x1c0c363875d0e7e 0x1cb409d8369022e 0x15641298760809b 0x1b1c3ae873f0096) (w 0xe742e581668097 0x128425180510806 0x17ec17b88e508e6 0x16042bf85b11056))) (q (q (w 0x2fc02683370096 0x1d641b4875b0276 0xc0c34284971276 0x1cfc0228305060e) (w 0x8ac38186c70eba 0x11624386a10e5a 0x1284182840312e5 0xcdc1ce8473054a)) (q (w 0x15842fd89bd058e 0x15fc05f89631056 0x1e9445e85810b06 0x1d641b4875b0276) (w 0x1d7439f84971276 0x12e16084870d8e 0xc1c0978607031d 0x19a44d8804b0d0a))))) (q (q (q (q (w 0x1c64035801b008a 0x2744350872d0e06 0x154a00dc72d0d42 0xcac00d40458a4a) (w 0x16ec2d788828037 0x6e18e801a8097 0x76a026c0eb13a9 0x13c43b0406b8b22)) (q (w 0x6e00d86eb017f 0x76c28382390a15 0x15642af85910c42 0x3ae25582fa81a3) (w 0x154a077c8790aa5 0x26c435041678a56 0x21bc03088ba831f 0xc9c37541c989d6))) (q (q (w 0x85448b41f98036 0x8a6255826e8423 0x135205fc0bf03f1 0x7e629e8541080e) (w 0x48a11cc2771321 0xb0c33e424d870a 0xa0e2d1826c84df 0xa9619e8341085d)) (q (w 0x2ee0e380bb0505 0x111c22283cb0b9d 0xafc1288336838f 0x1aac11089a28507) (w 0x3cc40b890e8663 0x92403a87f2867b 0x112445a8632869f 0x1021e5c78b0d1a)))) (q (q (q (w 0xf1432843dd8716 0x1d421e3c3c70c8e 0x22da1f1c4f709ea 0x11243c544038262) (w 0x101625184a1079e 0x119a203c4d90999 0x152c2a48417070e 0x219c144865e870f)) (q (w 0x219c44986628513 0x26c4074865888ab 0x2c32d44638846 0x14c4170854a88cf) (w 0x18cc24688b4891f 0x14361a6809e89ab 0x1a34386848d0795 0x100e24684028797))) (q (q (w 0x143e27b84f10ea5 0x144632a82c30c7d 0x1486156823305ed 0x16ec17a822d0669) (w 0x8b62c0857f0b62 0x14ea294c9830d51 0x1c12258c4b30962 0x71a259c75901e6)) (q (w 0x201c4dd41c78abe 0x16a229dc1a1066e 0x1bca29ec583045e 0x4ec37d45518956) (w 0x15f606d81208acf 0x167606d831502e5 0x168e0a481450d89 0x2aa2d4c2d71315)))))))) (q (q (q (q (q (q (q (w 0x11242a045b380d2 0x9bc34845c98586 0x1c04161875684df 0x118406e81248c0f) (w 0x1c00685dc88c3 0x6ac34146098016 0x99c1ef850a8c67 0x1dfc3a387c88c93)) (q (w 0xbb4094465b8dae 0x19a60ca868085db 0x1afa342c4430a19 0x67c31c46c7828e) (w 0xb40914639832a 0x1c0e30789d28d93 0x6a631c81a90c75 0x1a2231cc19511a5))) (q (q (w 0x158429041918322 0x14862c085830b62 0x1cda26ac19509a9 0x198a3a4c6710362) (w 0x19623a8c1a10336 0x1c0a3acc1a10362 0x1b32381c00d132e 0x1b36006800b000e)) (q (w 0x195e0cd81950cad 0x195c32c81a50ced 0x67c0d786588caf 0x18ec0cd86368eb7) (w 0x694346475b8eb6 0xe4c45541a58ce2 0x4b403788ba8ebb 0x1d9630788288ebf)))) (q (q (q (w 0x1f26051880f0f49 0x19023f9c209087d 0x5f403a864b0276 0x4240e846418302) (w 0xd6c3f9464b820a 0x205e1cb899c8fe7 0x249c4a389cf1005 0x266410485e10d2a)) (q (w 0x10fa2f0c96906b6 0x87c275469586b6 0x2c003899a9033 0x11041bd846c8017) (w 0xe341a5446d887a 0xc601881f09087 0x219e46987a50d0d 0x49a438c1cd09d5))) (q (q (w 0x112c3b0487d882a 0xefc1e348918ce2 0x112c38c43c78786 0x8ac3c848938cc2) (w 0xb6607e82d88f23 0x1822231c2a308c5 0x6741a748b584b6 0xd3e258846a833b)) (q (w 0x18f2201c1950805 0xa9439f446b8266 0x1c64224871c8c7b 0x1e0c27987528e33) (w 0x64435247938f26 0x17820c8c1a90c9a 0x266445987f30416 0x17861f8847e8353))))) (q (q (q (q (w 0xd2a3f9c12f05e5 0x13b439046b38d66 0x13b43ba48b78e46 0x11243bb49178eee) (w 0x1c9a49bc78b0ec2 0x67c42e49438e32 0x1e1e276878692e7 0x1d6434d498b8f16)) (q (w 0x6bc32149918ea2 0x1c4c0d88660835f 0x177427685d09333 0x268e04089929337) (w 0x1b1a4e0c1491209 0x1a6c0ca86810286 0xd441a546c7925e 0xf5c2438912925f))) (q (q (w 0x127a489c4850906 0x6bc33149c78102 0x3540de8120939f 0x5cc18a800c93ab) (w 0x35401e803f1276 0x19a6334869a93af 0x61a4ecc3e70a31 0x18142ff85c30f5e)) (q (w 0x13fc27d86d8830f 0x1bca0c3c187094a 0x68433b46d9864e 0x1a7a334c6690356) (w 0x120233bc72b0342 0x68435449db892e 0x6842e649dd8e6a 0x19a4363814313bf)))) (q (q (q (w 0x277e4ef86be8d8f 0x23ca390c4f50e41 0xc9c00e48f3871e 0x278e0de812493c3) (w 0x155a4f2c32b0039 0xc5a4f3c06300b6 0x32c28d49e98532 0x6c431b49eb8192)) (q (w 0x68448e46378366 0x19a40a386c693db 0x27be1c988048d8f 0x21b4455835f0959) (w 0x227a4f8c0030726 0x2166002885907fa 0x144c26685450571 0x14ac4ec45139166))) (q (q (w 0x127e045849e8a8b 0x241c37c81d11165 0x118c0c746f986b6 0x200c1cb86f8831f) (w 0x7544b444638f9e 0x21a40e888690396 0x5340a885dc8397 0x54622a86fc829b)) (q (w 0x11560158027087d 0x17bc434c13b08e5 0x26e4352489f8f4a 0x1d323adc75b0cda) (w 0x68439746778cee 0x1cac0d98646920f 0x241c35149698e9a 0x26f4072879e920f)))))) (q (q (q (q (q (w 0x19b40d6864c8f3f 0x241c3b346378c6e 0x1cac27987349373 0x26f618e801c89e7) (w 0x1f7a159c0c50565 0x64c35249d986b2 0x27ce33487310d12 0x10f440480c50a35)) (q (w 0x27de13988be93eb 0x48a406c80d02f9 0x22324fcc0d501f2 0x2544195834b0652) (w 0x227a446c4ab12d6 0xd5c1eb843f01c2 0x1dda110c2210d66 0x25ae3a686b389de))) (q (q (w 0x12ac4a882210695 0x254424d4221890e 0x104424d49fb8956 0x15be4fd856f11e2) (w 0x2234478c3e313c9 0x38447d870493fb 0x10fc0ee82730c0a 0xd5c4ae894d04c2)) (q (w 0x1d2c49d876d0a2e 0x121c25582210a9e 0x25ac2b789fd0f26 0x9ce4fd87928443) (w 0xa44307803f0fc9 0x176c4c887b70416 0xd5c267854f0a2e 0x1e4c0c684ab111a)))) (q (q (q (w 0x8844b5856f1276 0x88629282ae8417 0xa4631b89cf0e61 0x82c2c982210f25) (w 0x10fc01681ee8417 0x886255835712ba 0xc74157c50f0039 0x1f92105c20b0a9f)) (q (w 0x1caa2b7c27b0fda 0x1f6c39b46338c66 0x1f964ab87928fb7 0x22363a584ef0ed9) (w 0x1c1a47dc289066d 0x105c24d494d8636 0x1f9449d44178416 0x101a105c20b082e))) (q (q (w 0x13bc391440783c6 0x82e10584178e2e 0x1d32110c9570441 0x6ac3bb449b8c66) (w 0x8841f146338d1a 0x82c49d8323003a 0x684357422184e6 0x68434b42738ef6)) (q (w 0x265c3b247e58e0e 0x884190820a8ecb 0xec41d489028417 0x5fc1d684a28443) (w 0x17d42f685870bf6 0x902110c22108ea 0xaac121806f03ba 0x161c2d683370302))))) (q (q (q (q (w 0x63c34b42438b86 0x20040bf418f9362 0x240e407842e8763 0x26c62c0882b08e5) (w 0x26de0be87a5136d 0x5c222ac4550df1 0xa7417549cf80d2 0x27ee3ce817e85d7)) (q (w 0xefa4fec12f034e 0x6f442449ff8102 0xf8608483e09093 0x171a500c12f02fd) (w 0x235a205c40b016a 0x2d40be45c787e6 0x1e2205ac0e30236 0xcac071c6f709e2))) (q (q (w 0x28160d086ad1407 0x281e071831d0e71 0x1d52504c4ed0f09 0x28145034a0b89de) (w 0x48c3cb80b0940b 0x29605281788163 0x16ca502ca050ef1 0x4fc0b84a0d8102)) (q (w 0x161c0c04a0f80d2 0x118c3b14a118bd2 0x1762509c4430892 0xdec4574a158122) (w 0x28c397437b8702 0x17ec314850a942f 0x41c08186be9433 0x287648181829437)))) (q (q (q (w 0x99c50fc12f0679 0x288e405842c9443 0x154a512c3df08ed 0x14c42a58a278532) (w 0x286050842e9453 0x1c8a2f7c5ef08ed 0x4ec19e4a2b84ce 0x203c2154a2d84ce)) (q (w 0x198c07486fc901f 0x5461448150945f 0xab24d0c9a10bc5 0xc8c00e4a3184ce) (w 0x4ec2f787e09467 0x28de40082f4946b 0x219e43389b70e35 0x128a4dbc4f50e69))) (q (q (w 0x6643e04a39890e 0x6643cf47c181ca 0x181e303872a8f3f 0x71251dc3150541) (w 0xe7c0e2c3910b3e 0x21a423b822300a2 0x15942f982f705e6 0x4ec285861b0c32)) (q (w 0xe4625587928447 0x1a822cfc1991171 0x1a864e880bf064a 0x1cb418c831b0035) (w 0x3fc3fb46a18d42 0x13042a3403b8076 0x151c175854c8fef 0x164c4c0838685d7))))))) (q (q (q (q (q (q (w 0x27461e784a2870f 0x2252375c4f10dd5 0x123423a489587a2 0x6c19186ea947b) (w 0x21c1df401b8ec2 0x269429c88c68dd7 0x17d42d680f30c3e 0xf7c2f886170bca)) (q (w 0x111422385ce8c2f 0x28f60998a3c947f 0x4c113828d10bd 0xcdc05a811b03fa) (w 0x184205ac181023a 0xb5c30441fd8326 0x2d4199428d85a2 0xb5e0d08776816b))) (q (q (w 0x42608281090bb9 0x27c21684b30d45 0x1c9c16187128967 0x1ab450286b090bf) (w 0x4ec3914a418e1e 0x1d443984a438eda 0x291640589a48ea3 0xf5c4934a47885a)) (q (w 0x4ec0c384770886 0x90c3b785f50ef2 0xe3c27480e10726 0x1e140d4889909a6) (w 0x28143c682c309da 0x1c3c18e87390112 0x1ab41918725064e 0xf5c23b42438656)))) (q (q (q (w 0x25e42c089271056 0x3843b787a50276 0x2264269838f0726 0xc8c3928089140a) (w 0x90c504832b0d5a 0x13c400e42438f12 0x10822fac31d09d3 0x35c3c687398a5e)) (q (w 0x121c3bc897d1426 0x1dbc1a585d911ca 0x21341a982b7072e 0x110c2c0882b1412) (w 0x35e1de838f077e 0x258a426c3b30859 0x23ce09d88bd11e6 0x1d8c339845d087d))) (q (q (w 0x23cc07080f301ca 0x1e141a983270e1e 0x13c427687550dee 0x125c3bc876f09de) (w 0x1ab4502883b1276 0x20ee24387251406 0x38403784d30ec5 0x28143d287e10fb2)) (q (w 0x1152479ca030d5a 0x200c44c86e90f2e 0x1d7c520445586b6 0xe4c22a8763121e) (w 0xc9c38788f30ede 0x1d5437b87850afe 0x13bc27884ed0b76 0x1ab4502883b066a))))) (q (q (q (q (w 0x5f222ac7251406 0xf5c1a6875f9206 0x120c23f83c1025a 0x1c3c07983931077) (w 0x280c3568a05064e 0x1762504c45509d2 0x1bdc0468091139a 0x282c22a8a0909e2)) (q (w 0x22643748a148bb3 0x1e141c9835b0b1e 0x1d8c27884ed0dee 0x115650584550bb2) (w 0x260424782d51201 0xb0416186730f1a 0x23cc2bf85bb066e 0x1bdc3c283270e1e))) (q (q (w 0x1c9450284f109da 0x115650584550ede 0x4b409d807d0edd 0x1de22ecca030d5a) (w 0x28141c9883b1472 0x90c3b180f30112 0x280c35683270e1e 0x1ce606e87388ce7)) (q (w 0x25f43c683d70d1e 0x10bc243848d0886 0xd3425187bb0b92 0xef41e087790fa6) (w 0x1d8c0798089140a 0x1ab4193870f0486 0x1ce43e947859406 0x35c4be878d0d1e)))) (q (q (q (w 0x1eec2e48a3d0886 0x15fc2fd85830f5e 0x280c35688e5090e 0xf5c3bc85811056) (w 0x1dbc3c2838f08ee 0x1ebc2f285fb0ce6 0x16042c1857f1056 0x2243b185d9121e)) (q (w 0x13fc27e87550486 0x194c193870f09de 0x115412582550dee 0x1c9450186ad140a) (w 0xe5c10e84ea81af 0x281c06b87888487 0x92e4fd833481af 0x253a0e4c3930391))) (q (q (w 0x3040934455837a 0x194e1c987988bb3 0xb0447e467380de 0xb040cc809c8d1f) (w 0x29605380a48d5b 0x152429788a30a99 0x3cc48186b08def 0x1c960cc87508e1f)) (q (w 0x1ce64c8866d0d4a 0x1dda3a8ca170e59 0x104c1fe47559122 0x1dbe27887768ec7) (w 0x1cd4354819d0c9d 0x1de6074842c833b 0xc4f347858896 0x7c401886348f1b)))))) (q (q (q (q (q (w 0x7c647580948063 0x110231ac3d70851 0x20ee1ad83f5020a 0x3ba05cc4db0171) (w 0x1282077c3490a5e 0x112425244db8892 0xd241f286f09147 0x14ac1f585188de3)) (q (w 0x23ae24b89f291cb 0x96e12d82e30675 0x96a392c1170e49 0x6dc50741c18382) (w 0x6660cc868e84b7 0x12ca347c19313f9 0xd241e944b38846 0xd6c28988d687a7))) (q (q (w 0x1d4124824a8a27 0xb8c16e80068493 0x23ce1a6842e8497 0x136a43ac8750d2d) (w 0x1f4c36047f98ff2 0x24063cc834a91fb 0x253e02d805f1009 0x1c72159c2b30a31)) (q (w 0x21fc307497d9332 0x188e31184728c1f 0x5840ad805502f1 0x1d2c09d871680ab) (w 0x16c0b0415b8d3e 0x9ce139873a82c3 0x1bea34fc8750d5d 0xb0c3c5471790be)))) (q (q (q (w 0x1e2a3a5c70d0e6e 0x3e44ea485f89de 0x26663dc89f890eb 0x5da4f3c0f9019d) (w 0x5ca029c05302c2 0xa74513405580aa 0x120c1fd848482c3 0xfe41e685d882ef)) (q (w 0x1e6a1fdc393072e 0x119c27545d98656 0x27061ca89c093f3 0x202e156880b085d) (w 0x1cd24fdc3290bb5 0x1bca4fec73709da 0xf143954a038656 0x117c21e43c58e6e))) (q (q (w 0x32c06487f0940b 0x7ee1b881fa8193 0x1ce2503c2571219 0x195c3524a09863a) (w 0x1ffe3ff88828caf 0xa6e094829b0245 0x1c6c09889b50cfd 0x26c40be41319356)) (q (w 0x26c629288b09357 0x26d634183070e55 0x16c44418873118d 0xb0439748738c2a) (w 0x159c382466b8cd6 0x1aac0c9868c8acf 0x10b41d587ba9417 0x15fc2fd85830bca))))) (q (q (q (w 0x128c0fd84a08f77 0x16ec2fd83350666 0xc1c2c0857f0af6 0x2076002881c83f7) (w 0x164c4d882990ec9 0x12ac4f54593808a 0x59e24c8166941f 0x1a920d1c1a30d11)) (q (w 0xd2a509c707067a 0x1c4a28fc51f06f6 0x161c3d28a158646 0x129427d8540942f) (w 0x54450b86050c5a 0x1cdc278801d0e76 0x394392873b08a6 0x285250bc6630dfa))) (q (w 0x285607285ad134a 0xadc321858f1319 0x1cdc1e287dd0726 0x129425083c3090e) (w 0x285c3978a150c0a 0x1bf439d84530456 0xf16331872502a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,12080971911),(5,12080971943),(6,12080971923),(7,1116972981198831736),(13,14362787926),(14,1425454),(18,62871485144761566481203340),(24,8486439136440018600103),(27,8966104026902922125513),(29,6752269527285920596103),(34,136905506914492),(37,11843327642267988451354),(38,117570471175457090184601610),(39,156546838408199490898281799097936335093792),(41,36558191914900458220800452084559372427),(42,4462669911486872350414054800654482),(43,136903694680245),(53,26106183779),(54,53198639723788536736989320),(62,120410416038030),(78,16926990841650492131713038),(79,12618090910408166268998),(80,1670883296013762582),(81,12618090910408166268950),(82,66498631664601462463430801),(88,4482848325663525781442146834940040),(90,239478555724302879372056982676053456799775627191435274),(92,1121515067961319577),(93,282270278373146871828672757766),(94,916177787583101432530488442964),(95,14362820694),(100,136905506381971),(104,61479228978961837655872615892151238690),(107,16241868914),(113,16241770610),(117,136905507004598),(119,136903896244412),(132,968374535333167216),(135,963870386419859607),(137,1094492921246490777),(143,1040449725315375251),(152,8043618172539943247899),(166,842260551895662704),(168,1116998272919207993),(173,8043708259925788049435),(174,3383607),(176,14765465781),(179,133604958503069),(187,8929210537655118545042),(195,36574175444400737622622240),(199,963870386419859479),(200,86871888756769),(204,2398324453952106733582),(206,569510452340436130371662635030),(209,702614322790277145),(210,702645112270495777),(211,11806208973588706598929),(212,9150675058678522634447),(215,7084198295981418356761),(221,7896075758342134489233),(224,869298093518168209),(226,23576857725379736531984394),(227,136129065463174158265326177157794008154129),(228,124259512475787),(229,74961924148731595262673034),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,99515601338502),(237,23757373539),(240,10847144907794660253702),(247,8523413684433464967302),(248,69823804794779357802520714),(250,10847144909444330348550),(252,113652751966364216383176756),(253,390660774542806199975480254115423709274138),(254,11806208973589243486237),(257,125732122414916735919767560),(258,136905506619545),(260,1117019716349272262),(261,1094496220117393614),(264,1040455771153162409),(265,900821639964467334),(269,13282160193960348811304),(272,29319845736435318991872026),(273,2332719768173730046861926101008415),(276,133606166421685),(278,86742825904327641916506138),(284,1094498968963309715),(289,124258706907275),(290,117269494144196338226946082),(291,29319808829428677921341469),(292,19647258389713345988214801),(293,106115288473735),(294,65289705903524282327285908),(301,8117283551094550700171),(302,62871226953399327377178764),(305,136904701190297),(306,12765583798204147130397),(309,282280554095039643588122443794),(310,11289920815357093109778),(311,9150404801458388541468),(313,1116998271308333089),(316,1094477525801844870),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,11806208971389213605905),(324,1116992773347090489),(326,101717107744880),(328,105563317993505),(333,7969808679346279465096),(338,188022327369750),(343,1687726),(344,8523413693231168536710),(345,9003105598140916899991),(346,1121523315976560841),(347,120410483581070),(355,11806208973589042167833),(361,136904432885943),(362,1121523315305160857),(363,61577013501983),(364,968361341193633816),(367,1121529912375124149),(370,5903674262249538740366),(373,75264192533143952200892568),(374,41210449345230768672792641907717226632),(381,136905506963638),(382,118210788843673),(408,16308748318),(414,26296202859679909463449626),(418,8929206035155875651785),(419,14794739153262386675778),(423,7626485626920758319577906935300162),(433,133606166544550),(434,8486470663288824971407),(445,120411087560905),(446,128107534688406),(451,9187577560621930692792),(456,16309313742),(461,7933050324479804768394),(465,133606166577322),(466,15200531491888021717004),(472,1418651476888338446),(476,68311946656591656231493770),(482,5030513005693281688666277163827231),(483,891791900586811473),(484,124258774278283),(485,5030488239032153616101227825987615),(486,116009685147786),(489,14295900366),(494,1049431081818857606),(496,972895730905047175),(497,15436726319),(509,35893496846798265157725801991927701640),(512,14564114486),(513,3579078226246335963158),(514,106394622148047674540294161),(515,1121523314097250473),(516,15436529718),(517,16617236399593237087901235419493253126),(523,13825949754),(526,134704872988879),(531,977397131509285006),(536,977399330801049742),(541,968389381894381715),(554,65289410557456870878118033),(557,9187568539678377894089),(560,75263491412736369298186390),(561,1040450275608494287),(563,12080996520),(564,136354006220952),(565,29319808829438023770046493),(566,9150553451042148909206),(574,64383048328715367900954771),(583,136903694655641),(584,124807925784691),(586,121510733349021),(589,927847086824210465),(591,114363102126219),(596,3579064710499651502097),(598,16242229475),(599,30226244894692669982834698),(600,206716307021912),(601,846816880043695580120248672326),(617,1040449725315334286),(618,29319808829440772280672285),(621,12987052816778924843040),(623,1121529913314574503),(628,1425521),(633,126457663193152),(636,1783487031935615022),(642,5050894460773731803735194545209366),(646,12618469225971206258775),(647,1687599),(648,9150404794861318774800),(649,601708682565632874157379469462),(655,14698619087),(656,86742604520875811462660118),(657,118211795427475),(660,86869069840414),(666,968387729405624455),(669,240186664156269352916145717279),(670,10588683330128273858582),(673,123615100291544634567647238),(674,133605092925618),(679,1687745),(680,16309313710),(682,14351864145614343323654),(683,8486466158039661658246),(684,14315123789751604543522),(685,14942159955973048975366),(686,136903493386397),(687,15089887040847405711394),(688,3449143),(689,3514655),(690,3547451),(691,8043618185727237677083),(693,36574286124867380446691360),(694,136905507012792),(695,4381461043096104420541146531512456),(699,3514649),(700,3547417),(701,3416349),(702,55617266144289887205113992),(703,3383583),(706,1121530462063755417),(707,3547423),(708,14499591230488700059682),(709,14647165183078376472610),(710,14794739135668052885538),(711,120960977551507),(712,3187043),(713,136905506914520),(714,3186983),(717,100067639099446),(718,8117382631936224346265),(719,10551929459065653248025),(720,3186995),(721,8080601732130087682126),(722,36574286084320138514333728),(724,65288746528717261354746001),(726,3547447),(727,3383611),(728,3416379),(729,62870046285209169762017416),(731,13872496542762679066649),(732,80273610948675),(737,3547457),(738,134155184021661),(739,8523382168583599734931),(740,113643491624268673533354039),(741,14942313105852063088706),(742,711649014735487006),(743,15052993570294320398402),(744,1035908187906162790),(745,123616834470152191827386402),(747,4219253764885110406635521900691482),(748,1302631),(749,105563720646689),(750,80273610948720),(751,3187027),(752,1094495670428688586),(754,3449175),(755,3514711),(757,702641815480746012),(758,3383643),(759,1292583126337929242),(761,3514715),(762,1581169),(763,13825916982),(764,3579060201952221806617),(768,3514721),(769,27506309415048039130251290),(771,9150512907648506642489),(772,12080971888),(775,14765416616),(776,11806208973589243494429),(777,936862532081139847),(778,3416435),(779,859166961513258265664530341919),(782,120906233092572646319226962),(783,12617969311018801094687),(785,27808651527870649867649038),(787,93696068076206599713513494),(788,3383667),(791,4464634531228745654297),(792,1950089428668399638),(793,85769423691809),(794,1540347076943732806),(795,83572547919905),(796,10551974491763392094230),(798,188030850195478),(800,708167595791243854139286085654),(804,111829881506892948957519927),(805,1022435325195247754),(809,120410416423054),(811,711654513232322590),(813,33853022344527157685223464),(820,864778000343506977),(821,8043645190834743615543),(825,120410416422927),(827,927847086958428193),(828,133605831123122),(829,1425487),(834,12618550336945597931607),(839,19647221500728248306376718),(841,10551947455322220896270),(842,1040450275608486038),(847,9150449851754554531870),(848,14362001441),(854,2398324455051618361358),(856,10551929453568162258958),(857,786511),(859,819735405792378934),(861,102266662355002),(863,864771402066083904),(864,968388282986668167),(866,927821796849270862),(867,58035339135439730027274273),(868,65288156192370657376403591),(870,119858848399450),(872,80273610948704),(874,837756402579406875),(876,1884343),(877,12215115830),(879,106108710928407),(880,1581110),(881,133606166700245),(884,932356186829086859),(885,936862535235395729),(886,981904030141407378),(887,12214255663),(888,120410953392282),(889,1884334),(890,12654903332112488210463),(891,136904768544952),(892,8523368657784717525126),(897,1094494570581229736),(903,26297162157928485549760526),(907,9150449853955188408377),(908,963872582959571002),(912,126456319918127),(914,105555331112985),(924,105563720712225),(932,864774698855833633),(933,1116998272918880313),(936,846816881224440323224990384150),(938,117657945636953),(940,711652310518341665),(941,86871620321313),(942,8338914723447048618122),(943,26297162157915841098891286),(945,1103514964244193426),(946,136905506586792),(951,786479),(956,12617969311017995788313),(962,12618009843414642122777),(963,136354877866097),(966,1035945575932190859),(967,1094495120404390089),(968,105562780344367),(969,1884366),(970,126453434687504),(971,14832836817),(972,113813011112078),(973,1425511),(974,2629919),(975,2398346975798534291481),(976,1117019161626460249),(977,136349643309145),(978,10551947470165694996502),(979,5801383230797183359292692140400662),(980,6420237140058287759494),(981,1589806406348177440),(982,1292568830941724704),(983,3449209),(984,134155184119965),(985,837722313356206107),(986,19647258443765338347929626),(987,133606233923782),(988,14564384921),(989,710606902247952746125117874198),(990,8486484160886587252763),(991,2892063),(992,2398324453952576544793),(993,4464580488031405129753),(994,1589803657770450970),(995,7084265876919165763648),(996,284753715345052498618726211606),(997,120960977617103),(998,1121529913046376658),(999,972895730972352647),(1000,977397681265098894),(1001,116562259992721),(1002,981870488190722141),(1003,7932816107058786025568),(1004,86441553801713007995387935),(1005,864776897878794299),(1007,118210788794503),(1008,10551947470165694996494),(1009,86441775180659589822799886),(1010,819741997962543137),(1011,11437526296992653131814),(1012,118211527385238),(1013,10551974489564368805902),(1014,837771247731761298),(1015,2629947),(1016,136905506832562),(1017,11584825526706189361181),(1018,12952387614),(1019,9187577554025263595719),(1020,11843354684208932642848),(1021,1292586425543950368),(1022,98416425255046),(1023,12802558334100885135386),(1024,2580767),(1025,1040449725382910154),(1026,120410080870554),(1027,2629943),(1028,8966135548799832473746),(1029,26297162157928486757777430),(1030,16926990787607296603275286),(1031,1292581477406097430),(1032,26599578080260235488083990),(1033,3383639),(1034,3088727),(1035,113812742217867),(1036,124258371461259),(1037,1117010367546597430),(1038,8966153565948462940307),(1039,75263602133733207933354120),(1040,1116998272918749241),(1041,14315123807345938333762),(1042,13825720350),(1043,113262583488576),(1044,136905506963634),(1045,3416411),(1046,2842967),(1047,1094498968963571890),(1048,968388282987126926),(1049,136905507012824),(1050,62871780463815627174445190),(1051,8486484121853924925523),(1052,8486340029205837258813),(1053,8966158069548157690003),(1054,113262583988288),(1055,19647110820264355939139598),(1056,73450582456316567458594962),(1057,8560262144282936787080),(1058,23576857725373137717116934),(1059,977394931881607310),(1060,65288783368158364753354897),(1061,14295900304),(1062,12617969311018599497743),(1063,11806208971939372072977),(1064,2842935),(1065,3039543),(1066,968387732895285383),(1067,65289669010057027776749704),(1068,8929206034605582499975),(1069,113812742193233),(1070,12987016787981636993041),(1071,16643981391),(1072,1693488165703065656),(1073,13872496542212319518776),(1074,15167873163),(1075,86446239720617418101612566),(1076,12765561280206010277919),(1077,1094495120403939478),(1078,120410416398478),(1079,15167774859),(1080,1017924576259162246),(1081,1032508487927246966222481711130),(1082,64986551913254707258335368),(1083,13651108582383788974135),(1084,14832853192),(1085,120410617757896),(1086,65289853522526062416937096),(1087,14765433011),(1088,14765490293),(1089,11585073225236054728730),(1090,972895731106177177),(1091,121510732496924),(1092,120410617798810),(1093,1040455769877454919),(1094,14631419994),(1095,95667175825457),(1096,963853890657984601),(1097,7896044216647773003834),(1098,1040445326866129038),(1099,1094495120404332698),(1100,1040449725315760270),(1101,121510464995478),(1102,995413729243439254),(1103,27808651527885493341773846),(1104,8523382168583801094294),(1105,12987052816778589241376),(1106,14832787656),(1107,13872496542762007986201),(1108,136904634466517),(1109,1017924578943811722),(1110,1094495120471548054),(1111,120410483581126),(1112,136905573990569),(1113,1040455773166624934),(1114,869293696008462448),(1115,15436562490),(1116,10551929440923711389721),(1117,986402131404865678),(1118,27808651491856696322809878),(1119,127007620407462),(1120,134156727935186),(1121,16926990841650492131688462),(1122,69823804979453883109982342),(1123,111829918476942290041921591),(1124,1544788004408262688),(1125,29319698144468883111936022),(1126,29319698112917294823981078),(1127,29319698112917294823981070),(1128,1292568831210225696),(1129,10551803340134145040406),(1130,279794095952418218034696757270),(1131,1040449725517127830),(1132,114363102093451),(1133,29319845736440270149648410),(1134,284744042757759830836367278102),(1135,16926990841650492131721238),(1136,26599578080272879938953242),(1137,136349643120727),(1138,133605361361074),(1139,851282596369686674),(1140,11437499272096421175334),(1141,995415927058317345),(1142,55616491349509745386070151),(1143,120410080518298),(1144,15436726431),(1145,1540340479806816278),(1146,113813010128967),(1147,120410483581063),(1148,963870386017198219),(1149,96723215973969593341706272),(1150,968390482009923719),(1151,26296202859679909463449614),(1152,116562125734030),(1153,1292580927314640918),(1154,986399382491603098),(1155,8043645194133748531233),(1156,11437373169657520209951),(1157,133055739748507),(1158,98967322083358),(1159,10551929453568162258970),(1160,289712427268365160154757873716),(1161,542278793642921171429886263318),(1162,846849518089030855946956030024),(1163,1884256),(1164,1121523315976364201),(1165,1121529913046130869),(1166,105565197238336),(1167,12618009843415447429145),(1168,1040455772629491847),(1169,7084252339176946802713),(1170,134155184070813),(1171,1040450275608510671),(1172,113808983597127),(1173,1040445326933483655),(1174,1040455772629557383),(1175,118211728761031),(1176,133606233923750),(1177,995415378779332754),(1178,120960977182859),(1179,136353804058713),(1180,1089990971021205705),(1181,14832697501),(1182,1666456664415027250),(1183,1094495670428213395),(1184,1044962121035997319),(1185,1117010367815032890),(1186,8929206035155875692742),(1187,8929264583050610270409),(1188,1121523315976626377),(1189,1040450275608436886),(1190,12952797238),(1191,120409946185867),(1192,133605831139541),(1193,1044962121573015718),(1194,133605830860978),(1195,133606166700233),(1196,14905428604010761609222),(1197,1121523315976298665),(1198,127008761258150),(1199,1089990971155439762),(1200,1040450275608019079),(1201,29319845686869884500394006),(1202,10603585566),(1203,8929215044004330766538),(1204,927847086018904097),(1205,1687648),(1206,8560329705972183711912),(1207,11678236702),(1208,1121523315238314134),(1209,12987016787981636984849),(1210,136353804386393),(1211,136903762043080),(1212,16711885015),(1213,7896134288640320413774),(1214,864793393237540897),(1215,8117414157133615890576),(1216,16711884953),(1217,127004197142558),(1218,34760233285634986286137366),(1219,995415926386376732),(1220,120959702368437),(1221,16644882552),(1222,932325396946477102),(1223,960671696029296940649682370594),(1224,864778000075071521),(1225,1035945575932084363),(1226,103371201321300480420937750),(1227,15235186856),(1228,7932820613957418115208),(1229,126453636219014),(1230,932356186828841099),(1231,136903225057464),(1232,1544798451580813362),(1233,1035945575932108939),(1234,11437499272096421175318),(1235,127007821783239),(1236,113261778632782),(1237,27808651527870649867649046),(1238,3039519),(1239,1035908187906162735),(1240,136905506881705),(1241,12080971872),(1242,7600923335263932358715),(1243,126456722620463),(1244,981890282486972449),(1245,11437373169657520111647),(1246,1581102),(1247,968367938397724810),(1248,986402131270672523),(1249,10847144907794660253719),(1250,120410617798856),(1251,114363102011531),(1252,1040445877024596103),(1253,14352026281799475060742),(1254,120960977592467),(1255,66496823744058005491163275),(1256,12987016787981905428497),(1257,8966135553199758000274),(1258,55616380669045303061651592),(1259,48362825755862776908226697),(1260,118210990121095),(1261,120410617389210),(1262,8486367051903113371681),(1263,58034269170230913495998497),(1264,1499182),(1265,65288783368158364753363089),(1266,1302574),(1267,64987511238522682488291475),(1268,864795044787724444),(1269,133605830647955),(1270,7084360464602881073183),(1271,120410416414874),(1272,73148092692936738978513031),(1273,105563720744993),(1274,73450582442805770187129014),(1275,69823436044573509705842871),(1276,124258371403944),(1277,105565398368289),(1278,15436611648),(1279,936862535235281035),(1280,10551803340134145040398),(1281,1884319),(1282,1121514518809354390),(1283,6641625099887354978334),(1284,96217871876129),(1285,711654510548230177),(1286,62871780292669494613074056),(1287,133606166192275),(1288,1544752266454679566),(1289,450657930411919904025178538010),(1292,1589833896957722674),(1293,7932964730244871307328),(1294,26297162157915291007500302),(1295,215419400557778545337688121373),(1296,284752505349182113926925770781),(1297,1400667868462891030),(1298,12765664862997775466522),(1300,136903963377845),(1301,837732760126152755),(1302,284753715308032908034016804895),(1303,7084369463005371957271),(1304,11437499272096353927190),(1305,1531950),(1306,27506087995559712257204238),(1307,1292566082363932698),(1309,9002839869819446337684),(1310,12765583798203610259485),(1311,123314123386405015691821122),(1313,981886980864598043),(1314,12654984380961251581974),(1315,284752808613717738307371589654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b42a084fb0e6d 0xdd4205462d88a6 0xaac00b80790fbb 0x1fac0be811d0236) (w 0x18b42c385790b5a 0x1ccc25284a10742 0x1c9422986bd0e52 0x8dc155462d81ca)) (q (w 0x18142c385ad0fd6 0x3941e2801d0c5a 0x54437e873b0cc6 0xfdc0a78888878b) (w 0x20f2316c72b0f8e 0x18b41d386bd8656 0x1c96048801c8c5b 0xd8c39a84f509e6))) (q (q (w 0x13ca015c0290056 0x12d44fe44f39112 0xa5c0f1891c8e53 0x230428d82b1012e) (w 0x1afc1fb8a0f1112 0x1ca439a84ab10de 0x25e316802b0846 0x1afc0628a0f10d5)) (q (w 0xac255886f105e 0x13ca14bc0970e5a 0xa5c04b872d07e2 0xd941bd89c48563) (w 0x16c35f80c3115a 0x1cb41f8802b0562 0xe1a015c297012e 0x85c1ee40978a4a)))) (q (q (q (w 0xf7c30b8868852f 0xe1e1cb86e88563 0xd2a1eec6f906b6 0x1b22279c6e312ae) (w 0x3ec0c5462d8072 0xa7c0ba46c98106 0x37e004806901be 0xf7c14fc13b08ed)) (q (w 0x1cb627887368e53 0xc6c399c327003a 0x20f620781228f8f 0x1aaa434c449013d) (w 0x1aaa4e2c65100ea 0x260424742d785ae 0x28541028280942b 0x3fc19082b9000a))) (q (q (w 0x107c1a5428185b6 0x2604093899f0a96 0xc9c16d80ff0062 0xa0401181e503da) (w 0x290c2cf86708063 0xc9c2a842818d56 0xf54457441f925a 0x135c1af886d010a)) (q (w 0x144c42c49419282 0x7b4001864b12c2 0xca439c4513925a 0xc9c27448598636) (w 0xf7c073880e933f 0x1db435586710502 0xc44cf87550f12 0x2fc20f83290f8e))))) (q (q (q (q (w 0xc64a085130642 0x1b62140c0270c25 0xd743ef40318062 0x144e18d89fa883f) (w 0x1192168c2d10af9 0x16a401980dd06aa 0xb4400381e50076 0xe420f832913e6)) (q (w 0xc6c0c68513010a 0x20f201dc0ff0062 0xec42c40ff882a 0x79618b85528077) (w 0xb4606380c31111 0x16c4f7838113ed 0xe4c44c835b1006 0xd5618d89f2862f))) (q (q (w 0x1c3a12fc1d904bd 0x138220fc34d00de 0x62a10bc38b042e 0x134a1c5c13f00fe) (w 0x10dc4044513810e 0x86417b457d83de 0x10f4159854a8b53 0x1e92159c3e70a4e)) (q (w 0x6dc1c5452781ca 0x184e3fb84388717 0x11c2188c3110019 0x21940af47898be6) (w 0x35a0afc4ab141e 0x7243ae40d78646 0x35e06b80e28f8f 0x712071c2c50555)))) (q (q (q (w 0x11d4112804700ce 0x16c4415816905ea 0x11343bc40478af6 0xd7404883c082d3) (w 0x24a425241c58726 0x15fc2f285fb085a 0xf7c11142258b06 0xc6c19386e485eb)) (q (w 0x13bc338435d89e2 0x13c4338444d8cce 0x15ee195865d08eb 0x11ca1b1c36301ad) (w 0x208a212c49d084a 0x96a239c4890916 0x106c06f465d81be 0x1baa06fc13f04b6))) (q (q (w 0x106e3e9834b06a2 0x1d6217dc2fb01ad 0x35a2bdc66d0af6 0x10143bd46e5905e) (w 0x3a438644058caa 0x146c06b46eb8ce2 0x14b629680d68a37 0x60a3acc48710e5)) (q (w 0x3cc09d8649135a 0x1de63f880d68307 0x4aa3f8c81d01ad 0x85610b84e1042a) (w 0x161c409884d0d61 0x1fde07986050bf6 0x2076074857b145d 0x281a417c57b0cc5)))))) (q (q (q (q (q (w 0x232a12bc25713da 0x1eec0c083b3075a 0x2136073844b107b 0x35a42cc2430f8d) (w 0x9d406b43f187e2 0x145e28b80d684eb 0x35a28ac51501ad 0x12ac06b45198a32)) (q (w 0x9e613c80d68957 0xff213fc50104fd 0x149406b43fd8a02 0x14ae29580d68a4b) (w 0x35a1f3c3e701ad 0xfbc06b43eb87d6 0xffe28083fe87df 0x35a1fbc3f701ad))) (q (q (w 0x140413e43f587ea 0x9de13b80d684fb 0x12b2432c89701ad 0x14044a244ad8a02) (w 0x24a64a880d6912f 0x35a3dbc7b701ad 0x19e406b41138226 0x250628089468cf3)) (q (w 0x24e24a2c50112cd 0x14041a249398a02 0xde01b80d6868b 0x35a22dc50108b5) (w 0x24fc06b46e38dc6 0x210642080d6927f 0x35a485c5011215 0x20a406b494792ae)))) (q (q (q (w 0x25464aa80d69053 0x35a2b6c56d01ad 0x1e3c06b48099012 0x21ae43580d68f1f) (w 0x35a022c04501ad 0x246c06b42298452 0x25564e980d69237 0x35a075c0eb01ad)) (q (w 0xcc406b43a38746 0x15462a880d68663 0x35a0d4c5010351 0x137c06b48c19182) (w 0x8e611c80d689bf 0x27c22a2c54501ad 0x27ac06b49578a02 0x82e10580d692cf))) (q (q (w 0x35a4d6c9f501ad 0x1c0c06b45e18bc2 0x20ce41980d68e07 0x35a16fc2df01ad) (w 0x24c406b4205840a 0x257e280895e9263 0x1d8a472c8e501ad 0x20ec06b47638a02)) (q (w 0x1f363e680d69077 0x35a0bbc50102ed 0x1d9406b40c98192 0x1d964d880d68a03) (w 0x35a0b3c16701ad 0x283c06b4097812e 0x13ce27980d69363 0x35a0afc15f01ad))))) (q (q (q (q (w 0x15f406b402b8056 0x164e2c980d68afb 0x35a159c2b301ad 0xe4406b48ad915a) (w 0xe46288864281af 0x6ba288c7db0e45 0x5744d241af8362 0x11243b846438b76)) (q (w 0x6c42bd49d38ece 0x1f9437086fc8af7 0x1a540c746db8db6 0xbe413d47e581c2) (w 0x126a17cc87f0aa6 0x214c4d2449b89ee 0x135434c487f918e 0x19fc38d871d0e32))) (q (q (w 0x150233fc2a30036 0x270c15344d189a2 0xe409542a78552 0x6542f5424b8496) (w 0x25943fa45eb8da2 0x231e2fa87768e33 0x11d40cd817b0e72 0x5ec39c831d003a)) (q (w 0x196418f882e88eb 0x27ae18f86aa9387 0x11d44f584f10fe9 0x1cd426b84c88feb) (w 0x26141a584a7097a 0x19ac0a8811903ba 0xa8c4d282ad0582 0x6c44ca411984ce)))) (q (q (q (w 0xad43a644bd8ea2 0x129c25d83af0eea 0xf7c324842f08e2 0x112c4ba87670696) (w 0x179c2f98615097a 0x207408c85ab0b4e 0x1b6a08cc6a10546 0x270c4be81190652)) (q (w 0x121c23a8499092e 0x1ce208cc7f50e72 0x46608c87f5064a 0x2ac01283890871) (w 0x6bc20d86bc804b 0x126439c882f0e62 0xcac33d41af8232 0xebe08187d68713))) (q (q (w 0x6c420d83890e99 0x1ce441781af0c6e 0x46624c81190fea 0x1cc20d1c1b10345) (w 0x68e41781a31246 0xc7c32b41af8232 0x4660d784750232 0x1a320d7c195118d)) (q (w 0x6be38c81af0bea 0x21aa238c80f0301 0x21043728967018a 0x12f609688ce88eb) (w 0x18de0a281490d6d 0x25ea32bc29304f9 0x214c324467b89de 0x1ffc13246bd91d2))))))) (q (q (q (q (q (q (w 0x1c8c346870d0a22 0x1b96161833284cb 0x11240c347518ff2 0x277c36847d78586) (w 0x1aa427686aa8ff3 0x10ac40a85408fff 0x2056193896e901f 0x2044c686f9135d)) (q (w 0x10cc1f080c70782 0x21061d186f2903b 0xc9c21983e10f52 0xc5c3794853903a) (w 0xc9c04a8853112e 0xc5e40e843307c2 0xc5c1a483d50775 0x17ba18bc3c1103a))) (q (q (w 0xe5c2e845ef8276 0x17bc3d2481d89ea 0x214e27887228bdf 0x72491c397062d) (w 0x248c37c8327103a 0x31c21983e1062e 0xf86013886c862f 0xf861f083ff06c5)) (q (w 0x31c36c84cf03a2 0x5c240ec3cd062e 0x1c7202cc05900c6 0x2072031c7670bde) (w 0x13d40ce4923872e 0x1ea402983a30602 0xc18d899d0782 0x672029c6e9003a)))) (q (q (q (w 0xe8c27a87351072 0xc1e080810f52 0x248c02986e9003a 0xfe41ff84150642) (w 0x207418d80e11266 0x1542029c0c7062e 0x21b442c805b02ee 0x14c1ca83210dd2)) (q (w 0x14e0638317103a 0x22ec217806f1421 0x2fc1ca834d07ae 0x28342ed419d88f6) (w 0xd544e0837906fe 0x67618d819d031a 0x4b40a489f30ebd 0xc6c1eb819d0906))) (q (q (w 0xc8405f8395069a 0x14c21b881501c2 0xc5e0de89ce833b 0x4b418b832110cd) (w 0xc8405f435582fa 0xc5c03083a286ff 0xd540c689f300b2 0xc6c21785e90b0e)) (q (w 0xd560d08736862f 0xd341eb831706fd 0xd9c1ff84151266 0x17ba18bc3f90692) (w 0x240c320437f871e 0xf5c19380bf003a 0x11ee18d85db069a 0x11ea320c88f0669))))) (q (q (q (q (w 0x3840ce83170642 0x31c017810d102a 0x1c0a086c053086e 0x75c21b81d507fe) (w 0x31c029802f021a 0xc84193875c833b 0xbc086819d03a2 0x21b2029c0c700a6)) (q (w 0x31c08a8027005e 0x13b43b5410d80a6 0xc5e2f7819d8eda 0x14c08a83d50501) (w 0x31c08683f90692 0x1cd63d3873a88f7 0x112437ac6f50855 0x1bcc18e89fc8ebf))) (q (q (w 0x1bd42f789428f4f 0x1bcc3d383230342 0xb41b1833101c2 0x9c01783c1071e) (w 0x45400d82810786 0xffc2c983d700a6 0x31c08686ed1266 0x6ee0dd824a8deb)) (q (w 0x1dc43b3875f0e5d 0x1d7e27687768497 0x6ec12586f5122d 0xcc420a80e10b26) (w 0xbc1fc802d06c6 0x43c23d82810786 0x434376893307fe 0x14c06381150036)))) (q (q (q (w 0x140426e410d87ae 0x75c1a5803f071a 0x118c4ff810b03aa 0x14c06387d311fa) (w 0x4341f384370866 0x13741db8842821f 0x7340ea81d109d6 0x21bc04685508377)) (q (w 0x6ee1f381bb0497 0xe361ee84ab03dd 0xe1641a83850695 0xede063808d1335) (w 0x31c1db83850375 0x4041c6810f07ce 0x14c0868433086e 0xd2c1c188328377))) (q (q (w 0x14021c1c3e7106a 0x6ec1c1808d03aa 0x43c21b8433018e 0x75a0ddc10d0202) (w 0x40406381bb0496 0xe5c4cd41bb821a 0xe340dd83c10497 0x10cc02980c70202)) (q (w 0x1bca0ddc10d086e 0x42c21b802d06c6 0x43406380530376 0xcc418b88b68707) (w 0xf041c783830646 0x1d6c016802706c6 0x38408781bb0216 0x10dc02980c707ae)))))) (q (q (q (q (q (w 0x212c3e7410f821a 0x225c06380530216 0x4342198437021e 0x118c12583ba8377) (w 0x31c0dd81011096 0x10cc21b810f112e 0x1be44cd41bb821a 0x43421980c70202)) (q (w 0xc5e27188b28497 0xe0e1e084ed0ed6 0x1db21c2c3171151 0xf1434d43838706) (w 0x54439a8187071b 0x13c400e8323063a 0x2d439b415181c2 0x1e2c09c8319058a))) (q (q (w 0x1d1c36b86711486 0x544355870d0efe 0x161c2bc85ed08ee 0x129430285fb0b86) (w 0xc5c3d0415181c2 0x5443d183c109da 0x9c1c183c1071e 0x18c19184e882a3)) (q (w 0xe140a886a50eee 0x9c1e183c1071e 0x384125810b0d82 0x225c063805307ae) (w 0x4342198437021e 0x1b2031c3cd0376 0x9c2a983390626 0x63408587390042)))) (q (q (q (w 0x17ac3d889de8043 0x8408085cd0da2 0x225c20881bb00c6 0x43c3b18433086e) (w 0x205c0638053021a 0x8608684370376 0x18142c3818112c9 0x125c0c8876f0946)) (q (w 0x16c00e8483090e 0x21b40378393070e 0x13aa029c8af0786 0x1f4c02981cd03a2) (w 0x21b41c988af004e 0x31c070802107ca 0x1c52010c10d086e 0x17bc37d40278646))) (q (q (w 0xca401040538e0a 0x59404d83a480c7 0x173c069803500ce 0x16242af85730ad2) (w 0xddc20680b70b1a 0xaa40ff8227051e 0x23ec372811d0236 0x204c2e185790b5a)) (q (w 0x10ac317880f0bd2 0xf5c07088e30ef6 0xb043b987430d9e 0x44383866d0e62) (w 0xd606384230222 0x24ca033c39307fd 0xe4c376406d88f2 0x31c03680670b26))))) (q (q (q (q (w 0x18c1c78423006a 0x19e19581ee806b 0xd400d8397075d 0x232201ac0630042) (w 0x25d4140842b0786 0xf5c070801b0222 0x235204dc063018e 0x1adc2e8801d03be)) (q (w 0x286c37c82d90656 0x18c06380e10bba 0xe5c2198021020e 0xffc2c9809a821b) (w 0x23c0178393084e 0xd4086811100da 0xc7c0318021018e 0x75c38140358042))) (q (q (w 0xe4c1cb83ff03aa 0xd407e80fb018e 0x62445d40358042 0xd4036c021030a) (w 0x9ec47389888137 0x12ac0e686791032 0xd9c086c3490746 0x24cc1ff83f90692)) (q (w 0x18c0638437005e 0xf0204dc09b006a 0x8401a809b0312 0x26e2ec8020806b) (w 0x1f40e883ff12a9 0x174446281850312 0x8419580630136 0x26e06381d10ffa)))) (q (q (q (w 0x41c1e680c707c1 0xbe010809b005e 0xbe0178a030041 0x106c452841500b1) (w 0xc7c14881a307a2 0x23e421b83c1077e 0x22c01a818d00c6 0xf0201ac021005e)) (q (w 0x43202cc08b072e 0xd2402c8367076a 0x31c1ff83f91266 0xd407e802f0006) (w 0x1b201ac0630042 0xd424f4059872a 0x86010802f00b2 0xbe21a84590fa1))) (q (q (w 0x249c01ac31d0de5 0xc6c00181150042 0xc08581150f72 0xff410540598636) (w 0x16602c854e80c7 0x234a036c0e901c5 0x64c07981fd0f3a 0x38e1eb87788137)) (q (w 0xe8408d87dd0239 0x7427a85288217 0x1cfc079863c821b 0x249c0108694821f) (w 0x1a720a8c9790223 0xa9407981658656 0x99c28586190bce 0x258a0c2c3410686)))))))) (q (q (q (q (q (q (q (w 0xd0c43b4189890e 0xcfc14f41918682 0x3844b141938682 0x64c0b241bb913a) (w 0x16a20eac7410327 0x20140efc4eb025a 0x13c437341ff8726 0x12ac3e342278e8e)) (q (w 0x21ec1bd80368497 0x89a01bc3f10726 0x24429a42818646 0x1d1c2768744851f) (w 0x26c41fb8888853f 0x64c416810e854b 0x2224062874111ae 0x178c415819285b3))) (q (q (w 0xfd41fb810f0e82 0xb6428d4193844e 0x26c4195869d0326 0x12ac12189210b72) (w 0x186414f82270322 0x9c3a384ef0e7a 0x21b40ea4027844e 0x1cfa0c8c09106be)) (q (w 0x2341cb8899030a 0xa0438a81910b72 0x9c2f9829f044e 0x89c0878164830b) (w 0x149a087c0270bce 0x1d0c38a869d0336 0xc8c08186650e82 0x89c269802f10da)))) (q (q (q (w 0xd6c08880270ac6 0x1d0a0b2c29f021e 0x22434e864512e6 0x89c3a381650126) (w 0x44422180270c02 0x614013c29f021e 0x43e277873c8127 0x16e2049c7470126)) (q (w 0x89c01382431242 0x43c14f80930956 0xf0c0dd40278e8e 0xfd43bc4093890e) (w 0xc9c113410f84ee 0x1fca013c0270dfe 0xe6c2404165860e 0x4443cb8802830b))) (q (q (w 0x64e468817c8323 0x1cda0ddc7ad02fd 0xfa423e41d58632 0xa0651b817c844f) (w 0xa7e0d987ab13a1 0x9c24584891221 0x6b60d6884e85b3 0x252a18bc8610a2d)) (q (w 0x258219cc34b09e6 0x24a419c433f89e6 0x8ac37943398956 0xd0e3ea87768683) (w 0xaac00d80e109a5 0xcdc2dd815d1376 0xd9e03782370462 0x19c400d87b90d29))))) (q (q (q (q (w 0x1c3407080e501e6 0x60429e883e8707 0x1d2c38683670706 0xb921b3c341065e) (w 0x147428b42e5836e 0x17941d587848707 0x1fdc41243858b06 0xdf44a9439b894a)) (q (w 0xe963e989c686fb 0xcfc016836106c5 0x8261ad8208867f 0xd2a16bc2d70e6d) (w 0x6543bb43ab8a5e 0x11b21d7c68d0d56 0x14443cf43b58a8a 0xede355831d0e6e))) (q (q (w 0x7f43b08a050e95 0x16bc2b185bb121e 0x1cdc50581650b6a 0x4b41db8671063a) (w 0x53c35580cb0186 0x1c8c13381450d1a 0x1ed20fec70d02aa 0x8b45008231046a)) (q (w 0x1a3439186ab025a 0x1cdc50581550a22 0xf1600e8145029e 0x240417b806f0761) (w 0xebc24984eb0432 0x4b43c983930f96 0x53c35581450196 0x1c340aa872304ce)))) (q (q (q (w 0x1fc21d8c4ad0db2 0xf7606188ad0a3e 0x7ec1f0c31d0e6d 0x9c3bb877f0dae) (w 0x243c1ee876087cf 0x1e4c3e5848707ce 0x1c341d883af0de6 0x1aac065812d0db2)) (q (w 0x1a340aa8723029e 0xf764d883b1828a 0x243a0fec32703f9 0x1d8413380f30a42) (w 0x143c18d85c70e1a 0x4b40fe801d078a 0x1c8c0a786ab0186 0xebc1ee83b102aa))) (q (q (w 0x15aa061c14f028a 0x121c3c587770f46 0x53e338878b058a 0x556355819b0eed) (w 0x14740aa8779029d 0x3e406286710a32 0x30c240886b0206 0x3143bc414f87ee)) (q (w 0x7f628789e4818b 0x22243a943b19112 0x1aaa1eec7f7078b 0x224425083dd0762) (w 0xfdc0618481090e 0xf76386814f0ec2 0x6e40da85110c81 0xfdc06183b087cf)))))) (q (q (q (q (q (w 0x1ac41d683c48763 0xb9c04b43c58d56 0x1a3436a81fb0e6e 0x1c8c243877f0dae) (w 0x25e4ed80270eee 0x121c4b189db0da9 0x25c1e243ff8d56 0xec435580f307fe)) (q (w 0x30c240877707ba 0x1c340a7876107ee 0xf1618f8748812f 0x194439b803f103d) (w 0x260406a819f0342 0x55424a86710eee 0x6341d886ab075e 0xfdc0618481012e))) (q (q (w 0xfdc06189da812f 0x234c3df84da82ab 0x1ddc0aa868d075e 0xfdc0618481090e) (w 0x1aac079878b0e46 0x14420aac14f0ec2 0x1c3439b875113b6 0x1204243831f0f16)) (q (w 0x5543b083f70186 0x25c386814f0eee 0x55618f8154829f 0x30c4ed8633029d) (w 0x554151873707ee 0x154204bc70d012e 0x25e04b8239064e 0x9e428d83230aa1)))) (q (q (q (w 0xfdc0048005012e 0x1d844268670812f 0xaba0a7c7770342 0xd4421d4155864e) (w 0x1aac0d081d48473 0xf0c251877683ab 0xf7618f87368763 0x1ddc32880950366)) (q (w 0xd4c45783d10762 0x121c43c8009000a 0xfde06184791176 0xf5c1fb84a71431) (w 0x244e688890eba 0x25c39182670186 0x774265878287ef 0xab414b84a70976))) (q (q (w 0x18542b081270a16 0x16042c1834d0886 0x3cc358870f08e2 0xffe0cf8776852f) (w 0xf5c04b8005052e 0x1aac1f987610182 0xa5e32880c70656 0x19c40cb875508e1)) (q (w 0xffc47f41978ec2 0x19440cb82970576 0xcac35580f307ae 0x1f20cbc3f30ec2) (w 0x65e06181970112 0x65c14bc06f00f9 0xc9c38641978186 0xc8c3914197832e))))) (q (q (q (q (w 0x65c193870d04ce 0x25403e4197812e 0x65c0618009000a 0x107c45743ff864a) (w 0x107e1eb841180fa 0x1aac20f81d50eed 0xfb406187d3064a 0xc8438683f30ec2)) (q (w 0xfdc37941d587fe 0x7540cb83290e1a 0x24002807d012a 0x12b21fbc1970186) (w 0x1f4c3ae88af134e 0xfb40cb81d507ee 0xeda0cbc0970012 0x3e444d41d58daa))) (q (q (w 0x30c0cb8888876f 0xc8c00e850f032f 0xe141d687ea87ef 0x1cdc18d870d0736) (w 0x19c40a787550336 0x1ddc3b086ab0ea6 0x12041f6834a829f 0xa743044385892a)) (q (w 0xe1426b854d0a8e 0xa760cb87930186 0xe1631c880102c9 0x65c3c982d50539) (w 0xc7439b83850d1a 0x99c3bb8443126e 0x3cc04b83f70e46 0x65c287801d0ec2)))) (q (q (q (w 0x6041d6839a812f 0xa7607987bb0342 0xb8e17182dd0c11 0x1d4c04b829d07c1) (w 0x53c3bb87610d56 0x25e0cb850f003a 0x65c04b81550e19 0x1c344ed81d4812f)) (q (w 0x22841db81090ce2 0x1e4c287801d0902 0x30c004809707e6 0x184204bc3f7032e) (w 0x65c0fe40c38c86 0x4cc1324097812e 0xbbc0da868d0eee 0x3544c081248267))) (q (q (w 0xa762a882fa83ab 0x6ac26d878b0656 0x1a3418f87370faa 0x7ba0d5c0970eee) (w 0x13d43c184ab0772 0xe6e00e8009000a 0x6341f343ad864a 0xabc1d683250316)) (q (w 0x3d418f87370656 0x19a1d6c6050b86 0x4cc253818b0772 0x1bcc19287230c92) (w 0x1db4004800507be 0x1c3407a831f012e 0x62a033c6290ec2 0xc940d581b50736))))))) (q (q (q (q (q (q (w 0x4ce3b080f5075a 0x6ae0dc80870315 0x213c15d81d50e95 0x69c34687770366) (w 0x1c8c1cd80670b76 0x194400e83250316 0xc7c39b81ab111e 0xc2c0e341b981ea)) (q (w 0xa0c25084a3057a 0x16ec2fd884f0c82 0x194400e877f0dae 0x19c09941c7804e) (w 0x1a343bb87d5038e 0x6ac0dc818d036a 0x3d418f8737012e 0x7428787610e1a))) (q (q (w 0x1a5437940678656 0xcac0fe87b901ea 0xd0a033c32900ce 0x3d6033813d012e) (w 0x280a099c63307b9 0x47e0338761023e 0x1e2c06483df04c9 0xc7c39b85110ea2)) (q (w 0x53409680970eda 0x47c386813d000a 0xca4033813d0266 0x1e4a064c77701ea) (w 0xea4251411f82be 0x16d42f98601147a 0x1444319811f1106 0x3243a9831f0e6e)))) (q (q (q (w 0xca438680f50eee 0x53409e87230d1a 0x1db40028067025a 0x40c19c4067812e) (w 0x1f540d284a08193 0xfbc06c842081eb 0xb1445389a70a3a 0x121c17d878b08d2)) (q (w 0x17ec07a86250942 0x7bc1a687851026 0x1c343388761000a 0x1ddc06488910652) (w 0x1ddc1e2809700ce 0x7437985510a1e 0x18c207ac0670656 0x1cdc13385e90582))) (q (q (w 0x1bac18f8723123e 0x19c419483250e1a 0x3d43b083df00ce 0x6b208fc0970eda) (w 0x47c3bb414d8582 0x23141eb893c823f 0x1cda0afc6f311ae 0x194418f85c3029a)) (q (w 0x1bcc0af85130c36 0x1c8c133832b003a 0xca438681fd064a 0x1407a811f0206) (w 0x6ea033c0670ce2 0x1aac00e888f138a 0x1c8c52188dc81eb 0x16942a88382823f))))) (q (q (q (q (w 0xfc1fd414d8342 0x19e445584f30696 0xae400485510a36 0x53415d80f704ee) (w 0x13dc3a9883b126e 0xc8436c878b04ee 0xc9c00e82490ca2 0xc6c39b87770342)) (q (w 0x15b20a6c0670d56 0xae426f88290986 0x3dc13b82db02bf 0x6ae4a38464834b) (w 0x1044678353078d 0x49c0de89c5012a 0x13dc3a981ab024a 0x740f38339126e))) (q (q (w 0xae40b383270db2 0x1cdc0d082770012 0x1ddc03386ab0636 0xc0400280d501ee) (w 0x10614681a5029a 0x53402083210a21 0xed2020c31b034a 0x9dc1fa8105021e)) (q (w 0xdb416c41058082 0xb3445385f90a82 0x160c3d7877f0f16 0x167c2bf85fb0942) (w 0x57a087c1a10ec2 0x1de441480c705a6 0xc8439182c7021e 0x1d542cf857f0b76)))) (q (q (q (w 0x10433881050ec2 0xc6c13b87370342 0x19c35580970eda 0x98407140418eee) (w 0x110c39182f30c3e 0x1142c989250602 0x16c424387d50a4a 0x38e2c185e50b02)) (q (w 0x1d543b2848f0c11 0x17ec07184a10886 0x1d843bb890f0afe 0xb7c01e860881c7) (w 0x3544c082e70256 0x1cdc33886510d1a 0x6840cd819f032a 0x1ddc04b80e3031a))) (q (q (w 0x19c35580410e1a 0x43e18981c0820b 0x1284243831312fd 0x67c487857f0bf6) (w 0x49e26a868d0ca2 0x182413a852d0541 0x354093810f0622 0x24dc26a868d037e)) (q (w 0x25c3b68777020a 0x1aac3b080410e1a 0xa1c16c412780ce 0x1ebc2fd853f0942) (w 0xcf42c1857f06d6 0x3cc48788e1119a 0x49e1718126829b 0x1cdc3a581a10299)))))) (q (q (q (q (q (w 0x57e3c5870d0efe 0x19c40cd82c50299 0x1e2c49b815f024e 0x1db43bf8761020a) (w 0x1ddc03386ab012e 0xb62082c0410e1a 0x1504250828706e6 0x15fc3d785fb0a7e)) (q (w 0x5f446688df0b06 0x5363dc843c824f 0x39433883f501c2 0x1db43bb878b024e) (w 0x19c355877f012e 0x65608280410e1a 0x5320d2c7b90ce1 0xb14338814d81f2))) (q (q (w 0x4141fa870d032a 0x5320cac0410f16 0x66c338810507ea 0x6543bb80670d56) (w 0x65607c843c829b 0xfd40a684430f46 0x31421e414d820a 0x53408283f50886)) (q (w 0xc4c3cf8736818b 0x128424380450602 0x100c2bf868d0bf6 0x6ae0cd80e502fa) (w 0x6ac338845f0329 0x4141fa814d018a 0x25c3b680410e1a 0x1063bb80670d56)))) (q (q (q (w 0x156a062c3f513cd 0x9c1a34105804e 0x65601385ca829b 0x15520d5c0271045) (w 0x9c02741ad804e 0x6d60138542809f 0x1320dcc027069d 0x9c05d404d804e)) (q (w 0x6fe013840a8177 0x28fa05ac0270169 0x9c00041c1804e 0x71e01381fa8003) (w 0x42a0eac02708e5 0x4443794027804e 0x7ee04685dc8217 0x4c2132c2ef017d))) (q (q (w 0x2402c413182f6 0x18e031893280b3 0x92432887d311b1 0xc6c39b86ab0a22) (w 0x13c4193801d025a 0xfac0a4831b13e6 0xc9c00e83210652 0xc1c1168a008493)) (q (w 0x13d4345412f825e 0x8b40978720845b 0x744f989b7021a 0x8b61ca88ee825f) (w 0x17404683a3025d 0x4be190831b00de 0x4bc13bc3951175 0x4be1948395045a))))) (q (q (q (q (w 0x4bc02d83950f31 0xe54097824910f6 0x24bc3f483ba825f 0x120c378802110f2) (w 0xe540048177090a 0xe0421c422d825e 0x242c43c8351077e 0xa361f289008493)) (q (w 0x4bc1ca824908fe 0x1f1a124c22d00b6 0xa4c14c82b9098a 0x52418d855303ca) (w 0x1e341e089450826 0xc84124847f0042 0x8b402d8395025e 0x4bc3cc8878825f))) (q (q (w 0xc9c1ca822d00b6 0x1e64146887a825f 0x243a116c08d072a 0x1a92124c0f31206) (w 0x84c092428d9022 0x84e207841501fe 0x63c47188cb0519 0xa6412f80a7024a)) (q (w 0x21e42a981e5082a 0x147c20e854710f6 0x130424889010482 0xc744f981c90746) (w 0xf0c374834d0f32 0x2342ab801b077a 0x524030812d072a 0x240a9811502ae)))) (q (q (q (w 0x22ec116812f0006 0x72030c395011a 0x1fa44a7408d8ede 0x9dc1ca80210776) (w 0xe5424283e5125e 0x1ac41e187fa814f 0x17442041578822 0x9dc053800902ee)) (q (w 0x178202ec39500c2 0x264c25689010926 0x17402d83950392 0x7427883ae814f) (w 0x1740a9814900c2 0x7261eb887a8293 0x1740a9806112dd 0x4b40e4824883cb))) (q (q (w 0x5241e0834d0f32 0x4bc44c801b03ca 0x29c02e805b072a 0x4bc030801d0dde) (w 0x16c4e6887080b7 0x1762c7805b03a2 0x6aa030c3f10901 0xaa44318269035a)) (q (w 0xb0c313853e814f 0x182405c834a825f 0x177205cc48f0a5e 0x49409480d50072) (w 0x12c19a4149837a 0x144436a8a0b0097 0x47a0e4c7230e6e 0x2fa0f2c2c101ca))))))))) (q (q (q (q (q (q (q (q (w 0xcf4116c0e109a6 0x290c3918267023e 0x260405c854a8493 0x1d2c15d81e50ce2) (w 0x13205cc32f0546 0x122c0df425f80e2 0x128425283750026 0x15dc300811d0236)) (q (w 0xaa446f80490b56 0x126072819b013a 0x12940098139004d 0x4740be87eb0942) (w 0x66c2bb85630c02 0x140c46d401381ca 0x53413681390916 0x15c42b985a1035a))) (q (q (w 0x5405b840d01a6 0x66c08e811b06ee 0x29c05d4027850e 0x4e400b848b06e6) (w 0x5f43f584a1094a 0x15d42bc857f0c0a 0x15041558287004e 0x4c31585ab0b6e)) (q (w 0x114c0cd80e50092 0x23dc1c9805c8027 0x45c1958a08804f 0x12418f896e8093) (w 0x13c40d887370336 0x1aaa024c049003a 0x742788651033e 0x279204ec31d063e)))) (q (q (q (w 0x2de39b80a789e2 0x2dc0d980a70ca1 0x28205dc09d0bb6 0x129c255864907be) (w 0x34e1c486c48143 0x96a08bc4ab1011 0x46e1d280dd0932 0x289415d885111d1)) (q (w 0x1db41c7812109e6 0x3740ee862d0d42 0xbf443683c1025a 0xe436487d30066) (w 0x17744e4835f01f6 0x13c439180670236 0x1b6c192832b003a 0x3ee0c680870652))) (q (q (w 0x2dc07d80a70c65 0x7f405d8049105e 0x2de1aa86aa814f 0x261430c849d0f11) (w 0xf7c26784a70c92 0xe3c07081010d42 0xf040198267120e 0xe40f586db10da)) (q (w 0x124417803b06be 0x7419186991306 0x29c05d80b709e2 0x17cc212809e8077) (w 0x28432486190bce 0x1b6c09684eb094e 0xc9c48380650d42 0x16c1cb834d06b6))))) (q (q (q (q (w 0x17341c3821d00d2 0x260c19186990076 0x2dc278801d0cd2 0x13aa01dc0bb014e) (w 0x19436387130142 0x16c1cb80f3120e 0x277c350821d00d2 0x2ec1a6835f06b6)) (q (w 0x1960d080a70cd2 0x129c13382f50d41 0xcc26787130202 0xe40f5832306c6) (w 0xe1c43689df120e 0x6841ae86db00ca 0xe9c024882f0076 0x2ec05b84f1003a))) (q (q (w 0x2dc278898d014e 0x2da019c0a70176 0x29c019867709de 0x1c4c0d086988067) (w 0x5842998a3a8077 0x2e0f1800b0c1e 0x19a412b83150149 0x2c27689dc80cb)) (q (w 0x2e334899101ba 0x98413384e50cf1 0x9cc43486a0813f 0x13b44ee895b1166) (w 0x1f42da89070bce 0x2a41a6816d05e2 0xc0401e86790782 0x154c23384e509ce)))) (q (q (q (w 0x2644044818d0b8a 0x27c11d82190cd2 0x1b6c191832b0076 0x21fc350409f864e) (w 0x4ac07089bf0576 0x241c233803d0246 0x14ac20c841d0a66 0x264406e818d0a3a)) (q (w 0x9f428a40a58cd2 0x27c27282f9019a 0x1b6c10e80a50b8a 0x19a4191803b064e) (w 0x2c120409f8656 0x24ec06e8065013e 0xb5c4c886690fa6 0x2e1e880890656))) (q (q (w 0x442032c99713f1 0x28ac386409f8a3e 0x2a607288de814b 0x1b9205dc267058a) (w 0x752066c8830fde 0x4ec389404d809a 0x117449d40fb8e5e 0x40401c829a8237)) (q (w 0x58606e834a8243 0x19c20b6c4570565 0x10dc1b1419f8bea 0x12ac4b641b18672) (w 0x43e08787f48367 0xcec16e85f50c11 0xc4c087818d0fea 0x6fe08088ec821f)))))) (q (q (q (q (q (w 0x36c07c87b90249 0x49408d8178843b 0x8740eb805900d2 0x16616e80db037e) (w 0x1fd402c84f11169 0x43c12c801d031a 0x123a02cc1af0626 0xbc088410f88be)) (q (w 0x274463402f89a6 0x25a202cc31f00b2 0x23c08dc05909ee 0x5e6195801d0106) (w 0x6be21f895f0881 0x46e195811b0039 0x41c0bc853511e1 0x75e0838339037f))) (q (q (w 0x75c0d781410935 0x62c29a81bf06c2 0x634195801d02f2 0x16083800500b2) (w 0xd2c003835910ad 0x1402c8738800f 0x48c06e800682f3 0x176c01c81210252)) (q (w 0x1640c681790202 0x1402c89f3000a 0x4864ee8774800f 0x1a01dc03b0e39) (w 0x1402c87390f72 0x1402c85da800f 0x5e401c873882f3 0xd2a0bcc00500b2)))) (q (q (q (w 0x40409180dd13b2 0x27cc39c8179031a 0xb5a080c059000a 0x1f4c091c67709de) (w 0x176c39c810108b2 0x160028059000e 0xd2a003c4f70d89 0x13c409941018a46)) (q (w 0x232099c32b003a 0x110c08841798656 0x3f42bd8a1a837f 0xfa400341d780b2) (w 0xcac22c801d110a 0x195c0b94007800a 0x33c1b2889b0192 0xb9409e83e901b2))) (q (q (w 0x75c003857b0d7e 0xca40028059031a 0x20ba003c1790266 0xe2c024c0fd0092) (w 0x5e40998059000e 0x5e402c8048800f 0xcac3cd85d08093 0x1241c5851305ca)) (q (w 0x4cc0028007010e 0x2b41078042800f 0x4fc32e40438156 0x1c20d81fc8093) (w 0x2ae3dc8110800f 0xd2a056c0070235 0xbf421e83510426 0x1ee407e8005031a))))) (q (q (q (q (w 0x1640038291015a 0x2b602c8123000f 0x44409084ed016d 0x444090875f00b2) (w 0x1c02c87390f72 0x22400e4007815a 0x48427682d6815b 0x33e12b801c816f)) (q (w 0x16ca06cc4ef0ced 0x1fe401f878f00be 0x18443283b7092a 0x140c6814b07e2) (w 0x1642ed89f30e72 0x82c0ba405f800e 0x6340a383a500d2 0x3540624061800e))) (q (q (w 0x143fc82790286 0x1644f98739000e 0x17c1878060818b 0x1644f980c50bb6) (w 0x27cc39c8113000e 0xc340b7405f80b2 0x9fc17f406181b6 0x63400380610642)) (q (w 0x51c004805f061e 0x1c02c873913e6 0x2c202fc007043e 0x3401e8875041a) (w 0x3e406a806102e2 0x63402f87f90286 0x27cc39c8007000a 0x89a02fc0590bb6)))) (q (q (q (w 0xf41a5800d04e2 0x50c07c80d508aa 0x1a43fc87b91332 0x1ce44f985db00be) (w 0x1c0028059031a 0x26ba002c007064a 0xca40e880d3118a 0xce2003c32b003a)) (q (w 0x41c1f18361035e 0x41c29a818b0282 0x740db80070106 0x21c0fe40078656) (w 0x1e003810305ca 0x37a006c0250085 0x122012c1b70f2e 0xf60db825b082a))) (q (q (w 0x6dc21980250019 0x3f4034807f0006 0x125c03140038716 0x24010803d07a6) (w 0x42c1e9400d8716 0x10e41bc893b0092 0x1fc12e8003001a 0x1a40db838b01fa)) (q (w 0xe18f832b000e 0x1f4c1a589390415 0x10fc2188440800f 0x227c3ac8580801b) (w 0x75425c89ca804b 0x15041ba80150402 0x189408e806d09b6 0x204c2bc85ad0bf6))))))) (q (q (q (q (q (q (w 0x3a40b488cb0bd2 0xc9c3f24015858a 0x10e26b8878807b 0x1cc2024c4070039) (w 0x29140514059871a 0x1ebc26887b680bf 0x1e944088583069a 0x4a030c0e70276)) (q (w 0x1c7c33f869902c6 0x86a009c6fb0d72 0x6e430684fb096e 0x12841ec848b032a) (w 0x17942fd836b0856 0x15fc2fc88cd0f5e 0x1a5c3d2813b0b06 0xb3c38487050df6))) (q (q (w 0x12dc2a04063858a 0x160c2fc870b0f5e 0x1a5c3d2813b00c2 0x18603187050df6) (w 0x160c09387af0961 0x1f0a034c7a50276 0x8ac00a84b7097e 0x1a9c4c1810d0d52)) (q (w 0x184031801300d2 0x57c19840138036 0x1794097842a802b 0x2d2030c7af0ac2) (w 0x15e416088b90272 0x1ae438f85c30b0e 0x1f242f486fb0e26 0x2d2031c0e70146)))) (q (q (q (w 0x4dc2bb85630b76 0x269446f85ab02ba 0x1c1438d82c104ce 0x18c36587690e5e) (w 0x13bc304406381ce 0x4142cc406d9352 0x1ecc3b3407f83c2 0x1e040ea89aa8107)) (q (w 0x111c07983df0276 0x99440d89d30892 0x2c624389aa810f 0x177205ac0f31461) (w 0x1e1c49b40c5812e 0x61c35540d38892 0x36e34d86af0d3e 0x10ba06fc0f30f91))) (q (q (w 0x161c2f386b10766 0x3a6079861b0c32 0x11240288781095d 0xa041b8839d07b2) (w 0x258c4d58403117a 0x3cc2fb4051891a 0xccc12a839081fb 0x12c43c04103866a)) (q (w 0x42e27b89e0820f 0x3840798339017d 0xe40638114821b 0x2fa063c12b024a) (w 0x14341dd4113837e 0x160c1c783c30bca 0x4ec3f08a35119e 0x39433a411587be))))) (q (q (q (q (w 0x110c3bd88cd0f72 0x99c1618a128237 0xefa08ec81b0892 0x112406f41218bae) (w 0x496037822c8247 0x196a097c27512a1 0x12a40dd845104a2 0x105402a407780ee)) (q (w 0x10f44a0810107fa 0x19443dc8055837a 0x121c244848b00ee 0xc0c07080bf0442) (w 0x19c418087db060a 0x794066811f067a 0x5ec386874b014a 0x1de277885f0276))) (q (q (w 0x6ec14f80710099 0x24ec02a864704aa 0x110c22880e11282 0x199c18089b5017e) (w 0x3343eb818711be 0x1c0430382670176 0x1d4c3a786c30eae 0x105c09d817b00ee)) (q (w 0x136446896b02aa 0x15622181111285 0x233a03bc99f0e45 0xe5c325410180de) (w 0x1e2a099c4d31132 0x24dc08a4139933e 0x2ac09ec777017e 0x3d403a82cd0ce2)))) (q (q (q (w 0x5ec3288327003a 0xe3c40140758276 0xf5c20784770fa6 0x4441ad84411056) (w 0x1f8409e81090b02 0x20609d806f0102 0x80a07ac1330351 0xdbc1b6882b0596)) (q (w 0xc0c512860303a6 0x4140d681ab060a 0x122c07687b5108a 0x8dc03c807b0912) (w 0x13c3e48231046a 0x2fc49b813d07be 0xc9c00e808101ea 0x1ddc36b877f00ea))) (q (q (w 0x1d609d83a7096a 0x110c2248111017d 0x4e44cf807480f3 0x1db203ac077009a) (w 0x162a03ac075133e 0x19440dd84f904a2 0xc14181808900de 0x1d2c066801d0492)) (q (w 0x1dfc52183670f16 0x12d438687230dae 0x1de03a804d074e 0x1c9c38b81870e39) (w 0x97c3d2405580aa 0x34430d85870fc2 0x6ea03dc2670ab2 0xafc19e88df024a)))))) (q (q (q (q (q (w 0x12c182830300f6 0x99c09d84b504aa 0x88c03580868097 0x1dec05f83df01be) (w 0x46a035c71104ce 0x1ac088835b10b6 0x1c4402586550112 0xe9c25a87810dba)) (q (w 0x15409d84f1003a 0x12e026807500ee 0x122c2f688451449 0x17ec039807101da) (w 0x228c08a87c9009e 0xf3c08880bf1036 0x20841c886b50802 0x4ec1d384b50586))) (q (q (w 0x44c0c3404f80aa 0x18fc32687d700e7 0x3cc4b9870680f7 0x38426980bf023a) (w 0x1bc2bf86010f4a 0xcdc0dd85bb0b82 0x5ec027807b04aa 0x278a027c0550276)) (q (w 0x3843e9867d01ba 0xf7c3e4812108d6 0x100401780bf1036 0xaec16182891042) (w 0x38446e407b8276 0x20608884d30802 0x47406f81870e0d 0x22403d8081017e)))) (q (q (q (w 0x15409d804b009e 0x5ec03b84f1003a 0x1ca025c075009a 0x1d9c38287d70586) (w 0x13402587710eda 0x5ec16b404b80ea 0x5ec06c404d8096 0x1dda026c04d0096)) (q (w 0xf02027c1a1133e 0xe3c2f3808911e6 0x13c423b85ab003a 0x20840798617134a) (w 0x1ddc1ef804f0db6 0x9cc4dc85db0106 0x684350817b0076 0xee026804b000a))) (q (q (w 0x44401784430201 0x48c05580be805f 0xd7437e80bb0cc6 0x1c4c07d872f0e62) (w 0xec399404b904e 0x22400583bc809b 0x741c785db0e62 0x1b6c30b84f1144a)) (q (w 0x143508827009a 0x1c4c39d87370096 0x5ec01d872f01f6 0x24dc0ee81b08077) (w 0x43408b8069101a 0x1ddc085870d0e96 0x1e2c3b687230ea6 0x12e01d8a430082))))) (q (q (q (q (w 0x7741b1404d89de 0xce44d6880d086e 0x2fc22180d7021a 0x1c0430387d7030e) (w 0x1340ad87570e9a 0xec025815502f6 0x13610481108097 0x85c070887d0ce1)) (q (w 0x24c446685f91182 0x24dc1a686e30a56 0x24040f38211017e 0x1941e188990782) (w 0x17741cb83c910de 0x1042558229125a 0xec4cf8a430eee 0x154391404f8096))) (q (q (w 0x24da02ac04f0096 0x43401080690672 0x1ddc386874b1012 0x13c025878b0082) (w 0x15409d803b0956 0x1d607c833880e7 0x2174182855f0381 0x101432a81030916)) (q (w 0x1de3bd86dd0f02 0x3540de89d70255 0xaec4d8830704de 0x31c28d407b8512) (w 0x9bc13080d5037a 0x13cc03d805105e6 0xa2403a80bf00ee 0x5ec15d82bf057a)))) (q (q (q (w 0x16c43bd813b074e 0x15fc2fd85bb0b02 0x2484121800f0f4a 0x1c4408684f1003a) (w 0x12c0398055009e 0xd2a028c03b0956 0x774130895d0cf2 0x434028880d11be)) (q (w 0xec02784ab0e22 0xe42028c0550276 0x233411283cf0112 0x40a03bc13b0f4a) (w 0x1c42e181ad131e 0xf3c42e88cf0c0a 0x1c635a87090c7e 0x93c451826b0f89))) (q (q (w 0x212433e408189fe 0x1c403d8081048e 0x100403b80e101e2 0x1d405980bf1036) (w 0xb2416587090d6e 0xaec16182891042 0x1cc02a813b009e 0x12c121892100a2)) (q (w 0x61a038c03b0956 0xc5a03ac7071036 0x160c13089310f5e 0x20343ec833d03ba) (w 0x4ec2558075021a 0x1c42744075817e 0x1cc028804d00ea 0x12c01d84ab00aa)))))))) (q (q (q (q (q (q (w 0x2440fd4051809e 0x1c63eb80be80ab 0x1db42558767009a 0x13c02887050ee2) (w 0x1cda025c03b0096 0x146025804f904e 0x1a2039c04b0e65 0x13c4224801d00ee)) (q (w 0x434398804d017e 0x1c4c397803b0956 0x1bf402887370e76 0x19da025c04b00e6) (w 0x1460d0817b0d66 0x58410a40698096 0x13cc255893112ba 0x12ac097870280e7))) (q (q (w 0x1cc3fc807583c6 0x13c400e89210486 0x63425587390eee 0x68401d817b13e6) (w 0x1a6025800500d2 0xcc00e807500e5 0x63439c873109e2 0x1cdc01d817b13e6)) (q (w 0xee025800500d2 0x12e49a81851209 0xd8422184d10999 0x242407080bf12c2) (w 0x5743d781eb134a 0x16ec2df85dd003a 0xcdc24b89350a1e 0x1a604b817b0392)))) (q (q (q (w 0x16b43f3850f03e9 0x16640ed850b0c36 0x440da81050c16 0x125c49a83d70bba) (w 0x4dc09a86d513b6 0x25c36b817b025a 0x17741b087de8023 0x19c405f8497126a)) (q (w 0x33405d833d0fb6 0x1c343a580690022 0x217c01d8097014a 0x105c0aa84ef096a) (w 0x125c2d1804a8023 0x384341896106fa 0x23a44d2816503ba 0x12e133815d0b5e))) (q (q (w 0x169c30a88810179 0x16542ef81db054e 0x26d42ac84970b22 0x93c12983010606) (w 0x12c2dd83370dca 0x61c05f8443089e 0x1c0430382670fae 0x1d5c287801d064e)) (q (w 0x443a9874f0d86 0x105c01d846f096a 0x112441e401192d6 0x12ac23a80bf10be) (w 0x11d405f80fd0076 0x44255803b02aa 0x11d4038404b8d66 0x1d343a981550e02))))) (q (q (q (q (w 0x44255804b0eae 0xf0c25e40118076 0x5dc47b895700de 0x16c1c98097018a) (w 0x27c05f844909e2 0x44193801d0272 0xc9c00e876f0076 0x1a643c805c8097)) (q (w 0x121403783d702ad 0x1a4424a81450ca6 0x64405f80f3070a 0x24ac007805d090e) (w 0x1dec3c5826709d2 0x16c1c987270e22 0x1860798060801f 0x19f4500867310f1))) (q (q (w 0x161c03086fb092e 0x112426d86050bfe 0xe4c2438191017e 0x1c6278836680c3) (w 0x18402e892b003a 0x287c44340618726 0x24ac02e8191017e 0x208413384f1003a)) (q (w 0x18438e87770e0e 0x441c9804b001e 0xa940e6400f8076 0x12ac1d187c71242) (w 0x441c9805b001e 0x4b4477400f8076 0x12e007804e8023 0xba030c00f0e65)))) (q (q (q (w 0x11744f783c3025a 0xbe1c981111006 0x4b446688f511c1 0x2fc22480f31226) (w 0x18437e8059005e 0x3c398873b02f6 0xbe01d804b0726 0x22ec49589b10d7d)) (q (w 0xbc255802b0f8e 0x3c025839300b6 0xae028800f8076 0xbe1a983d10775) (w 0x2514010803901fd 0xbc24a87cb00ba 0xec015804b8726 0x27cc39c8005031a))) (q (q (w 0xae0bd800f0bb6 0xbb2028c1ed00e5 0x15bc1e681e912a2 0x45c25584f300e6) (w 0x1b4401cc03900a2 0xec4758935127e 0x176c4f98739031a 0xac00781a102f6)) (q (w 0xec025804f0057 0x1ce44f98005031a 0x12e0bd800f0bb6 0x24d449f803913bd) (w 0x27cc0c6803b092e 0x1cc40bd85db0e72 0x3e025802b001e 0xfa41a5402b916e)))))) (q (q (q (q (w 0xa3c1a2843d1336 0x1ee401cc6f30f26 0x1e4c37982430ce2 0x237c07080bb095a) (w 0x99c0ce813b0586 0x61c22180388077 0x237c05f80e10076 0x102413382c30246)) (q (w 0x4ec3798243064e 0x245c2568793033a 0xe6007802b1316 0x18d201dc255053d) (w 0x21ec1a680bf126e 0x1774329886d10aa 0xe4c02d819700aa 0x17a42b281fe8097))) (q (q (w 0x65c02a804b0ca6 0xfcc11c8878809f 0x2fc0e2899b00ba 0x13b40c387d70f42) (w 0x102413382c3009e 0x262c45b86f3064e 0x1e4c1c9805b095a 0xe60078039122e)) (q (w 0xe4027c00f13f9 0x146418834a8073 0x18840fc40598fa6 0x121c1e1802680c3) (w 0x128a013c4db1146 0x17f434981a70132 0x123402381c70b7a 0x1ad431f867d060e)))) (q (q (q (w 0x13b441c40478e12 0x151449740738fb6 0xbcc0378261001a 0x3842bf85af02fe) (w 0x1d619981930b76 0x1e0c2e984fd00c1 0x196a030c77d0da6 0x122c32884510506)) (q (w 0xec43e984a50912 0x10402a80510786 0x17ec19b806109da 0x160c2bf87af0b76) (w 0x18616186f30f26 0x384037892f0019 0x59c030817d02fe 0xc0c18280730f26))) (q (w 0x4ec3c980750602 0x52006c4090586 0x3405f80d30fae 0xe44c5817b122e) (w 0xac09d800f0812 0x3600786d9033a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193132550029904561722414415878),(1,118208171581585),(2,1761313),(3,8154442783510117359761),(5,63174011891698235586912289),(6,74961444461316533595144223),(7,1117019714067316767),(8,120410080518171),(9,19915346241570119168204007144909725310719321382934),(13,14362787926),(14,1425454),(16,14161666199),(18,390663266723591464505920971921363331923990),(19,106393552732303301987196960),(23,1040445326933696657),(24,136903090692231),(25,1040437076837539873),(26,1884353),(27,120410953343090),(28,9150449853950691901471),(29,4169401060404111015953),(30,69823436008526018103148567),(32,80821755969562),(33,1121524415823847643),(34,136903963148402),(35,16626320778783268164973814043687774122264827781146),(36,1121523314097201198),(37,103372308148513484706275440),(38,1117019716349255887),(39,1116998273186922527),(40,968390482077540494),(41,4422025862299828705672540457263126),(42,932341339932188784),(43,136903694680245),(44,968390482009923726),(45,14698537099),(46,990912328437940358),(47,284753715345052498620337020950),(49,36225357568351563639451569706118668313),(50,13557465256),(51,10671513712),(52,986402131405242502),(53,185595547247970299060228542902281428650133606386368543),(54,13825900712),(56,74961038587844394049863711),(60,8523328109439380889689),(62,120410416038030),(63,252553672137058329290067755014),(65,981886979790856219),(70,1425504),(73,547234484875516184432147161114),(77,26296534919090934823247901),(78,106112536551457),(79,127008291610831),(80,571996908047808090278646439958),(81,12618090910408166268950),(82,837769593967476787),(83,1040437077709955105),(84,16926990841650492131721241),(86,113809185431598),(88,66796509210442440751923222),(90,93695994163116321102151711),(91,126456723390497),(92,4422025842051427991241178518650911),(93,299616248301339463385859964953),(95,14362820694),(97,284745856257174233466464870422),(99,35893496844314223907341769931154948241),(100,1040449722094084210),(103,475423383278327734429534240801),(104,61479228978961837655872615892151238690),(109,614076294640216583453972627486),(111,284753715345052498620269723679),(113,5050859797848132072827585195925530),(116,112131079872064285260906527),(117,136904701296754),(119,136903896244412),(125,8043645209524696244251),(131,206724829847640),(135,136903627546777),(136,127008090284239),(138,34396107108226992084263570341009547278),(139,8523341620242357043314),(140,121506236358689),(143,4422025842051427950707680817176598),(144,515045623493168444301780860954),(145,2454456317570696583682623694700575),(147,1349350269887736214376938461898709597021224982),(152,981886983817388059),(164,534845713351953324059349041264),(166,1805998431794724936),(167,963883580559392880),(168,136904701567183),(173,8043708259925788049435),(174,3383607),(182,1121514519010951282),(187,8080637785666051260531),(193,284755831075917288663582760974),(196,66796730562364126011801622),(199,963870386419859479),(200,1040453024387555530),(201,19647258430245742634549270),(202,1824012830304206920),(203,120410415980656),(204,2398324453952106733582),(206,15436824666),(207,12953255960),(209,105563586494497),(210,119311440936984),(217,8560329681782390980722),(218,15089702383366206349318),(226,986406529787093127),(229,74961924148731595262673034),(231,98416089710726),(232,124804368777350),(237,23757373539),(239,11585573202866460909618),(240,10847144907794660253702),(247,8523413684433464967302),(248,69823804794779357802520714),(258,136901546942578),(273,2332719768173730046861926101008415),(274,710640149700285549333606301718),(290,117269494144196338226946082),(293,8523382164184144134258),(294,65289705903524282327285908),(305,136904701190297),(317,837769598330101906),(331,120410416037903),(334,136901412896882),(343,1687726),(344,299616249518986732075724759071),(346,1121523315976560841),(347,120410483581070),(360,120410416013459),(362,1121523315305160857),(363,105563720384545),(373,75264192533143952200892568),(412,127008022642802),(414,26296202859679909463449626),(415,127008022519922),(416,1884207),(445,120411087560905),(447,61356343022191452939870230),(450,29318849468124207614500886),(469,16712114376),(471,86871888494625),(485,5030488239032153616101227825987615),(503,117112149532786),(512,14564114486),(516,15436529718),(523,13825949754),(550,13825671192),(557,9187460451637516640371),(560,75263491412736369298186390),(568,26599578134303431016497166),(586,121510733349021),(597,15504007282),(598,15436898419),(601,846816880043695580120248672326),(633,15503925362),(642,5050894460773731803735194545209366),(647,1687599),(649,8523364149783822516369),(655,14698619087),(658,16712114290),(669,240186664156269352916145717279),(679,1687745),(680,15235137650),(686,136903493386397),(688,3449143),(689,3514655),(691,8043618185727237677083),(702,38386042735230309766337391595998986354),(703,3383583),(706,1121530462063755417),(707,3547423),(708,14499591230488700059682),(712,3187043),(713,136903963377778),(717,100067639099446),(718,8117382631936224346265),(726,3547447),(728,3416379),(738,134155184021661),(740,113643491624268673533354039),(749,105563720646689),(750,80273610948720),(754,3449175),(755,3514711),(762,1581169),(763,13825916982),(764,3579060201952221806617),(768,3514721),(772,12080971888),(777,75264635322574959376261330),(778,3416435),(782,120906233092572646319226962),(785,27808651527870649867649038),(788,3383667),(794,1540347076943732806),(795,8080493645739030790198),(804,111829881506892948957519927),(809,120410416423054),(821,8043645190834743615543),(829,7896134288641394221145),(834,12618550336945597931607),(839,19647221500728248306376718),(848,14362001441),(854,2398324455051618361358),(856,10551929453568162258958),(861,102266662355002),(862,284755831075917288663650066470),(870,119858848399450),(872,80273610948704),(877,12214255649),(879,106108710928407),(880,1581110),(882,11806461178467179749408),(885,819738702582046743),(886,981904030141407378),(887,12214255663),(888,120410953392282),(889,1884334),(891,136904768544952),(908,12953305118),(914,113809051148334),(916,104576326557677776622018591),(918,12885426223),(924,105563720712225),(938,117657945636953),(941,86871620321313),(951,786479),(956,136903291977842),(968,105562780344367),(969,1884366),(970,126453434687504),(983,3449209),(990,8486484160886587252763),(991,2892063),(992,2398324453952576544793),(995,1017933926202032302),(996,284753715345052498618726211606),(998,1121520566325100658),(1000,977397681265098894),(1003,36574175444400187866800160),(1004,86441553801713007995387935),(1009,86441775180659589822799886),(1010,69823436008529866393845783),(1011,11437526296992653131814),(1012,118211527385238),(1014,837771247731761298),(1020,7084261373319203307553),(1023,15436333086),(1027,2629943),(1029,26297162157928486757777430),(1033,3383639),(1037,1117010367546597430),(1042,13825720350),(1043,113262583488576),(1051,8486484121853924925523),(1054,240186967199484584104573526038),(1059,977394931881607310),(1061,14295900304),(1065,12482723887),(1078,120410416398478),(1079,15167774859),(1081,1032508487927246966222481711130),(1084,14832853192),(1085,120410617757896),(1089,11585073225236054728730),(1092,120410617798810),(1093,1040455769877454919),(1094,14631419994),(1096,963853890657984601),(1097,7896044216647773003834),(1098,1040445326866129038),(1103,27808651527885493341773846),(1106,14832787656),(1108,136904634466517),(1111,120410483581126),(1112,136905573990569),(1115,15436562490),(1119,127007620407462),(1121,16926990841650492131688462),(1135,16926990841650492131721238),(1138,120410818887794),(1147,120410483581063),(1151,26296202859679909463449614),(1152,116562125734030),(1154,986399382491603098),(1156,11437373169657520209951),(1158,98967322083358),(1159,10551929453568162258970),(1161,542278793642921171429886263318),(1162,846849518089030855946956030024),(1163,1884256),(1164,1121523315976364201),(1165,1121520564311597170),(1166,105565197238336),(1167,12618009843415447429145),(1173,1040445326933483655),(1179,136353804058713),(1181,14832697501),(1184,8523377665534265466995),(1188,1121523315976626377),(1190,12952797238),(1194,8338910223695174844530),(1195,66196326413712660802625651),(1196,14905428604010761609222),(1197,1121523315976298665),(1202,10603585566),(1205,1687648),(1208,1121523315238314134),(1209,12987016787981636984849),(1211,136903762043080),(1212,16711885015),(1216,16711884953),(1217,127004197142558),(1219,995415926386376732),(1221,16644882552),(1227,15235186856),(1232,1544798451580813362),(1233,1035945575932108939),(1234,11437499272096421175318),(1241,12080971872),(1246,1581102),(1254,120960977592467),(1257,1117012560395837527),(1258,55616380669045303061651592),(1259,48362825755862776908226697),(1261,120410617389210),(1264,1499182),(1266,1302574),(1268,864795044787724444),(1273,105563720744993),(1276,124258371403944),(1278,15436611648),(1280,10551803340134145040398),(1281,1884319),(1290,16711590041),(1294,26297162157915291007500302),(1296,284752505349182113926925770781),(1297,1400667868462891030),(1300,136903963377845),(1302,284753715308032908034016804895),(1305,1531950),(1306,27506087995559712257204238),(1313,981886980864598043),(1315,284752808613717738307371589654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12c3eb83270811 0x245c01385fb1026 0x1e4c3798037017e 0xe4006800f1316) (w 0x5f40968912801b 0x36006804e802b 0x340d0800f122d 0xcda006c00f13fa)) (q (w 0x164a015c2bf04a6 0xf5c282403992f2 0x133421c80e103ba 0x12e26b835712e2) (w 0x10842a5816b13d1 0x14bc07786f107ca 0x2524027c8790696 0xf5c4bc861280c3))) (q (q (w 0x129c283850b0a3a 0x1864bc806080e7 0xab40fb81c300fd 0x1d613389a5026a) (w 0x44200ac7bf0029 0xc74125407792ee 0xda41eb891480f7 0x19f448288890baa)) (q (w 0x2804078812d036a 0x161c409818102fe 0xe4c01386050bf6 0x1ad405f83a7096a) (w 0x1fe18d881b0e22 0x18dc0ac80cb10f5 0x21b403e865306be 0xc6c03f806f0726)))) (q (q (q (w 0x256203fc05b02f6 0xdac00f83a1032a 0x10b425284a107b6 0x2222040c471020e) (w 0xbdc285812d07ae 0x743e38233094e 0x158405a831d010f 0x16042c185b10c2a)) (q (w 0x1fc13380bf0d62 0x4b40c4805c8113 0xadc03e835f0786 0x224037839310da) (w 0x1f605f807f01e6 0x220c34483090b11 0x78409681450b2e 0x10b41eb801f090a))) (q (q (w 0x16042d880f308e2 0x2d40fb81c30bca 0x23fc35885830ac2 0x121200fc77304ce) (w 0x141c1eb84a703be 0x7a03fc3930a12 0x16c3bd86d10a72 0x1fc13388ff0516)) (q (w 0x2d4043822b1256 0x160c2d886150ac2 0x99c25a86b10b02 0xd7c034401f8726) (w 0x7c037886d0ca6 0x2fc03e894d0726 0x112400a401f80f6 0x3cc38e8393004e))))) (q (q (q (q (w 0x2fc00f87270df6 0x20200ac09f0636 0x17942fd80b503ee 0x160c2bf87af0ac2) (w 0x99c07986b11186 0x16ac3008972803f 0x4d409b80750002 0x6451182ac8003)) (q (w 0x542a74017802e 0x13c436f87c8802b 0xc6c40d870d0e0a 0x1db4091878a80d3) (w 0x894000890e80eb 0x37c03780170d96 0x99c07983a7003e 0x274c224806a802f))) (q (q (w 0x1a403a84f1002e 0x5e1d3831b017e 0x290c3c580bb0349 0x44420085f50222) (w 0x5425a831b002e 0x5c2fa8722802f 0x21bc0a481f0802f 0xaec01086ed0ce2)) (q (w 0x49c08b8013044a 0x1043bf8937121e 0x290c3b683cb0f16 0x5ec00e855109e2) (w 0x1b8418e80bf01e6 0x4e00b80150636 0x5c00984ab0099 0x13c43bb831d055e)))) (q (q (q (w 0xd2a009c31d003a 0x214014884b117e 0x65c0e8895711ee 0x16c00e84f10f8e) (w 0x9200ac54f063a 0x5e07987d907be 0x1c8c00b8151017d 0x13c43868a430eda)) (q (w 0xc6c00a831d003a 0x1f1a00ac54f0026 0xa7200bc31d0aa2 0xc7400980150636) (w 0x27404289568027 0x13c40cb87770bba 0x5600e801300b6 0x24dc05188730bc5))) (q (q (w 0x290c3b682b1090e 0x5427887230f16 0x1a8418d86db01e6 0x7e00e8013000a) (w 0xa423087d10251 0x133c0f7802d0046 0x287411b880a8047 0x16b405a402981e6)) (q (w 0x19240c1861b046e 0xa41a68023094e 0xf7c0cd819f05ce 0x290c3b68777075e) (w 0x5ec2788723014a 0x1b6c00286a1031a 0x7c00e831b0026 0x3041264015802a)))))) (q (q (q (q (q (w 0xbc44488af0eb6 0x12540a2835306f6 0x7e1688393031a 0x26f4287831d0029) (w 0x31a00bc017002b 0x9ec08b87ed052a 0x290c02084f312aa 0x13c40cd809d0ce2)) (q (w 0xc6c00e8551011a 0x4c002818d02f6 0x153c00b831d002a 0x714249805c8027) (w 0x243c03780bf1202 0xbdc2da856302fe 0x12b413384eb0432 0x4c01a40158726))) (q (q (w 0x5da009c31f0e32 0x2600481530732 0x25200bc45b00ed 0x8ac19640238456) (w 0xb611e801c8053 0x1f1a01ac23f0039 0x8ac4ab404d8456 0x1ae4ad801c80d3)) (q (w 0x6ca03ac22b0af9 0x2c00e40778456 0xf601e801c8017 0x7203dc22b0495) (w 0x5400e405580aa 0x76495801c802b 0x152a03ec0050d41 0x12aa03fc4d70756)))) (q (q (q (w 0x1ffa040c4a70c92 0x27f2042c013001a 0x280c04240878026 0xd344098634810b) (w 0x194c43685fb10f6 0x23c2248393004e 0x4b414b80fa804f 0x226009890f0d62)) (q (w 0xe4c329802d09d5 0x25e4454834b08b6 0xa5c3de402d895a 0x23619e88ff025a) (w 0x461c980110029 0x1dac41b802502f9 0x3cc34580110f7a 0xa8c042802d0036))) (q (q (w 0x4405c811e802b 0xe1400a84ed0d1a 0x6c45b826701e6 0xa8c0428793005a) (w 0x193c3ca80588023 0x1614337401589da 0x5401d82bb0582 0x843f4401589da)) (q (w 0x144049800707aa 0x4ec00a804100aa 0xe40b6819d090e 0x14943c988b7006e) (w 0x1e04289170022 0x239402e87251201 0x11200ac393092e 0x227c0c984870602))))) (q (q (q (q (w 0xf5c00a819d0f7a 0x23434582610ef2 0x1e4c45b80850136 0x814337401581e6) (w 0x21400a82bb0582 0x147c5218192802b 0x8602285930602 0x8424b8a4301c5)) (q (w 0x3cc45b809b0d1a 0x2143c982a30036 0xb0410286708043 0x5427680210576) (w 0x1ffc00880070036 0x21c04282a3122e 0x1e4f28013016e 0x4600980890d35))) (q (q (w 0x1a00ac0130051 0xb0405440078682 0xccc40389088043 0x6c4f28010804b) (w 0xe4c00e805d0322 0x36a008c2a3000e 0x279435786a50892 0x36c352402d8036)) (q (w 0xde088844313ca 0xa8c003800f0059 0x3c15180370026 0x2092016c013000e) (w 0x27940098007001e 0x7c4e6402d805a 0x275c06780ae803f 0x24ec090812d0b3a)))) (q (q (q (w 0x1a8c1ef88950016 0x209401980ad003e 0x1ce44f986a50892 0xb403e818d0bb6) (w 0x4c003800f0d5e 0x7e429800b93ca 0xb6009872d0015 0x211c1e1808b0395)) (q (w 0x4441ad8601094a 0xcdc28785c100f2 0x1ddc03380130f22 0x143c07085128067) (w 0xcc001868d0186 0x4c003800f12ca 0xb400f84f10586 0x77444540038016))) (q (q (w 0x1f9c21480810b92 0x57440986290f5e 0x1af2019c5bb0b7e 0x9142c881db045e) (w 0xcc37283370606 0xb0c13384b507be 0x1774013850e8067 0x24dc019876d0012)) (q (w 0x19c3bb80030036 0xa8c27886d70efe 0x1c007800b12ca 0xe016801f0026) (w 0x2c00184f10f15 0x2594053876e8007 0x4c003800f0016 0x23c03440038006))))))) (q (q (q (q (q (q (w 0x3c4f289828017 0x7e00180070026 0xcfc19c80c900e9 0x138403b40278956) (w 0xfe413d834903b2 0x19c026811712aa 0x9c25584f10a1e 0x7c009800f1306)) (q (w 0xe15180070006 0x288434084970b89 0x1c15180610036 0xc29880130e26) (w 0x3940878662801f 0x3ec19e88df0036 0x99c00182a3001e 0x198a007c0130e26))) (q (q (w 0x260428f801b00c6 0x110c277872b02a2 0x247400782bb00ae 0xc151801300d6) (w 0x44413400f800e 0x46009861b0b0e 0xcf4340812d13b5 0x1cc1eb801b1442)) (q (w 0xc15180110a16 0x4c3898267000e 0x444413401f894e 0x6c072866308be) (w 0x7c07d833d11be 0x99c00180070546 0x209a00fc0130e26 0x141c28e854b0a3e)))) (q (q (q (w 0x1c4c13380030022 0x1caa008c4a70026 0x9e39b84ef02a2 0xf7c04080e90445) (w 0x4439780270036 0x3c253801f0576 0x1c4c34d873704ce 0x4c00180070052)) (q (w 0xe4c032400f8546 0x10c175401180da 0x64000401f9452 0x99c52380210d5a) (w 0x105c0a786c30cce 0x6221851f107a 0x3cc0088a15003e 0xa4035800f096a))) (q (q (w 0xc00380610036 0x7a00cc2a30026 0x243450a88250a3e 0x1c014806b0032) (w 0x6615180130006 0x4ec13380210899 0x1b44468417021e 0x9e003800302a2)) (q (w 0xb635d8a2d0d99 0x1982019ca150005 0x6c009889300c6 0x1b2c01580d0806f) (w 0x4ec30a85bb0ed2 0xcf42d3815d060a 0xdc13389a5004a 0x47c01682850066))))) (q (q (q (q (w 0xa8c013801b01e6 0xc0358537096a 0x112c02f402b800e 0x285400d8659031e) (w 0x2434351882502a2 0x3c00c802b0d32 0xc003802900d6 0x199a00cc2a30026)) (q (w 0x2854221851f107a 0xc079801100ae 0x243450a86588057 0x18400d802b005b) (w 0xc003802900d6 0xdfa01cc2a30026 0x1aec366806507be 0x19ac06f80368083))) (q (q (w 0x10402b80330886 0x4c013801b01e6 0x1c001806b0546 0xb0401c802d0576) (w 0xa403580190576 0xa8c0098003000e 0x12c0274019801e 0x1c001801312f2)) (q (w 0x28540084027894e 0x12d4000402d8006 0xa8c00d80f3000e 0x400f80108003) (w 0x3c00c8027005a 0x4c00180070052 0x19ec52340118546 0xd2c1a98417029e)))) (q (q (q (w 0xba400088b10a5e 0x1364024834d0dee 0x9c00d80f30022 0x1c014800f0032) (w 0x615180130006 0xac26c86f70091 0xa400082bb0582 0x3c0098003000e)) (q (w 0x6401382a30036 0xec017863a8003 0x7402e848710f2 0x4635588250726) (w 0x28544c082d5132d 0x441608659003f 0xc00380290002 0x6400782a30026))) (q (q (w 0x28a445286128003 0x4629889791282 0xb52015c0070006 0x99c010844d08be) (w 0xd6c44684170276 0x265c00180070092 0x138c480402b8056 0x4c40ad806f0aba)) (q (w 0x9419e88ff0602 0x285401b402d8006 0x47c277802c8073 0x24ec2e2402d81e6) (w 0x110c26b80df0d0e 0xb415d80570a92 0x14c401c8267070a 0x4015801b01e6)))))) (q (q (q (q (q (w 0x1c014800f0032 0xb615180130006 0xe64c0807f0a99 0x1c0018263006d) (w 0x185406840378546 0x1da436583050606 0x269405080250b4e 0x14dc25a803704ce)) (q (w 0xa8c015801b01e6 0xc024834d03e6 0x99c4d04025800e 0x147422180370966) (w 0x9415d85490a9a 0x265c26c8049069a 0xa4015801b005a 0xa8c0098003000e))) (q (q (w 0x400c84a7001e 0x1241ad8824801f 0xb52008c011132e 0x265c012c0490d0a) (w 0x179c48f8659142a 0x6c04083df0c32 0x3c34c86a30022 0x1c01480190002)) (q (w 0x615180130006 0xd4c32980350999 0x7402e887909ae 0xa4277874d0726) (w 0x4c1518003000e 0x26ca007c0010eee 0x1c001806b0066 0x1cc404180210cda)))) (q (q (q (w 0x4638e82670026 0x1c22f811112d5 0x20c010866d0006 0x1c7413380130e62) (w 0xf7c27782228033 0x4425380190036 0x1ddc133800f0ece 0xa4000871d0d4a)) (q (w 0x1cb2000c2a30026 0x9c030400f8026 0x4600380030026 0x143c033800b0bb9) (w 0x44004c00909e2 0x143a005c00113ca 0x1bda008c9e502a2 0x136426484c7040e))) (q (q (w 0x1bac160805e8033 0x1db450a86711122 0x6427887230c12 0x6c00780070006) (w 0x44f280110546 0x3e0058003000e 0x1c4f280170a1d 0x7c33840118006)) (q (w 0x192430c85e7123e 0x13c4391876d07be 0x2794008801b094e 0x2c0078003000e) (w 0x27943b782a30002 0x29c01440018002 0x24740d0890c8017 0x27940358739142a))))) (q (q (q (q (w 0x4c151800a801f 0xc009800f000e 0x1ce2007c001000e 0x4c4f28011803e) (w 0x5e00080070006 0x28540d181190b89 0x2c00b401f8a62 0x1c1518013001e)) (q (w 0x7c4d9400b8002 0x400380030032 0x2792007c00b0026 0x1c00180110012) (w 0x3c0098001000a 0x279411186a48013 0x1d9c1ef84f109de 0x99c00784a70012))) (q (q (w 0x1f4005871d0eee 0xfbc3e640018002 0x3ac00140098696 0x600082a3000e) (w 0x3400089e10d2d 0x1022001c9e50026 0x21e2003c9e10002 0x2e1c9805d0ca6)) (q (w 0x18fc12a868f130d 0x174005806f015a 0x2e3868393003a 0xb84514803d0161) (w 0x152c458859b001f 0x1a5c44a834b0a5e 0x24ec514859a8023 0x166a00bc06b056a)))) (q (q (q (w 0x17c43f285e5004a 0x1a5c37d872900a6 0x44400d870507be 0x197a00cc0010802) (w 0x17e42a6859b05d2 0xe3c1e0834d0982 0x4402380170032 0x1c1c2b3801b07be)) (q (w 0x2c08883a70e0a 0x4c37e86fb0d2e 0x400180070802 0x3e00780568023) (w 0x18540a684a70c39 0x111c222839f002e 0x188c51a80470b02 0x1bc05687e3022a))) (q (q (w 0x1c2429b800f0022 0x6c1ef85670e0e 0x100408883a70e0a 0x1bf437d86970016) (w 0x400380030026 0x1c07589e513c2 0x1b6a001c9e10006 0xe000800313c2)) (q (w 0x13c400140078682 0x4c00686ab0017 0x4005870c801b 0x36006800f8652) (w 0x1c8a008c0150005 0xbc01140158016 0xe4c02e88790ca6 0xb6c01c401780b6)))))))) (q (q (q (q (w 0x19c407387c88033 0x1aac3b680190eaa 0x54405f80150016 0x440188003002e) (w 0x2552005c007001a 0x27e41cb8151039e 0x246415a891b0012 0x1c00584ab00f6)) (q (w 0x3400880310006 0x118401f834a8007 0x268c3fc80f713aa 0x27cc002818d0062) (w 0x1639c82db0bb6 0x1439c80190019 0x4c001800d0022 0x27842fb4003801e))) (q (q (w 0xc28780030002 0x2001c3190003 0x28cc00040058642 0x61928000800f) (w 0xaaa004c341000d 0x3941608199045e 0x364b280068017 0x1822007c50f000d)) (q (w 0x464c08a1505aa 0x4e001872d000d 0x13c400580110ce1 0x1c35885830ac2) (w 0x14ec3bb400b8036 0x1f0433880390576 0x2c27882370462 0x1c0a8801b0026)))) (q (w 0x26007800d0012 0x240078071000d 0x1a004c013001a 0x1600280090dde) (w 0x1400384f105ad 0x10006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h95 h97 h112 h117 h118 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u114 := (R u118 (R u98 (R u82 Z2586 82) 98) 118)
  have u53 := (R u117 Z2700 117)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u126 (R u118 (R u117 Z2781 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2787 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2788 117) 118) 126)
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
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z986 18),Z2117,Z3762⟩,⟨Z330,Z1286,(R (R Z2325 u111 111) u125 125),Z3946⟩,⟨Z547,Z1500,Z2912,Z4038⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1836 98),Z3462,Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R Z1070 u86 86),Z2166,Z3849⟩,⟨Z383,Z1337,(R (R Z2458 u47 47) u64 64),Z3970⟩,⟨Z612,(R u127 (R u95 Z1592 95) 127),(R Z2990 u62 62),Z4059⟩,⟨Z787,(R u34 Z1916 34),Z3553,Z787⟩⟩,⟨⟨(R Z190 u66 66),(R Z1178 u119 119),(R (R Z2222 u111 111) u123 123),Z3902⟩,⟨(R u65 Z441 65),Z1400,Z2623,Z3991⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R (R Z3096 u59 59) u64 64),Z4083⟩,⟨Z820,(R (R Z2010 u111 111) u119 119),Z3618,Z820⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2265,Z3924⟩,⟨Z512,Z1436,(R (R Z2699 u114 114) u120 120),Z4017⟩,⟨Z670,Z1792,Z3333,(R Z4120 u120 120)⟩,⟨Z940,Z2086,Z3716,Z940⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z999 82),(R u34 Z2132 34),Z3773⟩,⟨Z336,(R u18 Z1302 18),Z2330,(R Z3952 u112 112)⟩,⟨Z558,Z1508,(R (R Z2935 u59 59) u61 61),Z4042⟩,⟨(R u95 Z767 95),(R u98 Z1840 98),Z3488,(R Z4162 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3861⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),(R Z2511 u53 53),Z3975⟩,⟨Z616,(R u127 (R u95 Z1598 95) 127),Z2995,Z4065⟩,⟨Z792,(R u55 Z1961 55),Z3575,Z792⟩⟩,⟨⟨(R u1 Z205 1),Z1190,Z2229,Z3907⟩,⟨(R u65 Z449 65),Z1407,(R (R Z2642 u119 119) u123 123),Z3996⟩,⟨Z653,(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),Z4103⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3633,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z275,Z1251,(R Z2272 u112 112),Z3929⟩,⟨Z522,Z1440,(R u117 Z2745 117),Z4022⟩,⟨Z695,Z1799,Z3352,Z4125⟩,⟨Z953,Z2094,Z3724,Z953⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1009 82),(R u98 Z2148 98),Z3823⟩,⟨Z345,(R u82 Z1316 82),(R Z2355 u62 62),Z3959⟩,⟨Z562,Z1538,Z2948,Z4048⟩,⟨Z779,(R Z1875 u53 53),Z3495,Z779⟩⟩,⟨⟨(R u65 Z130 65),(R u55 Z1139 55),Z2198,Z3868⟩,⟨Z405,Z1369,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨Z622,(R Z1627 u31 31),(R u126 Z3004 126),(R Z4070 u112 112)⟩,⟨Z796,(R u55 Z1974 55),Z3591,Z796⟩⟩,⟨⟨(R u1 Z213 1),Z1199,Z2240,(R Z3914 u120 120)⟩,⟨(R Z483 u2 2),Z1423,Z2647,(R Z4000 u112 112)⟩,⟨Z658,Z1777,(R u126 (R u118 Z3221 118) 126),Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),Z2044,Z3642,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z302,Z1267,(R (R Z2297 u47 47) u61 61),(R Z3936 u120 120)⟩,⟨Z530,(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z4026⟩,⟨Z719,(R u34 Z1810 34),Z3412,Z4131⟩,⟨Z966,Z2102,Z3737,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1023,(R u98 Z2157 98),Z3840⟩,⟨Z363,(R u82 Z1325 82),(R u126 Z2374 126),Z3965⟩,⟨Z584,(R u127 (R u95 Z1583 95) 127),(R (R Z2961 u123 123) u125 125),Z4054⟩,⟨Z783,(R u117 Z1898 117),Z3505,Z783⟩⟩,⟨⟨Z172,(R u95 Z1160 95),(R (R Z2217 u111 111) u123 123),Z3896⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),(R u55 Z2601 55),Z3985⟩,⟨Z633,(R u95 Z1634 95),Z3087,Z4076⟩,⟨Z808,Z1997,Z3613,Z808⟩⟩,⟨⟨(R u65 Z227 65),Z1216,Z2253,Z3919⟩,⟨Z492,Z1429,Z2682,(R Z4010 u120 120)⟩,⟨Z665,Z1781,Z3321,Z4114⟩,⟨(R u82 Z907 82),Z2065,Z3666,(R u82 Z907 82)⟩⟩,⟨⟨Z314,Z1280,Z2307,Z3942⟩,⟨Z542,(R u95 Z1474 95),(R u55 (R Z2829 u53 53) 55),Z4032⟩,⟨Z723,(R u98 Z1826 98),Z3439,(R Z4138 u112 112)⟩,⟨(R u18 Z974 18),(R Z2112 u97 97),Z3756,(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z995,(R u34 Z2119 34),Z3763⟩,⟨Z331,Z1287,(R (R Z2326 u111 111) u125 125),Z3949⟩,⟨Z551,Z1501,Z2922,Z4039⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1837 98),Z3463,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1081 18),Z2170,Z3854⟩,⟨Z388,Z1341,(R (R Z2459 u47 47) u64 64),Z3971⟩,⟨Z613,(R u127 (R u95 Z1594 95) 127),(R Z2991 u62 62),(R Z4061 u120 120)⟩,⟨Z789,(R u34 Z1918 34),Z3560,Z789⟩⟩,⟨⟨(R Z191 u66 66),Z1182,Z2223,Z3903⟩,⟨(R u65 Z443 65),Z1401,Z2624,Z3993⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z3111,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3619,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2269,Z3925⟩,⟨Z513,Z1437,(R u118 (R u117 Z2732 117) 118),Z4018⟩,⟨Z671,(R Z1794 u97 97),Z3337,Z4121⟩,⟨Z950,Z2088,Z3718,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1000 82),(R u34 Z2135 34),Z3774⟩,⟨Z341,(R u18 Z1303 18),Z2331,Z3955⟩,⟨Z559,Z1514,(R (R Z2938 u59 59) u61 61),Z4044⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),Z3489,(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1129,(R (R Z2193 u47 47) u59 59),Z3863⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),(R u117 Z2525 117),(R Z3977 u120 120)⟩,⟨Z617,(R u127 (R u95 Z1599 95) 127),(R u126 Z2997 126),Z4067⟩,⟨Z793,(R u55 Z1964 55),Z3578,Z793⟩⟩,⟨⟨(R u1 Z206 1),Z1191,Z2230,Z3908⟩,⟨(R u65 Z450 65),Z1412,(R Z2643 u119 119),Z3997⟩,⟨Z654,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z3120 u123 123) u128 128),Z4104⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3637,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z1259,(R Z2274 u112 112),Z3930⟩,⟨Z524,Z1441,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4023⟩,⟨Z703,(R u34 Z1800 34),Z3359,Z4127⟩,⟨Z962,Z2096,Z3730,Z962⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1010 82),(R u98 Z2151 98),Z3833⟩,⟨Z346,(R u82 Z1319 82),(R u126 Z2361 126),Z3962⟩,⟨Z563,(R u126 Z1542 126),Z2958,Z4050⟩,⟨Z780,(R u117 Z1892 117),Z3496,Z780⟩⟩,⟨⟨Z139,(R u55 Z1142 55),Z2200,Z3875⟩,⟨Z406,Z1370,(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨Z628,(R (R Z1629 u31 31) u64 64),(R u126 Z3010 126),Z4071⟩,⟨Z797,(R u55 Z1977 55),Z3593,Z797⟩⟩,⟨⟨(R u65 Z221 65),Z1200,Z2242,Z3915⟩,⟨(R Z484 u2 2),Z1424,Z2664,Z4005⟩,⟨Z659,Z1778,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R Z4110 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2058 u102 102) u112 112) u120 120),Z3644,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z305,Z1268,(R (R Z2299 u47 47) u61 61),Z3937⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2823 55) 63),Z4028⟩,⟨Z720,(R u34 Z1811 34),Z3417,(R Z4133 u112 112)⟩,⟨Z970,Z2103,Z3739,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1046 u53 53),(R u98 Z2158 98),Z3841⟩,⟨Z372,(R u82 Z1328 82),(R (R Z2377 u102 102) u112 112),Z3966⟩,⟨Z588,(R u127 (R u95 Z1586 95) 127),(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨Z784,(R (R Z1900 u97 97) u102 102),Z3509,Z784⟩⟩,⟨⟨Z175,(R u95 Z1166 95),(R Z2218 u111 111),Z3897⟩,⟨(R u1 Z423 1),Z1394,(R u55 Z2606 55),Z3986⟩,⟨Z634,(R Z1658 u128 128),(R (R Z3092 u59 59) u64 64),Z4077⟩,⟨Z811,(R (R Z2005 u111 111) u119 119),Z3614,Z811⟩⟩,⟨⟨(R u65 Z231 65),Z1225,Z2257,Z3921⟩,⟨Z497,Z1430,Z2693,Z4012⟩,⟨Z667,Z1789,Z3325,(R Z4115 u112 112)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u114 114),Z2067,Z3670,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u114 114)⟩⟩,⟨⟨Z317,Z1282,Z2309,Z3943⟩,⟨Z543,(R u95 Z1484 95),(R u55 Z2865 55),Z4034⟩,⟨Z724,(R u98 Z1827 98),Z3452,(R Z4139 u112 112)⟩,⟨(R u18 Z981 18),(R Z2114 u97 97),Z3758,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z997 82),(R u34 Z2125 34),Z3764⟩,⟨Z333,Z1288,(R (R Z2328 u111 111) u125 125),Z3950⟩,⟨Z554,Z1502,(R (R Z2933 u59 59) u61 61),Z4040⟩,⟨(R u95 Z762 95),(R u98 Z1838 98),Z3465,Z4155⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1082 18),Z2174,Z3858⟩,⟨Z395,(R Z1362 u31 31),(R (R Z2460 u47 47) u64 64),(R Z3972 u112 112)⟩,⟨Z614,(R u127 (R u95 Z1595 95) 127),(R u126 Z2992 126),Z4062⟩,⟨Z790,(R Z1929 u54 54),Z3572,Z790⟩⟩,⟨⟨(R u1 Z195 1),Z1184,Z2224,Z3904⟩,⟨(R u65 Z446 65),Z1404,Z2636,Z3994⟩,⟨Z651,(R u34 Z1719 34),Z3117,Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),Z2019,Z3620,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z244,Z1247,(R Z2270 u112 112),Z3926⟩,⟨Z518,Z1438,(R u118 (R u117 Z2733 117) 118),Z4019⟩,⟨Z690,(R Z1795 u97 97),Z3339,Z4122⟩,⟨Z951,Z2091,Z3719,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1007 82),(R u34 Z2137 34),Z3799⟩,⟨Z342,(R u18 Z1305 18),Z2333,(R Z3957 u120 120)⟩,⟨Z560,Z1532,Z2946,(R Z4046 u120 120)⟩,⟨Z777,Z1850,Z3491,Z4165⟩⟩,⟨⟨(R u65 Z128 65),(R u55 Z1133 55),(R (R Z2195 u47 47) u59 59),Z3864⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3978⟩,⟨Z618,(R u95 Z1600 95),(R u126 Z2998 126),Z4068⟩,⟨Z794,(R u55 Z1968 55),Z3579,Z794⟩⟩,⟨⟨(R u1 Z207 1),Z1192,Z2233,(R Z3909 u112 112)⟩,⟨(R u65 Z452 65),Z1413,(R (R Z2645 u119 119) u123 123),Z3998⟩,⟨Z656,Z1746,(R (R Z3122 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z3639,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z1260,(R Z2275 u112 112),(R Z3931 u112 112)⟩,⟨Z525,Z1442,(R u63 (R u55 Z2811 55) 63),Z4024⟩,⟨Z705,(R u34 Z1802 34),Z3385,(R Z4129 u120 120)⟩,⟨Z963,Z2097,Z3733,Z963⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1011 82),(R u98 Z2152 98),Z3835⟩,⟨Z347,(R u82 Z1322 82),Z2362,Z3963⟩,⟨Z564,(R u126 Z1545 126),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨Z781,Z1893,Z3498,Z781⟩⟩,⟨⟨(R Z164 u2 2),(R u55 Z1145 55),Z2205,Z3881⟩,⟨(R u1 Z411 1),(R u95 Z1372 95),Z2594,Z3983⟩,⟨Z630,(R (R Z1630 u31 31) u64 64),(R Z3015 u114 114),Z4073⟩,⟨Z804,Z1985,Z3595,Z804⟩⟩,⟨⟨(R u65 Z225 65),Z1202,Z2247,Z3916⟩,⟨Z486,Z1427,Z2670,Z4006⟩,⟨Z663,Z1779,Z3317,Z4111⟩,⟨(R u82 Z901 82),(R (R (R Z2063 u102 102) u112 112) u120 120),Z3651,(R u82 Z901 82)⟩⟩,⟨⟨Z308,Z1271,(R (R Z2300 u47 47) u61 61),Z3938⟩,⟨Z539,(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),(R Z4030 u120 120)⟩,⟨Z721,(R u34 Z1812 34),Z3432,(R Z4135 u112 112)⟩,⟨(R u18 Z971 18),Z2106,Z3741,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u117 Z1065 117),(R u98 Z2160 98),Z3847⟩,⟨Z378,(R u82 Z1329 82),Z2448,Z3967⟩,⟨Z590,(R u127 (R u95 Z1588 95) 127),Z2965,(R Z4056 u112 112)⟩,⟨Z785,(R u34 Z1906 34),Z3524,Z785⟩⟩,⟨⟨Z184,(R u95 Z1169 95),(R (R Z2219 u111 111) u123 123),Z3900⟩,⟨(R u1 Z426 1),Z1395,(R u55 Z2607 55),Z3987⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),(R (R Z3093 u59 59) u64 64),Z4079⟩,⟨Z814,(R (R Z2008 u111 111) u119 119),Z3615,Z814⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1230 u86 86) u120 120),Z2258,Z3922⟩,⟨Z498,Z1432,(R (R Z2695 u114 114) u120 120),Z4013⟩,⟨Z668,Z1790,Z3327,Z4116⟩,⟨Z917,Z2070,Z3671,Z917⟩⟩,⟨⟨Z323,Z1283,Z2320,Z3944⟩,⟨Z545,(R u95 Z1487 95),(R u55 Z2866 55),Z4035⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3456,Z4141⟩,⟨(R u18 Z982 18),(R Z2115 u97 97),Z3759,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z998 82),(R u34 Z2131 34),Z3765⟩,⟨Z335,(R u18 Z1297 18),Z2329,Z3951⟩,⟨Z556,Z1503,(R (R Z2934 u59 59) u61 61),(R Z4041 u112 112)⟩,⟨(R u95 Z764 95),(R u98 Z1839 98),Z3467,Z4156⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1087 18),Z2185,Z3860⟩,⟨Z399,(R (R Z1363 u31 31) u59 59),Z2488,Z3973⟩,⟨Z615,(R u127 (R u95 Z1597 95) 127),Z2994,Z4063⟩,⟨Z791,Z1958,Z3574,Z791⟩⟩,⟨⟨(R u1 Z200 1),Z1187,Z2228,Z3906⟩,⟨(R u65 Z447 65),Z1406,(R (R Z2641 u119 119) u123 123),Z3995⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R (R Z3118 u123 123) u128 128),(R Z4095 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,Z3632,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z262,Z1248,(R Z2271 u112 112),Z3928⟩,⟨Z519,Z1439,(R u118 (R u117 Z2736 117) 118),Z4020⟩,⟨Z694,(R Z1796 u97 97),Z3341,(R Z4124 u112 112)⟩,⟨Z952,Z2093,Z3722,Z952⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1008 82),(R u98 Z2145 98),Z3821⟩,⟨Z344,(R u18 Z1306 18),Z2344,Z3958⟩,⟨Z561,(R u126 Z1536 126),Z2947,Z4047⟩,⟨Z778,Z1852,Z3493,Z778⟩⟩,⟨⟨(R u65 Z129 65),(R u55 Z1136 55),(R (R Z2196 u47 47) u59 59),Z3866⟩,⟨Z404,(R u95 Z1368 95),(R u34 (R u18 Z2551 18) 34),Z3979⟩,⟨Z621,Z1606,(R u126 Z3003 126),Z4069⟩,⟨Z795,(R u55 Z1970 55),Z3589,Z795⟩⟩,⟨⟨(R u1 Z212 1),Z1197,Z2235,Z3912⟩,⟨Z455,Z1414,(R (R Z2646 u119 119) u123 123),(R Z3999 u112 112)⟩,⟨Z657,Z1769,(R u126 (R u118 Z3220 118) 126),Z4106⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z3641,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z300,Z1265,Z2276,Z3934⟩,⟨Z529,Z1447,(R u63 (R u55 Z2814 55) 63),(R Z4025 u112 112)⟩,⟨Z718,(R u34 Z1803 34),Z3399,Z4130⟩,⟨Z964,Z2100,Z3735,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),(R u98 Z2154 98),Z3837⟩,⟨Z352,(R u82 Z1323 82),(R u126 Z2365 126),Z3964⟩,⟨Z565,(R Z1547 u86 86),(R (R Z2960 u123 123) u125 125),Z4053⟩,⟨Z782,(R u117 Z1894 117),Z3500,Z782⟩⟩,⟨⟨(R Z165 u2 2),(R u55 Z1148 55),Z2211,Z3895⟩,⟨(R u1 Z414 1),(R u95 Z1384 95),(R u55 Z2600 55),Z3984⟩,⟨Z632,(R (R Z1631 u31 31) u64 64),Z3071,(R Z4075 u120 120)⟩,⟨Z805,Z1988,Z3596,Z805⟩⟩,⟨⟨(R u65 Z226 65),Z1214,Z2252,Z3918⟩,⟨Z489,Z1428,Z2681,(R Z4009 u120 120)⟩,⟨Z664,Z1780,Z3318,Z4112⟩,⟨(R u82 Z903 82),Z2064,Z3661,(R u82 Z903 82)⟩⟩,⟨⟨Z309,Z1277,(R (R Z2302 u47 47) u61 61),Z3940⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2826 55) 63),Z4031⟩,⟨Z722,(R u34 Z1815 34),Z3437,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u18 Z972 18),Z2109,Z3746,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u117 Z1069 117),(R u98 Z2163 98),Z3848⟩,⟨Z380,(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3969⟩,⟨Z604,(R u127 (R u95 Z1589 95) 127),Z2968,Z4057⟩,⟨Z786,(R u34 Z1910 34),Z3525,Z786⟩⟩,⟨⟨Z185,(R u95 Z1172 95),(R (R Z2221 u111 111) u123 123),Z3901⟩,⟨(R u65 Z440 65),Z1399,(R u55 Z2613 55),Z3988⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),(R (R Z3094 u59 59) u64 64),Z4081⟩,⟨Z815,(R (R Z2009 u111 111) u119 119),Z3616,Z815⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1234 u86 86) u120 120),Z2259,Z3923⟩,⟨(R Z509 u66 66),Z1433,(R (R Z2696 u114 114) u120 120),Z4014⟩,⟨Z669,Z1791,Z3328,Z4118⟩,⟨Z935,Z2076,Z3697,Z935⟩⟩,⟨⟨Z328,Z1285,(R (R Z2323 u111 111) u125 125),Z3945⟩,⟨Z546,(R Z1498 u125 125),(R u55 Z2869 55),Z4036⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1829 98),Z3460,(R Z4145 u120 120)⟩,⟨(R u18 Z983 18),(R Z2116 u97 97),Z3760,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
