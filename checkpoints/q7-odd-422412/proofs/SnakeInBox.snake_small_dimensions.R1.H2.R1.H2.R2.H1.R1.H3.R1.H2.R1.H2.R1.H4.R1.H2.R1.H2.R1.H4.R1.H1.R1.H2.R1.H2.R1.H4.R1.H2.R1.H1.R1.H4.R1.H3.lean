import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1056831) (lf 141838208024582) (lf 141838208024582)) (node (lf 12684992683) (lf 3539313) (lf 12684992683) (lf 12684992683)) (node (lf 58829979639883) (lf 1884262) (lf 58829979639883) (lf 58829979639883)) (lf 1908841)) (node (node (lf 47830433718291) (lf 3522845) (lf 47830433718291) (lf 47830433718291)) (node (lf 102816619602099) (lf 1179664) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (lf 1974385)) (node (node (lf 1279072873654468628) (lf 3408207) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 3825655833) (lf 1277980) (lf 3825655833) (lf 3825655833)) (lf 51133398278171) (lf 68727597867123)) (node (node (lf 10805780625) (lf 3514795) (lf 10805780625) (lf 10805780625)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (lf 6376087639) (lf 13872528070710125068344))) (node (node (node (lf 2885804043) (lf 8658067569) (lf 2885804043) (lf 2885804043)) (node (lf 1360121175480778766) (lf 3506547) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12322848423588720590862) (lf 2031736) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1630362445917470794)) (node (node (lf 47832447049751) (lf 3522863) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058227) (lf 131951059927056) (lf 12685058227) (lf 12685058227)) (node (lf 12617996333166656897046) (lf 138553095848026) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1657395039200673872)) (node (node (lf 10551960982613777399822) (lf 3162451) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974297) (lf 126454307012636) (lf 101717107974297) (lf 101717107974297)) (lf 12765570287405265141786) (lf 2040051)) (node (node (lf 1368103) (lf 3457383) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 119858981978166) (lf 4228309023) (lf 4228309023)) (lf 6376054815) (lf 1121530463204868280))) (node (node (node (lf 43433863667727) (lf 1056881) (lf 43433863667727) (lf 43433863667727)) (node (lf 96768768655502) (lf 3449251) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712209) (lf 126457662455886) (lf 1712209) (lf 1712209)) (lf 1925290)) (node (node (lf 7969714099905612644488) (lf 3375425) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 132506990739632)) (node (node (lf 87971601793174) (lf 3473751) (lf 87971601793174) (lf 87971601793174)) (node (lf 1116994424628641944) (lf 1294366) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 68725718605909) (lf 1990871)) (node (node (lf 3825541159) (lf 3441003) (lf 3825541159) (lf 3825541159)) (node (lf 21475885118) (lf 117660227125306) (lf 21475885118) (lf 21475885118)) (lf 14765719760) (lf 1711438235534524508))) (node (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849681) (lf 3391869) (lf 132503030849681) (lf 132503030849681)) (node (lf 63228026216531) (lf 138552290541646) (lf 63228026216531) (lf 63228026216531)) (lf 139104127639725)) (node (node (lf 50029725442059) (lf 3522881) (lf 50029725442059) (lf 50029725442059)) (node (lf 101717107859607) (lf 119856968712216) (lf 101717107859607) (lf 101717107859607)) (lf 16711885015) (lf 1666395641519816754)) (node (node (lf 10805829789) (lf 3473755) (lf 10805829789) (lf 10805829789)) (node (lf 103366643761306) (lf 133051511095326) (lf 103366643761306) (lf 103366643761306)) (lf 68725718605853) (lf 1761463)) (node (node (lf 1400875) (lf 3408241) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 136351925076026) (lf 47834058006599) (lf 47834058006599)) (lf 63229100089443) (lf 139104597409980)))) (node (node (node (node (lf 1543626759) (lf 778303) (lf 1543626759) (lf 1543626759)) (node (lf 15906218155) (lf 3359091) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 1917034) (lf 1695823) (lf 1695823)) (lf 66528037642343)) (node (node (lf 30238650343447) (lf 3473695) (lf 30238650343447) (lf 30238650343447)) (node (lf 133053122248883) (lf 119856431841296) (lf 133053122248883) (lf 133053122248883)) (node (lf 52232775721043) (lf 126458467762266) (lf 52232775721043) (lf 52232775721043)) (lf 13577380161132188991568)) (node (node (lf 1302559) (lf 3440975) (lf 1302559) (lf 1302559)) (node (lf 8120639543) (lf 113260167282716) (lf 8120639543) (lf 8120639543)) (lf 12765570287955625001034) (lf 13724936103172250435636)) (node (node (lf 160532187676712) (lf 3359079) (lf 160532187676712) (lf 160532187676712)) (node (lf 516151) (lf 1490998) (lf 516151) (lf 516151)) (lf 6376087631) (lf 13872528070709319761976))) (node (node (node (lf 1171471) (lf 1056893) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 3178869) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 2064508) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1630362445917274154)) (node (node (lf 100615985504407) (lf 3162419) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685090997) (lf 85772107743256) (lf 12685090997) (lf 12685090997)) (node (lf 12617996333166656798742) (lf 136354877866086) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 132507057856721)) (node (node (lf 10551960982613777367054) (lf 3359063) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107875993) (lf 128653330300956) (lf 101717107875993) (lf 101717107875993)) (lf 1802459) (lf 2040039)) (node (node (lf 56628540203047) (lf 3506535) (lf 56628540203047) (lf 56628540203047)) (node (lf 21475344440) (lf 136351656640566) (lf 21475344440) (lf 21475344440)) (lf 6375989279) (lf 2072701))) (node (node (node (lf 96217938927759) (lf 3162371) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218677297294) (lf 3473785) (lf 96218677297294) (lf 96218677297294)) (node (lf 62127843434513) (lf 131955220676686) (lf 62127843434513) (lf 62127843434513)) (lf 1941613)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 1245208) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 48934106505241) (lf 132506990543024)) (node (node (lf 87971601793166) (lf 3359067) (lf 87971601793166) (lf 87971601793166)) (node (lf 103916399648923) (lf 117658348077086) (lf 103916399648923) (lf 103916399648923)) (lf 51133398294557) (lf 1990839)) (node (node (lf 7046766631) (lf 3457387) (lf 7046766631) (lf 7046766631)) (node (lf 175930450886712) (lf 119859250413626) (lf 175930450886712) (lf 175930450886712)) (lf 14765719712) (lf 1711438235534458972))) (node (node (node (lf 12080873621) (lf 3482023) (lf 12080873621) (lf 12080873621)) (node (lf 1466419) (lf 3416479) (lf 1466419) (lf 1466419)) (node (lf 12470404365078758055954) (lf 119861129461846) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 139104396091565)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388631) (lf 136349643374616) (lf 12282388631) (lf 12282388631)) (lf 14564384921) (lf 1666395641519685682)) (node (node (lf 10805829785) (lf 3490139) (lf 10805829785) (lf 10805829785)) (node (lf 102816283967642) (lf 136350046027806) (lf 102816283967642) (lf 102816283967642)) (lf 68725718491165) (lf 2039929)) (node (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687948871) (lf 1687630) (lf 56630687948871) (lf 56630687948871)) (lf 1612345848116297798) (lf 139104597278908)))) (node (node (node (node (lf 11275468937) (lf 210015311609918) (lf 11275468937) (lf 11275468937)) (node (lf 12685025453) (lf 3391859) (lf 12685025453) (lf 12685025453)) (node (lf 12322848423588720623686) (lf 1966192) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 13282196226605859799080)) (node (node (lf 47830836387863) (lf 3522847) (lf 47830836387863) (lf 47830836387863)) (node (lf 7852171315) (lf 126453501706256) (lf 7852171315) (lf 7852171315)) (node (lf 52232775721031) (lf 133055537627226) (lf 52232775721031) (lf 52232775721031)) (lf 1657395039200706664)) (node (node (lf 17044242358287) (lf 3457359) (lf 17044242358287) (lf 17044242358287)) (node (lf 66524279136281) (lf 117658213859356) (lf 66524279136281) (lf 66524279136281)) (lf 12765570287955625000986) (lf 139104933028021)) (node (node (lf 1482921) (lf 3408231) (lf 1482921) (lf 1482921)) (node (lf 516143) (lf 113261912113206) (lf 516143) (lf 516143)) (lf 6376087583) (lf 16712114409))) (node (node (node (lf 43432789811215) (lf 8658034801) (lf 43432789811215) (lf 43432789811215)) (node (lf 96768768688294) (lf 3408249) (lf 96768768688294) (lf 96768768688294)) (node (lf 1704143) (lf 117661569302606) (lf 1704143) (lf 1704143)) (lf 1630361895557480490)) (node (node (lf 118208171548823) (lf 3277107) (lf 118208171548823) (lf 118208171548823)) (node (lf 16443187381) (lf 86871619387416) (lf 16443187381) (lf 16443187381)) (lf 12617996332616565440534) (lf 132507057660081)) (node (node (lf 88521357615247) (lf 3408215) (lf 88521357615247) (lf 88521357615247)) (node (lf 136901614297241) (lf 133051376877596) (lf 136901614297241) (lf 136901614297241)) (lf 1794202) (lf 2040023)) (node (node (lf 100617059377319) (lf 3309929) (lf 100617059377319) (lf 100617059377319)) (node (lf 175930450886712) (lf 1523770) (lf 175930450886712) (lf 175930450886712)) (lf 14832836817) (lf 14020102025498824900700))) (node (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030849709) (lf 3187075) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 133054732320846) (lf 16174948559) (lf 16174948559)) (lf 68727060930667)) (node (node (lf 50029859676187) (lf 3440961) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107957927) (lf 113259898847256) (lf 101717107957927) (lf 101717107957927)) (lf 66526426882073) (lf 1990771)) (node (node (lf 87971601760398) (lf 3391835) (lf 87971601760398) (lf 87971601760398)) (node (lf 102816351084699) (lf 126454441230366) (lf 102816351084699) (lf 102816351084699)) (lf 68725718605901) (lf 1892567)) (node (node (lf 7046897705) (lf 3506539) (lf 7046897705) (lf 7046897705)) (node (lf 21475885112) (lf 126456320278586) (lf 21475885112) (lf 21475885112)) (lf 14765654176) (lf 139104664527069))) (node (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 63225878470707) (lf 3359103) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820755) (lf 126458199326806) (lf 6241820755) (lf 6241820755)) (lf 131957302050988)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 828762948696850582) (lf 100066027552796) (lf 828762948696850582) (lf 828762948696850582)) (lf 1794139) (lf 1666395090623021106)) (node (node (lf 10805829777) (lf 3539291) (lf 10805829777) (lf 10805829777)) (node (lf 139100906021037) (lf 138549069316126) (lf 139100906021037) (lf 139100906021037)) (lf 16980353243) (lf 13872528070710125199448)) (node (node (lf 129205167055019) (lf 3457393) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834057990151) (lf 1753174) (lf 47834057990151) (lf 47834057990151)) (lf 1612345848116297766) (lf 139104060407996)))) (node (node (node (node (lf 1812062219) (lf 8658067577) (lf 1812062219) (lf 1812062219)) (node (lf 15906250925) (lf 3424627) (lf 15906250925) (lf 15906250925)) (node (lf 12322848423588720623630) (lf 1982578) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136905372803303)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622771) (lf 128652524994576) (lf 12416622771) (lf 12416622771)) (node (lf 12617996333166656897094) (lf 136354072559706) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 1657395039200706640)) (node (node (lf 10551960982613777399830) (lf 3490127) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8120639513) (lf 119857237147676) (lf 8120639513) (lf 8120639513)) (lf 12765570287955624935450) (lf 136355885498548)) (node (node (lf 12081004712) (lf 3424615) (lf 12081004712) (lf 12081004712)) (node (lf 516127) (lf 117659958689846) (lf 516127) (lf 516127)) (lf 6376054863) (lf 136905641238745))) (node (node (node (lf 43433863553039) (lf 1056889) (lf 43433863553039) (lf 43433863553039)) (node (lf 96768768688270) (lf 3424633) (lf 96768768688270) (lf 96768768688270)) (node (lf 1695886) (lf 119860592590926) (lf 1695886) (lf 1695886)) (lf 1933547)) (node (node (lf 118209782210711) (lf 3359031) (lf 118209782210711) (lf 118209782210711)) (node (lf 16443220149) (lf 100065759117336) (lf 16443220149) (lf 16443220149)) (lf 14497276054) (lf 132506990739664)) (node (node (lf 87421577519247) (lf 3424599) (lf 87421577519247) (lf 87421577519247)) (node (lf 1116994424628740248) (lf 100066161770526) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1810525) (lf 2039991)) (node (node (lf 127005875364007) (lf 3391851) (lf 127005875364007) (lf 127005875364007)) (node (lf 175930450886712) (lf 113262180548666) (lf 175930450886712) (lf 175930450886712)) (lf 14832771233) (lf 1711438235534524524))) (node (node (node (lf 3422773267) (lf 3260675) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849705) (lf 3375485) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948497) (lf 136353267253326) (lf 16174948497) (lf 16174948497)) (lf 139104396091627)) (node (node (lf 50029725442067) (lf 3506497) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639155) (lf 117657945423896) (lf 12416639155) (lf 12416639155)) (lf 66526426767385) (lf 1666395641519816786)) (node (node (lf 87421510402190) (lf 3440987) (lf 87421510402190) (lf 87421510402190)) (node (lf 103366643826842) (lf 131951999451166) (lf 103366643826842) (lf 103366643826842)) (lf 51133398229021) (lf 1892535)) (node (node (lf 12416589993) (lf 3285391) (lf 12416589993) (lf 12416589993)) (node (lf 178126521466952) (lf 133053390143546) (lf 178126521466952) (lf 178126521466952)) (lf 14497218720) (lf 139104597410012))) (node (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (node (lf 11289668611578937106450) (lf 3383707) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7852499029) (lf 133055269191766) (lf 7852499029) (lf 7852499029)) (lf 138554573168812)) (node (node (lf 120409073901723) (lf 3293509) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 102265050841116) (lf 1515577) (lf 1515577)) (lf 52233044189267) (lf 2007157)) (node (node (lf 10805813401) (lf 3318163) (lf 10805813401) (lf 10805813401)) (node (lf 1135011022027194524) (lf 1425454) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 16980353181) (lf 13872528070710125199416)) (node (node (lf 7315234859) (lf 3482023) (lf 7315234859) (lf 7315234859)) (node (lf 56630151012359) (lf 1785946) (lf 56630151012359) (lf 56630151012359)) (lf 1612345298024710182) (lf 1056863)))))
set_option maxRecDepth 65536 in
private def p1908857 : Prog := (q (q (q (q (q (q (q (q (w 0x98e118829f04c5 0xa3a11cc21d0471 0x9ea11ac2350522 0x77213dc28f0522) (w 0x8d407941dd8306 0x86c13440f383c2 0x892134c17f046b 0x8c40784225843a)) (q (w 0x3c6102829d043e 0xa3e07080e305c1 0x692115c2950455 0x3ba0d2c1e304f6) (w 0xa5a170c21f0462 0x9fc122432d843e 0x91e1308246848b 0x8ca075c0bf01d5))) (q (q (w 0x94a119c2990536 0xc6a197c297053e 0x7c2198c16302ce 0x58417e43338532) (w 0x93e148824e866b 0xa02125c29f0495 0x90a0d4c1a9043a 0xa6c14c421d849e)) (q (w 0xa6601f82fe8503 0x95219bc0e305c5 0x93612682558536 0xce6168816905f9) (w 0xb6e16d816b062d 0x78a10dc21b04f9 0x33a0f1c1a304f6 0xcca032c0d100ca)))) (q (q (q (w 0x784067c28d0432 0xa1a0f0c1c101a3 0xa7c14142198522 0x8ce11980ee84f7) (w 0xcb4141427d83e2 0x7fc04e81b903e2 0x6540c181e28373 0x2ac06b41e383fe)) (q (w 0xa0414640a7814e 0xa3614a82128507 0x996142829b04c9 0xa1619581d50641) (w 0xa140e581cd0639 0x8541098000850b 0x85614082788427 0x8ba0ddc1c10375))) (q (q (w 0xaea059c0b305c2 0x7c2117c0c10186 0x7402b42798382 0xa7e11981ec8503) (w 0x9ba15dc27f04e5 0xa44138426f8536 0xa1e0db8189050e 0x46c11e82950491)) (q (w 0x70418c411b81ee 0xa560ca81f28493 0x99a0d3c195034d 0x13c08742678522) (w 0x54087404f829a 0xa6e08a810c8523 0x754171806b0601 0x6a4114431d83b2))))) (q (q (q (q (w 0xc2418080890306 0x2c0e681d5063a 0xc14086810f0222 0xbf414882df0536) (w 0x80c0ff82ff02c2 0x43e19a82fe8113 0x6a610f829703e5 0x3dc000828d0479)) (q (w 0xc5c0b1832683e7 0xbfc0b182fa843f 0xba40b182e48453 0xad40b182b8847b) (w 0xc3c0b0830c851b 0x59c17e42b58662 0x13c04442b985f6 0x5a40128046809f))) (q (q (w 0x22610580ee808f 0x94a077c20f01e5 0x622079c1430352 0x9fc12c41a9832a) (w 0x6340a1825384e6 0x6dc130828884e7 0xb8414e427f84b6 0x4440d14205840a)) (q (w 0xb8602d8050853b 0x68e0d1821503d9 0x61207bc23f01ed 0x1ce0bd817f00e6) (w 0x4120bfc26104b5 0x8340ee418581f6 0x610b800083bb 0x882031c22700c5)))) (q (q (q (w 0x9dc000420d8476 0x3de12f80f68003 0x9020c2c1010309 0xa0c0ee421784aa) (w 0x20604080de8443 0x52206fc21d0215 0x3e40f94227849a 0xd402340f981fa)) (q (w 0x6dc10c8242808f 0x7ce10b814281fb 0x9aa0a2c32f0289 0x3ec0bd814302fe) (w 0x20c0cf423b8202 0x342041c18f0322 0x3ba068c1c102b2 0xaec128419f8382))) (q (q (w 0x5e40938189047f 0x96e08c810101f6 0x50a057c0af038d 0x6040d7425f84fe) (w 0x7dc05781fc84c3 0x7f6130817a815f 0x49a051c0a90145 0x70a054c11901f6)) (q (w 0x49e0db81bd014a 0x27a0e1c0290095 0x464094422d845a 0x50c126812c8253) (w 0x9861238274849b 0xbaa0f0c20103c1 0x1f406d426b818e 0x9fe01f814c84ef)))))) (q (q (q (q (q (w 0x14e01e805900a5 0x2a202ac05b00a9 0x2a206fc0fb01be 0x5f2113c119044e) (w 0x8d40fe426384c6 0x99613281b683fb 0x80c0ff80c10165 0x58417f40b3813a)) (q (w 0xc940e083288183 0xdc00c80408507 0x10601e80508033 0x80c0a38217020d) (w 0x85e0e381f8828f 0x85a073c0e705a1 0x9620ccc0dd0332 0xb84073426984d2))) (q (q (w 0xbae0eb830085c3 0x39c170802b05c5 0xac02a42e181c6 0xc1202ac0e7066e) (w 0x66c08081470226 0x7ec0fc8303029e 0x34418580dd0332 0xb0401883070262)) (q (w 0x140e9801b038e 0xbb417d8299007a 0x13400a82a10612 0x80402a800b0026) (w 0xb8401980e1017e 0xac06580cd0192 0xb7a002c0e7066e 0x19c002801381ca)))) (q (q (q (w 0x1619b80cb0192 0x41200ac0e105d9 0x734032401b8202 0xcda018c1d9000a) (w 0x7cc085404d83b2 0x92418a40558406 0x2fe03e819080cb 0x7da064c19d03f1)) (q (w 0x9940bd40cb838a 0x18e1158062819b 0xac2068c1190499 0xc2206ec2f9026a) (w 0x5c2072c2b3026a 0x22c06d41058222 0x5e413481488227 0xc0a0a3c2030202))) (q (q (w 0x46407d8147017e 0x74c03783070602 0x38c14882fb05c6 0xcc14c804d05fa) (w 0x1a602b804d80d2 0x69a017c02f05f9 0x81c13c406f8412 0x5ee1048294828f)) (q (w 0x612094c1610251 0x58c054418582c6 0x5a60b481c28153 0x9f20c8c2090345) (w 0x58c11341998416 0x6760b0824c8337 0x5a20d1c1670475 0x59c06f40e981d2))))) (q (q (q (q (w 0x3460b080d081bf 0xa020b0c16704b5 0xac02841698016 0x636080818c834f) (w 0x1be0bd821500dd 0x51a064c1c70191 0x4641018159028a 0x3240438216828b)) (q (w 0xa401182b6810f 0xabc01282e68047 0x98c07640238046 0x32607d8108804b) (w 0x3b609f811d0235 0x7ba031c063013d 0xcc02b409f8466 0x46e0cb81b28213))) (q (q (w 0x17602e811702e9 0x7e208ec02305a5 0x6f2055c0ad0156 0x20406d40ad82f2) (w 0x9ac157408181ae 0x9c15640d7845e 0xa9a090c1210046 0xba209fc2a9032e)) (q (w 0x6420a3c31b0052 0xb41594175832a 0x64601582b282f7 0x322058c0b10241) (w 0x58c00d40c982ce 0x37606e82f08037 0x4861798159057d 0x4ac09480fb0645)))) (q (q (q (w 0xb2401d83228253 0x6000822c8077 0x19a095c15d0295 0x31c159407b80f6) (w 0xf601e82c08367 0x232056c1190159 0x332036c09700da 0xc42066c123024a)) (q (w 0xc4a091c2d502d6 0x1ea092c2d702d6 0x1ee048809300ee 0x19603281630505) (w 0x246168816b05f5 0x24e16e816b0631 0x596168816505fd 0x70e16c816b0629))) (q (q (w 0x71610180c70331 0xa720e3c1d90671 0x774149810d0436 0x60c0ca81ff0262) (w 0xc0c18083070382 0x20c18583050612 0x78a0eec1d30256 0xc0c18081b301ca)) (q (w 0xc2c18282fd0612 0x5c40b9811100b6 0x4ac04181c703ba 0x5e406682208367) (w 0x7040ca81ed0306 0xc241818301060e 0x7fc185830505fa 0x53c0e9812b0106))))))) (q (q (q (q (q (q (w 0x76415c81d90366 0xa6c0ec810f039e 0x43e05d80da819b 0xbca066c0cd0571) (w 0xc620cac2ef02c6 0x3ba0d9c32902c6 0x76406640ef80ca 0xb0c0b182c6819b)) (q (w 0x3360eb80cc838f 0x334167816b05c9 0x80c0ff809e82d7 0x5ae061816a813f) (w 0x4720eec14b02c9 0x73416d40b18162 0xa7a0b5c16b023b 0x80c0ff81af0326))) (q (q (w 0x33e06781de835f 0x53c0ff81af0302 0x57404981c103ba 0x60c06741af83ba) (w 0x75409181af024a 0x70c0a781ff0382 0x7740b5815d0126 0xc22049c10d023a)) (q (w 0x74404940cf8272 0x7040c181748127 0xc1c18483010606 0x754041830b060a) (w 0x53c0488115039a 0x24c08881dd02ba 0x2460b2833903a2 0x80c0ff806b0049)))) (q (q (q (w 0x3ba012c0c30306 0x52c114406b8406 0x3be06682e28127 0x80c183819f0615) (w 0x3140e8815d0262 0x8a409d82b3019e 0x5ea049c09301de 0xbb4171801d0166)) (q (w 0x4bc183814d0532 0x74409e8091019a 0x24e15c82290126 0x58c19240ef821a) (w 0x80c0cc411d862a 0xc7c0b383148247 0xb9c0b382e4824b 0x73415a4163819a))) (q (q (w 0x9c05982ee82cb 0x9e0b182fd02ce 0x24409d805b02e5 0x244027812e82c7) (w 0x8a408a8304809f 0x5e4012416781de 0xc0c183830105c6 0x334148830905be)) (q (w 0x7540e882290122 0x73406082fd02ce 0x67a012c0c105fa 0x6e417641678262) (w 0xfc0e0814f02f2 0xc1c0a5830105c6 0x3341848303029a 0x7540e880250122))))) (q (q (q (q (w 0xfe012812b0616 0x5ae077816d009d 0xfe15c81cd007d 0x444185806f0605) (w 0x454182815d029e 0xfe0778025007e 0x9601f814b0049 0x9e01381c90249)) (q (w 0xae201fc1d10569 0x704091406f83a2 0x1bc184830b060e 0x1be0a780cd01ae) (w 0xacc03781cd004d 0x9ec07681ba804f 0x8c400f813702b6 0x224059806b038a))) (q (q (w 0x6cc0608203038e 0x47404e8065018a 0x7e0ca80cd047a 0x8f4062820302cd) (w 0x7c02c8173019a 0x47410f81b30122 0x734013828d007e 0x7e013814b056a)) (q (w 0x7c048827f007d 0x63c0c9809e804f 0x8f406281b3004a 0xa3410f8065019a) (w 0x7c048827f004e 0x9c13f8164804f 0x9200fc091003e 0x3bc00f81150106)))) (q (q (q (w 0x244016812e803f 0x7e15c801f0276 0x3bc00f81150105 0x65c0c7401f804a) (w 0x3040e882fc804b 0xb60b58092804f 0x4c406281930349 0xc1417180af0306)) (q (w 0xc2402782b30602 0x3340ff81cd03aa 0x9c0778093022a 0xbf400f802d02c6) (w 0x7e00f812b0182 0x3c2013c1010351 0x7c025402d803e 0x12600f8048807f))) (q (q (w 0x4b2025c01f0285 0x7c0a4404f803e 0x1ae00f810680cb 0x3ca037c01f0215) (w 0x7c12f4083803e 0x24600f82728113 0x812049c01f0251 0x23c16f401f803e)) (q (w 0xb3a047c00b001e 0xc2a011c0230162 0x724183409d8416 0x10602c8040813f) (w 0x18a057c0b701b5 0x3840de81b7014a 0x32410e80a880c7 0x2ce08c80648163)))))) (q (q (q (q (q (w 0x68a05bc2530311 0xc12060c30302f2 0x43408a80c58422 0x35e095809c819b) (w 0x942076c20f0611 0x584054819303fa 0xa1a077c17901f6 0x8640a08127023e)) (q (w 0xbea078c18904e2 0x79c07640f3819a 0x6c40b6809d03ee 0x3b40658066820f) (w 0x2740838095012e 0x72c180409782da 0xbf40a582ff02c2 0x5b4098809f0272))) (q (q (w 0x65c18180f30326 0x25e0768097013a 0xc04058814b05fd 0xbf4150800f0396) (w 0x45c088813101e6 0x3b4067809705be 0x3e183816d041e 0x6d404bc09f01d9)) (q (w 0xc02007c00f0163 0xbf40e582ff01de 0x3c09880f30606 0x4ac0768139060e) (w 0x2c404e8025013a 0x66c0058108801f 0x3c06240b181be 0x6140bc80fc801f)))) (q (q (q (w 0x5e404440cb8232 0x1640b940898202 0x734076405982be 0x37e08c80cf85fa) (w 0x25a077c1cd05f9 0x4ac17f409781be 0x6c204bc097013a 0x2dc0254085810a)) (q (w 0xbfc180810102f2 0x5c40a7815d0606 0x2de0cb81930356 0x1ac07f80070425) (w 0xa2c0b881110036 0x12c00b80f1029e 0x91c0bf81bd00ca 0x62413882750432))) (q (q (w 0x1e08081db02f2 0x44400d80f90509 0x53c0a9815702e2 0x19402580370072) (w 0xb24080824702fe 0x73c051401780b2 0xec17a80db01b2 0x23c035401b8066)) (q (w 0x6c0328259048a 0x5c41528111035a 0x6e0e5805900ba 0x6c0fa80eb03d1) (w 0x8dc13a818b00f2 0x8040808007002e 0x2dc0c981db03d6 0x25c04f81b50396))))) (q (q (q (q (w 0xbfc04e800f018a 0x27406281970606 0xc0a003c09d0256 0x63c17e82ff0196) (w 0x6fc18081cd0296 0x27c0b8811103ee 0xbfc0448302802f 0x25c0df80250602)) (q (w 0x5c0ae814f013e 0x27400780c5000e 0x21403b8066802f 0x7a405581f90362) (w 0x314007809d002e 0xbf200bc1cb000e 0xbfc01283010182 0x7340fb814f02ba))) (q (q (w 0x5c0f281870302 0x31404b809f000e 0xaca003c0ed013a 0xa841608061008e) (w 0x404025825d044a 0x3b404f82010232 0xbfc04e815f029e 0x5e00382d1001a)) (q (w 0x93c0328045009d 0x614120824304aa 0xa9200dc10101f6 0xa8c08c801b0396) (w 0x44408b82d1001a 0x1c007801702e2 0x5e06280ed013e 0x6e153813f031d)))) (q (q (q (w 0x5c408b82d1001a 0x68400d40378342 0x26408d83028037 0x4400682df0036) (w 0x5c01b82d102de 0x314003800f013a 0xb4400682a08023 0x3c0088177022e)) (q (w 0x3b40778007018a 0xaf2006c09d0256 0x8c01a817300be 0xfc0748049028e) (w 0x73c06b800d0402 0x3b400382d1001e 0x91408280c88023 0x3400780110446))) (q (q (w 0x3b40e580cf0602 0x342006c0ed039a 0x3ec01483030202 0xbfc18082e3004a) (w 0x53c0e6830705fa 0xb440e780d7001a 0x3140e481cb000e 0x33417d809d01da)) (q (w 0xb2006c01f000f 0x8fc0c64007800e 0x4608080b0801f 0x1b4046809500cd) (w 0xa4416840178142 0x39a00dc2fb0026 0x15400dc01b0086 0x8e02680e6803f)))))))) (q (q (q (q (q (w 0x9615880c705f1 0xa60c6826100dd 0x5f2016c00b00dd 0xb8a01ac07500e2) (w 0x5201bc0e303ae 0x14a01cc0e70082 0x13c1288245005a 0xc0c18381010232)) (q (w 0xbc05f81d301f6 0x5400d8039003a 0xdc19b830101ce 0x7c0b4819c805b) (w 0x18c01a80f4803f 0x83411a82190032 0x97412c82570472 0x244025808300fe))) (q (q (w 0x5e40ac80e30402 0x69a00cc01b0202 0x9c039403580b6 0x90c136826f04ce) (w 0x4d403780f70482 0x15c008800b0266 0x7c0a8815502f2 0x6c08080fb0232)) (q (w 0x46400c401f81ce 0x2fc0e98303060e 0xdc180802f0322 0x6601682c101ce) (w 0x404144817f0095 0xc1c18180ad0232 0x9e04d830105fa 0x29c05e808b00ad)))) (q (q (q (w 0x2fc01380db0102 0x39c0ec801b03a6 0x5140e78308804f 0xcc17e81d3060e) (w 0x7640168037004e 0x9e0ac801903d6 0x39c00f80350555 0x74c16680bf0596)) (q (w 0xf416481d9058a 0xdc0738019004e 0x6607182e3005a 0xbe200fc1d305ed) (w 0xbdc0e08027839e 0x38400c828f03a6 0x2a402d80dc806b 0x7640e982fd05ee))) (q (q (w 0x7c414b824b039e 0x39c00d8201006a 0x484147803705ea 0xb400c813d01c2) (w 0xde0e9828e806b 0x37401281e1003d 0xb409e812105f2 0x64070828f03b2)) (q (w 0x7e00c828f039e 0x76417e8145004d 0x142012c0e105ee 0xac01b80250066) (w 0xa3c15f8035003e 0x39c070802d0032 0x74c18340198026 0x960da8086803f))))) (q (q (q (q (w 0x3600680c30611 0xbea000c0a50001 0xa6405983030202 0x38c00640278066) (w 0x360eb81cb05c6 0xb600a827f01cd 0xc0c016801105fd 0x6c02d80bf01ca)) (q (w 0xc040ec82fd003e 0x39c00a81d7039e 0x5c01240118026 0x28406a80d3011a) (w 0x2fc00c80bd0616 0x4402882990046 0x7c00a801301ce 0x5e40074011839e))) (q (q (w 0x53418182ff0126 0x1e4017830101ca 0x75c00d8277021e 0xac00e80150026) (w 0x2ec0e7801f01ce 0x404181400f8022 0xc0407280bf0336 0x3c0198299005e)) (q (w 0x44015801f039e 0x39c00d81d70026 0x84000400f802a 0x2b40db80030012) (w 0x864037818d009e 0x95c12282bb049e 0x464080817904b2 0xa641598303004e)))) (q (q (q (w 0x54071810301c2 0x2fc00d80fb01ce 0x7c00a800f000a 0xc417e82eb0026) (w 0xc417e4001801e 0x4040144003801e 0x5e407d814d05fe 0x400d83030602)) (q (w 0x2c00680790006 0xe00f801500fa 0x400780a70029 0x3c00a800300f6) (w 0x3c00a80af0026 0x44c03440038002 0xc05c80b501ce 0x4c0008015001e))) (w 0x7066e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1908857 : (runProg 5 (evenMask 217) (s1908857,get4 s1908857 0) p1908857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h16 h24 h30 h32 h55 h59 h61 h97 h111 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z3236 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z1107 82),Z3832,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1866,(R u97 Z4092 97),Z1866,Z1866⟩,Z2647⟩,⟨⟨Z516,Z3458,Z516,Z516⟩,⟨Z1262,(R u97 Z3905 97),Z1262,Z1262⟩,⟨Z2170,Z4122,Z2170,Z2170⟩,Z2859⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3682,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u32 Z1400 32),(R u97 Z3948 97),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2283,Z2966⟩,⟨⟨(R u112 Z821 112),Z3763,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z4034,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u63 Z2394 63),(R Z3094 u59 59)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u63 Z3266 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1154 u24 24) u55 55),Z3840,(R (R Z1154 u24 24) u55 55),(R (R Z1154 u24 24) u55 55)⟩,⟨(R Z1983 u55 55),(R u97 Z4100 97),(R Z1983 u55 55),(R Z1983 u55 55)⟩,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z531,Z3543,Z531,Z531⟩,⟨(R u82 Z1319 82),Z3914,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2193 u59 59),Z4132,(R Z2193 u59 59),(R Z2193 u59 59)⟩,(R (R Z2884 u24 24) u55 55)⟩,⟨⟨(R Z748 u16 16),Z3697,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1423,Z3955,Z1423,Z1423⟩,(R Z2302 u61 61),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z917,Z3789,Z917,Z917⟩,⟨(R u63 Z1572 63),Z4040,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u63 Z2401 63),(R Z3123 u128 128)⟩⟩,⟨⟨⟨Z320,(R u63 (R u32 Z3273 32) 63),Z320,Z320⟩,⟨(R (R Z1180 u95 95) u119 119),Z3861,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z2011,Z4108,Z2011,Z2011⟩,(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1341,Z3924,Z1341,Z1341⟩,Z2223,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3721,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1445 u96 96),(R u97 Z3968 97),(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2335,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u18 Z972 18),Z3805,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z4054,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32)⟩,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3200 u30 30) u61 61)⟩⟩,⟨⟨⟨Z460,Z3331,Z460,Z460⟩,⟨Z1218,Z3874,Z1218,Z1218⟩,⟨Z2076,Z4113,Z2076,Z2076⟩,Z2788⟩,⟨⟨Z627,Z3619,Z627,Z627⟩,⟨Z1375,Z3930,Z1375,Z1375⟩,(R u112 Z2255 112),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u112 Z807 112),Z3738,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3978,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2339,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z1023,Z3827,Z1023,Z1023⟩,⟨Z1751,Z4063,Z1751,Z1751⟩,Z2499,(R (R Z3225 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u63 Z3246 63),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1109 82),Z3833,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1958,(R u97 Z4094 97),Z1958,Z1958⟩,Z2652⟩,⟨⟨Z518,Z3464,Z518,Z518⟩,⟨(R (R Z1285 u73 73) u81 81),Z3908,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z2171,Z4127,Z2171,Z2171⟩,(R Z2880 u55 55)⟩,⟨⟨Z724,Z3683,Z724,Z724⟩,⟨(R u32 Z1401 32),Z3949,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2297 u61 61),(R Z2991 u50 50)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3784,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u97 Z4037 97),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u63 Z2396 63),(R Z3096 u59 59)⟩⟩,⟨⟨⟨Z300,(R u63 (R u32 Z3268 32) 63),Z300,Z300⟩,⟨Z1167,Z3842,Z1167,Z1167⟩,⟨(R Z1984 u55 55),(R u97 Z4102 97),(R Z1984 u55 55),(R Z1984 u55 55)⟩,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z544,Z3553,Z544,Z544⟩,⟨(R u82 Z1325 82),Z3918,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z2195 u59 59),Z4156,(R Z2195 u59 59),(R Z2195 u59 59)⟩,Z2897⟩,⟨⟨(R Z749 u16 16),Z3716,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,Z3956,Z1428,Z1428⟩,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z935,Z3791,Z935,Z935⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z4048,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32)⟩,(R u63 Z2402 63),Z3177⟩⟩,⟨⟨⟨Z334,Z3317,Z334,Z334⟩,⟨(R (R Z1181 u95 95) u119 119),Z3862,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2021,Z4110,Z2021,Z2021⟩,Z2753⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨(R Z1364 u59 59),(R u97 Z3927 97),(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2232,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3733,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1479,Z3970,Z1479,Z1479⟩,Z2336,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u18 Z974 18),Z3806,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u32 (R (R Z1631 u16 16) u24 24) 32),Z4055,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u32 (R (R Z1631 u16 16) u24 24) 32)⟩,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R Z3201 u30 30) u61 61)⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z3335,(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z1235,Z3875,Z1235,Z1235⟩,⟨(R Z2086 u33 33),Z4114,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2794⟩,⟨⟨Z628,Z3620,Z628,Z628⟩,⟨(R u123 Z1383 123),Z3938,(R u123 Z1383 123),(R u123 Z1383 123)⟩,(R u112 Z2256 112),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u112 Z810 112),Z3739,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3979,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2349,Z3071⟩,⟨⟨Z1051,Z3828,Z1051,Z1051⟩,⟨Z1763,(R u97 Z4080 97),Z1763,Z1763⟩,(R (R Z2615 u55 55) u59 59),(R (R Z3226 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u82 Z1113 82),Z3835,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1979 u55 55),(R u97 Z4096 97),(R Z1979 u55 55),(R Z1979 u55 55)⟩,(R Z2673 u50 50)⟩,⟨⟨Z519,Z3467,Z519,Z519⟩,⟨(R u18 Z1297 18),Z3912,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2175,Z4130,Z2175,Z2175⟩,(R (R Z2881 u24 24) u55 55)⟩,⟨⟨Z735,Z3684,Z735,Z735⟩,⟨Z1404,Z3950,Z1404,Z1404⟩,(R Z2299 u61 61),Z3004⟩,⟨⟨(R u82 Z907 82),Z3786,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z4038,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R u63 Z2398 63),(R u123 Z3099 123)⟩⟩,⟨⟨⟨Z309,(R u63 Z3269 63),Z309,Z309⟩,⟨(R (R Z1177 u95 95) u119 119),Z3859,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z4103,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z545,Z3559,Z545,Z545⟩,⟨(R u82 Z1329 82),Z3919,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R Z2196 u59 59),Z2901⟩,⟨⟨Z752,Z3718,Z752,Z752⟩,⟨Z1430,Z3958,Z1430,Z1430⟩,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z948,Z3799,Z948,Z948⟩,⟨(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u97 Z4052 97),(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u32 (R (R Z1628 u24 24) u30 30) 32)⟩,(R u112 Z2472 112),(R Z3198 u61 61)⟩⟩,⟨⟨⟨Z346,Z3318,Z346,Z346⟩,⟨Z1212,Z3866,Z1212,Z1212⟩,⟨(R u112 Z2045 112),Z4111,(R u112 Z2045 112),(R u112 Z2045 112)⟩,Z2755⟩,⟨⟨Z622,Z3616,Z622,Z622⟩,⟨Z1369,Z3928,Z1369,Z1369⟩,Z2233,Z2912⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3735,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1490,Z3975,Z1490,Z1490⟩,Z2337,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u18 Z985 18),Z3808,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),Z4059,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32)⟩,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3220⟩⟩,⟨⟨⟨Z512,Z3339,Z512,Z512⟩,⟨Z1248,Z3880,Z1248,Z1248⟩,⟨(R u34 Z2122 34),Z4118,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R (R Z2802 u102 102) u114 114)⟩,⟨⟨Z647,Z3632,Z647,Z647⟩,⟨(R Z1388 u95 95),Z3944,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2276,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u112 Z812 112),Z3741,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1535,Z3980,Z1535,Z1535⟩,(R u112 Z2358 112),(R Z3092 u59 59)⟩,⟨⟨Z1064,Z3829,Z1064,Z1064⟩,⟨Z1764,(R u97 Z4082 97),Z1764,Z1764⟩,(R (R Z2616 u55 55) u59 59),(R (R Z3227 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R u63 Z3265 63),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z1115 82),Z3837,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1982 u55 55),(R u97 Z4098 97),(R Z1982 u55 55),(R Z1982 u55 55)⟩,Z2678⟩,⟨⟨Z522,Z3488,Z522,Z522⟩,⟨(R u82 Z1316 82),Z3913,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2191 u59 59),Z4131,(R Z2191 u59 59),(R Z2191 u59 59)⟩,(R (R Z2883 u24 24) u55 55)⟩,⟨⟨(R Z747 u16 16),Z3686,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1413 32),Z3951,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R Z2300 u61 61),(R (R Z3015 u106 106) u114 114)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3787,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z4039,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u63 Z2399 63),Z3111⟩⟩,⟨⟨⟨Z310,(R u63 (R u32 Z3271 32) 63),Z310,Z310⟩,⟨(R (R Z1179 u95 95) u119 119),Z3860,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z4104,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨Z557,Z3572,Z557,Z557⟩,⟨(R u82 Z1332 82),Z3923,(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R (R Z2218 u99 99) u105 105) u111 111),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z761,Z3719,Z761,Z761⟩,⟨(R Z1443 u96 96),Z3964,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2329,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z961,Z3803,Z961,Z961⟩,⟨(R u32 (R (R Z1629 u16 16) u30 30) 32),Z4053,(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u32 (R (R Z1629 u16 16) u30 30) 32)⟩,(R u112 Z2476 112),(R (R Z3199 u30 30) u61 61)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z3323,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1215,Z3873,Z1215,Z1215⟩,⟨(R u112 Z2057 112),Z4112,(R u112 Z2057 112),(R u112 Z2057 112)⟩,Z2781⟩,⟨⟨Z625,Z3618,Z625,Z625⟩,⟨(R u123 Z1371 123),Z3929,(R u123 Z1371 123),(R u123 Z1371 123)⟩,Z2243,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3737,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3977,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2338,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u82 Z1007 82),Z3823,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4062,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R Z3224 u125 125) u128 128)⟩⟩,⟨⟨⟨Z515,Z3341,Z515,Z515⟩,⟨(R Z1256 u17 17),Z3881,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u34 Z2134 34),Z4121,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R (R Z2805 u102 102) u114 114)⟩,⟨⟨Z660,Z3639,Z660,Z660⟩,⟨Z1394,Z3945,Z1394,Z1394⟩,Z2277,Z2965⟩,⟨⟨(R u112 Z816 112),Z3756,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R Z1552 u96 96),(R u97 Z4021 97),(R Z1552 u96 96),(R Z1552 u96 96)⟩,(R u112 Z2371 112),(R Z3093 u59 59)⟩,⟨⟨(R u18 Z1083 18),Z3830,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1765,(R u97 Z4084 97),Z1765,Z1765⟩,(R (R Z2620 u55 55) u59 59),(R u63 Z3235 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1908857 ok1908857)
