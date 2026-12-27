import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2541667 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136350046027806) (lf 90119) (lf 90119)) (lf 129205167022219) (lf 14832738445) (lf 68727329415253)) (node (node (lf 936845490254913676) (lf 128657893703776) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225878437907) (lf 16443416787) (lf 1843393)) (node (lf 120409073885339) (lf 33539064422427) (lf 121510733455517) (lf 3375425)) (node (lf 368681) (lf 118210990497927) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 62127843434573) (lf 942183)) (node (node (lf 14161207443) (lf 138554572243056) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 119311441748119) (lf 3211529)) (node (lf 103914654638235) (lf 35738222026805) (lf 9298167940976408625308) (lf 3359055)) (node (lf 127005875314855) (lf 7047028745) (lf 1941613) (lf 113259361976336))) (node (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 132506252353743) (lf 16712114409)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 136903762043081) (lf 3490079)) (node (lf 1302559) (lf 103916399599773) (lf 194621209362531) (lf 3375457)) (node (lf 3825541129) (lf 12175256455500821782538) (lf 1135039063399415980) (lf 1753174))) (node (node (node (lf 43433863553039) (lf 138552290541646) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 133605361377491) (lf 16980549853)) (node (lf 32437673615379) (lf 101167352037526) (lf 1810525) (lf 3326251)) (node (lf 53328528793617) (lf 12953526449) (lf 1044962122311188646) (lf 3506539)) (node (lf 58827026571307) (lf 1053962173263995018) (lf 1990771) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 113261375242286) (lf 1204359) (lf 1204359)) (lf 1053944578930204810) (lf 44535523139599) (lf 13724918087124272185396)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 14564368533) (lf 3195139)) (node (lf 120407194820747) (lf 1414162721943142426) (lf 139103322218709) (lf 3522881)) (node (lf 1482921) (lf 127007486173319) (lf 59930564976683) (lf 3416479))) (node (node (node (lf 891803995751907463) (lf 105565599039546) (lf 891803995751907463) (lf 891803995751907463)) (lf 15906250925) (lf 53331750412305) (lf 843831)) (node (lf 1243039680132456466) (lf 7852236853) (lf 118761685926038) (lf 3490065)) (node (lf 121506572230797) (lf 68723570860085) (lf 1585320401323098144) (lf 3539279)) (node (lf 127005338427527) (lf 13490512009) (lf 68726792478797) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 123709085524113) (lf 16712016089)) (node (lf 118209782145159) (lf 3825655831) (lf 12765561280206010400794) (lf 3227941)) (node (lf 1288047087694561294) (lf 106115557073053) (lf 16242262243) (lf 3514795)) (node (lf 12416524455) (lf 129206509478091) (lf 1657386792527921232) (lf 1917034))) (node (node (node (lf 43432789794823) (lf 128657222615126) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 981902380739747986) (lf 16980353213)) (node (lf 50031738740763) (lf 35737953558569) (lf 53332555816989) (lf 3506479)) (node (lf 53330676293661) (lf 178126521466952) (lf 66528037642343) (lf 3285391)) (node (lf 58827831861259) (lf 7315529805) (lf 7718330451) (lf 136349911810076)))) (node (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 1504245711217672206) (lf 139104664576213)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 1761367) (lf 3293443)) (node (lf 6862900449933387776138) (lf 102816351084699) (lf 139103322218653) (lf 3227973)) (node (lf 56628003282983) (lf 1035945575462789254) (lf 1630361895557480490) (lf 3383707))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 62128917192777) (lf 8121131113)) (node (lf 30238650327059) (lf 12685058227) (lf 53332287348821) (lf 3244315)) (node (lf 121508719763613) (lf 68723839311917) (lf 15101305049) (lf 3359063)) (node (lf 1035927981128999046) (lf 15638143177) (lf 13429734148749316948012) (lf 138548129792016))) (node (node (node (lf 86321394720907) (lf 117661569302606) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (lf 963870385950048390) (lf 101717107957927) (lf 121510733439179) (lf 3162407)) (node (lf 10738720922) (lf 1581121) (lf 7047274535) (lf 3309923)) (node (lf 11879653513) (lf 129206375243915) (lf 132507057856721) (lf 2064508))) (node (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 5973385299) (lf 2072817)) (node (lf 87421711769747) (lf 136901614297269) (lf 68725987057749) (lf 3473717)) (node (lf 123705863954589) (lf 14228750536) (lf 66528037642281) (lf 3482023)) (node (lf 96218878664843) (lf 14027432139) (lf 134706483585203) (lf 105563719991326)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 4094009357) (lf 13960339654) (lf 991347)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 1089973376486105234) (lf 5839151127) (lf 3514795)) (node (lf 1286173) (lf 103366643761306) (lf 8265136760400524181660) (lf 3342663)) (node (lf 100617059377319) (lf 5973352521) (lf 129758144512170) (lf 95667175669776))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 114912858316945) (lf 8121032761)) (node (lf 47832447049751) (lf 12416622741) (lf 123709622509781) (lf 3522845)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 15101272225) (lf 3473755)) (node (lf 2751782921) (lf 1663051) (lf 139104127639757) (lf 1490998))) (node (node (node (lf 112710479126669) (lf 128656685744206) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 133605092925651) (lf 1711436585663037500)) (node (lf 17044376608779) (lf 828762948696850582) (lf 990912328639266970) (lf 3162411)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 128108608413863) (lf 3342697)) (node (lf 15637749897) (lf 129207314768011) (lf 16175145169) (lf 105563585773596))) (node (node (node (lf 114910844690577) (lf 131956025983066) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827497320592) (lf 5973385237) (lf 2040033)) (node (lf 102814874558611) (lf 864792845495992488) (lf 123709890978005) (lf 3506491)) (node (lf 123705863938193) (lf 12027736550504451858438) (lf 132506789404873) (lf 3342709)) (node (lf 129204227498123) (lf 14832771277) (lf 134156727763122) (lf 123155906297886))))) (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 837765199746654346) (lf 15906480269) (lf 68727329415221)) (node (node (lf 936845490254913672) (lf 131956428636256) (lf 936845490254913672) (lf 936845490254913672)) (lf 11289920813158069854226) (lf 14295916693) (lf 1135043461647171776)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 139103053766861) (lf 3408193)) (node (lf 434217) (lf 127007083520135) (lf 1080992019110232232) (lf 3219847))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 53331750412361) (lf 942167)) (node (node (lf 12013756563) (lf 136355683172466) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 119311441649815) (lf 3178765)) (node (lf 121506840682651) (lf 35738222026797) (lf 1843297) (lf 3408207)) (node (lf 127004935774343) (lf 14027399367) (lf 68727060930667) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 123158187999296) (lf 11476770955) (lf 11476770955)) (lf 11812593834) (lf 123709085573265) (lf 16712114393)) (node (lf 100615985488007) (lf 1499191) (lf 1117015867454554312) (lf 3522847)) (node (lf 17044242358287) (lf 139100906021037) (lf 133606435250403) (lf 3408225)) (node (lf 7046897705) (lf 12175328513094859710474) (lf 1080994218401956012) (lf 1785946))) (node (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 120410953375891) (lf 16980549821)) (node (lf 50029859659795) (lf 100617260679318) (lf 53332555817045) (lf 3359023)) (node (lf 53330676293663) (lf 12953526433) (lf 127558852591782) (lf 3539307)) (node (lf 58827831877675) (lf 1053962173398212746) (lf 7852679251) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 123156980039726) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 1504246261309063238) (lf 139104933028083)) (node (node (lf 5570207763) (lf 128658296356966) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 16443482325) (lf 3227907)) (node (lf 120409073901723) (lf 103916399648939) (lf 123709890928797) (lf 3547567)) (node (lf 1482925) (lf 127008023044231) (lf 1630362445917470794) (lf 3473789))) (node (node (node (lf 1188989886728839174) (lf 113262180548666) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12684992653) (lf 62127843434513) (lf 712759)) (node (lf 117110136348821) (lf 7852171285) (lf 118761685827734) (lf 3522833)) (node (lf 121508719730843) (lf 68723570860077) (lf 1585320401323032608) (lf 3162451)) (node (lf 127005875298439) (lf 14564335817) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 35737416622125) (lf 8855446076609906966728) (lf 16712016057)) (node (lf 819742003734659206) (lf 3691405351) (lf 1558296054712647706) (lf 3260709)) (node (lf 1288046537603203086) (lf 9298023808194401697964) (lf 1892455) (lf 3539297)) (node (lf 11342766217) (lf 113813212455051) (lf 1657386792527921200) (lf 1966192))) (node (node (node (lf 43433863667727) (lf 131955757547606) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 1089988771796639890) (lf 139104664395965)) (node (lf 50031738707987) (lf 66524816023607) (lf 68725718605909) (lf 3522863)) (node (lf 53330676293649) (lf 1679561) (lf 62129454243913) (lf 3375473)) (node (lf 10994520702001000833034) (lf 5436448781) (lf 7718199347) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 114912858300615) (lf 139104664576181)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 5973401683) (lf 3326211)) (node (lf 8043492070650799079562) (lf 846779546229620890) (lf 139103053717661) (lf 3293509)) (node (lf 56628540203047) (lf 1646665) (lf 130307900137643) (lf 1179664))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (lf 26941189349391) (lf 62128917192721) (lf 8121131097)) (node (lf 47830836371475) (lf 12148170901) (lf 53332287348809) (lf 3375389)) (node (lf 121508719730829) (lf 68723839311901) (lf 15101305041) (lf 3539287)) (node (lf 1384489) (lf 14564270217) (lf 13429788191944845393964) (lf 1277980))) (node (node (node (lf 95117487743115) (lf 119860592590926) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622097) (lf 1728595) (lf 2072701)) (node (lf 963870386419851398) (lf 101717107957911) (lf 121510733439131) (lf 3211559)) (node (lf 10738720918) (lf 35738221944865) (lf 6912794663) (lf 3342691)) (node (lf 15637815465) (lf 129207314800843) (lf 16175177937) (lf 86871887822876))) (node (node (node (lf 114909770817677) (lf 123159932829786) (lf 114909770817677) (lf 114909770817677)) (lf 106114751733905) (lf 7852433491) (lf 2072801)) (node (lf 87421711769739) (lf 106115288719529) (lf 53332555767837) (lf 3359035)) (node (lf 106113677910161) (lf 1630279) (lf 62129453998121) (lf 3506545)) (node (lf 129204361732267) (lf 14832738507) (lf 133605898215603) (lf 113260301500446)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 13893189830) (lf 991335)) (node (node (lf 14161191059) (lf 138554169589866) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 5839052823) (lf 3547567)) (node (lf 51129237069837) (lf 846779546229620890) (lf 9298167940976811344028) (lf 3162443)) (node (lf 96218610196615) (lf 7047094345) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 123709085573321) (lf 8120901689)) (node (lf 10256777044238822162438) (lf 16443187381) (lf 136903762043093) (lf 3359007)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 15101206689) (lf 3490139)) (node (lf 7046766631) (lf 58829979623499) (lf 139104127639725) (lf 1523770))) (node (node (node (lf 43431850270727) (lf 131955220676686) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446953) (lf 118211795902611) (lf 1711436585662906428)) (node (lf 32437673631771) (lf 101167352135846) (lf 120960977617050) (lf 3195179)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 127008828350631) (lf 3359083)) (node (lf 8560118009301034123400) (lf 1053962173398221003) (lf 16175145137) (lf 113260167282716))) (node (node (node (lf 792721505079361672) (lf 136354072559706) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827497287824) (lf 7852433429) (lf 2040001)) (node (lf 120407060603027) (lf 9150449853405433594024) (lf 123709890977997) (lf 3522875)) (node (lf 1008911880453079196) (lf 118211393167559) (lf 132506789404841) (lf 3211639)) (node (lf 102816082649227) (lf 15906513101) (lf 133605831098546) (lf 126454441230366))))) (node (node (node (node (node (lf 141838208024582) (lf 100067235512366) (lf 141838208024582) (lf 141838208024582)) (lf 1053944579064430763) (lf 8707854109071898132620) (lf 68727597867093)) (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 14832836821) (lf 3162371)) (node (lf 120407194820755) (lf 1414163272303001626) (lf 121510733389981) (lf 3473729)) (node (lf 160532187676712) (lf 127008023109831) (lf 1117024664621220008) (lf 3375485))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 62127843434569) (lf 942135)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 3825639445) (lf 118211661586583) (lf 3326221)) (node (lf 121506572230805) (lf 35738222026781) (lf 53332555800657) (lf 3457359)) (node (lf 100617059360903) (lf 14564270279) (lf 62129722712141) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 126456722931776) (lf 13624254603) (lf 13624254603)) (lf 11812593830) (lf 132505178595473) (lf 16712114361)) (node (lf 118208171532423) (lf 3825655859) (lf 1794139) (lf 3178789)) (node (lf 1288047087694594070) (lf 139100906021021) (lf 15705358563) (lf 3473761)) (node (lf 7046766601) (lf 12175328519691929477130) (lf 1135039063399170220) (lf 1835104))) (node (node (node (lf 43432789794827) (lf 123159664394326) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783081) (lf 133605092909203) (lf 16980484317)) (node (lf 32437673615371) (lf 1515577) (lf 53332555817037) (lf 3408175)) (node (lf 35736342732817) (lf 12953460897) (lf 127008761233574) (lf 3244397)) (node (lf 58827831894059) (lf 6241755211) (lf 7852679219) (lf 128653330300956)))) (node (node (node (node (lf 9799024774) (lf 126455514972206) (lf 9799024774) (lf 9799024774)) (lf 3288703019) (lf 1504246261309063182) (lf 136905641320661)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 14832803989) (lf 3260675)) (node (lf 120409073868947) (lf 103916399648923) (lf 139103322218701) (lf 3178821)) (node (lf 12081004712) (lf 963883583378350214) (lf 1630362445917470762) (lf 3506557))) (node (node (node (lf 109960827576454) (lf 117660227125306) (lf 109960827576454) (lf 109960827576454)) (lf 15906349229) (lf 62128917192781) (lf 13798705061769037660214)) (node (lf 116560313360530) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3277077)) (node (lf 103914654638221) (lf 68723570860061) (lf 1585320401054597152) (lf 3277139)) (node (lf 819750800968704134) (lf 15638077641) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 909820593553113227) (lf 136352327729216) (lf 909820593553113227) (lf 909820593553113227)) (lf 62125695688749) (lf 8855446076609906966672) (lf 16711884985)) (node (lf 963857191810515078) (lf 3691405335) (lf 1558296054712582170) (lf 3309861)) (node (lf 88521357615255) (lf 9298010295745849426076) (lf 7047274595) (lf 3162467)) (node (lf 15637749927) (lf 129207314784459) (lf 1657386792527724592) (lf 1982578))) (node (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 1089990970819895442) (lf 1139544861982818492)) (node (lf 50031738707979) (lf 66524816023593) (lf 68725718605901) (lf 3162419)) (node (lf 88521357631633) (lf 1745097) (lf 62129454243881) (lf 3408241)) (node (lf 10994736881380184383498) (lf 7315628109) (lf 134706483716307) (lf 100066161770526)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 114363102478534) (lf 1135041812513849524)) (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 5973401671) (lf 3350935)) (node (lf 8043618171440365453450) (lf 103366643826858) (lf 139103053652125) (lf 3342661)) (node (lf 56628003266567) (lf 5973286983) (lf 129207851638955) (lf 85771570872336))) (node (node (node (lf 1812045835) (lf 128655343566906) (lf 1812045835) (lf 1812045835)) (lf 1360113478899417126) (lf 123709085573325) (lf 8121131065)) (node (lf 30238650327047) (lf 16443154611) (lf 66526963769431) (lf 3391773)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 15101304993) (lf 3359067)) (node (lf 3288670247) (lf 15638012041) (lf 132507057873101) (lf 1294366))) (node (node (node (lf 112710479093899) (lf 123159127523406) (lf 112710479093899) (lf 112710479093899)) (lf 62126769446959) (lf 12470512451469814947858) (lf 68726792364093)) (node (lf 1269787) (lf 101717107859607) (lf 120410684874907) (lf 3309863)) (node (lf 10671571094) (lf 35737953509409) (lf 128108608643271) (lf 3211625)) (node (lf 12416524425) (lf 120410416439435) (lf 16175177905) (lf 100066027552796))) (node (node (node (lf 97317584773257) (lf 126458467762266) (lf 97317584773257) (lf 97317584773257)) (lf 132503030800529) (lf 6241853525) (lf 2072769)) (node (lf 102815008792731) (lf 136902151184567) (lf 68725987057741) (lf 3391803)) (node (lf 123705863954577) (lf 47834058006599) (lf 13282196222757367775272) (lf 3539313)) (node (lf 102815948431499) (lf 15906480331) (lf 134156727894226) (lf 117658348077086)))) (node (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 1712209) (lf 991319)) (node (node (lf 10403111059) (lf 133057014022256) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 12617969311018801217558) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 9298167940976811278492) (lf 3195211)) (node (lf 127005338443943) (lf 7047159881) (lf 129758144315562) (lf 102264245534736))) (node (node (node (lf 2885902347) (lf 113262583201856) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 132505178595529) (lf 66528306077785)) (node (lf 100615985488019) (lf 16443220149) (lf 123709622509769) (lf 3408159)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1013430876934635680) (lf 3539291)) (node (lf 3825606697) (lf 58829979639883) (lf 130307900154029) (lf 1572928))) (node (node (node (lf 25840603766799) (lf 133054732320846) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446929) (lf 133605361361107) (lf 1711436585126035516)) (node (lf 50029859676187) (lf 101167352135830) (lf 120960977551514) (lf 3244331)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 127558852821190) (lf 3391851)) (node (lf 1400875) (lf 981897982156300426) (lf 132506789224625) (lf 117658213859356))) (node (node (node (lf 936836693155217544) (lf 138553095848026) (lf 936836693155217544) (lf 936836693155217544)) (lf 8855301943827363070096) (lf 14564368595) (lf 1974497)) (node (lf 102814874558603) (lf 1116998273120764072) (lf 123709890977949) (lf 3277117)) (node (lf 1008911880453079184) (lf 127007486189767) (lf 136904835915977) (lf 3252619)) (node (lf 129205167055019) (lf 14027432077) (lf 2007157) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 105564793733166) (lf 1138823) (lf 1138823)) (lf 1053937981860438154) (lf 1695823) (lf 68727597867061)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 16443449557) (lf 3187075)) (node (lf 102815008776331) (lf 1414163272302936090) (lf 139103053766813) (lf 3506497)) (node (lf 1417385) (lf 118211393151111) (lf 1925227) (lf 3391869))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 62128917192783) (lf 843863)) (node (lf 14161436819) (lf 7852204085) (lf 118761685926086) (lf 3457297)) (node (lf 103914386186381) (lf 68723839311931) (lf 1585320401323098192) (lf 3490127)) (node (lf 127005875364007) (lf 15638012103) (lf 62129722712109) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 11745444006) (lf 123709085556881) (lf 136905641107641)) (node (lf 118209782210711) (lf 3825655847) (lf 1558296054712647754) (lf 3195173)) (node (lf 1288047087694594062) (lf 106115557138589) (lf 16242229475) (lf 3490145)) (node (lf 11879653543) (lf 120410416455883) (lf 62129454063665) (lf 1884262))) (node (node (node (lf 25840603750407) (lf 126458199326806) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 133605361344659) (lf 16980484285)) (node (lf 50029859659787) (lf 35737953558581) (lf 68725987057755) (lf 3457327)) (node (lf 53328528777233) (lf 869298094524989600) (lf 1908841) (lf 3309933)) (node (lf 58827026554891) (lf 7315497035) (lf 64329148424243) (lf 131951865233436)))) (node (node (node (node (lf 1543577607) (lf 131953073193006) (lf 1543577607) (lf 1543577607)) (lf 4094009387) (lf 1504246261309030414) (lf 136905641320629)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 16443416725) (lf 3285391)) (node (lf 120409073868939) (lf 103916399583387) (lf 123709890863261) (lf 3195205)) (node (lf 1368103) (lf 1035941177416278150) (lf 1630362445917274154) (lf 3539325))) (node (node (node (lf 109962438189190) (lf 119859250413626) (lf 109962438189190) (lf 109962438189190)) (lf 15906218125) (lf 53331750395921) (lf 2039929)) (node (lf 1237015) (lf 12416622771) (lf 1777753) (lf 3277079)) (node (lf 121506840682637) (lf 68723839311925) (lf 12986944727638820388896) (lf 3342675)) (node (lf 1035923583082487942) (lf 14027399305) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 9887797121271134789642) (lf 138551351017536) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622121) (lf 8855446076609906933904) (lf 136904835801273)) (node (lf 963870386419851410) (lf 3691307031) (lf 1558295504352788506) (lf 3326245)) (node (lf 87971601793174) (lf 9298023808193998979228) (lf 7047274567) (lf 3195235)) (node (lf 12416589993) (lf 120410282221707) (lf 1657386792259289136) (lf 2031736))) (node (node (node (lf 82209907429036952849072140) (lf 136353804124246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849681) (lf 1089990970954113170) (lf 2072825)) (node (lf 85231410240267290920763402) (lf 106115288719541) (lf 68725718605853) (lf 3309875)) (node (lf 106113677910173) (lf 1745101) (lf 66528037642313) (lf 3457393)) (node (lf 102816082665643) (lf 7315496973) (lf 134706483716275) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 13960339658) (lf 1135043461982617780)) (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 837769598330101906) (lf 5973401623) (lf 3482023)) (node (lf 8043618172539877081226) (lf 103366643826842) (lf 9298167940976811344076) (lf 3211591)) (node (lf 10847144912192706764806) (lf 7047028807) (lf 129758144512202) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 132505178595533) (lf 8121032793)) (node (lf 47830836371463) (lf 12685090997) (lf 66526963769417) (lf 3490077)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 15101272273) (lf 3391835)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 132507057873069) (lf 1425454))) (node (node (node (lf 95118293082253) (lf 126457662455886) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 120410953392339) (lf 1711436585663037532)) (node (lf 17044376608787) (lf 100617327796375) (lf 120960977617098) (lf 3326247)) (node (lf 1318945) (lf 1441187618913452080) (lf 128108608643239) (lf 3309929)) (node (lf 15637881001) (lf 129206509461643) (lf 132507057660081) (lf 102265050841116))) (node (node (node (lf 114910844559497) (lf 128657491050586) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827497320616) (lf 7852466261) (lf 2040049)) (node (lf 120407194837147) (lf 136901614297257) (lf 68725987057693) (lf 3473723)) (node (lf 106113677893777) (lf 47834057990151) (lf 136905372803303) (lf 3309941)) (node (lf 129205167038635) (lf 13758980237) (lf 134156727894194) (lf 119857371365406)))) (node (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 53331750412365) (lf 991287)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 4094074931) (lf 119311441748167) (lf 3178761)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 9298154428528259072156) (lf 3244363)) (node (lf 100616656707719) (lf 5973286921) (lf 129207784521898) (lf 105562780467216))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 114912858284177) (lf 66527500640313)) (node (lf 118208171532435) (lf 16443154581) (lf 136904298930391) (lf 3473695)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 1859683) (lf 3318163)) (node (lf 7046832169) (lf 58829174300683) (lf 1135039063399416012) (lf 1687630))) (node (node (node (lf 43432789811215) (lf 136353267253326) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 133604958691475) (lf 16980549869)) (node (lf 50031738724379) (lf 828762948696850582) (lf 120410617757850) (lf 3309867)) (node (lf 35736342749201) (lf 12953559201) (lf 127558852821158) (lf 3457387)) (node (lf 32438747504683) (lf 1053955576194228362) (lf 16174948529) (lf 119857237147676))) (node (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 14832804051) (lf 1974465)) (node (lf 120407060603019) (lf 1531963) (lf 139103053766869) (lf 3350935)) (node (lf 1008911880453062800) (lf 127008023060679) (lf 136904835915945) (lf 3342711)) (node (lf 129204361715851) (lf 15906611405) (lf 68727597867123) (lf 131951999451166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202e3d382571015 0x201e12b825d100d 0x201c3cc82550f3d 0x201e213840a8f33) (w 0x229e44f888710be 0xf24454c3ab06e1 0x105a455c41b0832 0x21ba456c41b0746)) (q (w 0x1e642e748af8c4e 0x1dbc30d888d1163 0x22cc458889e9167 0x18a441248b18ede) (w 0x17411b48b39122 0x1fec40687a9116b 0x1a7437188b30c36 0x20363cc85cf0ed6))) (q (q (w 0x1aea45bc637113d 0x22ee38088b98f22 0x3a41ae88bd828a 0x21d43fd883302c6) (w 0x15a443f863f0ad2 0x22de45b87991166 0x54409e843902fd 0x10c06580ad082e)) (q (w 0x22da45fc00b008e 0x80c11184050872 0x3405f809d062e 0x221a111c0af117e) (w 0x1f1a45bc87f0ad2 0x1e4438048c18ad2 0x231645d835a9187 0x58c0748325028a)))) (q (q (q (w 0x21ec40088390fd2 0x10e43cc88b71182 0x8040218417027a 0x31c056800d008e) (w 0xf242ce82230182 0x512111c7cb015e 0x20e40b188b781d2 0x1f1a460c87b1002)) (q (w 0x232646088c78c36 0x232e43f861b110d 0x22c434b86bf1192 0x2326100800c9163) (w 0x107440688b10182 0x2bc0ee8675082e 0x19c433786730f96 0x2fc45f800c901b))) (q (q (w 0x27418b48b1818e 0x233621c8416917f 0x19c43378223101a 0x19d41e4859d1162) (w 0x1a6c38442238ce6 0x203646388b28e13 0x1b041ae86990e0d 0x34060880c9167)) (q (w 0x12a426b822303fe 0x16742cb85ed0bde 0xdec1c383710792 0x198432f866f070a) (w 0x12bc30986110cc6 0x1f1c30d87ce8447 0x340118565119f 0x11942f6859707ae))))) (q (q (q (q (w 0x12bc11184a70956 0x20c2111c65f0cde 0xeac26148d181d2 0x10542f684a711a7) (w 0x197c339866f0b2e 0x150c2ae48d58c22 0x2366232800c91af 0x1b8a46dc3ad0831)) (q (w 0x186c44648dd8f22 0x58c29648df913e 0x21d4074883291c3 0x157433788ce91c7) (w 0x18441e4837111b6 0x22e43a048d591aa 0x129a472c14911b7 0x184446a85ed1156))) (q (q (w 0x230446d88e09157 0x1e4437948d59002 0x1ea2473c7410de7 0x1e5a474c88d0866) (w 0x2032475c7ff0866 0x23be1c288ed8cde 0x30417181c905b9 0x7dc100818d001a)) (q (w 0x6340f981ae91e3 0x23ce17182dd0392 0x105c20e88c711a9 0x23c447980af1162) (w 0x19d4339866f11de 0x16741c383850cc6 0xf2433084d70cbe 0x17bc465837b06e2)))) (q (q (q (w 0xdc41e485970bda 0x88c455838506f6 0x184432f86730cde 0x230c37142238c26) (w 0x88e11187c09157 0xb72458c3d309ad 0xeb42c248d585ca 0x23c60e6858491df)) (q (w 0x22a2111c2230f91 0x23d620c88f387e2 0xdc247bc7910ed5 0xb8a47cc439087e) (w 0x23ee14985fb0ab6 0x1f3a47ec7410a59 0x240633788ff8c3a 0x1d92361c69b0d85))) (q (q (w 0xda42d987110efa 0x1aa63a486a88b67 0x7f412349038ee6 0x241e0ee8318920b) (w 0x1daa484c29105b9 0x2404111490b91ba 0x240612a835c8447 0x243643c84e90fcd)) (q (w 0x243e37387710d7d 0x20e2488c3250fcd 0x6c2489c8330c36 0x24561218247038e) (w 0x221a48bc61d113d 0x88c3de49198c3a 0x187443342238cea 0x22bc44848678c36)))))) (q (q (q (q (q (w 0x3a40a3486790ce 0x209248dc163115f 0x206248ec61d0c56 0x247e48e886f0c3e) (w 0xb6a47ac8f50835 0x24860d0856303ae 0x1e9a491c1e5046d 0x173a492c16302be)) (q (w 0x1dac1ae852d0c7e 0x158a31fc7010e82 0xa5400649278352 0x218c1c288749253) (w 0x24b60ba81529257 0xa0c36287810dd9 0x31c0aa46ed830a 0x12a424385f4925f))) (q (q (w 0xc9c1ab493188b2 0x24d615d86169267 0x24de30383290cb1 0x24e612885710b95) (w 0x12aa49dc01f005d 0x51a49ec3a30756 0xabc14b493f921e 0x250e37987009283)) (q (w 0x6124a2c36302a5 0x1ab4347c68f0d96 0x1b2e23e88f28d5b 0x17e2479c1a70abd) (w 0x22ec0a449478c16 0x324a5c35b1293 0x1e243a1494d83f6 0x1a743c2494f8f0e)))) (q (q (q (w 0x254e3a4874692a3 0x255e29589558e0e 0x1c9a392c7710e49 0x103c393c6e90e92) (w 0x254435d49598472 0x256e46d852a92a3 0x25763c387890e05 0x257e07d80ff0019)) (q (w 0x3e44b0c0fd0019 0x25963c8873492c7 0x1a6437c49678e82 0x25ae3c486f492d3) (w 0x25a439d496d8d7a 0x258c4af882e92d3 0x25c64b2878492df 0x2a24b9c95706b5))) (q (q (w 0x1a5438a40a98d5a 0x1052356c6cf06d2 0x14241b84975870a 0xf1c26e45098a1a) (w 0x118425349778a06 0x1b9e34b86e692f3 0x8e24bdc7050472 0xdc2371c69d0dc6)) (q (w 0x424006497d886a 0xc124c0c10512ff 0x1e44398498384fe 0x21c430e88a48e63) (w 0x1aee47b86ba930b 0x261e2e7869b0ee9 0x262642f861f102d 0x262e41f862b1029))))) (q (q (q (q (w 0x26363f6862b0fe9 0x90a4c7c69b0dd5 0x18ac413499183e2 0x26560d382e29327) (w 0x1d024cbc50306e1 0x1e243c349998e62 0x1a6634c86c08f0f 0x542360c91910c9)) (q (w 0x97c0c64919820e 0x266e386836884bf 0x20b6416861d1071 0x26763fa861d1001) (w 0x267e3f6861f1001 0x1a560c286950d9d 0x1b3e1b482a50e2a 0x97a4d0c3d509b9))) (q (q (w 0x1b1c0c2425f84ca 0xc5c023831484cb 0x8e446e87408d8f 0x26964aa835a9347) (w 0x12a24d3c10b02a9 0x40c00649a988c6 0x7f412049ab820e 0x26be0838154935b)) (q (w 0x212a4d8c1fd0b39 0x21324d9c84d0c32 0x221a4dac8150c3e 0x212a4dbc81d0c3e) (w 0x3241fc83f0c46 0xa443e649b98146 0x26f64a7852e9377 0x17da4dfc3d50019)))) (q (q (q (w 0xa3c00649c18c16 0x27162a185989387 0x1c824e3c97b06b5 0x272e3a089c98f22) (w 0x1e2439b49cd881e 0x27462a185fa939f 0x1afa4e9c37b0831 0x275e20789d58e4a)) (q (w 0xf5426b49d98292 0x27760d3856293b7 0x12c4efc1a7048d 0x278620c84170722) (w 0x278e19383250fd5 0x279641983250fc5 0x90a4f3c8b30291 0x243c0a449e983f6))) (q (q (w 0x16f42cd49eb8472 0x12a22cdc3c903e6 0xa1418a445b88b6 0xfc422849ed866e) (w 0x27be20c841b0756 0x21ca4f8c6970edd 0x27ce3f0888909de 0x27d6110822d0b39)) (q (w 0x11424fbc3fb0b89 0x1d6a4fcc36d06de 0xe2420c47918f22 0xcb40f2830693f7) (w 0x27fe129835c93fb 0xf82500c97b06b9 0x10c03d4a0387e2 0x281e461875a940b))))))) (q (q (q (q (q (q (w 0x136c26f83f307bd 0x282e14783169413 0x283632d895d06b1 0x283e40d819310e9) (w 0x53a508c7910f09 0x2fc0064a1381e2 0x25fa50bc0c5142b 0xc5a4bfc09d018a)) (q (w 0x63250cc2af056e 0x1c041ac4a1b843e 0xd644a18304943b 0x28860e7818c943f) (w 0x288e122824703de 0xc5c18e8221040d 0x289e3c08684944b 0x28a60c280050d8a))) (q (q (w 0x8ea0f0c1e103ce 0x22ac1ad41e783ca 0x1a140024a2b846e 0xe8c1c846858d0e) (w 0x30c05e800c8d0f 0x1a743ad858c945b 0x28be3c3876c8eb7 0x105a518c0250831)) (q (w 0x822343c41b0d0e 0x1e243724a33843e 0x91237ac6f5146b 0x1f3a519c2471466) (w 0x250c18342eb85d6 0x20e40f28810946f 0x28e6025800c9023 0x3251dc43d06e1)))) (q (q (q (w 0x1a6c37d4a3d813a 0x1bee37987848d37 0x28fe02380490b3d 0x29060ee85a10b31) (w 0x1c82521c3d30835 0x1a5c382472191ee 0x95c11a46978ede 0x23de27f89968edf)) (q (w 0xd0c0c6499789ae 0x43426d4a45867e 0x29263b8875e948f 0x29362c88a4b8dee) (w 0x293e11082270485 0x91a528c1c70485 0x7942c74a53808e 0x163c525830694ab))) (q (q (w 0x295e15882969497 0x1d72485c90b046d 0x1e04395475d946a 0x1e0438d472b8e1a) (w 0xda41e0870d0e37 0xea41d381da946b 0x203c12987ac94b3 0x296e1188255101f)) (q (w 0x1972407c799101d 0x185c2fb4a5d8b46 0x12a41d2838e94bf 0x2940064a61895a) (w 0x299623084de94c7 0xb72533c5a30b99 0xe1420d4a698532 0x29b627d837094d7))))) (q (q (q (q (w 0x1f62537c4f909ad 0x11c0a84a71865a 0x9c2564a738486 0x12141b84a758046) (w 0xfe449e84a914ef 0x29ee1bd841494f3 0x12aa53ec18b04f9 0xecc1b846cb8d96)) (q (w 0x12f41b843b3890e 0xe1c2564a7f8972 0x2a0e13f82e29503 0x20a2542c18705f9) (w 0x11fc1b84a8783ca 0x2a2e27c8a6c9513 0x9e613d818704f1 0x25f213dc1ff048d))) (q (q (w 0x242c2e6497d8876 0x1bae4c386ea951b 0xb744c3c1c9035d 0x1972548c2e3151f) (w 0x1c3234ec69d0f0a 0x1c361b48005144e 0x19ac513c2bd0c2d 0x2a5614882e29527)) (q (w 0xc72224c44906e1 0x1ab40c24a978522 0x2a660ba81508d5b 0x2a6e33582bd069d) (w 0xe3254ec0a101a1 0x26942944a9f874a 0x146c1b7851c9543 0x1476219852c8a37)))) (q (q (q (w 0x632551c7490ee5 0x11842544aa58392 0x2aa624585f4954f 0x1052555c45d09b6) (w 0xe942544aad87a6 0x1743cd4aaf895a 0x3240064805900a 0x90c4074ab18182)) (q (w 0x874356480f8492 0x2ad646d85289567 0x2ade26f83f309b5 0x1af255cc2910bf5) (w 0xe8c2b14abb8f12 0x1241ef4abd875a 0xd621efc4db09ae 0x42c18b4abf8666))) (q (q (w 0x131c34e87349583 0x10344e585268d3b 0x168c2c54ac3884e 0x841d4802e958b) (w 0x2b1e24b85288043 0x22dc39bcabb0e6d 0x133255dc0e9099a 0x1ce2564c3bd01ba)) (q (w 0x1644263875f0ee2 0x7c40c6475f877a 0x2b2e0d4819d001a 0x2b3615a82bd0629) (w 0x51c567c8db0a59 0x2b4e06d814495a3 0x2b56444866f110d 0x2b5e1b8845707b9)))))) (q (q (q (q (q (w 0x133256cc3850959 0x88c2fc4adb89ce 0x2946528824695bb 0x2b7e3408673069d) (w 0x14a2570c049082d 0x165a571c4cb12ce 0x2a8c3a34ae58b72 0x2a8e12d85ca8e8f)) (q (w 0x1722573c2910bed 0x2a8a574c56b0862 0x3dc0a845718ae2 0x14b44e5840a9547) (w 0x2b3e567814495d7 0x132576c4270b91 0x80454b4aef80a2 0x6842bd855e95e3))) (q (q (w 0x2bce211852c8af7 0x80a57ac7430a51 0x1c541b44af7844a 0x2be64ae865c8e2b) (w 0x2bee2e282250b3d 0x80a57ec2011251 0x51257fc2970016 0xf5c0064b0191b6)) (q (w 0x1d2c3848abe9607 0x2c1e0ab8150960b 0x2c2625380250951 0xc12585c3870835) (w 0x62c2e24b0d865a 0x2c241c784a6961f 0x2c4e21385cc9623 0xb7458ac023035d)))) (q (q (q (w 0x62458a4b1785b6 0x24d430b82db05ba 0x2c664b3852a962b 0xb8258dc2f70319) (w 0xbcc16d4b1d839e 0x2c8605082dc963f 0x157a591c2af0319 0x2c9e2bf8b258342)) (q (w 0x2ca630782890bed 0xe32388c71106d1 0x1592595c55f004e 0x23c42b24b2d8712) (w 0x191c16e48f18aba 0xc260748308965f 0x2cc61e684fb09ad 0x17e2599c1cd0b05))) (q (q (w 0x133259ac60f0512 0xec1e24b3781d2 0x1c4e38983688077 0x17d259cc3cd09ad) (w 0x185a59dc5fd0a7e 0x2cf62fa85fb056a 0x14aa3bbc7770c11 0x17c59fc40d1396)) (q (w 0x1cae39583689683 0x1cea4e6c9cd0a59 0x43c26f473b8e92 0x2c8e10f8b229687) (w 0x2c4239ac8c30e69 0x2c1429448c38972 0x165c02583dc960b 0xcec18b4b458b32))))) (q (q (q (q (w 0x2d2604f800c968f 0x12a25a5c385094d 0x1bec32d4b4d9692 0x2d4602f8146969f) (w 0x275e02f89d7028d 0x2a4a49dc1cb1275 0xd444074a938916 0x1a463488004901f)) (q (w 0x12349c6930009 0x1a2c00246898d12 0x1634680048d17 0x612346c6c50309) (w 0x1b340c246c58d92 0xab637882ac830b 0x18b21b4c70f06d1 0x1dfc31646c98ef6))) (q (q (w 0x1ad63c486b48c5b 0x1ada353c7710d4d 0x1c2c35546b78e92 0x1ae638586b88d57) (w 0x1b42366c7810e99 0x1e0436c46d18f02 0x1bc63c1874e8db3 0x1c7236dc7830db5)) (q (w 0x1e0c344470b8f06 0x9963c182648d13 0x1a2a1b4c78306d1 0x1df4362468b8efa) (w 0x1c3e3be87108d8b 0x1a42002c7690009 0x1cfc38946918e7e 0x1a9637f86a48e23)))) (q (q (q (w 0x1b8236bc6ff0dad 0x1bfc34946e18dfe 0x1bfe22b8a6e8d27 0x632389c00713c1) (w 0x183c0c6471d8582 0x1d2606f8b0c8e7f 0x19623a6c2d31281 0xc941ac474f8df6)) (q (w 0x1dc602382068ed3 0x1dee00480a11521 0x1732180c3010b1d 0x1cdc0a3477d8d2e) (w 0x1e0623f8aa88eff 0x1e0e2fb84810bf5 0x10443c4c9d5028d 0x278606a81509283))) (q (q (w 0x52405b80b30d25 0x29be1988694816f 0x1332554c1070019 0x13bc06f865d12e2) (w 0xdd43864b0d865a 0x6ac006437586ee 0x2d4e079815086ef 0x2d56193869706b5)) (q (w 0x11a25abc9f10b99 0x29c2344b598142 0x2d7630b85f896b7 0x17e23bec77d06b5) (w 0x2d8613f8b5f88a6 0x4523c4c7890819 0x2f416e4b638012 0x30c0064b658526)))))))) (q (q (q (q (q (q (q (w 0x235613f88d496cf 0x12b25b4c38b0019 0xe2c2564b6b88ca 0x2dbe384835896db) (w 0x1a725b8c9710995 0x132a5b9c5a3077a 0x2dc432d4b758e6e 0x132a5b8c32d01be)) (q (w 0x2dde32d87490bce 0x6325bcc8bb06b1 0x8942e24b7b84e2 0x2dfe57d859696fb) (w 0x1d5a5c0c0af0955 0x1c443b34b838e22 0x13bc5b847678b62 0x16bc2d686ac96e3))) (q (q (w 0x1ab62d586ac970b 0x17225c3c7870cb1 0x2d3c3a44b898b46 0x17ae27785eb0bc6) (w 0x2d3e1dc80d509b9 0x2dda5bfc3d316fd 0x173a5bbc4ef01be 0x132a5c5c35d0d2e)) (q (w 0x1dea5c6c0dd09de 0x264056477b814e 0x2a8204cc13f0276 0x1cac22a4b8f82d2) (w 0x2e46211841f0e57 0xde25c9c3bd098d 0x254c2934b95802e 0x5c3498718972f)))) (q (q (q (w 0x144c28a83709733 0x2e761b784c29737 0x195a5cfc1dd1389 0x114c2534ba18b46) (w 0x201c2638ba386e6 0x129c050846c974b 0x1d942d84ba78956 0xdfc2bc855c8b63)) (q (w 0x2ea61bf855c8ecb 0x102a3b2c5430ec9 0x2cf25cac40d172a 0x181432b4bab8a86) (w 0x2ebe2a18596975b 0x184630884590be9 0x325d8c6130bed 0xf342cb4bb38142))) (q (q (w 0xec2054bb58b6a 0xfdc03e403b881e 0x2db60648b6c976f 0x121c5dcc3a50985) (w 0x2eee06085f9095a 0x129a5dec6950eb1 0x253c2944bbf86fe 0x25542944bc18cb6)) (q (w 0x3fc5324bc386b2 0x2f1e1ec84dc978b 0xad40c64bc9821e 0x15941d3855e9797) (w 0xc741a18206979b 0x2e3e1928b8e979f 0x150c5d783f31689 0x2f4e1c584aa97a3))))) (q (q (q (q (w 0x5125cec36b1739 0x3f418c4bd592b6 0xb725ecc20117af 0x3544c14bdb8146) (w 0x24ca5eec4db0bf2 0x196a5efc25b05da 0x96c1ab4be1863e 0x181c3028b8505da)) (q (w 0x1722176c65d0cb6 0xdfc5d346058b5a 0xadc5524b8586da 0x2f9614882da97c7) (w 0x1de25bacb750289 0x14041b847798d2a 0xffc5be4be78a0a 0x2f4a5bec5970b3e))) (q (q (w 0x3142554be9818a 0x2fb638d899a97d7 0xe042554bef8076 0x2e0e5c185748703) (w 0xcb4295894f0cb9 0x9c0d64bf189ee 0xa625f9c55f0aba 0x2fd617182e1055e)) (q (w 0x12aa5fbc0c30356 0x165a5fcc37f0982 0x12ec1b84bfb8b6a 0x15f42ae4bfd8982) (w 0x2ea62be8ba897ff 0x149a600c0c917a5 0x22a2601c4f10962 0xd62454c48507f2)))) (q (q (q (w 0x3ec26d4c05864e 0x3026193835a980f 0x32572c3cd15c9 0x8c0654c0b821a) (w 0x1a3436c81ea981b 0x30462b3855c981f 0xb8a505ca0b0019 0xaf430a4c13851e)) (q (w 0x1435780ba982b 0x173a05dc069000b 0xc9c55046af96aa 0x305e142818c96ab) (w 0x259c2664c198342 0x2cbe59785f69837 0x2e9260ec4670bf5 0x2dba5d2c9c912ca))) (q (q (w 0xfd426b4b6f863e 0x254c3b04c1f87fe 0x308e1fc83709843 0xc5a612c0ad0279) (w 0x109c5c44c278522 0x183c14585f89853 0x17d45ad85f69857 0x30b61488b1696b7)) (q (w 0x32a617c1430995 0xcb45bb4c31800e 0x30ce0b6815096ef 0x157261ac1d30b05) (w 0x11f44584c37870a 0x30ee1e483709873 0xf0a61ec3870831 0x22c238dc99b0e36)))))) (q (q (q (q (q (w 0x194261fc48b0902 0xaf418b4c4185ca 0x31163a385cc9887 0x2e9a623cbe709b9) (w 0x105a624c36d06f6 0x121461c4c4b87ae 0x2fee1e48bfa9873 0x1a52626c36d0a31)) (q (w 0x1bb2627c25904b6 0x12843284c51853a 0x434087800c98a7 0x315e1dc841698ab) (w 0x29da3bbc7110eed 0x1de43044c5987e6 0xaa423b87768c13 0x119406084a88553))) (q (q (w 0x316e30685f48ef3 0xaa432b4c5d88b2 0x43426f42a98cba 0xf244664c5f88ce) (w 0x318e1e4841498c3 0x29ea21bc4371475 0x1194254443d887a 0x29ee1c284189477)) (q (w 0x106c632c04902a1 0x31a614a831c98cf 0x17da635c3f31511 0x1d1c2964c6d84fe) (w 0x162a638c5c918df 0x7a42c843c18782 0x31ce0d58b2c83d3 0x158a603c467180d)))) (q (q (q (w 0x31de0d58c758712 0x2d2a63cc47d08d9 0x31ee1c284ab0142 0x31f6052809d15b1) (w 0x31fe2ae83b111e1 0xdc25ffc37d17fd 0x1d1c2e74c8187f6 0x3216219851d1907)) (q (w 0x53a643c929062d 0x25a41834c89817a 0x323613f82da9917 0x31162198c450a39) (w 0x323e1d881d30b09 0x23c2648c0df0995 0x2c3c30b4c938a86 0x8c5d9465f8cbe))) (q (q (w 0x9140d48544961f 0xe1c2554c9583fa 0x209c1a287d4992f 0x90a64cc4e709d2) (w 0x2d5264dc59d0baa 0xe144064b5589ce 0x22c0544c9d923e 0x6f410a8479054a)) (q (w 0xd6c08f811d0996 0x1c2435c896506b2 0x2a6192874b0e82 0x8541f584790d9d) (w 0x85608f811d037a 0x2a82152c4f71609 0x273235cc33309ee 0x12a425684af06e6))))) (q (q (q (q (w 0x2c160fe831c8d9f 0x327e27389571811 0xf82650c5430b3d 0x1972651c41b0872) (w 0x11f447a4ca5865a 0x329e54083870956 0xc7257ccaf91811 0x1a5c5334ca98402)) (q (w 0x32b645582369957 0xd04657c33d0319 0x38407286929963 0xd64153865a9967) (w 0x93c3464cb5865e 0x28dc6044cb78496 0x39c3484cb9864e 0x142c1b84cbb81c6))) (q (q (w 0x13a45c74cbd8a1e 0x3306158831c997f 0x13a45714cc38632 0x304629f8c10998b) (w 0x331e243847d0be9 0x33261a383490319 0x332e0b58253193d 0x306e0748c1b0a4d)) (q (w 0x90a666c543198d 0x11f42344ccf84c6 0x29b62428a6c99a3 0x334e26e80a509ad) (w 0x54266ac19d0abd 0x336607a8cd782e2 0x131a5acc47d16b1 0x33762948cdb92ce)))) (q (q (q (w 0x337e2cc83f507b9 0x272c2064ce18b3e 0x338e14a83169397 0x1f404081d10041) (w 0x2ebc2a18afa8043 0xa2c30785f695f7 0x18f631e865699cb 0xc52673c19d0481)) (q (w 0x27f2674c3190146 0x3740a34ceb81be 0x33be1be837099db 0x2972678c1670fa5) (w 0x33ce19689fd0df6 0x8e267ac8f709b5 0xf5420d4cf7831e 0x10cc4de8a5c99f3))) (q (q (w 0x129c58784aa937b 0x1bae375823899f7 0x242e53381e51215 0x33f61b8848509b5) (w 0x2fc67fc10502a9 0x340e51b835a9a03 0x89c682c2b1069d 0x342663c84aa9a0f)) (q (w 0x137c26e847f1845 0x9b6136817e9847 0x17ec2fa82b5052d 0x280e50184189a17) (w 0x8940c64d0d8836 0x34460238a329a1f 0x2982365c6cb0831 0x11842fd4d1388c6))))))) (q (q (q (q (q (q (w 0x17d415a85fa9a2b 0x83c5144d1788c2 0x345c14b85fa9a33 0x2adc67e4d1b88c2) (w 0x9746558c0899fb 0x34760d382e09957 0x7240258a6b0361 0x24520d8c2450486)) (q (w 0x106420b83850096 0x15940e681ac9a3f 0x1bd41834d218aba 0x349606281529a47) (w 0x5941ad4d27801a 0x11f42554d29864a 0x1e9a695c3871502 0x9541298883088a))) (q (q (w 0x34be1ff85c49a5b 0x165a37ac6f50605 0x163a57bc59f15ee 0x2fc0a7475d8eba) (w 0x34ce1d885629a63 0x308a69ac3850ac9 0x34de20d84170746 0xdc269cc10902a1)) (q (w 0xe146904d3b86fe 0x6240e48a689a7b 0x28a2534cbf5035e 0x14ba0c8c1950322) (w 0x33ca0caca670e8e 0x95c3ce452f89ee 0x1b6636c868c9453 0x2b6269fc3f908a1)))) (q (q (q (w 0x1b2e1c28a6b0d96 0x350623e849f11e9 0x158a455c8ab0469 0xe9c2554d43870a) (w 0xcb43f34d458762 0x19ae3358c149a8f 0x3056112822f0099 0x33f26a4c22d0b89)) (q (w 0x352e25684a906fe 0xdc26a6c37f0955 0x141c26e4d4f92ee 0x942b24d5181ee) (w 0x1c00580d09aa7 0x2f3e5e783169aab 0x2d0c235847f09b9 0x315e20e8c569aaf))) (q (q (w 0x8d4181818f1919 0x2d22646c98f0d36 0x356617082db0186 0x21fa235c47f08d5) (w 0x2842fc4d5b8326 0x357e0c78a829abb 0x2b9a6b0c3a70721 0xfd42cf4d638c16)) (q (w 0x1ac3cb4d658b32 0x1743d04d6780c2 0x215a6b3cd670fe6 0x173a6b4c8170c52) (w 0x21543d38d6b8856 0x208c314888c9adb 0x31c62138c709adf 0x35c642286291029))))) (q (q (q (q (w 0x14b26adcd5b1039 0x1f024e5c4271396 0x35d63dc8d738c56 0x1e7a6bbc3330fc1) (w 0x35e642187f102c2 0x35ee1e684fb09b9 0x1f1c31386291031 0x35f631387c09033)) (q (w 0x139c3e84d7f8f8e 0x1f1a6c1c7c31b03 0x361e3dc8d858c52 0x20ac3f980db0fb5) (w 0x362e27b85289b13 0x218a6c6c5b70b31 0x22326c7c81b0c56 0x18a44134d918c4e))) (q (q (w 0x18a43fd4d939126 0x109c2064d958fda 0x366612a883c9b2f 0xc626c8cd9110d5) (w 0x35266b285991a92 0x366e1d583ad0ca1 0x367641e806b0fe1 0x11b26cfc10b0639)) (q (w 0x10326d0c4d308fe 0x7bc0c647218e42 0x17dc3c189349b47 0xabc16882fa9b4b) (w 0x2f341c642fb8392 0x36a62a185649b4f 0xc526d5c5430abd 0x7241204dad856e)))) (q (q (q (w 0x34441234daf839e 0x36c623f84689a23 0x36ce12381f31465 0xc626dac5bb0b31) (w 0x36b26dbc1ef149e 0x10cc42d4dad855e 0x13a43f54db98852 0x26ac4184dbb89ce)) (q (w 0x36fe177818c9b7b 0x370625486470be9 0x1032529ca5302a9 0x1d4c2a04dc39392) (w 0xef420546958d2a 0x371e1de840c9b8b 0x34c26e4c46514c1 0x9c6844d318206))) (q (q (w 0x3140aa4d0994ea 0x37360d282e29b97 0x21f26dfc2f31b7d 0x36ee6dd87df09ee) (w 0x286a6e7ccc71679 0x28645524dd1839e 0x33860fe8ce0954b 0x6325afc5fd16bd)) (q (w 0xdb428f4dd39b5e 0x36ec4f94dd586d6 0x338c05285f893e7 0x375e2d187fc9b77) (w 0x37662548b090195 0x11220cdc19b0489 0x17442254449888e 0x9122e8c3fb075a)))))) (q (q (q (q (q (w 0x98c0c64ddb8046 0x13726efc2691bbb 0x165a6f0c3d901fe 0xaa6f1c5990096) (w 0x113a008c39f0022 0x14aa015c44d06d6 0x724122444d884e 0x124088444f839e)) (q (w 0x37961de84cc8223 0x136a6f3c5770ff5 0xec42c24de98202 0x37b632781d71bd7) (w 0x1bbc0cb81830505 0x5404986910daa 0x8d411b8303060e 0xd5c38088dd0de6))) (q (q (w 0xdc183428383ca 0x1bbe46e86f3046e 0x7941ab82830e02 0x1bbe0f286ee8507) (w 0x1fda6f7c1e50b19 0xe9446b4df189ce 0x15fc2af4df38762 0x37de18f813c9beb)) (q (w 0x7cc6fcc58517e5 0x242344dfb830e 0xf640064dfd871a 0x380632582e09bff) (w 0xdc2701c36f07b9 0x45a702c5b50af2 0xf4c20b4e078092 0x382e22184169c13)))) (q (q (q (w 0x1f3c706c4b50f89 0x160c2ee82429c1f 0x383c3e04e11875a 0x38561de889a9c27) (w 0x2c4270bc0c10019 0xa6270cc4a7074e 0x386e17082db013e 0x90a70ec1990319)) (q (w 0x18a46f34e1f83fe 0x9124cfc7ed133e 0x24ba6f3c1d3039a 0x177c1214e219356) (w 0x22b22efcae1008e 0x2d22711c36b07c2 0x389618b831903f6 0x1fe2713c1bb1705))) (q (q (w 0x2496492879702d6 0x38a64118427102d 0x14b2715c1dd0b39 0x5a44b94e2d884e) (w 0x12f45364973864a 0x2d662508b5894db 0x3682335c48b0cd5 0x24946bc4da1814a)) (q (w 0x35e670687c0924b 0x333a008c1b90021 0x3246e64e0d83e6 0x2fde0048bf69b9b) (w 0x347a0d8c0070361 0x5a435c4d1f800e 0x33c00480d28d73 0x34e2608c48819f))))) (q (q (q (q (w 0x17aa624c2951b75 0x37c05445eb865a 0x170e11285c28153 0x2fd252fc78314bd) (w 0x8c0a94dbb834a 0x235c2a18b2a9c5f 0x38c66f3818c9657 0x34da5b1c00716c5)) (q (w 0x254c2944e3387a6 0x218421487b09c6b 0x38e61de8b0c9c6f 0x12aa71dc2b105b9) (w 0xbc458d4e3d871e 0x38fe3c38a5c9637 0x3c46444e418e86 0x2f414982e29c87))) (q (q (w 0x391e2d1858c9c8b 0x388e6868e230721 0x90a724c04b0d0d 0x2f342c24e4b808e) (w 0x17cc2a34e4d8abe 0x165c02582029c9f 0x2ef42ba4e518b32 0x35640d2800c977b)) (q (w 0x1e9c21588549ca7 0x16646b285c49cab 0x369e6d385649caf 0x1a1a5edc0bd17b5) (w 0x55272cc00707ae 0x396e7298a2d17b6 0x39762a485f309bd 0x311272fc0bd02a9)))) (q (q (q (w 0xef42674e618b46 0x39961de85909cc7 0x44a733c0f302fd 0x25c432d4e69813a) (w 0xed40174e6b971a 0x39b607c800c876b 0x62c4f68771062d 0xa446d24337866e)) (q (w 0x297c0d0854493db 0x39c61488be51cdf 0x332739c50f14fd 0x71c5f24e75804a) (w 0x240c0384e77985a 0x39e624086149207 0xb0237ec68f0df9 0x2082160c4830902))) (q (q (w 0x39ee2d085a31362 0x17d273ec1fd0485 0x11845844e7f88c2 0x36406b86929d03) (w 0x366720844c81af 0x40426e4e4189ee 0x29745178a669d07 0xc641a08c16945f)) (q (w 0xa141894e85863a 0xee42ce4313867a 0x3a2614883149d0f 0xa445f2802305b9) (w 0x67c60b82dc9d17 0x1d1c5334e8d8046 0x3a4662787149d1f 0x12a425683a514ed))))))))) (q (q (q (q (q (q (q (q (w 0x385e6e68e1694ef 0x1514749c38b0ac5 0xa4414286149d2b 0xc4e07e83128c2b) (w 0x166274bca4f0629 0x1e5a74cce570452 0x30416e4e9b84ae 0x3a7e0d382da9d3b)) (q (w 0x306616e8c1905c1 0x2d7e2658b5f0cb5 0x3472750c0c905c1 0x36b46e94ea3818e) (w 0x3a9619f83169ba7 0x2992621cc4315cd 0x32753c0470096 0x126c0a44ea998f6))) (q (q (w 0x33a60f78ce89d57 0x21d2756c28705b5 0x36c3ef4eaf8c42 0x3ace0a388af1d63) (w 0x248a75ac6211065 0x1f923aec1e50eba 0xc0c18281e501b6 0x3ade75986bd12d6)) (q (w 0x21ca525c1e51495 0x103a75cc855077a 0x188444545538aa6 0x3ac244bc8971d77) (w 0xef455d4eb181d2 0x2a265448b089d7b 0x1f043118627111d 0x3b0605c87c09d7f)))) (q (q (q (w 0x207e3108625103d 0x1ee2761c1670f25 0x18643e64ec58c4a 0x2092764c7cf1d8f) (w 0x3b2e76388a30c4a 0x1f4a766c619110d 0x1f5a767c0df01d2 0x3b043dc4ed181ba)) (q (w 0x20846e388169d83 0x8dc48788ae9da7 0x8dc393840c9dab 0x3b5e30c88388e4f) (w 0x1eca76ac05d1da9 0x29dc26d4ed981be 0x25e276dc461156e 0x386276ec3a70762))) (q (q (w 0x155404f800d07aa 0x1e0474089790bf2 0x3b741b88c590916 0x136c55b8edb14ca) (w 0x1ac4724e1988c2 0x1ac2084edd889a 0x167c727831c9dbf 0x393e5a1810f0402)) (q (w 0x36d2770c28b1761 0x165455c4db583ee 0x43462f8467063a 0x27b43228ae698bf) (w 0x3b960fb8e889dc7 0x2412773c4871269 0xd6a774c46114ea 0x175474c4eeb84aa))))) (q (q (q (q (w 0x251416e45d58b32 0x357416e49458186 0x2d246ae4eed8526 0x100e20185c49abb) (w 0x3bbe2a881bb0ae9 0x27aa778c06b10a9 0x16428b4ef380d6 0x279a09cc139026a)) (q (w 0x212277ac25300ba 0x211a77bca5b0f32 0x9da77cc89b1266 0x168c6f74efb839e) (w 0x1f40e882769bdf 0x7d474441d18102 0x13bc7354efd8672 0xa442fc4e6b8666))) (q (q (w 0x3c0604f84a89dff 0x1332542c18b1509 0x8a40404f039916 0x138409d4f05845e) (w 0x3c2652887b69e0f 0x3c2e074805d028d 0x1c42786c1e51da9 0xcbc5374f0f89e2)) (q (w 0x1816216860494df 0x2b32788c2951839 0x99c0c64f13808e 0x13c438a4f1584c2) (w 0x17f46364f1789ea 0x3c661ec859e98db 0x297c58782011599 0xa4455c890917ca)))) (q (q (q (w 0x2bca484c9ed15ce 0x13d47874af3896e 0x1bd637a82349e1f 0x1a5278dc5e11c35) (w 0x2cb22ffc5ff0c0e 0x69c12246078352 0x2cb60e18bbc8d2b 0x8d411b8015032d)) (q (w 0x17241ce852c802b 0x74c34a4f1d8862 0x3c7e47981a71c9a 0x3c3c31ec63d0a4d) (w 0x13c42138a349e43 0x3a5a51ac4e709ea 0x3c7451a4e9783f6 0x27c44a98a5d14ce))) (q (q (w 0x1c0c38287070f0e 0xc5a51ac5a306b6 0x52791c9291cda 0x512368c68d0da2) (w 0x18d432c4f25815e 0x2e7e2d08b9e9e4f 0x14aa2d9c3ed0b65 0x1c641bc4f2989ce)) (q (w 0x2eb238cc69306f3 0x181421887111e1e 0x18163c2876b0b92 0x18142e3856f1e41) (w 0x24dc0c2456f8f0a 0x1e444a987850ade 0x9342d18def0ec2 0x15be1ec8e4e849b)))))) (q (q (q (q (q (w 0x2c3a2e3c1a50489 0x36340c6460587aa 0x1e3431d8e34975b 0x2f0a506c65b141a) (w 0x283650686350c66 0x1e441838b4f0b21 0xf5420b45918de6 0x39607286849787)) (q (w 0x150c6fac19d1be9 0x16c636285b09c9f 0x11a2790c25d1ad5 0x2d7a795c5fb0f06) (w 0x3ca25afc787139e 0x2d43424f298866 0x4c1cc870c9e5b 0xfac019847b0112))) (q (q (w 0x514294852b0cb6 0x1e1408f811d028e 0x1bcc35b869912a6 0x36c27b83050df2) (w 0x139c5ea4033865a 0x10b474843eb81d2 0x3a4639b8ac88e1b 0xc12797c4e91921)) (q (w 0x105a798c359058a 0xc0a69fc8ad1a7e 0x237437982350596 0xb1416386f49e67) (w 0xc9c79987011266 0x39607080e48deb 0x196a796c0b11e59 0x7403d4f3389ce)))) (q (q (q (w 0x3cde12b8a669e6b 0x3ce603380630d21 0x17342e5839b0ae9 0x8da79dc2130436) (w 0x3a45af4f3d921e 0xef47814f3f89ce 0x3d0e6d282dc9e83 0x34da7a2c5431b4d)) (q (w 0x3cfa7a3c59f008e 0x2cda79fc0e91306 0x7cc2ce4f49877a 0x87c114859c9e97) (w 0x1bbc51a858e9e9b 0x1c043c881e50b46 0x1bbe193825506b6 0x2c5a51ac1e50605))) (q (q (w 0x31427a7c18d0512 0x24e18383030126 0x2c92436c61910d9 0xa245d84b2583ae) (w 0x3d4e31c85ca9ea3 0xb6a7aac01901c9 0x22ba158c2b1056e 0xef452a4f5780d6)) (q (w 0x3d660cc8e1a94ab 0x248a7adc5510471 0x3c2a691c1e51a46 0x228a7aec4e7156a) (w 0x14b27afc61d0c46 0x7ec5eb4f6191ca 0xc74110834e97af 0x243c11d4f63862e))))) (q (q (q (q (w 0x2d7c35e4f658292 0x3da612287b69ecf 0x2b8c29484991601 0x124c24b8b749603) (w 0x3aac2074b019602 0x1d2c3a086c31392 0x125c24a89d896eb 0xcd24eccb750a5a)) (q (w 0x10c09e43358dfa 0x2dd602e894a8dfb 0x1f6a2dec5bd0b39 0x7dc2de4f6b8666) (w 0x2dd61298b749edb 0x36e43d084270f59 0x3dbe2bf85629b73 0x18527b8c0671975))) (q (q (w 0x9841214f738916 0x1ee27bbc1ef1eeb 0xbac3de4f7985d6 0x3b0676087b485d7) (w 0x9127bdc06b0291 0x3dfe1338f7d8332 0x2f327c0cc3b0b2d 0x1845154f838346)) (q (w 0x2d5c35f4f8584a6 0x2c4e12a8b1296af 0x1e7a7c3c3d90b39 0x11327c4c83d00c2) (w 0x2bb27c5cb130e8e 0x3672576c44d0e8e 0x320c2264f8d84aa 0xef456d4f8f884e)))) (q (q (q (w 0x1ec427387a49f23 0x37c66f888029f27 0x3e563f383331141 0x3e5e3f380dd10f1) (w 0x3e6622689551201 0x33b27cdc4e10a55 0x3a45804f9d8d86 0x332e2148cca9603)) (q (w 0x3e7e42980df0fb5 0xb8270dc1a11c35 0x8e41ae818f05ca 0xd6c11983069f43) (w 0x1fa2119c7070df2 0x2f927d1c7d50c3e 0x7043464fa58342 0x27c42e541c18d0a))) (q (q (w 0x3ea620e8bd49f4f 0x3eae00380090225 0x3eb61ac89011f29 0x3a960c68c171d49) (w 0x2c027d7c0e91025 0x204444c4fb189ce 0xf0e01f83c29023 0x3ece16382c91de5)) (q (w 0x1b8e38082cf0dc5 0x3cc27dac61910b9 0x1af445c896b0e02 0x3ede1cd87769e63) (w 0x3ba7dcc1c90abd 0x25604a868b0d62 0x21ba077c10306ed 0x1512345cf5f10da))))))) (q (q (q (q (q (q (w 0x30a43ff437786ee 0x224a358c567133e 0x168c42d486d89ce 0x264c438486f90b2) (w 0x200430d87fa9327 0x226c2738876933f 0x3eee1b58c929ebf 0xc227dec15d0fb1)) (q (w 0x13a4564430983ca 0x3efe06d81469593 0x2b240ae8f9d0e79 0x1ac0ae8eb29593) (w 0x20bc42987f70fbe 0x20e40f288989f3b 0x13a44ad8cec9f83 0x21ec30f881a9f87))) (q (q (w 0x5740b087949f8b 0x3f260d68e4c9f8f 0x21ea74dce9b0ffd 0x226445287e919d6) (w 0x33b47ce4fcb9072 0x20dc0f288949f9b 0x209c30f88a49f9f 0x1ff435888029fa3)) (q (w 0x3f1c67887968d63 0x20ac03587ee99e3 0x28a651488369f8f 0x3f4e42d82570f41) (w 0x1f5a7eac15d15a5 0x3f5e7598fcd9f9a 0x3f66409861f1071 0x2a327edc18f03b5)))) (q (q (q (w 0x1f82546c1dd0b42 0x187442f4fdd82b2 0x3e4c0b08f0a9fbf 0x3c2e39d8699166e) (w 0x1ef27aec1611eb9 0x58c3da4fe182c6 0x208c30f889e9fc7 0x3f9e31187cc9fcb)) (q (w 0x23fc3e04fe98f82 0x5845bd879291ff 0x3fae73482dc96f7 0x1ed47f6c15d0f65) (w 0x3fc604f8e749fdf 0x3fce3ce8f570f49 0x3fd641b8f5710f1 0x14ac3df84290f25))) (q (q (w 0x1ebc30e87a29fef 0x3fee30e87c09ff3 0x3ff6431861d10f5 0x1eca7efcfdf10a1) (w 0x8945d74ec39d86 0x3f1c7e642259942 0x13dc3f44fcd8fde 0x3ffe248861d130a)) (q (w 0x40063ed84f710c1 0x3fda801c06b0f7d 0x3ed442f4d819b02 0x21840358cec9f6b) (w 0x109c3e54ff78fd6 0x401e29587bf200b 0x40263c981610f69 0x1ebc44f89bd1131))))) (q (q (q (q (w 0x218c3138874a017 0x21c4313889290c7 0x1fa430e87dc90e3 0x1f746758868a01b) (w 0x187441689851ffa 0x1843d24ceb9f96 0x21bc4304fcb90a6 0x40461688e4ca01f)) (q (w 0x109c48bc91710d5 0x33ac37c89530a4e 0x148c4f98867138a 0x2184437865ca027) (w 0x4ec24680aca02b 0x6ac0664135826a 0x123658b82db05ba 0x405e0bb827106cd))) (q (q (w 0x40666b38db91ec1 0x2422730c2571cc1 0xce477249098a86 0xb6c7f88564a037) (w 0x3fc60d0854305c2 0x2eac49882d71a29 0x407623085431c9a 0xb84256802714c1)) (q (w 0x51446d9006a03f 0x137c26b80d509c2 0x5dc242852091b7 0x1f429184af2032) (w 0xf7c1d9901911a6 0xf3c02284af090e 0x156c00688db12f2 0xb6c2fd85f9015e)))) (q (q (q (w 0x2db429182dd1d3a 0x1ac6c443b388c2 0x2f9c3618149028a 0x158c803837f0e96) (w 0x3b6c70c84e105ae 0x236c1e7804907be 0xa4c2308b6d001a 0x12b42ad8dcea033)) (q (w 0x406405782e1154e 0xece33d84610766 0x3240608dff11b5 0x395a46dd01f015e) (w 0x2c7c1708b491d4e 0x61c0d08b6d0a86 0xbcc46d846105e6 0x95c48548db88c2))) (q (q (w 0x2b82485c05d0866 0xb845a480af1f52 0x3ea606a81af162e 0x2b8280ccc3f1269) (w 0xa4c169800d14f2 0x13847d490190bf2 0x2c2c532867b203a 0x118433f83d31162)) (q (w 0x30467c800c9163 0x29e65b68ad9070a 0x3a044ed8b491a29 0x2cf466389310f02) (w 0x22c433d8a790a8a 0x22dc7ce48b188c2 0x401c3a586c31f9a 0x3fd2585c52313e6)))))) (q (q (q (q (q (w 0x3e727d4cff304ae 0x1b0c4b28fd7185e 0x2c2c803874b0e82 0x1f0a617c52313e6) (w 0x3eec32f4f9d9b02 0x116416e85f7094a 0x23947ce4fbb8a86 0x33241b348e59ace)) (q (w 0x5dc3df8ef30492 0xb6c057818f11ca 0xd2480b4cc985ba 0x3f362ad84ac8693) (w 0x3f5e2f984a50ac9 0x12bc296841d0101 0x21e479f88369fe7 0xdcc20784271142))) (q (q (w 0x1d047eb8ff3094e 0x22e418f896b0e4a 0x5241b386bd0d7e 0x9cc028806b02ee) (w 0x23943df8b0b1692 0x3240578b1f0cfe 0x3fce17981a105c2 0x2c2c0bb805100f5)) (q (w 0x9cc58f81cb0cfe 0x139c4b74ff591ca 0x405e06a83051076 0xdb422c84891621) (w 0xc7c80b8137015a 0x13840bb805106ce 0x9fc33f90071616 0x22e44b587411fea)))) (q (q (q (w 0x9cc03581490d7a 0x30447287bf001a 0xbcc0c480af0192 0x3ea47e948e59fe6) (w 0x1d2c4c786c30472 0x38f2585cd671f3a 0x144042893d11a6 0x19fc6178b0b02ee)) (q (w 0x71c2298459001a 0xa4c0c781cb033e 0x239416e82e1203e 0x19ec7f982f30a46) (w 0x20ec074887c91a7 0x17e42438b4a91cb 0xfc421f837108b2 0x121e1c28a6b0832))) (q (q (w 0x3f5c2b18deb1695 0x121e1c2848705ae 0x17cc585cc7f0955 0x2d72617cad9070a) (w 0x312c20d89f9094a 0x39bc58f4b5d87ae 0x2d746dc4b1f8312 0x1044f98bd500f6)) (q (w 0xd7c19d80d5021e 0x1b1c57881890396 0x24240068b171cee 0x2bc3e0867b1d3a) (w 0x36fc5f28e8b05ba 0xa44291867f2036 0x6ac46c84ac96bb 0x3bf45588a950ab6))))) (q (q (q (q (w 0x19ec52f8545031a 0xa445ae83370f82 0x13dc06d8cf291b3 0x186430d888e96bb) (w 0x37ae07f84d8911f 0x1012737c6190f5d 0xcc3f44fa980f2 0x272a7e9c839114a)) (q (w 0xe1458549cb80d6 0x20ec0f2889a9617 0x2e1430289749fe7 0x31fc47888ef1696) (w 0x18167268385186e 0x228e45186211121 0x228a70dc1891c35 0x109c7b0488f911e))) (q (q (w 0xa1419b48a380d6 0x3fd630c889e9ec3 0x227480bc6211119 0x215c310885ca033) (w 0x406e4fb859c90bb 0x370e3a084291b85 0x224a810c3850955 0x8042cf50238c42)) (q (w 0x12a45dc84aca04b 0x409e1c288f49773 0x1be2814c37f1701 0x30040064e359c6a) (w 0x40468088da4a057 0x297432b832b0bfd 0x27c43c38def1272 0x1d043a287430f22)))) (q (q (q (w 0x29e2816c5a30a52 0x30bc16e4a7988c2 0x15144f64487890e 0x128c54f502f9dca) (w 0xd1c7f75031804a 0x95c4d14347831a 0x3324d1c05d0a3a 0xb742fd800b1f76)) (q (w 0x395c72882890406 0x150c72681ab031a 0x1ecc13f80329f77 0x3eec0c5834914be) (w 0x39340c789a30f26 0x1f443dd82310a86 0xeca4d1c67f0f96 0x301c144848d1162))) (q (q (w 0x139c1a487c3031a 0x40b43c987b309c2 0x268c3e4890b16ba 0x1f443dd854b0462) (w 0x19fc3e5867b0f9e 0x34d446d88d2891b 0x22c60d085431fe2 0x18743e08a790765)) (q (w 0x1f2481684e70f86 0x1f3c2a5848d1162 0x1f4433f87cb0cf6 0x109c3df448d8f76) (w 0x1dac3e08a67090e 0x63c11a88dd0c3a 0x1f2412482db03ca 0x6347dd83670512)))))))) (q (q (q (q (q (q (q (w 0x1f443e78231068e 0x55c33f87cb0f76 0x2021a3cfef0692 0x394410180430ba2) (w 0x3fc472b8d350abe 0x2cea2e8c1a10a86 0x1f046f786591fae 0x1bcc30e8a490f0a)) (q (w 0x1f242d18a350dee 0xd9c13f831f0ba2 0x68413982e105b6 0x3fbc3c98349068e) (w 0x1f2c246815702c2 0x8c43dd87d10f9e 0x123633f867b0a46 0x20ba1a6c34d06cd))) (q (q (w 0x1f3a469c7d701ba 0x19ec76448db8c32 0x3c2a246c48d1347 0x1dcc11287c30772) (w 0x22c42e68fbb203a 0x1e4c0b0843304ae 0x19fc3e587bb0462 0x1de40068de30b42)) (q (w 0x148c33d8e131802 0x22c62a1848d095e 0x5dc7dd82730ba1 0x8c433d88b10692) (w 0x25d22e8c67f0a46 0x236a458cc7b1606 0x17444d14a798cf6 0xaac2f287768ba3)))) (q (q (q (w 0x47432d8d7908f2 0x10c435a87871162 0x1efc35e841d085a 0x2bc76e814517aa) (w 0x9fc16d82dd0356 0x13dc06d832d0066 0x1f2c2e88fed0f66 0x12bc29187bb0fa2)) (q (w 0x1e4a155c67f091a 0x1f443e587c91216 0xa2466444798f76 0x121c0c683470766) (w 0x1ecc1a485231c26 0x1f243dd87cb16ba 0x123433d84790fa2 0x1d3a1a3c67f0556))) (q (q (w 0x9fc18f8a350c66 0xd1c1398b1f06ce 0x2d742d187b302ee 0x1f443e587c90f9e) (w 0xaac33d84790f76 0x19ec764848d0cfe 0xaae31087cc82ef 0x263c4e485530471)) (q (w 0x35ac1a3c7750ed6 0x9c0d7434984ae 0x19ec0bb88ce8767 0x61c139834c82ef) (w 0x10cc53342738312 0x5de0bb87b4869b 0x24e449b824d0da1 0x1e444c7876b0f0a))))) (q (q (q (q (w 0x7942d18def0ec6 0x404429f85430f92 0xbd43e782c30a96 0xbcc177818d0416) (w 0x19fc3e587bb0fa2 0xbd43e788c702ee 0xbd43e78ec702ee 0x1f7a0bbc67502ee)) (q (w 0x1f3a126cad3116e 0x3bf40c642ef8cf6 0x1f347d288d888f3 0x5dc11886190c3a) (w 0x121e17788c705de 0x8c4763861d11b1 0x5dc24382f305de 0x6ac79a8a94890f))) (q (q (w 0x2dec0c6800d00ae 0x3d8458f80fd01f2 0x55c1488909062e 0x3fb419d81610f26) (w 0x121c463862f1d8e 0x15e17781770462 0x2c7c19b84790019 0x157a0bbc2911212)) (q (w 0x8da177c1a103a6 0x18843e34337927e 0x15e33a805688f3 0x1ed2243c6230fe9) (w 0x384c71a405780ae 0x123629189f319d6 0x154e445862710d1 0x105a2e8c0070229)))) (q (q (q (w 0x26fc20b47f5886e 0x32345338d469163 0x10cc3f348d983ca 0x297443c490b8f2a) (w 0x1f8c31387dc926f 0x189c4de87a28fbb 0x13dc19685531b22 0x2fc2474c8e91216)) (q (w 0x36443ee89398b46 0x20da474c8e90aa6 0x23a43ce88351cc2 0x3b0c2918e1310e2) (w 0x1f9c12b88d891d3 0x224a46cc7950fca 0x1d2249fc8a50c36 0x26f63e18f2f12d2))) (q (q (w 0x3cda46cc90b11b1 0x1ebc44f889913e2 0x14b44c2861d0e8a 0x54c06388fe9677) (w 0x2d7633d805702de 0x2fc43a58b9f1919 0x14a42198257065a 0x3ffc3d787e9113e)) (q (w 0x8925bdc82d0c3a 0x34497818d0092 0xb8414481ab0342 0x2e7e5b280c705ba) (w 0x1f047098b7b1309 0x15c33f8523173e 0x2dee5ae8ec30cf6 0x27e463dcc4b0019)))))) (q (q (q (q (q (w 0x31c80f8bb91502 0x311452082349773 0x32443d24a4184ae 0x2594520879d0f2a) (w 0x14a43a58741131e 0x114c23085f313e6 0xb74170818f1772 0x148c43388df018e)) (q (w 0x3b0c33d805716ca 0x290633f8b7b16ba 0x2a9c229827f1379 0x384c0638bb905ba) (w 0x12bc3e887b30f76 0x19fc2918b7b1482 0x2d7433d805716ca 0x36e44fd88b0937b))) (q (q (w 0x1f042468b3b083a 0x123633f8ec30cf6 0x28d443b80d51db5 0x23641968749060a) (w 0x1a6c16e827f0f76 0x3fcc3b788a09163 0x263c4f888b10f62 0x36e4296874b0e8a)) (q (w 0xb741708c2f031e 0x2d9433d848d018e 0x26f45ae8ec300ae 0x239c3a4448d8cfe) (w 0x9fc61787c31f3a 0x384c06382dd154e 0x12bc3e887b30f76 0x19fc02b8523091a)))) (q (q (q (w 0x12365ae8ec30cf6 0x1d263a489691921 0x27cc3dd87b30f86 0x9fc2298461127e) (w 0x31c49882dd167a 0x26f424688e90a8a 0x19fc02b852316ba 0x54a246c9a30cf6)) (q (w 0x5cc5a98b6516ce 0x1d2c34d8cea8edf 0x454570841d0a4e 0x384c80987bf02a2) (w 0x3caa458c52313e6 0x54c0a882d70212 0x2e7c72681ab001a 0x356246ccb650a86))) (q (q (w 0x3c12473c00d0356 0x16fe2e085bf07f6 0x54406380471162 0x23644738d3902a6) (w 0x5cc3b7827316ca 0x19ec33f848d00ae 0x236606181529163 0x3d3c13889f506cd)) (q (w 0x384c80987be86cf 0x1a1c1b385bf0a46 0xb840a880c7008e 0x340d78d3918ca) (w 0x9cc33f867b1162 0x23641188b650ede 0x9ce02b848d02e6 0x23647218b530019))))) (q (q (q (q (w 0x9ce13989a286cf 0x4042246c0c702a5 0x42476d45bf8a86 0x22c630d88988edf) (w 0x402a474c36304e5 0x261430e8fff065a 0x16fc3dd8b3b1216 0xbd42918e130f82)) (q (w 0x9cc5ae8ec305e6 0x23a402b848d0cfe 0x16fc24688668b7f 0x9cc17a805711d2) (w 0x340828c888b7f 0x54a498c8d91a72 0x5cc46c800d017a 0xba49fc0570b7e))) (q (q (w 0xebe03d8081075e 0x5440208dbf04e2 0x236413982f3127e 0x5ce02b85bf02e6) (w 0x1a2a138cb7710f5 0x9cc17a8057091a 0x1a2a0b9c8e902e6 0x18442f427385ea)) (q (w 0x7641da42f38f5e 0x8be1178402876b 0x2d4a201c2311ded 0x27c45f45bf82da) (w 0x23a61428c42917f 0x357249fc29518bd 0xadc71d49a38012 0x29060af8b74937b)))) (q (q (q (w 0xca59dc15f1de9 0x60479d403382ba 0x2d9e0c48e7096bb 0xa925bac5430be9) (w 0x5747e142a582d2 0x5341af831682bb 0xd7e1b1829105ba 0xd7c5bbc67b0d15)) (q (w 0x2c7a1afc05702e6 0x34616810715e2 0x2d94745829102ee 0x15c1188b770cf6) (w 0x9ce139817782e6 0x54408189450019 0x9cc1488dbf1dfa 0x5cc02b835f02ee))) (q (q (w 0x42c6848e2082ef 0xa3c4978273818e 0xd8c06382e105ba 0x54c0bb817300ae) (w 0xd7e02b8177018e 0x3bf481780ef062d 0xb746df82f50672 0x31c1af8291152a)) (q (w 0x15e02b817302ee 0x3212077c0df1989 0x16fc00641738ad2 0xbd633a805682ef) (w 0x1ea219cc967200d 0x22021afc7af0c36 0xbd43e243638b46 0x15a60808b4685eb))))))) (q (q (q (q (q (q (w 0x7947e782570f55 0x1740ac8cec928b 0x200c3d8887d0fd6 0xbd634082f4963f) (w 0x21d25a3c22d1cad 0x26b25bbc7e301be 0x69c72649ad8332 0x2e7e34a87b696f7)) (q (w 0x33c43d38fdd0ff1 0x30be27385289773 0x1ea2621ce8d0019 0x2e0262fc88d04ae) (w 0x3f4c4434b8186e6 0xc145b08c9098cb 0x2c425b0c6f312ca 0x29fc5884c8588b2))) (q (q (w 0x3d62598c4611662 0x7343024c8d8312 0x181661b8d351616 0x2d7a585c46109ad) (w 0x36c1824cc589de 0xdc2675c32d1993 0x1e0459e4bbf977e 0x1b4c001819699e3)) (q (w 0xa7c0da82650dda 0xc24183823b0426 0x25ac37381e51246 0xe07486bd0d7e) (w 0x1e5a0dacf7f0319 0x5ce40087f902e6 0x632109c4e910f5 0x259c6f241db83b6)))) (q (q (q (w 0xa7e06f84e9089a 0x259e3fd8ad30fc5 0xe03580031ead 0x1eda684c28f1d39) (w 0x312c6dc42f585ea 0x406c6254d39883a 0x12c1214d4787ae 0x35761498e9c9ab3)) (q (w 0x326bccea70485 0x97c144854904f6 0xb6c34a8d1d013e 0x19fc17a81a71e3e) (w 0x3243454dbf919e 0x347412f82891b7e 0xbd40d382db0d2a 0x387c2a2425f919e))) (q (q (w 0x3412282d11b4a 0x97c1b082f50cea 0xa4c5dd42d1911e 0x223c16884650ef2) (w 0x26a2168c68110ce 0x171c16849a98182 0xb4612f836105ea 0xbd416883610d29)) (q (w 0x3f8c3f8425f84be 0x1440bd42d19fc2 0x6ba17ac08300fe 0x4b403f41af8396) (w 0x3e3411d412d8106 0x23a452f4361846a 0xa4457885451777 0xa445478a949b7f))))) (q (q (q (q (w 0x32260b68c88951f 0x38d614780c11521 0x167420b822913ed 0x27de0ff83d70486) (w 0x2fd271dc3d319a5 0x3a92730c2e3014e 0x2f92738c3190686 0xd0c0c681991b5e)) (q (w 0xcfe0fd8e89067e 0x36be73881f51d49 0x5426a7c37b1a9d 0xc7c5154e7181ea) (w 0x3a9618e831703ba 0x3bd608380fd0fa5 0x2402455c8ab06b5 0x31bc2e74ef78e12))) (q (q (w 0x1d2c31c8ef698df 0x3bde12a852d18de 0x18ec2e786971201 0x211277ec2550c6e) (w 0xf4c57b4f058c36 0x3cd67de87f09e17 0x12bc25a84a90f81 0x132c239871a9e6f)) (q (w 0x22dc3e144cd899a 0x3c660ff8f189e77 0x18e61ae86390b9d 0x3d3e0fe828f0639) (w 0x3cd40b481630fa5 0x20f40b187f29e6b 0x3d8628384da9eb3 0x3e3642281630ff5)))) (q (q (q (w 0xc1a7cece6d1e69 0x15444ac4fa59022 0xacc09e454f8a9e 0x25661498c1c8567) (w 0x38f260ec48f0279 0x11f6236836d08fa 0x3271ec04b082d 0x19c45dd4f4f9e9e)) (q (w 0xa4418e81fd0a8a 0x11f623e8a609777 0x139c7ddc3271419 0x105c2eb859c9f7b) (w 0x175e0ff83d71c3e 0x387a7e1c2691ef9 0x9022eac1ff0baa 0x248a134c2690332))) (q (q (w 0x2c6ab4fd380d6 0x282e50583190096 0x2c827ebcdb70319 0x36fc00640a7814e) (w 0x21147dd88929643 0x10526dfc9130c36 0x13dc3ec4fdd886e 0x1243434fed909e)) (q (w 0x36fc43688749fe3 0x2942fd4dbf8c36 0x11c64d4fff8146 0x5ac3c94c9b8092) (w 0x1ff46f287f2a017 0x3cd407e8f9ca023 0x404e2228c4a9f3b 0x2f0a80dc7810a2d)))))) (q (q (q (q (q (w 0xc9c79f501d888a 0x2354182502d92d6 0x235638386f906b2 0x28d2817c17102a5) (w 0x28dc694503384fe 0x27b4745503583ca 0x40e60d28a32a06f 0xa6281dc0270955)) (q (w 0x6240c382df1832 0x2a0214cc5851bda 0x2a060048d2b08da 0x17cc2b18ded05bd) (w 0x4240aa4c199a6a 0x40f60fd831c9a57 0x40fe14984650bf5 0x2f3a820ca3f125d))) (q (q (w 0x43c6ab4bcf851e 0xf3c26b4d578016 0x411612187b6a087 0x4244d050478492) (w 0x4126051892e9343 0xc1a689c0c11a25 0x9544bd504b8d36 0x2ac45b5497b9202)) (q (w 0x291a5b5c549001a 0x15244784a4788c6 0x410c1ef504d893e 0x413e12a85caa087) (w 0x1fcc3ed8ceb1055 0xf7c1ec84d6a0a3 0x28cc02384d8a0a7 0x386e5928e1a89b3)))) (q (q (q (w 0x355a82ac1fd0f6d 0xe24006505787aa 0x416e0578ad8a0b3 0x1e0459e8c6b16f9) (w 0x41762158caa98d7 0x205c410879b1026 0x1e4a82fc823104e 0x11741ef506182ca)) (q (w 0x2fc51d506386de 0x418683087b29477 0x2f1a832c25d145d 0x38fc3814bc78212) (w 0x419e1998a5c9c7f 0x20ea834cd3b12f1 0x1f5c41a883720ce 0x41b64f187baa0d7))) (q (q (w 0x1eca837c9ab02a1 0xe8c25350718666 0x41ce34b83568747 0x54a83ac1071531) (w 0xfec2cb4a15942a 0x41e64ef87b6a0ef 0x90c3db82551fc9 0xbac40a507b8492)) (q (w 0x41f60f287c885d7 0x20843ea8cf31045 0x379443e4cf3904e 0xf6a83fc89b10c2) (w 0x18a441943db87e6 0x24dc43b50819026 0x1e6c30f87ae926f 0x41fc2658936a107))))) (q (q (q (q (w 0x1a3a83fc787139e 0x32d4106872d037a 0x196c23984551812 0x168c71c420d86b2) (w 0x211c41e884f0d1f 0x1cb642487d91082 0x1ff43e9868f0ffd 0x832347c7f70fe6)) (q (w 0xc1c83f8305012e 0x1e1c4b589e31c73 0x421635e88b90e02 0x1e52843d07f0e05) (w 0x2262844c15f02b6 0x3a4265508b8c3e 0x217c30d8856a11b 0x22dc39b908ca11f))) (q (q (w 0x225419382eca123 0x1e1c38088471132 0x2aec35e88b9077a 0xc9c52e42ed916e) (w 0x2d443d587ad0f3e 0x1cf44b286c30f0a 0x2bc2548453211a 0x21d2176c0e905da)) (q (w 0x14aa849c81b0c52 0x40243e2509582ae 0x2084314888aa12f 0x3d667ac8854a133) (w 0x426e4408163108d 0x1f1284ec1631081 0x422c410509f85a2 0xc9c72a9064a117)))) (q (q (q (w 0x210c44188810f4e 0xb2404786eca0cb 0xc140de8259053a 0x1a6c6048359116e) (w 0x40543c787090d86 0x214c41e80e9064e 0x2972850c7f310b6 0x1fe41938b3712e2)) (q (w 0x220c43988811d72 0x1cec46a4eb99086 0x42743fb50a3815e 0x429684d87fca13b) (w 0x37c853c9651bc9 0x41ec6048fa30e02 0x2bc39d81dd11aa 0xc9c75e8b371e06))) (q (q (w 0xef4396868f1d9e 0x1e1452e8fe4a0f7 0x3b3c78150a992ca 0x7943db50ab877a) (w 0x37c1968f02a15b 0x37943e450af877a 0x21242138194a163 0x16ac304419596aa)) (q (w 0x3ccc32e81bd08e6 0x11ce1938cb5180a 0x212452e85a30601 0xef4263819508e6) (w 0x25943a587091bca 0x1d0c3c387410f22 0xc9c49b41958a52 0x2e5c3c644739082)))))))))) (q (q (q (q (q (q (w 0x21e42398427126f 0x21847ac90a0972f 0x2cdc7de87f0a143 0x1d044b283bd032a) (w 0x24410650b38a52 0x22dc8468327060e 0x42cc3fe884701d2 0x1b0c34d89650f0e)) (q (w 0x1d2c3a087430e12 0x24dc52e420d8a52 0xc9c0b187ff084e 0x1fc42138c1a926f) (w 0x42941de89371092 0x8362918b97041a 0x1ffa291c0610e4d 0x379249bc8791e92))) (q (q (w 0x1e444b283bd0602 0x98e13187b69837 0x150c1ff87810a3d 0x7948574f4997a2) (w 0x42ae0f290aaa14b 0x3adc7ab827f1ecd 0x1ff43f2806b02b6 0x3ade1938ecf2156)) (q (w 0x3d9e0f283271f09 0x145a855c98316bd 0x3e12857c36b06da 0x16fc69350b383ca) (w 0x370e6e1852a9a4f 0x221a85ac42900c2 0x1c1c4a9861f1b02 0x36063dc8f79180a)))) (q (q (q (w 0x360285bc123125e 0x360628d90b7091a 0x146c6c0816d1a4d 0x1f0c33b8a3b0cfa) (w 0x402e80587c49b03 0x55c51d851b1a4e 0x22644088f409a4f 0x19f46938d809e83)) (q (w 0x349e3e8867f0f7a 0x360642a8a0d10bd 0x2d4485bc7371bc9 0x150c1ff901aa173) (w 0x260c2fc501b97a2 0x1c0c37990aa9307 0x22e47ab50ab8e02 0x2d4285dc7b70e02))) (q (q (w 0x379285ec42912b6 0x22044db8ebd2146 0x235441250bf81d2 0x301405782c90e76) (w 0x22643818ebd1bca 0x360485f8a0d205a 0x430619387b501d2 0x430e3db826f0d29)) (q (w 0x26dc30d81e510fe 0x58c1de8f03110e 0x3d643da909b01d2 0x138419390c1124a) (w 0x3d5c861879ea137 0xb440748843217a 0x1b0c4da861b108a 0x21340748de50e7a))))) (q (q (q (q (w 0x20f442187f1108e 0x426e33b84e12136 0x43060748c8b2119 0x2132861c327133e) (w 0x7748618f059e0a 0x145c1ff83f30b3a 0x406c588845308fe 0x349c85784e12136)) (q (w 0x21ea84dc6770cfa 0x21cc420909d1f76 0x19f427086772136 0x14fc6784d279a4e) (w 0x1f4433f8d2699e3 0x20f419390149a4f 0x226482e87aea137 0x26d47f2905f0c3e))) (q (q (w 0x14d4246505f85fe 0x42a46f2505fa0be 0xc9c06f81650f56 0x114c5b9908aa153) (w 0x3e8c285850f177e 0x26d47f283272152 0x1efc82f8157091a 0x34ea82fc4e11a4e)) (q (w 0x3e8c253850b0a1e 0x168c5b98b0d08a6 0x3f94193908b077a 0x123269dc4e1136a) (w 0x34ec82f90a982ea 0x2efa82fcd270f7e 0x143c1938b7308a6 0x1ffc3f887fd0a16)))) (q (q (q (w 0x13843df905f0d1e 0xa6c30b468f9a4e 0x114c2fc86ed0916 0x42340f1827f012e) (w 0x25945ef8307060a 0x1e3c3c287090d36 0x217c84d83270c3e 0x138442d8859107a)) (q (w 0x1eaa0f1c0e90bc2 0x42248428b5120f6 0xa6e07481410bc2 0xe4c176815f0f25) (w 0xa6c285850f06e2 0xa6e69384e10922 0x1614021802113b9 0x34122826713be))) (q (q (w 0x1edc0d385330a6a 0xbb62708dd51d6e 0x2bc0a5806b20f1 0x1af465e837f0956) (w 0x114c860907f03ba 0xbb4285850f177e 0x349c27083270536 0x1de460080e90282)) (q (w 0x1edc0d98b7a8297 0x195c195853f0bfe 0x1e145b9858b14aa 0x1ce44b284531492) (w 0xef42d18de5177e 0x2134423850b0a1e 0x34ec0a5872d1092 0x152c34780e903c6)))))) (q (q (q (q (q (w 0xe3a0a5cd2709c2 0x12ac6ea892f0ba2 0x78e063902f018e 0xa6e1828c6d0cb5) (w 0x1e1414d83271e09 0x423439e89650d36 0x20340f1899f01d2 0x1e0459e845308ca)) (q (w 0xbfc270814b0a8a 0xdcc6e2414b8f86 0x1e1425389c90537 0x109c5b98a5d08a6) (w 0x26dc7f2908b05db 0x174609181528a67 0x52e693814b0d05 0x18f45de468f8d02))) (q (q (w 0x1724533839d037e 0x1d043b587850a4e 0x109c2a585a31836 0x3f9484583290656) (w 0x97c29989b7101a 0x349c270868f0f7e 0x97c7e245338296 0x52e0a585330d1f)) (q (w 0x14ce22983b90d39 0x56c73586351809 0x78c39e87b50e12 0x211422984651922) (w 0x3d24588880d0fc6 0x186c17f84e11baa 0x168429941e38296 0x13845e88bbf15f6)))) (q (q (q (w 0x78c285850f0f8e 0x14ce693814b0c36 0x12ac0c582d714bd 0x150c1bf85c5179a) (w 0x26d44228cbd17a2 0x78c2878533064e 0x1f3c693814b0c36 0x55c2468f8c83c7)) (q (w 0x203430d887f1b7e 0x1d0c226453385fe 0x406c29987ce8d3b 0x1a040f1c14b03c6) (w 0x406c12f880c8a67 0x1f0c0a581e30a66 0x2ef20f1c6790297 0x1a6c71c4533873a))) (q (q (w 0x253c226874b0e86 0x108c39546ed889a 0x25944a984c70a56 0x18224a7c7010e0e) (w 0x30146048cb5037a 0xef40ca8477129e 0x197432d85a90b56 0x14ac2388b908b53)) (q (w 0x1e344b28953098e 0xef40ca85a90f0a 0x31c29f8d0a8b53 0x114c3c884a9158a) (w 0x1f2c52e8b730f0a 0x1f2451d82ff077a 0x6fc29945ab8f7e 0x1dac53385271852))))) (q (q (q (w 0x168c60d84270e82 0x20f442488471086 0x6fe19383290656 0x14ce317854b0b56) (w 0x16a434d808f0609 0x58c39e86bd116e 0x1ffc49b80e9205a 0x124417688490bc2)) (q (w 0x58c85586ec8b53 0x225442387fd01d2 0xdcc60846ed8bc2 0x27c46e2858b1852) (w 0x1e143c589c90f22 0xef452e85a3084e 0x16a62d486ec8f1b 0x6fc2998eb92142))) (q (q (w 0x12442a581e32036 0x18bc69385e109c2 0xc9c6b845338296 0x1d3604f874c8ddb) (w 0x174606385d1125d 0x5b464f825d0f51 0x322c265494f82ae 0x109c4a7815101aa)) (q (w 0x77443f888d108a 0x16ac3dc859d0c52 0xffc2298d2709c2 0x2c4423f851707e6) (w 0x146c85785d11ad2 0x1744376853303c6 0x16ae0f1851b0a66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(2,3173083187703512645638),(8,145141507874825),(10,747804643539490373091471999016),(16,936858134638633100),(21,1080987069898670224),(25,4612122900030191558685),(29,827043686533867342118183862342),(43,1135013221251162159),(73,6368958884011645846577117779017768),(74,25087350714439489479065606),(76,66498742345067554189582476),(83,116010826260627),(84,874013476387037888069861900317),(91,123623216985036756824997898),(93,212949565034410780403521675274),(103,117659959279767),(105,9187568539678377894089),(107,1841989291971141638),(108,309519165923789313519502458912),(114,1751932692720738310),(119,29319808829438023770046493),(136,7490215850328657715346),(150,7674696811760307019912),(154,56826155070416369027793036),(156,41875225666782005104206695762565955729),(165,41875712506512215898716895048228642875),(174,3579078221848289452046),(185,41210611520316187947307356373102362654),(187,716158662213771398),(194,222104838832168),(200,31131758528153741401669642),(202,21924665601663726905742508694022516508416880893984),(205,96768768680071),(215,1035923583015133318),(216,64987400589598832329089163),(218,824257699600760977),(223,2676407965341675309148843041891268496277872699),(224,17229111589060411413045254),(232,594274090083935937877033230476),(237,70124486750212318741971080),(240,32340684347767820887670790),(241,41875611049898356226091085415603740731),(243,11142315338119445266446),(244,13355924648406880313355),(262,21925134043909900487850247135544708002255414616123),(265,9150566911255912357917),(266,386576056749472643801173466243810168381466),(273,1139545412208287850),(274,1094503917571096749),(279,138554573168781),(281,1059696320886729280101571313679),(294,86446239585456102966550550),(303,16644579511),(305,132503030833198),(306,216057524879400),(308,1085468127255675049),(310,72846045570359781772984464),(312,63145348291007673556275872826944610333),(313,599227965676834873488390185106),(316,1080969475564880016),(317,129204361674891),(321,18943669410322057190275958781503733807),(332,337600322000798704219003710184697560744082),(333,12323321316393806856271),(335,279806791223248854758038175773),(338,4612122915974116999197),(340,7707625170669437038695704552898632),(341,1982567),(342,128150416794022560659816468),(344,103916131229862),(345,66497856869826268782346380),(352,7859263338288086687922),(360,105563720261665),(373,1116998272918487097),(374,35893516913776679601333252806903717948),(375,1040455771018895529),(377,9150512881256066572303),(378,554660008826812768581927919752),(381,1116998273120755879),(384,109411771653769707727052827),(388,94904624852840169098043423),(393,6899906541816393212043),(410,37478951172067865624117276),(411,14508844018487257410519054),(412,12803121364321205714976),(415,9335146978823103701131),(419,111527207249060129654824974),(420,279805884750195533073965260814),(422,111225787599529899735777297),(431,136354878062608),(432,747778050492341194612722188326),(433,8634085101539662078048),(435,100616052662429),(436,216059672625224),(442,26297235985448724523532298),(443,8634098644228005576842),(444,15053002578592818323462),(448,972895730502123655),(465,972895731106586825),(471,6494010606653822566534),(473,1035937327380496551),(474,15637487750),(480,7343049349592778218679346689310730),(481,12175328513094859710491),(493,1053963823470985419),(495,8634067138824709456076),(501,309514329630138465305336471574),(513,1080969473349263407),(539,132505379938511),(542,1085485721589465289),(548,123709286916241),(550,12987016787981905813536),(551,12416573609),(557,972895731307430035),(565,1089992620221554834),(569,7707909931336695836263705259753531),(572,1884275),(574,599232500292500697545736077446),(579,117658348314654),(582,118209782218911),(614,57491484122092335728539755907505143818),(620,4746628607068213612765908798103718),(644,139103322218696),(653,1135030266232520860),(654,12987016787981636993041),(657,24181431311148993462222865),(663,309519165923789295375412863002),(665,2810224687861446998638986807446027047887659067),(679,31738103154494604124217358),(681,128658297241706),(692,986394433817034909),(695,1058472370967634059),(696,13577348635934797078569),(701,1085494518957400233),(712,1022604971449958754996294475818),(717,8670987641972487217325),(724,6957779324686928508636764980802834885171495552214579853865323302039814203),(725,2810224686199851151726968290604109760396222523),(728,33853944816841031007174696),(729,37480722275694266527842348),(734,1058458625931321514),(735,87421711687819),(737,1080994218401956011),(739,100617126535303),(744,995413727431090333),(746,1135036313881665675),(747,1085496716705521803),(751,1085481321395085451),(757,4612203982417885093917),(767,37783396502000237560561704),(770,74962330121229603585056975),(771,1040455772629491847),(772,36272091640008663774887976),(776,1139544311555875029),(778,9298262511619103187123),(790,15053083658781287170102),(796,911220587444230069240163860512),(798,7708187196958688130282974519984208),(799,1020099166546597742856454406176),(815,9150688574425945243852),(821,134706416558269),(834,213856219643910),(835,1035945575932575878),(836,216055242899462),(837,16644980950),(838,213308745809960),(839,136354073157722),(840,222652312666118),(841,224851335921670),(842,127005875372207),(843,3023169),(844,3514655),(845,3547451),(846,15348200029416728420384),(850,3350797),(851,3481873),(852,3514641),(853,3547409),(854,309517956997911143298609086504),(855,309519165813032273038830600224),(856,7464550726654371997607293113458718),(858,3416349),(859,3514653),(860,4612122915974116933661),(861,3023135),(864,136354475982944),(865,3547423),(866,218256548134952),(867,103366643826827),(868,14462787848422581518390),(869,127008023109782),(870,3187043),(871,532377691032703401500782886926),(872,6125540256393235927987932551790632),(875,3350823),(876,164380478373928),(877,3219755),(880,3350827),(881,11843057419692470886414),(883,3481903),(885,34155991687194967395319822),(887,309519165923789298674753200160),(888,3219811),(889,3383611),(890,37781330205429361757511722),(893,3121467),(894,66497856824778177679360139),(895,1013430327111753930),(900,3547457),(901,3219787),(902,279803768429039432424491483185),(903,218258695880776),(904,222656742391880),(905,64685206127272410331078795),(906,224306009833544),(908,30830781564451929039388678),(909,32039633624114613744893962),(910,73751411801024293963628692),(912,1661872248267030542),(914,3481935),(915,24181431311148993462222862),(917,34457559077345613054541842),(918,5111761502069282085085689812615227),(920,3383639),(922,2842945),(923,2842911),(925,3514715),(927,1121531013698519208),(931,3023201),(932,37782326473739374294351901),(934,102266997989527),(935,1418702609883955260),(941,1860046026913366058),(942,32644945066125572801159182),(943,32342381650910976496230442),(946,8966203116541158547657),(947,33853944816845430664527916),(948,11806208973589243494429),(951,8966104026349407748235),(952,1053937981860438171),(955,36272091640008665385730100),(956,1094493471136735379),(957,1035943925054292115),(958,34156139261156903793066016),(959,1562766664964194318),(960,133605831188693),(961,133605831123122),(963,3416445),(964,24181431311140196295327758),(966,4685546137609459657245335354990652),(968,3383659),(972,864786795631353905),(1006,126458199769116),(1018,132505379922122),(1026,6715398548333900587023),(1027,12322934001327489499206),(1029,8264925050529462878257),(1030,16644882614),(1031,1080957378721488945),(1032,9150639005139001606187),(1036,15436791990),(1039,15436529779),(1046,136353804664890),(1055,133055269830720),(1070,133056343687246),(1073,126458468679770),(1075,16644882646),(1078,9298194897145512566875),(1079,8855491110951476633678),(1080,138553901891708),(1095,16644980966),(1099,133056612319338),(1105,279803768576604364068803043350),(1107,827018908498896205596313862214),(1108,14832836817),(1109,19647258394225192691089440),(1110,13893189833),(1111,10551947470165694996494),(1112,136355146186855),(1113,1292568830941724704),(1114,11142049619144025038865),(1115,10551947470165694996502),(1116,3383583),(1117,2629919),(1118,1445673074652561430),(1119,103366643605651),(1120,5801383230797183359292692140400662),(1121,69521536631065378811396296),(1122,1292568831210160160),(1123,1884281),(1124,1058448728246075526),(1125,136354878718048),(1126,113813212446865),(1127,2031846),(1128,8264979067335235330075),(1129,8043618171433854951451),(1130,1059731987518848873676346228762),(1131,1094503917638443206),(1132,100616052662407),(1133,2031731),(1134,3383599),(1135,136355549855856),(1136,12986944725439260139551),(1137,8486484160886587252763),(1138,9298140900131283918875),(1139,8523224525001234464906),(1140,8966135536155247419546),(1141,8855148803293056737310),(1142,16980426934),(1143,1117024664621293736),(1144,9150666051479267770566),(1145,1044962122311065775),(1146,119311240388806),(1147,139103053766856),(1148,116562259992721),(1149,73450766883216111613165715),(1150,1855536378696826912),(1151,2031830),(1152,11806425149669892284448),(1153,111526358554691710335696904),(1154,129205167055014),(1155,103366643630123),(1156,76171477315286115515064503),(1157,8855139796093801996316),(1158,8855419025868775497821),(1159,2482463),(1160,8855139778499468304443),(1161,136354878406714),(1162,1035927981598785670),(1163,136355549724784),(1164,102815075917963),(1165,86441775180659589822799886),(1166,16644489303),(1167,16644751542),(1168,1040440377856114857),(1169,11142315338119512449038),(1170,1008911880251637793),(1171,1044962120431952007),(1172,1094477525801844870),(1173,8043712770668483002454),(1174,123705729663121),(1175,118209782210714),(1176,120408805474463),(1177,11806479192865622130736),(1178,1135043461982617785),(1179,7018307999974621793804271076630587),(1180,309519165923789306921090285597),(1181,13423141001),(1182,118211527385238),(1183,8966176086144348250259),(1184,23879015370781403396653070),(1185,2629947),(1186,594281947880267333963476230187),(1187,1139547611231568050),(1188,1445673074652528654),(1189,19647258394216945615552526),(1190,842269349062525062),(1192,3121439),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,1094498968963309715),(1197,1292586425543950368),(1198,3121473),(1199,120407060603014),(1200,842259452384133254),(1201,102814874558598),(1202,3383643),(1203,708171221535739103332985470998),(1204,2842939),(1205,3416379),(1206,2580767),(1207,707150362641645626),(1208,3121499),(1209,29319845686888028321480733),(1210,1040449725382910154),(1211,1139531116141191322),(1212,1094495120471548102),(1213,34154552733070276633559054),(1214,123709286916303),(1215,986406526565703831),(1216,120407194820742),(1217,94909679945346522674585626),(1218,138555109851260),(1219,1035929630799093894),(1220,136353267761230),(1221,117660630564928),(1222,117659959279646),(1223,3547439),(1224,96768768712843),(1225,138552827887740),(1226,1040432131183337622),(1227,1139531116342493384),(1228,2892119),(1229,213310893555784),(1230,136353804435486),(1231,136354878177310),(1232,990912328437588107),(1233,1099011909875818634),(1234,1589806406616612896),(1235,120409073901718),(1236,986407080079843475),(1237,102815008776326),(1238,8670811988390934077609),(1239,102815008735371),(1240,1062978718233223343),(1241,136355683762240),(1242,136352328237120),(1243,136354475720800),(1244,98416693690502),(1245,102816619585650),(1246,103916131229846),(1247,986402131471908998),(1248,1139547611231699122),(1249,842273747645841542),(1250,1094504467595583658),(1251,19647258394225192422604814),(1252,3383631),(1253,279803768576604378913216659487),(1254,29319698112943135964528654),(1255,3416411),(1256,1094503917571162290),(1257,118211460325577),(1258,2744607),(1259,24181431293125797785845777),(1260,29319661219454985995280398),(1261,990912328639307915),(1262,1044962120432017583),(1263,127005875364010),(1264,10738720795),(1265,1134992872366907451),(1266,8486340029205837258813),(1267,19647110820264355939139598),(1268,102816149790859),(1269,14508844000472858901004302),(1270,76171477315281164759933111),(1271,8855446081008020537488),(1272,3481969),(1273,1135030266030686301),(1274,129206173802669),(1275,9298240006266692165771),(1276,1080987070167130256),(1277,127007553347719),(1278,94905289007684416478355482),(1279,11806208971939372072977),(1280,19647110820272602746191886),(1281,8634058125027915120778),(1282,6494024117452704669832),(1283,2974017),(1284,8634062630277010899082),(1285,599229175598801197092744413318),(1286,37783396411922745173442592),(1287,8486484158686758821927),(1288,3121515),(1289,720663362091008147),(1290,968361891486318726),(1291,118208171532426),(1292,102816753819802),(1293,98967926169768),(1294,1855518784631537696),(1295,19647258443769736931311642),(1296,101716906614956),(1297,842274847224881318),(1298,8633918497494601515146),(1299,1135043461982617789),(1300,8855274904080005603375),(1301,19647258394225192691040270),(1302,100615985488010),(1303,37783101309053563100954672),(1304,114363102060679),(1305,1053944579131490442),(1306,11585037196439035723823),(1307,1445688469694529562),(1308,111611907031174),(1309,1094493471136538771),(1310,85222285721734),(1311,129207784136843),(1312,2398346971400487747601),(1313,129207314800838),(1314,139100906021032),(1315,990912328974688403),(1316,3481963),(1317,32644945066126123295170586),(1318,1418692713071067178),(1319,12685009069),(1320,11745444009),(1321,788221204926480523),(1322,109411771653779054783848495),(1323,851282596369686674),(1324,7416487435123968778406),(1325,1080943079768596527),(1326,14020088508102268911676),(1327,9298276039463032750258),(1328,8486470663288824971398),(1329,116008879734918),(1330,1094495120404332698),(1331,13577366650333239574576),(1332,599232499111764944048062873734),(1333,127008023109834),(1334,1013431426891849943),(1335,1842040971433844776),(1336,7084252354570109820987),(1337,792729752423358603),(1338,118211594215559),(1339,995413729243398294),(1340,1581171),(1341,127008023118031),(1342,8855301946026721869968),(1343,123709622509772),(1344,8929206034605582499975),(1345,100616455241779),(1346,136352328261805),(1347,7084387452663326171179),(1348,8154433776310325674119),(1349,123709890977992),(1350,71635164107590728847581198),(1351,73450729886136376067539078),(1352,8486326530506415587462),(1353,136355885326525),(1354,1094477526070509718),(1355,1094477526070542490),(1356,123705729695889),(1357,9039899997201130422428),(1358,963886330949066886),(1359,977398780709625990),(1360,29319845722916825407553568),(1361,120407261962397),(1362,842274846687944858),(1363,1094495120471548054),(1364,842260551895761030),(1365,1094498968963555482),(1366,1058466322915647686),(1367,118211594494102),(1368,118209782145162),(1369,32946327979816185804161037),(1370,1292586425544015904),(1371,120410617782426),(1372,1094498968359362743),(1373,27808651491856696322809878),(1374,127007620407462),(1375,11806479192865420607517),(1376,986391685037965471),(1377,34155733486843123370377230),(1378,13356005721448725102666),(1379,12986944727638752886807),(1380,32342344752912628957028366),(1381,8523206506205483950226),(1382,134702725243050),(1383,29319698112917294823981078),(1384,29319698112917294823981070),(1385,10551803340134145040406),(1386,123153624793184),(1387,64987548258139110620332170),(1388,1040449725517127830),(1389,12765709902292852490266),(1390,9335146991469098057834),(1391,1013413832088191132),(1392,114363102093451),(1393,29319845736440270149648410),(1394,1139539913509396685),(1395,1099011914909311159),(1396,13577312604388663763017),(1397,29319698112943136233275424),(1398,34156139369260889183739936),(1399,7453250304037310570635),(1400,8966176068551893532811),(1401,12987052816778052313120),(1402,1873550777474809888),(1403,8670987639222433071242),(1404,309517654212968340240143351840),(1405,76171292834334579537576138),(1406,8966176068551625236614),(1407,56221766037669437796352171),(1408,29319845736439718850330655),(1409,1058459725509836934),(1410,1058448728716075162),(1411,10671570977),(1412,118761685926023),(1413,1094495670428688586),(1414,4612172457219889520669),(1415,116009685147786),(1416,8486475169637500305608),(1417,111225344855148633803726895),(1418,623996742240588306150480822446),(1419,8486331036855090659496),(1420,1562802403186180128),(1421,136901614297260),(1422,824256049930616982),(1423,708177872841365309530366246959),(1424,5111781311830436381587432015020166),(1425,833264349233897640),(1426,1040455771153162409),(1427,1121523315976364201),(1428,1121529913046130869),(1429,73450914556265487358607560),(1430,36271648864101102483046444),(1431,75264598406563314047271062),(1432,601709891971112877298493800648),(1433,1080992019110232231),(1434,1121529911972389045),(1435,12765561280205473407007),(1436,1058466873409683661),(1437,2398328957001978265617),(1438,9298276039463033012434),(1439,29319845686895725909377038),(1440,240188175867049786649616834577),(1441,986403780672577675),(1442,8707921672962785788108),(1443,76171182140359338062487722),(1444,98416425255046),(1445,1040450275608510671),(1446,7969961829223145488518),(1447,120960976511003),(1448,10551893412126692425745),(1449,87971601817739),(1450,309514329630174497402702397472),(1451,1292595222710714416),(1452,119861331779735),(1453,9003105606939157643476),(1454,111234457600773039487164461),(1455,1032515441575152628765896966170),(1456,8377239354492949303023205873852442),(1457,981886983818403975),(1458,1094475876803010707),(1459,623996742166819330510323900585),(1460,1040449724778430602),(1461,70730536237648054674604166),(1462,1040449725516931207),(1463,1950162546862784544),(1464,4612208486017445355549),(1465,309519165923766794971811274812),(1466,1099011915513651410),(1467,8486484144393913065499),(1468,1292568831210225696),(1469,74962256293718160435437736),(1470,9298240006267967611082),(1471,76171182131347190535807180),(1472,118761684787223),(1473,36271648864107700828045352),(1474,8929264583050610270409),(1475,1878069771875745852),(1476,13577366650333239771216),(1477,34155991687204313848217632),(1478,12765709898993713274909),(1479,29319845722916825340444701),(1481,12765628834750780817487),(1482,827042477460455760500823244872),(1483,326709956585018334067782743625183737274427),(1484,1472716112021020682),(1485,139103053611165),(1486,136354476007629),(1487,127005875372078),(1488,14020088509751939129436),(1489,118761684885575),(1490,8377170021389043374715695199281226),(1491,8929206035155875692742),(1492,1121523315976626377),(1493,76171477315286115515269330),(1494,8892389113697330872488),(1495,1094504467595583690),(1496,1139544311555596466),(1497,116008611299462),(1498,1085496717980950733),(1499,7674768884197953249416),(1500,1008893188419747873),(1501,614091710621456779331247661210),(1503,8523368657785053659340),(1504,37783211944482009621430304),(1505,120410483581067),(1506,8966104026352293486731),(1507,1058466873409265803),(1508,1058466873409495179),(1509,134702188298408),(1510,127008761258150),(1511,626468388938756412872705859722),(1512,73450951463264434129682638),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,846779546028187787),(1516,1058449279075721355),(1517,828762947421692051),(1518,777500098112323837167787278395),(1520,1711471770639171676),(1521,103916265373863),(1522,1094477526137757862),(1523,121510733349021),(1524,1040450275608092807),(1525,972895730300870791),(1526,181974812164168),(1527,6774587278111916776881606179225670),(1528,37782916796570231252451357),(1529,8560329705972183711912),(1530,8929061901822569136274),(1531,8929264565456209174663),(1532,1121523315238314134),(1533,1085496717980852429),(1534,136903762043084),(1535,1121523315976560841),(1536,1040450275608289415),(1537,12987070831177098764368),(1538,11806479192865622130720),(1539,1094495670428213395),(1540,11806479192865622065184),(1541,986391133134340230),(1542,819746952006787218),(1543,17531343052985563827470346),(1545,842273746773524627),(1546,1067464173972308107),(1547,842273747646120104),(1548,330794342172799683370721218246018749218966),(1550,74054823978158554413744268),(1551,130306826453197),(1552,2974049),(1553,986403230916870298),(1554,544757697290793402271590924428),(1555,1094478076094898330),(1556,111225787599529900205940815),(1557,1121529911972421813),(1558,73450729886136926427529384),(1559,12987070831177367224352),(1560,819742003734659211),(1561,87421711761553),(1562,1080992019110232241),(1563,1044962122311327951),(1564,1058466323519676623),(1565,1058462474557808840),(1566,118211460325511),(1567,1103511116020621519),(1568,1121530463204868153),(1569,56524071293056340049674378),(1570,34156139337730741036646417),(1571,986399382491603098),(1572,1099011912359174291),(1573,129206576603275),(1574,8265136760399987286172),(1575,1842034374364004401),(1576,34456489031063754745643026),(1577,75264635327071961598066839),(1578,120409073868934),(1579,13892198475),(1580,121510599155912),(1581,1121529913046376658),(1582,1121529913046393045),(1583,8855473062466562695215),(1584,129206509478033),(1585,1058460275534569670),(1586,5111781306086415285293226949607455),(1587,932353985255563403),(1588,1094477525197996179),(1589,623996742166846378499186073800),(1590,133605830336563),(1591,34155991763778153507848224),(1592,34156139369260888915304480),(1593,1040455772629557383),(1594,1044962121035858055),(1595,1044962121035997319),(1596,1089990971155439762),(1597,1058460275534086278),(1598,1040449725315375251),(1599,9150666051479267909830),(1600,130306356682952),(1601,1589832797848731696),(1602,73450730016758360065032392),(1603,8965964399367460831366),(1604,6752224489640446550161),(1606,8929061902373466005673),(1607,1117024664621359281),(1608,12765561280206010277917),(1609,74962367014719950362837190),(1610,8375664079363223412871),(1611,972895730904776839),(1612,57128644878783260614418486),(1613,1085496714557874315),(1614,136353335009462),(1615,309514329630138468605683433504),(1616,1094503917571096746),(1617,70730204169238078947467402),(1618,14020088505352482938909),(1619,118211392749703),(1620,1058448728715903115),(1621,309519165923712737481087778833),(1622,1445681871819456526),(1623,851283145454321821),(1624,103916399558813),(1625,1842004685268148230),(1626,114859759342597481028821024),(1627,1747432393037717551),(1628,37781330205425513064038426),(1629,1824007878944710662),(1630,123709890822301),(1631,29319808829428677921341469),(1632,851283146058317978),(1633,102816485294234),(1634,1032515441575152628214060523546),(1635,133605831155925),(1636,11584825526706189361181),(1637,309514329630133965006056054801),(1638,1094503917571219669),(1639,132502896615594),(1640,981904030141407378),(1641,120960977551507),(1642,1044962122311000233),(1643,123705729720474),(1644,123707608785053),(1645,1589821252104241226),(1646,29319845736440270149992480),(1647,71032730812578762820239498),(1648,71032730812578761746538634),(1649,1094478076094660755),(1650,1121529913046163637),(1651,1040428282691272873),(1652,846779546028318867),(1653,11585118260681968443421),(1654,10551947455322220896270),(1655,1040448076048335047),(1656,9298276039462697451619),(1657,41875550224940676663520618621694238746),(1658,1139531116342476954),(1659,1360178899908419598),(1660,120410416398475),(1661,972895730300936330),(1662,986407629500252314),(1663,120407194779795),(1664,120410952949907),(1665,19647258443765338347929626),(1666,9298023808193931870364),(1667,9298023808193931911324),(1668,968376736571383955),(1669,8966135548799832473746),(1670,1053962173465280650),(1671,130304208887976),(1672,1053944579131490459),(1673,69521315270132644193656966),(1674,1094498968963571890),(1675,1094498968963571893),(1676,18438037404183536125165574),(1677,73450582456316567458594962),(1678,1040432681274695830),(1679,7933036814229268979851),(1680,8523413684433464967302),(1681,32340979549718945017839630),(1682,118208238706823),(1683,5111768931825248716213776148971579),(1684,11806208973588706598929),(1685,120407194779787),(1686,67707557569739948162424879),(1687,1135039063399309484),(1688,968376734960574611),(1689,1040450824424702118),(1690,1040455773166624934),(1691,120410416431258),(1692,8855495580467182968913),(1694,69823804979453883109982342),(1695,8855446083207043825808),(1696,119311441748175),(1697,1044962121573064870),(1698,128107534688406),(1699,76171182131336742020923531),(1700,76171182131347188388020378),(1701,8523382168583801094294),(1702,1040450275608436886),(1703,76472638732920062094139546),(1704,1139531115805270173),(1705,1040455769877831815),(1706,117659959222411),(1707,8929210537655118815371),(1708,111612242813067),(1709,8486511180284925698087),(1710,1094492919300546707),(1711,100615380688935),(1712,1049465171377447046),(1713,9335174031210079281335),(1714,129207784546474),(1715,927828394320977935),(1716,126457663111246),(1717,13577312602188029493265),(1718,911191576360645440403602669616),(1719,131956831862896),(1721,1753143),(1722,1753270),(1723,8264843975289668640829),(1724,8966104026350548803723),(1725,1058469622188712090),(1726,1753191),(1727,1884374),(1728,5030592241107505926047954045992992),(1729,138553095626845),(1730,1884215),(1731,1884342),(1732,7600896314770914394139),(1733,12987070831177165439005),(1734,1085496717980573866),(1735,119861130215514),(1736,131956832125040),(1737,138553901629564),(1738,126456052301854),(1739,12322934001327489499150),(1740,7600923311624432263215),(1741,1121530461661241528),(1742,7600923336362504347663),(1743,986391134678106271),(1744,133055739748507),(1745,842272098110234792),(1746,9298276039463032791218),(1747,8523413693231168536710),(1748,1094503917571063974),(1749,1094503917638443174),(1750,102816753819818),(1751,9334894775043940892811),(1752,995415378779332754),(1753,837765749569536138),(1754,1139539913509134509),(1755,102816082665626),(1756,1080977169931051089),(1757,73146875099735434166681735),(1758,8264857502583775559738),(1760,75264598406562216347639958),(1761,240188175867049786649616719886),(1762,12322906976431257542726),(1763,12322906976431257542670),(1764,73450730012249808406995078),(1765,118208171556999),(1766,968374537145409671),(1767,9298276039463033053394),(1768,101716906614955),(1769,842274846889312426),(1770,1135028616763613340),(1771,8633787863964255625246),(1772,7969961829223346978962),(1773,96768768532615),(1774,1085466478122492072),(1775,132503232192687),(1776,1058466873409249419),(1777,129758144512139),(1778,12765628834750780792858),(1779,15637799081),(1780,990912328639144093),(1781,8117553796212875042955),(1782,131957033476281),(1783,109412398870107956040917039),(1784,9298140884736309698590),(1785,1094503917571219657),(1786,1121523315976298665),(1787,8117274542246028476477),(1788,614090803558139179633424580776),(1789,5030631863957386563715866889134251),(1790,65894353330339971014918343),(1791,1058466322579603590),(1792,1121524412602171542),(1793,981901830581215370),(1794,8892398125847945208020),(1795,8043694749126906568850),(1796,129207314809039),(1797,123708951314577),(1798,132506923163821),(1799,136354474958935),(1800,8597218681173656813736),(1801,136354475982937),(1802,9298212923638247186507),(1803,7932924208295196156042),(1804,1094502817254269082),(1805,8929264587446643253417),(1806,824257699600760999),(1807,129204428857483),(1808,968376736504078470),(1809,70730646931632093517660294),(1810,6936818041062713122950),(1811,36271648864107700828045351),(1812,8855364996965891448886),(1813,129758144315435),(1814,12987016787981637378080),(1815,91819959640199),(1816,128105185665196),(1817,129207314800794),(1818,69521167570066619963170950),(1819,9298086833846011830353),(1821,1058466873409659027),(1822,114363102224523),(1823,11843372707404541820988),(1824,309519165923789306371401580573),(1825,824246703410618515),(1826,1094475325906346131),(1827,13356005721448725102634),(1828,8486466158037581258886),(1829,96768768565387),(1830,9150666051479267508390),(1831,9187573052624927580329),(1832,8707921672960638042284),(1833,6789226074074862731402),(1834,8265069165717538734161),(1835,9298240006267967209642),(1836,1058472370632253579),(1837,828762948495466634),(1838,8634098664021563957402),(1839,100615985512595),(1840,8929174493463661822102),(1841,12765628834200420999194),(1842,13355924648408021327914),(1843,67706930173310499835478155),(1844,8043492070650799120522),(1846,842259452384067718),(1847,136349106462736),(1848,102815075917981),(1849,1013431426757615773),(1850,963879732268687506),(1851,73450729886136926427553966),(1852,1135041812513841332),(1853,500184299868763656465291255862),(1854,129205167063215),(1855,1099011914909573335),(1856,1094495120471548039),(1857,990912328102273181),(1858,6899906535768945041562),(1859,129758144053323),(1860,1094478076094898346),(1861,1094477526137757831),(1862,6899911046515666509959),(1863,13023964328121953026096),(1864,86744375574962615928217629),(1865,1044962121572728967),(1866,8634121186418619629703),(1867,842270998598623371),(1868,9298240006267967250602),(1869,8855148803289835233310),(1870,968375087236792467),(1871,1040432681274720431),(1872,968375087236694151),(1873,8523364137141049614495),(1874,463043377573595008880301309966),(1875,1094495120404078731),(1876,8523368657784717525126),(1877,10551929462364255281166),(1878,828762948898177171),(1879,126458467868762),(1880,981870484633411611),(1881,86446239585456102966550542),(1882,126456320385082),(1884,326709956706777189055988631770224998973499),(1885,128658296430698),(1886,264946977058585753522872246294),(1887,16242229462),(1888,117659959279639),(1889,85771571437601),(1890,1491059),(1891,1982585),(1892,2031858),(1893,16644980918),(1894,136354475171936),(1895,711654509138894875),(1896,6862891406993494630427),(1897,827014676003959742973000204302),(1898,225322920576877649162462814225),(1899,136351925035066),(1900,85768014356507),(1901,1094495120403939478),(1902,279803768724178316658479456278),(1903,12322780866295170981919),(1904,1139544311555645621),(1905,9298253512116429856951),(1906,8966176069101918019757),(1907,1135043461982658745),(1908,73450914497709894297575559),(1909,11806425149670160719904),(1910,1099011912090706067),(1911,1621361843598065703),(1912,8265069139324829949967),(1913,23878056036510077672480790),(1914,842258351797813276),(1915,299615645240530850851462701088),(1916,792357796103220073476047437872),(1917,8855301948225745174700),(1918,36574175408367542557073440),(1919,1099011913835569335),(1920,972895731106341011),(1921,27808651491857247890653210),(1922,136354878455872),(1923,6936696433977169379421),(1924,11409891374),(1925,71032730817082911062605962),(1926,264946673646399610962649014289),(1927,1824026575072108616),(1928,1094498968963342483),(1929,1103484725190942859),(1930,98967926202513),(1931,1837537373954220104),(1932,1058470171944280203),(1933,6863017558368784269427),(1934,111234162421339913628229664),(1935,9150666051479267631279),(1936,13577312602188029632529),(1937,8965964399367662157958),(1938,1288112508703596570),(1939,14020088512500382269497),(1940,106390084321065885076029457),(1941,8966135553199758000274),(1942,1751930493697449994),(1943,12765583798204147130397),(1944,86742825904327642453377050),(1945,14020088509750865256508),(1946,864778000343506977),(1947,945838393240854617),(1948,1823983689688825871),(1949,10552519427318371049494),(1950,1292559484488859662),(1951,8458542304514273450104985848602655),(1952,337598991677406690229001257338119525982234),(1953,76171477315281164491440278),(1954,73450914551752541345202310),(1955,8670987648569691422859),(1956,623995230714383414939600142492),(1957,1062978718233125037),(1958,129206173704365),(1959,71031291808897980798419078),(1960,1139544311555612853),(1961,13577348635934797013040),(1962,14351832623166603354135),(1963,86441553765684210439553055),(1964,8265069192108837552161),(1965,11142306355109513519118),(1966,309514329630174494103362068497),(1967,9298212975316300472413),(1968,1139531116342124698),(1969,76169411027718040785748122),(1970,14206428078128464511811598),(1971,309517351501898090115840081937),(1972,11812519982),(1973,7600761188634916823101),(1974,1058458625931436205),(1975,1121523314097201318),(1976,14942272553111431372815),(1977,9298262516566905512115),(1978,96218878656657),(1979,102816082665617),(1980,136351656190009),(1981,10551893420373096783894),(1982,100617126535337),(1983,100617059377297),(1984,8707921672962383143112),(1985,1040455772226789511),(1986,23878683284360327426474001),(1987,1062978719373934731),(1988,7600923328665922953231),(1989,279807093454708262015361998880),(1991,34155991763780352463994912),(1992,104576695564622343550132250),(1993,9298140877039728304144),(1994,9298239962829606625341),(1995,8855419025868774957083),(1996,279803768724178326555694850080),(1997,1585388571379499040),(1998,58035339135439730027274273),(1999,8043708243427744768027),(2000,6491118844266153468700924303376398),(2001,136351656935452),(2002,6369290704535133481679323430084634),(2003,1914091971288039472),(2004,584374197026853189020225249420),(2005,981871590655615111),(2006,792357796324418850233786949664),(2007,6863008500583537827867),(2008,37782510941182860168790047),(2009,23878388113937700028153887),(2010,136355683876942),(2011,297140974715045566830726447156),(2012,1044962122311082153),(2013,37783396411922745173434400),(2014,37783396411922195417620512),(2015,10551803340134145040398),(2016,9150639005135377129515),(2017,132503433502889),(2018,136354073067610),(2019,7600896314764337471503),(2020,614090803558139169737283010694),(2021,8043708236831480209423),(2022,8523418197380820164758),(2023,8855491099955487432747),(2024,138555109589116),(2025,91277847339953085911261215),(2026,10551974491763392094230),(2027,842272098110210202),(2028,136351925583930),(2029,8560118009301033877543),(2030,1085484072322023622),(2031,136353804828750),(2032,105559626096671),(2033,86867928686625),(2034,136355549462640),(2035,1982551),(2036,1982678),(2037,539797474468438131381311332490),(2038,9298023790046486437952),(2039,86871888371745),(2040,8486466158036507517062),(2041,9298212957725321977899),(2042,136355548913776),(2043,5801393130689613225708247631265823),(2044,136353804320784),(2045,1753209),(2046,136354073329754),(2047,133605830647955),(2048,9298086840441269624910),(2049,113252852031503),(2050,131947905556559),(2051,12987588805058301231136),(2052,86871083065377),(2053,123154966519841),(2054,136353804419100),(2055,9298240005716868702286),(2056,856725236946700783730016108570),(2057,1085496716705276043),(2058,940910601039015841510602686524),(2059,131956831314032),(2060,133057014972528),(2061,623995230714383416589069009102),(2062,1085487920612253835),(2063,69521167673662056447795350),(2064,1040450275608486038),(2065,138553901154419),(2066,1058470170803527819),(2067,1040450825364340943),(2068,1040450275608436759),(2069,8523368657783106977930),(2070,1032515439619671655611617468447),(2071,123705729720470),(2072,119310837670039),(2073,11585361481450796834863),(2074,2170378777931900061016850704842769),(2075,76171477315281164759916679),(2076,8633913996643820191879),(2077,972895728220422279),(2078,842270998598467723),(2079,1094498968694874259),(2080,8670987646369057202315),(2081,8634067138824709456011),(2082,11812552750),(2083,11408908334),(2084,968374537212387475),(2085,1950091627960025114),(2086,5030636817228811682747041411915976),(2087,13577312604388730609711),(2088,777488611213829415970521333810),(2089,8117553796213143863435),(2090,129205167022126),(2091,8929210537655454359691),(2092,1040445326731919498),(2093,1040449725517127703),(2094,309519165923708233881460408337),(2096,85771571175457),(2097,8966171583096624423118),(2098,39881586512054135041752243399245398075),(2099,114852565058373786924490781),(2100,73450766923757856256327884),(2101,7707939643711617683618049972248634),(2102,1135009371148263485),(2103,102815075917958),(2104,85770296107069),(2105,1661864000654606384),(2106,1013412731167056011),(2107,1058470171273437386),(2108,127005875322926),(2110,128646820257835),(2111,69291121041790809157195973726378098714),(2112,126456320933946),(2113,136351656837136),(2115,53340385092371818682350289003013963802),(2117,136355146809450),(2118,12765561280206010277919),(2119,136354878570574),(2120,27808651527885493341773846),(2121,126458468417626),(2122,1585355586030764112),(2123,123155906691105),(2124,128658296979562),(2126,8043645194133748531233),(2127,123158188507169),(2129,859185698018648258062359674903),(2130,309517351981630540618521763869),(2131,15237492540627860709402),(2132,1013428125940572305),(2134,95664692748331),(2135,1135030266232520905),(2136,12766200791903456845850),(2137,264943047090355745753244368913),(2138,29319845682389375690997777),(2139,10588913034053053702170),(2140,264946977058585738679398121489),(2141,97022716900882642953830431),(2142,29319845682366284873023505),(2143,2765610946133566489060298991892783592120778783),(2144,27808651527886044909617183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541667,get4 s2541667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc24885a91d71 0x77486087b48b53 0x145c1ff83f30b3a 0x16a4588845308fe) (w 0x42bc299814b09c2 0x349c0f185ab0f7e 0x29744b88de48b53 0x1d047f0844c8ddb)) (q (w 0x2c44229908d12ca 0xc9c42487f11086 0x42bc2d587bf0b52 0x349c270853303c6) (w 0x14ce825878e83c7 0x1af42d4c96b1e7d 0x253e6eb87fe8b57 0x1e6a4b8c06b0f6d))) (q (q (w 0x19ec0f14b918c52 0x52e3e887c30296 0x78e0b18b19166d 0x52a58ccdcd0f6d) (w 0x56c3d94b378a62 0x8361068eb8977b 0x52c24290af0985 0xd8c4414bdf966e)) (q (w 0x2e5e5cb887286c7 0x2204376816d13c1 0x1f2a4f0c88320ca 0x6fc4f087c90f1a) (w 0x19dc3df820d172e 0x152c80d8bdf0c5e 0x12bc2f084e10922 0x6fe59b814b0a36)))) (q (q (q (w 0x1fcc7ac902d15e9 0x210c19389e095eb 0x18bc0ca87c893c3 0x55c2468d86832b) (w 0x17842708195172f 0x146c33b89e1095e 0x2cdc5ef81bf0f7e 0x6563e184e10296)) (q (w 0x21544298af51079 0x2bd65c987fc93c3 0x6544f086770419 0x12bc2f084e10922) (w 0x6560a58bdf166e 0x83618182c50125 0x19740de82171c56 0x1c2434d8787180a))) (q (q (w 0x14a4550874b0e86 0x13845cb89e1864e 0x17843e287bd095e 0xffc1f981bf032a) (w 0x52c2428b370a2e 0xfcc1ff89e09727 0x407a4f0c4e1095e 0x2bc22988150c9a)) (q (w 0x211445b908d0c52 0x25944f088410fe2 0x14a43a587410d86 0x6545c987c505a2) (w 0x178427081bf17be 0x121459b8517095e 0x168c52a414b8296 0x52c33d8bde832b))))) (q (q (q (q (w 0x214c21388788297 0x27860ee8ed4837f 0x2b1249bc9371129 0x52c3e84a55877a) (w 0xc9430d87e88297 0x42443f94b3793ca 0x22c44454b9390a6 0x2e5e339814a9163)) (q (w 0x26dc4da81691f45 0x3046338814a97bf 0x26da60dc5d11019 0x3f947d1908b053e) (w 0x1f8419288d49917 0x1cec3a090071086 0x24bc06a84cb12ca 0x322c06384a908a6))) (q (q (w 0x37c1928f029917 0x1f0c64587be9a4f 0x55c2468bde9917 0x3cbc3ed4bdf9916) (w 0x13845ef4c8b90a6 0x1d025efcc11172e 0xef45d2c44d174a 0x34ee7f2908b136e)) (q (w 0x31c255837f1735 0x1f3a6b8c4e11a76 0x375e3dc8dbf8c3e 0x1efc6b88157091a) (w 0x2f7c6088b970f86 0x306c5ef4d718296 0xc9485f4bdf9ae2 0x306e42187e10ff2)))) (q (q (q (w 0x35c63a089652161 0x306e7678c1b200e 0x210c3f0815b0ff1 0x306c3df4e2b9e6a) (w 0x23547e24c1b9c56 0x11345ea8953015e 0x21e41928eb1084e 0x21043ef88730fee)) (q (w 0x30447158c1b10a6 0x306e5ef8b9709c2 0x12a4685809f0bf5 0x2e6c8148ebc9c73) (w 0x138442a88810ff2 0x2e4c8148b9a9cd7 0x423457a4b9389c2 0x114c7358b930672))) (q (q (w 0x52c28a8513177e 0x201c446433989c2 0xdcc453861b10fe 0x2bc39c84ab0e4a) (w 0x3a41de8ebd1bca 0xce4847899f1162 0x2f7c5cb909f09c2 0x2e7a19ccc111836)) (q (w 0x18e4289c24904aa 0x186c38489f110ea 0x11343a587451f8a 0x21cc43c909d084e) (w 0xce4429887b1082 0x13845cb8bdf1822 0x229e13782448673 0x2bd63db80030f91)))))) (q (q (q (q (q (w 0x2cda5c9c66517a1 0x14443e24b3785fe 0xffc3088518972f 0x313228ccbd10a86) (w 0x2e4c4674b9b86d6 0xe0219cc14b0672 0x7fc3db43818192 0x2f4612a83569727)) (q (w 0xce25bccb7915a5 0x348219cc14b0cde 0xdfc5e684ab0046 0x2e5260dc54317bf) (w 0x3b40758d971732 0x404430d83bd1b8a 0x2e6621388010ffa 0xce60a586750671))) (q (q (w 0x130a284c4bd0a11 0xce428484851736 0x52c5cb85098296 0x24464888848972f) (w 0x1c5c07680eb0d11 0x201c5ca8de5002e 0x149c3a089c912ca 0x152c1de84271586)) (q (w 0x203484589891fca 0x3ae4ee88ce802f 0x25947ab8b99126d 0x1d2c3a086c31392) (w 0x12442e88fe30a52 0x17446ce40ed89c2 0x211c42483bd1586 0x1efc07587b701da)))) (q (q (q (w 0xe4c1d883a5002e 0x12bc27084910986 0x14446088339090a 0x5e5cb814b0a12) (w 0x12142618df3119d 0x14242888339002e 0x52c33a87c30296 0x3ae06f8b60802f)) (q (w 0x5e00b866f0295 0x2c52076c6290fa9 0x52e4068ae70522 0xce63de8bbd0f69) (w 0x2952284c67d0a35 0x1e4459e85278a7e 0x2dcc3c284531587 0x20a441b833320d6))) (q (q (w 0x20ac41a883b0fae 0x3f948338fa2962b 0x1c0c3c38fd12116 0x2d864da8f7906b2) (w 0x3544a7806b1d49 0x1e1c5af90150cba 0x1f2c12a835b0e06 0x200c7488ff6972f)) (q (w 0x2e6643087eb1136 0x1f643f880dd0dd9 0x2e5c41e8849108e 0x41d43c946ed9732) (w 0x34943d98165001a 0x2fa483741659a62 0x2e667b58860972f 0x2d847d183331fa1))))) (q (q (q (q (w 0x2b7a5b0c4e1136a 0x1b1c0d38e970562 0x2e6c37687b69737 0xa4400686c7063e) (w 0x2e5c5b087791802 0x138400b8509162a 0x1bb628d85310a6a 0x2b9c52f8f130019)) (q (w 0x2d8414890371642 0x1bb42a28b1108ca 0x5c2848b151baa 0x1bb628d853109c2) (w 0x1bb419c81650f79 0x142458a851b0a6a 0x419a0b2c4e1002e 0x20a441b8a551422))) (q (q (w 0x20ac41a883b0fae 0x2c5629a851a8ddb 0x3bfc58a8b971bb1 0x17e429f809f0dda) (w 0x1e0425c8a771622 0x5941b7847f0916 0x375400b84e10a12 0x5c3dd41658a36)) (q (w 0x1bb623f88c28a13 0x230e54a903b151d 0x203253bc48d1019 0x2b7c0c48a19162e) (w 0x17cc1008113062e 0x11945be859d1eda 0x14244d8867d1622 0x1bb428f83ff07e6)))) (q (q (q (w 0x5946ea851b1e92 0x5947a48a770a62 0xcda0b2cb150a36 0x5943e1451f83ba) (w 0x148a0b2c51b0d02 0x21243cf83bd0856 0x1f2a376c403108e 0x25747754a779dd6)) (q (w 0x146c33c8164962b 0x146e026800c82cb 0x146c00681fb0f75 0x2c5e1de90b48a37) (w 0x20d43db879d1062 0x42d43d74b619056 0x1f241de89b70c3e 0x19dc3dc87b70f7e))) (q (q (w 0x2fa428d8b611c42 0x19dc261451b9476 0x1f0a5cbd0af090a 0x13840b68b970a36) (w 0x48c0ab83db002e 0x4be0b2867d025e 0x2d0228dc28b1b45 0x3c046ec4b418852)) (q (w 0x2ef66ed8bd29737 0x1eec608cbd7190d 0x5c0be826f177a 0x59433e81230262) (w 0x32d465b4c4d825e 0x1b34384878506ba 0x131c2a0873d12ca 0x3de484583bd0ebe))))))) (q (q (q (q (q (q (w 0x2e6c3de87bf08a6 0xc6418b81dd0522 0x5c2f084e10f76 0x48c09881570a96) (w 0x4bc3db81650cee 0x19f45cb87c3189a 0x16c04a412f8fa2 0x10342638de5006e)) (q (w 0x14ac3a089c912ca 0x1ff43cb83bd0852 0x2d041de908a806f 0x26dc4c480372106) (w 0xc6428d831680b7 0x464270805a812b 0x19f409785091ce2 0x374a28dc01702ca))) (q (q (w 0x3040068a8503f6 0x69c6e682e317ca 0x142428d86cd8522 0x6a4122451b8cee) (w 0x6340ce8244972f 0x258c6088341067a 0x146c137c26f172e 0x249228dc1650a12)) (q (w 0x1424738851b04de 0x9be0b2867d025e 0x20bc33b86cd1f89 0x2d82137c26f002e) (w 0x42e228dc4e10cfa 0x94c1488ea501aa 0x210c3d387f900b6 0x2d866b388551102)))) (q (q (q (w 0x3a9474480d50a3d 0x1e846c08253063e 0x147e1488d670fe6 0x42f40a390b70f55) (w 0x94c50687ae8f43 0x3546138ea5063e 0x359c28f80370f42 0x2c5c3cf451f8522)) (q (w 0x1ec2626c83d108e 0x147c430889b162e 0x1edc5b0805b189a 0x19f433b81191ce2) (w 0x59400b84e10a36 0x51a02dc26f025e 0x24a4512426fa16e 0x147e30f87b88a37))) (q (q (w 0x2c5e0d580c91529 0x3a2461380471cd9 0x9d40ea807a96c3 0x4cc1a0818d16ce) (w 0x375c58b8b61067a 0x142402d812f02ca 0xc7c506405b8cee 0x21ec7e28b1716c2)) (q (w 0x19f44398677105e 0x138402d887d1082 0x1f1202dc165002e 0x4bc73842758cfa) (w 0x1eec13a82d102ca 0x203402dc05b002e 0x2eec81b8960825f 0x11940b28913025e))))) (q (q (q (q (w 0x15143c08017167a 0x15140a5412f80b6 0x1e0400b812f1226 0x309a02dc05b0a8a) (w 0x259406a878517c2 0xef403584c704de 0x222442a88810ff2 0x9be5ac8b2e825f)) (q (w 0x39c202dc67700b5 0x19fc02d416f82de 0x195c2b885fe80b7 0x27c4524878514aa) (w 0x131c198873912ca 0x9d62d183bd16e6 0x142c2878e73177d 0x1e1431e8c288ae3))) (q (q (w 0x1d843c889530ed6 0x29522ffc4270b46 0x15c441885ff19e2 0x20dc41c827508a6) (w 0x20ac41a883b1052 0x295213ac54b09c2 0x131c7f287391492 0x26247e8908b077a)) (q (w 0x18f622984e10a7e 0x33ec0ce8cb117ad 0x14c465e837f179a 0x1b342988bbf0c7a) (w 0x1bb2285c50f0a16 0x1e1c380901506ae 0x359c11b86e511ba 0x3bec0ea8a050806)))) (q (q (q (w 0x6340ee8b6705ca 0xd0409887b7063a 0x2d8407e831f067a 0x18f458b80c716d6) (w 0x15c41bf85f30956 0x142c2708e73197a 0x39cc5ef8cbc8ae3 0x2d82285c5710a16)) (q (w 0x142c58b8ae71526 0x39b4608450b8ae2 0x1214261457197ae 0x9d428586828c7b) (w 0x9d600b816500b6 0x1dac226835314cd 0x109c3b0879112a6 0xf4853876a86a7))) (q (q (w 0x1b8462781eb14ce 0x2b142c785410ea6 0x109c198832f06a6 0x20c41de878d0b46) (w 0x20d441d8829106e 0x142e118854b1056 0x2fa473881310ae1 0x9640738c0e8d9b)) (q (w 0xd6c0a2858d05ce 0x1c24361879106b2 0x6343c787850366 0x15c418f8341202a) (w 0x30ac2548b09015e 0x21bc42c853f0462 0x1c72173c85b10c2 0x4940f7864b0afe)))))) (q (q (q (q (q (w 0xc5c18a838b124e 0x7743ad41258ae2 0x4ac80a831d0f0a 0x17cc2f68125063e) (w 0x205c7ac87f305ce 0x218441e885910de 0x19e428586cd0a7e 0x2972173c4e10bc2)) (q (w 0x22044418a551422 0x99c122471d9112 0x2e943ff8b410f5a 0x17f451186508eb7) (w 0x11343a187871e66 0x1d6c1de889b112a 0xd040c6871d05a2 0x15c42ad8555063e))) (q (q (w 0x13846158b09094e 0x1b36366853f0cf2 0x4962f685f30249 0x2b2c2bf8e950019) (w 0xd0418e818d03f6 0x17cc092812b067a 0x1b34173412588ca 0x178433c850b024a)) (q (w 0xe2c49342e789c2 0xc2c095804c8d9b 0xa543668571001a 0x190c32484010bf2) (w 0x142c09282e717fa 0xb9e27085e10cf2 0x3bfc0d3864517c9 0x19e4285812505ce)))) (q (q (q (w 0x1632092c4e10bc2 0xb9e430885910de 0xda2c6c75f0f91 0x3dba3adc7c50f42) (w 0x6a42b24761833a 0x37d40c647a18716 0x1e842b8834112c3 0x1384285812519ca)) (q (w 0x16c1ed80170bc2 0x4960b282750cf2 0x9542138353145d 0x20dc41887b714aa) (w 0x20ac41a883b1052 0xc6407e89288a17 0x7d47914a05862a 0x1eb47cc87a69423))) (q (q (w 0x1c0446e823700c2 0x55c20186ed06ba 0xb946ec81350b7e 0x1b1c02185ef0ca2) (w 0x30ac45f820701fa 0x28440ee87b70952 0x1efc5848b61140a 0x14fc28584a70aaa)) (q (w 0x16c0b28679024a 0x281613a84e1002e 0x1d043c88e650f91 0x7740ab87c50a52) (w 0x3407e8319026a 0x338a508c4af0a7e 0x3e2a508ca1101f2 0x28443df4acb929e))))) (q (q (q (q (w 0x1004615867909c2 0x359c3ad4a1197fa 0x354091807d124a 0x1ffa3adc11909c2) (w 0x2cbe40187fd14aa 0x1d0436187911ef6 0x55c3e285290e96 0x1edc3df875b026a)) (q (w 0x12b405780c5003a 0x100450880090716 0x28142578bfd1152 0x49429f850b1856) (w 0x16c0b282750cf2 0x1efa3adc4e1002e 0x258c18d81dd0b1a 0xdc3fc4a058a7e))) (q (q (w 0x24946b386c3028e 0x48c265807d0e7a 0xc5c08c84e101aa 0x2fa45e9801d0f7e) (w 0xd8c44440378f6e 0x46416885288233 0x1d043e483bd0b16 0x132c39c89651492)) (q (w 0x16321b1c0d501ea 0x1efc1b1831b03ba 0x10045028037095e 0x11fc2f9851707f2) (w 0x14fc285875b08a6 0x59413a8679024a 0xde270801700b6 0x3d640a785bf142d)))) (q (q (q (w 0x28bc3848db91dd6 0x202480a82550f1e 0x218441e885910b6 0x2c512431b90aa) (w 0x28aa1b1cdd91736 0x74442384031ace 0xc741fc81dd0ebe 0x114c23f85f30a2e)) (q (w 0x1edc00b850b06c6 0x138429f871d05a2 0x1636270831b02a2 0xa4458d81a105b5) (w 0x5c29f850b0b1a 0x2f0444d458d89c2 0x17e40ee85fd1cca 0x14a43a08791063a))) (q (q (w 0x24a4185804c8eb7 0x22523adc31f0eb6 0x33741de88471dd6 0x1d2c384875b08a6) (w 0x14fc0a882d10a52 0x3bac450475b863e 0x1d6c38e4809909e 0xf6c2c684af0f7e)) (q (w 0x4c4099812b063e 0xd0419e818d0f6e 0x19e429f850b006e 0x138400b805b02ca) (w 0x158a1edc12504ea 0x15fc1ed838b0346 0xdc19e8341031a 0x5c270853f0a16)))))))) (q (q (q (q (q (q (q (w 0x59413a867900b6 0x2c5452e4037824a 0x142e58b8b6087b7 0x1e9c1de8e550a45) (w 0x3f6a291c8811106 0x263c1ae823505ca 0x36e484a874b0e12 0x1bb40c6857f0a46)) (q (w 0xb449481dd03ea 0xc640ab82790806 0x3d40a8816d062e 0x3ee432845238f6e) (w 0x16362bf8dd90be2 0xc6449481f5031a 0x33944b18ce3062e 0x1c7612a8f8e8be3))) (q (q (w 0x1efc67285230be1 0x17c627086790f76 0x1c1c58cfb0ac9 0x17c63dd850b0be2) (w 0x220c5b9845306c5 0x1ec23adc8891102 0x7443d687ab05da 0xc72176c1dd1f0a)) (q (w 0xbb22c6c00b0b1a 0x7740e886ed124a 0x1d6c28d818d0b1a 0xc7c0a887b719ca) (w 0x2c9c0c6458d8682 0x16361a08ce50b1a 0x63467d857f0ac1 0x4c42c680070716)))) (q (q (q (w 0x1efc2f8812b0682 0x1eec672840107f2 0x146a2c6c4e10cf2 0xb1c368451b92c6) (w 0x3e2c77582a30436 0x211a2f8c2551f32 0x63c2f885610536 0x27243e5842706c2)) (q (w 0x1d2c3a08709131e 0x6cc2bf87c50a52 0x7740fa8157031a 0x258c0058319026a) (w 0x1efc672854b0a36 0x1efc29184af0f6e 0x35c4294429b99ca 0x35407a87c505a2))) (q (q (w 0x3b4a291c4af0f7e 0x1ac40358edd059e 0x1586213818f0ac2 0x1f2c2b0890706c1) (w 0x1d144c789c913e2 0x1f14294874b0e82 0x148c09a81571b96 0xe2c58b87b70f7e)) (q (w 0x19e4270829b0012 0xa6e2578ce50802 0x1f2c7758a5d108d 0x1d0c38487871012) (w 0x1f1416885290e96 0xd8625787b702a2 0x9be148826f1571 0xc7c095813106c1))))) (q (q (q (q (w 0x145c3dd858d0536 0x42bc09280370f02 0x5c27082750cf2 0x113201bc05b02ca) (w 0xdc3e1412592a6 0x3401881ea806f 0x1e843a984650dc2 0x15041078781167a)) (q (w 0x17fc562858f0a7e 0x20c41de85a30f1a 0x20d441d88371072 0x152c2f084e11056) (w 0x379c2c241eb8462 0x15c41c581a90ac6 0x7ae34081eb0676 0x20c43db80571fb1))) (q (q (w 0x17cc31e836280af 0x34ea13ac33b062e 0x338c09a429b82ae 0xa2c28d83190086) (w 0xd8619d8963062e 0x26241b084c30535 0x258c27082750f02 0x15c19d8b6102de)) (q (w 0x16c34090af03d6 0x9d60b28037002e 0x7469d807d2011 0x42bc5448bd307f2) (w 0x4a431e84e1136e 0x2c5c3df90af0246 0xa6e31e8b08803b 0x7418b85f311e1)))) (q (q (q (w 0xa6c00b80570676 0x15c0b790af0716 0x59434090af03d6 0x9d400b805b006e) (w 0x2d0200ec0370d1e 0x19ec00e405782c2 0x40dc406401d806e 0x742a289130ae2)) (q (w 0x203201bc01702ca 0x5be2a28a9315ce 0x244c0b780370295 0x5c00e85450f02) (w 0x52e07a8dca806f 0x210a0b7c679006d 0x746c341eb86b6 0x4ac4a6831c84eb))) (q (q (w 0xa6e1488dcd16c2 0x77409782ed0dd9 0x21418e831b124a 0x61c07e831f0262) (w 0x30b40068b61035e 0x3b8c0648be51cee 0x17f414884e11186 0x1edc55c845315ce)) (q (w 0x9bc2a2903f0536 0xdc3dd82750ba2 0xfe400b816500b6 0x1e040b785170802) (w 0xdc33d801d0a8a 0x17cc67040178f86 0x15c45eb83151612 0x17cc5cd401d83fa)))))) (q (q (q (q (q (w 0x3524634831d0536 0x14d4738801d0256 0x594287867d14fe 0x26c200ec01703fa) (w 0x203201bc3ff07e6 0x145c23f848b1dfe 0x5c00e901b006e 0x39cc60d401d8a12)) (q (w 0x19f4406854318d6 0xde00e8165002e 0x1de41c089631641 0xdc4848e73197a) (w 0xde284801702ca 0x16e23f84851621 0x5c01b901b1019 0x2ac426188c28257))) (q (q (w 0xffc1f9859d0402 0x406c857805b0a2e 0x7401b812b002e 0x2e443d4401d8a12) (w 0x4ae33c801c806f 0x5c095901b1b0d 0x9547e38236825f 0x3a2c68488c882cb)) (q (w 0x320b7cf6d1636 0x5bc28441af9b9a 0x145c1ff83f30b3a 0x406c857801d00b6) (w 0x5e09780170256 0x200200ec1ff1561 0x26c202dc88702c6 0x14545eb866507ba)))) (q (q (q (w 0x19bc6eb412b868a 0x11c744412f802e 0x2c5c006416f984e 0x2b9c77f854508ca) (w 0xa4433486610d8e 0x9be09780170a12 0x252a13ac673002d 0xd0c772429b863e)) (q (w 0x9d428c88ce85db 0x1ffa13ac26f002e 0x100c19b87fb02e6 0x12bc03d89251ace) (w 0x2a544618efb003e 0x32474581dd0f6e 0x35407a81230252 0x142c6138b611d12))) (q (q (w 0x9d428883450256 0x9bc28482ed0ce2 0x5c33a8017025e 0x2e1200bc0170cde) (w 0xb8a091ccbd1ce6 0x319440041299c2e 0xb9413f8a1e8257 0x69c68e812f85c6)) (q (w 0x64e0c989ea82e7 0x3b42137c73f16b5 0x52213ac145116e 0x1740a4431b80be) (w 0x240437189e68677 0x1ac12a8fb304aa 0xd8e199865a86c3 0x1d2a1c0cb81081d))))) (q (q (q (q (w 0x14409b43f396de 0x17c12e894a826f 0x48e27e81228803 0x14261de81e50e4d) (w 0x3bac285c249173d 0x22ec0a3450f86b6 0x3a72288c0db1a52 0x30422d4287850e)) (q (w 0x11c4249872a88b7 0x14ac1f685cc88e3 0x145621687410ed6 0x103a28cc0c9192d) (w 0x1394295451b80d6 0x10cc0384523883e 0x12a415a8e788a6b 0x112a15ac66f05ba))) (q (q (w 0x35142c1456187e2 0x16360808e848b07 0x1742e8cf3d0291 0x1c00580cc8be3) (w 0x18f60db82348bff 0x3462007c00f0381 0x23401e8019036e 0x5240a38239046e)) (q (w 0x70615186c3131e 0x2982330c46315b1 0x53a334c0090ef6 0x3bf477b414f82da) (w 0x1ac631e86d08d1f 0x1c241ae81c106b5 0x1c244c78fa08383 0xad615a86508dc3)))) (q (q (q (w 0x1612371c1071951 0x109c4e646ed8312 0x1cae1998eea8e4f 0x2ab239fc2551541) (w 0x22d23a9c3ab074a 0x42c26e475b84ae 0x20265af87428ef7 0x22d6147809d0639)) (q (w 0x230e08680a11411 0x270a478c52d1085 0x241e17082dd034a 0x2972484c6450bf1) (w 0x29440c649b1863e 0xb72502c1fb1b6e 0x10a46e14a1185ee 0x29260d38564945f))) (q (q (w 0x309c16e822117c5 0x2a261488a95152e 0xb82549c07908a1 0x3140818e8b04e6) (w 0x2c566108a5484e7 0x216113822b0109 0x133a590c3bd1131 0x38340c647378e6e)) (q (w 0x220478687f89683 0x1c7244b6b8f4e 0x35426542098412 0x2b8471e804c96df) (w 0x91c3db4b8187aa 0x86c1088306970b 0xbae7bc82ea9723 0x2d425cfc8f30f6d))))))) (q (q (q (q (q (q (w 0x22ba5d2c40d13aa 0x36ba5ddc0e90e6e 0x25b41834bbf820e 0x21fc31088849783) (w 0x93413a882e910b 0x9d60758a1c849b 0x2876761900b1085 0x3caa5ebc2551715)) (q (w 0x9742e64bdf81f2 0x2f8e0f98f7497c3 0x512607c61d1131 0x188c3e044998932) (w 0x306e1e984de9823 0x3e6202bc3bd00ad 0x18ac4104c2185ca 0x298c615486990d2))) (q (q (w 0x6240c5827694c7 0x1d840fd905884ef 0x30a604a831919c6 0x954480806b1959) (w 0xe8423a8ab2989b 0x1734295806f038a 0x145429a851d0dd6 0x1ba44a986a90866)) (q (w 0x95c11c88dd0ed6 0xe86273844c838b 0x105c20c83c719dd 0x10cc2954ab391f2) (w 0x31a60d4824698cb 0xc521a6c25d0699 0x11a218bc3170ee2 0x134e23f84d3014a)))) (q (q (q (w 0x8e411d89451451 0x12c425987148ee3 0x28a602f8ba4928b 0x1bc29686a70e89) (w 0x135c08884da974b 0x31ae0ad87688223 0x2ae2643c8bd06b1 0x2f940d38b0f0a8a)) (q (w 0x20da64bc1fb03fa 0x97a654c87901d2 0x31c360425f8cf6 0x95411a4cad936e) (w 0x8dc0a48e9a996f 0x313a670c98f0d86 0x1a5c5894cef8642 0xf5c0ff859e8d2f))) (q (q (w 0x346633b8e1299e3 0x1742198b57028d 0x34c60bd808096af 0x3baa69dc3d31e8d) (w 0x1c842e64d458e02 0x2ede1f88bb68e43 0x241234bc6971dd5 0x35c60fe8243038e)) (q (w 0x27aa6c0c52b10e5 0x57c19d4da380ba 0x92412a8f688677 0x22246cb88609b87) (w 0x9744628b509bab 0x10060af840096a3 0x9026f2cb111d7d 0x377614282691bba))))) (q (q (q (q (w 0x37d63ff8d6b0f2d 0xa444e180c91fd1 0xd2621583489c1b 0x385e1ad895d1e65) (w 0x1fca724c25514cd 0xaac3e34df59bea 0x39b65fe80cc9cd7 0x1852738c0fd1d09)) (q (w 0x413a60ecf73183a 0x39ce42188830232 0x3a4606382911fd1 0x1f8a236c48108d9) (w 0x225c43a87fb1592 0x12845a14ac98556 0x282e003810f1416 0x1fcc41e8b991295))) (q (q (w 0x21247ca835a9d2b 0x2184395883c9d37 0x213a74ec85b0fb6 0x216a752c8a104aa) (w 0x1ac5644d999b32 0x1c743f84ac98ff6 0x1c763ff87f30ff2 0x228c45c8d451085)) (q (w 0x37c438e4d459ef6 0x3b7442e471d8ff2 0x3ae677588449d6f 0x3dec45c82ab0e02) (w 0x21542738eb69d87 0x4064761886110a6 0x196c58f4eb78e3a 0x1ca439186c30f0e)))) (q (q (q (w 0x100c6b38e950822 0xbc0bd83b9010a 0x157c1b9854913ea 0x34140c38de50ac6) (w 0xb5c057829113e6 0x3dec3f84085863e 0x104638486c306b6 0x3b7a391cdf10ff1)) (q (w 0x385a4eacf7b13aa 0x200c3fb89f584aa 0x2c7e3ff87f90fe2 0x215441e89f510a5) (w 0x27524fac85b10c2 0x2c9c1b985491d0e 0x3f9c3e08b11094e 0x3a142e28b1f13ea))) (q (q (w 0xc7c18680850682 0x3a4433d8007015e 0x112c32086430bfa 0xdbc829836d0cf2) (w 0x38341428e790c2a 0x19dc148866f1ee6 0x34e472a8e9a810b 0x842a4851b0806)) (q (w 0x129c0bd855f06e6 0x1c9438087c11622 0x51435f88b91fce 0xccc58f4021815e) (w 0x2c7e3f887d31006 0x8441e8b9913e9 0x35402080fd163e 0x8404283188043)))))) (q (q (q (q (q (w 0xdbc2258f7320a6 0xa1473c861506da 0x19bc2fe86430c82 0x19dc748867b0cf2) (w 0x8614882d71c1a 0x15240c68b271bc9 0x190c010820103ea 0xa1473c861506da)) (q (w 0x86148866f1c1a 0x38ac49280fd026d 0x7ec123408582ae 0x3a1209bce0d05ae) (w 0xc7c2b38eb70afe 0x351480c4b1f8632 0x1fe439f87f09a73 0x34e442e473f8ffe))) (q (q (w 0x12ec328473f8e7e 0xa3c06680ad091e 0x383400382d3050a 0x31640264d459d22) (w 0x4ce71580850266 0x218442a84e710a5 0x138426d87231a72 0xc6418f81330e7e)) (q (w 0x2b2442e4133895e 0x35dc4214ac98556 0x1cfc5648ad51a73 0x3f451f89f31c56) (w 0x12ec0568133021e 0x2bc31784a10982 0x12bc33d866f0cf2 0x40c42b180cd0a8e)))) (q (q (q (w 0x212099c7b7000e 0x3dcc30a8021091e 0x1edc33786791c1a 0x86748867b026e) (w 0x1440ec81d300f5 0x38ac49280fd1d0a 0x115c75f448f82ae 0x2f9c1e78de906e2)) (q (w 0x2c7c2c0857f188e 0x123c3db866f1d0a 0x220a30ac67b0cf2 0x103439fcdb91caa) (w 0x359c74a84110e52 0xeb42b044118806 0x1341dc84111a62 0x18546838d050456))) (q (q (w 0x2bc1488319063e 0x4dc3db866f0cee 0x3a4433d8679091e 0x173c74d44119c1a) (w 0x1ec03e8249083a 0x3a6c2268d6c80fb 0xed40bd807d0806 0x27c438087411d3a)) (q (w 0x1c740a286bf1172 0x43c02080fd13e6 0x159c247841101aa 0x19e47068007015e) (w 0x19ec09b87b70cde 0x194203ec6771d22 0xa3c148807d0266 0x383416b82d3050a))))) (q (q (q (q (w 0x8409b8e910cee 0x9e401681da80fb 0x200c3918aca805b 0x1ffc3f987f90fe2) (w 0x217445188848267 0x38aa099c1332032 0xb409981570272 0x3afc26084bb015a)) (q (w 0x19442af84af1416 0x15243db8007015e 0x55c03d8924805b 0xdbc5d380cc8267) (w 0x10c03f8c230896 0x4e6003838f0096 0x33842e887751be9 0x4cc09c84031ace))) (q (q (w 0x16042bf81d903a6 0xb42b38649031a 0x7d410080430096 0x1f40ee830b0622) (w 0x19bc09b87b70042 0xa3c148867b0cf2 0xb5c16980af050a 0x8674886771c1a)) (q (w 0x224c29582551d1d 0x225c80c887f108a 0x21b443f402d8556 0x124401682ab1256) (w 0x106c20e857f1ac2 0x12c71e8d37031a 0xa4418881f50402 0x19dc7068007050a)))) (q (q (q (w 0x1edc33786790042 0x1f0203ec67b026e 0x3f9c01681399a6a 0xe1442241db8a92) (w 0x188c20c87c10556 0x7d620e83db1096 0x34d41da8c3505e9 0x10641d386230f82)) (q (w 0x1ffc4248a410f5a 0x9e600380af113a 0x225c1c7c3850f81 0x224a1dac4191fce) (w 0x10641558fe7071e 0xc7c13c83b503ea 0x76c20e8ae10632 0x4e444941f58a92))) (q (q (w 0x27ca09cc2ab1fce 0x225a13cc10f01fa 0x1f042e58d350b46 0x3bac3828fe713e2) (w 0x3a0a1c7c54904aa 0x3fb442083b5937e 0xed43f3441189c2 0x13dc208838f10f2)) (q (w 0x210a1dac4e109ce 0xc7c1da8883071e 0x7d409c82790632 0x19bc33c80070a92) (w 0x7d62b3867b0f6e 0x40942a385550835 0xa4403e81f507ae 0x19dc70682d7051e))))))))) (q (q (q (q (q (q (q (q (w 0x1f609b80211d22 0x151c2b183850199 0xa3c14883d7204a 0x84706800705ae) (w 0x11420fac07d1d22 0x105c026805500a2 0x1321c7c679115a 0x38341c78d050456)) (q (w 0x19bc33b867b0042 0x39e4629422b861a 0xc363378b431aae 0x1c241558eb92031) (w 0x168c43c438f8f1e 0x196408c8f5f09ce 0x19442fe838f0cb6 0x8ac1ea83cb1cda))) (q (q (w 0x1c169828f063e 0x1f42af86791c1a 0x1edc0fa85490272 0x8433d866f026e) (w 0xa4416b86771d22 0x9e420e81da8273 0x27cc01641db95c2 0x10742518651183a)) (q (w 0x38f420d8687061a 0xa1418c80430096 0x15242af800705a6 0x1edc0fa81db00fa) (w 0x19ec33c866f026e 0xb5c70686770042 0xc2c09c40218522 0x22a432840218042)))) (q (q (q (w 0x7446a280850cd6 0xa441858341091e 0x55c09b867705a6 0x84715892500a2) (w 0x383433d8e910cf2 0x249407e8051026a 0x19e401081571c56 0x3834142828f0cf6)) (q (w 0xf5c2a440219d22 0x3522016cd3514d6 0x14c1d7407d947e 0x3e644354053800e) (w 0x4d624a840e810b 0x368a02bc4e700ad 0x5043d3880b212e 0x215485287e0826f))) (q (q (w 0x20c443988811112 0x168c423413993e6 0x173c2e48ea504aa 0x37424c8b8c83a3) (w 0x1ed40edc9651172 0x11c7f541f58e02 0x1f5c6138e890522 0x3bac1728c09063e)) (q (w 0x194c3f38fad04aa 0x11ec304422b8cee 0xd8c65a865d043a 0x1acc3c2811f023a) (w 0x188c3da80dd03b6 0xd6c0de84ef0c3a 0x7d43de8abf0666 0x24040a287fe83b7))))) (q (q (q (q (w 0x1f2a0fac7090d86 0x14fc74481dd1c8e 0x131414884911e56 0x8767f38c2701f2) (w 0x22543fe88bd1201 0x2bc0fa8763043a 0x3a2c0d582e5152a 0x7bc3db8677001a)) (q (w 0x5bc74480d501f2 0x3f9c1a08ee5184e 0x8763de81db0f66 0x3b94613854517bd) (w 0xa4424887dd0682 0xbf474542859fce 0x8743f4834116c2 0x76c262861d050a))) (q (q (w 0x8760c3818b1fce 0xf0a142c2610f6d 0x131c26585a30e3e 0x12c424982a90e1e) (w 0x14a4226842d0862 0x1cf43a5878f0a56 0xc2e273861d0c46 0x876315821d0f71)) (q (w 0x2cb2186c42b081d 0x39241b1c5cb0736 0x65c00081ed0b46 0x99436286d30dba) (w 0x17444f5832f036e 0x27c412a89011dd6 0x52445c87010d7e 0x99667289608003)))) (q (q (q (w 0x18ac30e86791049 0x1e1c4d88c28871f 0x3543938743102e 0x51c7558497158e) (w 0x139c18586c30292 0x20947f3838f103a 0x18ac24888190c3a 0xf0e33b8822876b)) (q (w 0x9942a18821076a 0x206430e88251fce 0x252a1dac62b0922 0x95476080010662) (w 0x124430e87ed0c4e 0xed43db83c30c56 0x18ac30e88250fda 0xd6c18f85708003))) (q (q (w 0x1d8c40b87090712 0x7743cd8e4700be 0x91c410824904ce 0x35c43b0853f048a) (w 0x208c7f38265033a 0x209424888190cee 0x512132c62b0c3a 0x6140f08cbb0166)) (q (w 0xd6c19783310da2 0x786384898f0d86 0x78418586791039 0x189c7f38dab1042) (w 0x208c12a861d104a 0xed624888190c56 0x207420e81790105 0x7843ba830b1c92)))))) (q (q (q (q (q (w 0x20e12a862b0c4e 0xdc411783ff1bed 0x3e0445580f90136 0x80400685fb0f06) (w 0x395c57e8bff03ba 0x72c04188690a86 0xed40c781c70346 0x1ac0338255102e)) (q (w 0x208c13287b7100a 0x194c0d9857f0cee 0x206430e88251fce 0xc5a041c62b0922) (w 0x26e67285430516 0x208c1ae8a071c8d 0xb0433b824905ca 0xc5423481dd192a))) (q (q (w 0x208404d85711892 0x3394615853f0a86 0x634658860f0516 0x1f5440c80010106) (w 0x18ac24887ed104a 0x67f384c50c3a 0x69c5f28b1b0f9d 0x284413740838a8a)) (q (w 0x1e0c05080a7126a 0xa445738ab91e56 0x1f740d289628137 0x20c2a18905160a) (w 0x3f9c148861d0922 0x2c3c3068efe8107 0x258c0968af111f2 0x1ea442b81cb16c2)))) (q (q (q (w 0x3a2c61682dd1cee 0x2c6c02e806b17ca 0x150c43387dd0ff6 0x3f9c14886270922) (w 0x1f9c33b87e881f3 0x22ac0c68255067a 0x77418f818f0342 0x4b42ff8a94825b)) (q (w 0x18742488a25152e 0x3f9c14883170f6e 0xd6445e88008347 0x2a541728b1b015e) (w 0x2d6432841b397ca 0xadc56689bd166a 0x155c4b1818d0fd2 0xc3c0d981ab0342))) (q (q (w 0x151418f81a301aa 0x20c3db80f9062e 0x20e7f382910c3a 0x22e43db87010455) (w 0x1f4c3f48149034e 0xb744b180af0fba 0xa4430e84911d16 0x6ac4b140f99fce)) (q (w 0x3e458d88910fd2 0x26c041861d0c4e 0x3e62488fe70ca6 0x258c1248ddb040d) (w 0x279c0b78e890a86 0xc7c40088910fd2 0x6cc1728b1b015e 0x35407c8be5152a))))) (q (q (q (q (w 0x26c041861d0c4e 0x3e62488fe70ca6 0x2bc1ac89491001 0x2f9454a82e51636) (w 0x3d9409687fa8347 0xb7464b80af0f6e 0x7740d1818f154a 0x3e46138a97063e)) (q (w 0x4148809b0106 0x189c7f38491043a 0x76c32984c50c3a 0x2d6416f40018f7a) (w 0x20e2f685f30ca2 0x36ca000c0010f75 0x26e0d38da7000e 0x3e60a8809d02a5))) (q (q (w 0x28b472c81ff13bd 0x1c7f8412d818e 0x11c4ef8ff08347 0x392c03c8ae08367) (w 0x7860d387b683b7 0x106210ecf7d0319 0x200a115c41b07e2 0x8be7f987b10be2)) (q (w 0x1062132c62710ad 0x179c79942c18766 0x1e1c182830ba11a 0x3a435e896b139e) (w 0x2cca1d9c4e7115e 0x8417043b58ab2 0x21ec404852a8787 0x9e40878f9d083a)))) (q (q (q (w 0x229406a8ae1020e 0x12c53588fe87e3 0x29ac7fd43ff8cee 0xffc18e804907e2) (w 0x19c4148816f063e 0x30425643f18cee 0x23fc1ffc38508ca 0x233c33b83f1001a)) (q (w 0x2b8418e43f18cee 0xfc43e244119c7a 0x3bb455282e287e3 0x2a5c11082911346) (w 0x112e77f80a5184e 0xe242b185d913f5 0x2364168447b8356 0x9454a42d182ae))) (q (q (w 0xfcc744448f804e 0x10742ca83f38a5a 0x32470984190836 0x12662478e8b05ca) (w 0x1f042ca84b507e5 0xb04653841b083a 0x1264171819f034a 0xa443e782d10f7a)) (q (w 0x11ec2a28e8b05ca 0x123c3388677206e 0x19f43df87c507e2 0x192c2c242d184be) (w 0xfc64908563157a 0x3b8c26a8663184d 0xf842a28ab90bee 0xfce74580070522))))))) (q (q (q (q (q (q (w 0xd141a08b1b0d05 0x1654744831d1cd2 0xfc41f98a431e56 0x30c20c822b0836) (w 0x1c14880230192 0x11ee2478e8b0012 0x25944a984c91b01 0x3eb422987010e0e)) (q (w 0x54c3de8eff02ae 0x1a0c7d589f30c8a 0x3540c682ed0682 0x1654744831d1b5a) (w 0x1edc0cf8e8b05ca 0xb8c52183b9034a 0x3b8a176c48f0522 0x161c17685f70446))) (q (q (w 0x8ac20d83f3083a 0x67c0d281ab0582 0x3a2c148847b05c6 0x150c43342c1891e) (w 0xfcc0d583f085db 0x106c29b851905da 0x123c14884190456 0xb043398ee30cf2)) (q (w 0x288c18b42c19d16 0x19143098663150a 0xbb614885f71dc6 0xb4412f82c10f7d) (w 0x22d411088be8583 0xfc645f800c862f 0x1c243a0850f11e1 0x114c24e87330e62)))) (q (q (q (w 0x383c34186631dfe 0x336456f43f3863e 0x29ac3e085ff07e6 0xac405782ed0a8a) (w 0xfce5f28b1b02de 0xbb42a28a6b122e 0x17fa23dcbe51636 0x1514535847b160e)) (q (w 0x12c20d837305da 0x107418782210402 0x5bc5f282910822 0x210c2748bd485db) (w 0x1af4662884f0ce6 0x1fc442087d9028a 0x200c1a183f288f7 0x3bd43fb859d198a))) (q (q (w 0x22e42e681450b42 0x240412a87010e06 0x7d43ba83730092 0xc7c07e810f08f6) (w 0x41c05780d502de 0xa4418e82470f6e 0x1ffa0facbe505ca 0x11ec0fa8359117a)) (q (w 0x43c024841b0672 0xc7406a80fd020e 0xc7c5f282e505da 0xa44208841d02de) (w 0x243429541f5815e 0x110c3db8d2d1dd6 0xd6c124880f1c96 0x1d043808047083a))))) (q (q (q (q (w 0x1fe4274852a85db 0x33144a988030ce6 0x1eda1f9c7030e0e 0x3bac12484999c96) (w 0x3bd43fb83f306b6 0xbb445c81450ffe 0x5bc18f82910672 0x41c07e80d5083a)) (q (w 0x110c3cf42ed821e 0x1f6423d81591c56 0x41c08782ed0fe2 0x5bc18f80d501fa) (w 0x2bc1488411083a 0x15142528ab882b3 0x632176c41b0d0e 0xbb40d0855b11d2))) (q (q (w 0x2bc4110804b0836 0x5bc0fa8159152e 0x2a5c1108aa482b3 0x17dc3318ee283eb) (w 0x3a5c4c342ed8522 0x106c176855b031a 0x72415b81f50092 0x5bc0ac82e305ba)) (q (w 0x191417e41598522 0x3422581f58576 0xb8c16e81c902b2 0x2c3c5f243f38522) (w 0x1a1a176cab905da 0x68410384118b2a 0x22d45588be5192e 0x112c15e8317031a)))) (q (q (q (w 0xfcc1f882ed001a 0x150c208447b82b2 0x11ec16a8a23040e 0x112c45a8317057a) (w 0xfc41768ab1001a 0xb043df815907e6 0x1f2a0acc2d104be 0xc3c12142079202)) (q (w 0xe1c1e3841a8583 0xbb60868bce85a3 0xbb218bc3c305b5 0x115c67a42ed8016) (w 0x30c0aa43c386da 0xbdc18b43f38216 0x115c1ef4411833e 0x332225c4490886))) (q (q (w 0x151223dc46708c2 0x128e68a84611f9a 0x1f3225ac2551f9d 0x182c2fa44c98c4a) (w 0x15860048e348ab3 0x344a2c0c0f11911 0x7c466745c98012 0xfc60b783f08bcf)) (q (w 0x3882304c9db2085 0x2c461460b800e 0x18560058bce8c27 0x42f2029c18700a5) (w 0x56c288464582c2 0x19ae0838a048a23 0x2d5a359cc1915b1 0x1841a446c584ae)))))) (q (q (q (q (q (w 0x6ce00381b28693 0x1aca334c0c10cd1 0xec414c46b3870a 0xec6273878c8533) (w 0x17412988c5028d 0x1b4e2578e2c8da3 0x38b22f8c2530be1 0x43c81e46dd92a6)) (q (w 0x6346f38cd48e3b 0x12b40828b688e47 0x1dbe230876f1db6 0x323c6c8a912e9) (w 0x23e461e47dd8c12 0x1c8138cfa900b 0x202669e8d35070a 0x202e4568c81082d))) (q (q (w 0x133c26380d51e0d 0x212e0cc87b6901f 0x24e21d3c3a70769 0x188443f43b5884e) (w 0x21b63a685f890d7 0x14aa442c25f0f79 0x1dfc26548919b06 0xc9c2d5891a8eff)) (q (w 0x225e2e28b448b57 0x227666a81d319cd 0x1e9245acf770f6d 0x1e743cf87b1193e) (w 0x200c64f87f0917b 0x20aa45fc7f70fde 0x1fce3f9885301d2 0x3aca461c0e91cc5)))) (q (q (q (w 0x632462ceb11782 0x234c0a348f18822 0x28fc08b48d39d66 0x119414a85fa822f) (w 0x24ae0e38b1c921b 0x25261ae89e3210d 0x37544b0ce1510f9 0x23524c3c8611142)) (q (w 0x4ec71549a38d32 0x16c42649b182ae 0x3d5c35d8b1280b7 0x2b40be813e8d77) (w 0x1e9c72a8a28827f 0xef43fc88551106 0x26f643988551102 0x26fe6b38403066d))) (q (q (w 0x22f24edc2c91809 0x1e5a45ec7a71b72 0x28163f887ff04ba 0x73c5f248bf917e) (w 0x1fe20ccc199135a 0x139c43049ad9de2 0x1ffc035885a9417 0x2a162298b8c9447)) (q (w 0x214a552c1bf12e5 0x254c46a4a0b9416 0x2b260b688d8958f 0x173c2e58427201d) (w 0x137423584de9597 0x2b361938af888d7 0x2b7e2cb8d0f0b3d 0x1eda57cc4411c79))))) (q (q (q (q (w 0x109c41e4b0784aa 0xf645e24b1d9092 0x2d5e2138836963f 0x2ff22dec1f30b79) (w 0x28f426d4b59879a 0x118458483d90952 0x85c3464a3d9616 0xd640de865d196a)) (q (w 0x31c3da4b6986b6 0x8525c6c2e505ba 0x3a2c54742158732 0x27c47a98356978b) (w 0x1e2e3c7878b0e12 0x17ea299c5330cb9 0xa4c23283ff0a8a 0x11fc4be8418979f))) (q (q (w 0x1f5a5efc3851696 0x3ac441780dd1d9e 0x1f6c192883c9833 0x30760f288588fb7) (w 0x206a5a8c15f16a1 0x75c2b14c239f5e 0x1f9a614c1a117ca 0x17320adc7ff02b6)) (q (w 0x10ac5f04c35a0e6 0x314e12a85cc97c3 0x85629582150a51 0x1c043a0835b06b2) (w 0xc9435e88b90d6a 0x322653280169903 0x1eba64bc0091b91 0x2072667c7e902da)))) (q (q (q (w 0x97c67582390596 0x1afc421896b0dce 0x1747df85110d7a 0x220c3f087f904ae) (w 0xb2e0368bb91112 0x10cc3a08d8b1141 0x36c7df8ad11172 0x1a8a288c7b500ba)) (q (w 0x13c11c81491eaa 0x2b444c786c3006a 0x1d2c2d785ad174a 0x147412b8c4500ba) (w 0x1f9c48587d30fd6 0x1b45dc82cb0a22 0x10bc1cc8766806b 0x196c29581df08ee))) (q (q (w 0x27f41838c65194a 0x25ac06d832d09ee 0x22e43a086bd0f0e 0x16ca0efc05d1f7e) (w 0x248c5c884f3073a 0x95c3628c650b9e 0x1d040ef88a10866 0x22e44b589f10dce)) (q (w 0x36c7df86bd0d7e 0x1a7a0efc7b500ba 0x14d4008801901ca 0x1aac11c8149028e) (w 0x17412b898f0d86 0x15d412f80ec865b 0x7144e381830fb2 0x195478787571dde)))))))) (q (q (q (q (q (q (w 0x173c2e68637073a 0xcb43a5877518ca 0x1f4c3f5825700ba 0xd40ef87e71216) (w 0xd60368bb90596 0x173a036c6371ddd 0x3b61ce839f1206 0x254c632811b00dd)) (q (w 0x2cb20c1c4330d52 0x2744ca41c58aa2 0x150c7ff41df8526 0xcb65928e4c8597) (w 0xe7e1928a3718d5 0xdfc6f98cfb1799 0x331c5a6442f8a86 0x1bd223bc4590f06))) (q (q (w 0x5a43de44f383ca 0x2072288c7b30f8a 0x1d4c1b845358c56 0x110420145759872) (w 0x2a342cf45af8886 0x192463f459f8b2e 0x37cc1b845b38aba 0x249c3db4655999a)) (q (w 0x55c46c909e8d3f 0x100c53346a384be 0x1740e046c59092 0xe2452146f584a6) (w 0x224c19987e28ea7 0x101c0ac8fe88ecf 0x240e32583168fa7 0x242e3d6805d0ffd)))) (q (q (q (w 0x1eea493c3c915ed 0x15dc63b4a378fa6 0x3f3c1dc8a4c8aef 0x1edc20d8327146a) (w 0xb6c51988a104fe 0x31dc003864b0cde 0x225441b8c730a7e 0x15dc1c481ab1b52)) (q (w 0xc847f986b0946b 0x263c51b8eeb1812 0x2e2c2e787750e12 0x82c20e8a3504aa) (w 0x6343db89fb110a 0x28cc06486a30512 0x192c337867905b6 0x101c0ac8da91c02))) (q (q (w 0x6ac2a582c3000e 0x31dc2b3857f0712 0x1522351cfe90417 0x82e639820b0ea6) (w 0x2ac45e986b31501 0x82c35181ab000e 0x22da105cd7f0aee 0x36ea2bbcc051176)) (q (w 0x32465346a38012 0x1c81c420b8416 0x1d4e12a8c6e8d67 0x2a222e3c5c70f6d) (w 0x2ae479580a50142 0x97c19c4a358522 0x35743268778946f 0x92412a9044949b))))) (q (q (q (q (w 0x29f60c48a7c951b 0x328433380490631 0x176c2af4667938a 0x2c22592c1a9048a) (w 0x8c6a94b4d9b9e 0x6ac19682e09723 0x157c0eb8e4c865b 0x119447d84ac83af)) (q (w 0xb8c188824691f7 0x38b25d2c1a502aa 0x1662622c90112aa 0x3d0441c4599968e) (w 0x34842528d0a968f 0x19ac0fd8cc098d7 0x190c5ba466b9c4a 0x31be33787d096eb))) (q (q (w 0x33063d5825d108d 0x3cc2666c6771b7d 0x8ac1b84cd5864e 0x338653d801699b3) (w 0x32161b684bb1909 0x9d21d1c3a31621 0x139c43f416982d2 0x79473282e684eb)) (q (w 0x216403087aa9623 0x36fa588cfcb1622 0x3b641824ce78cf6 0x1a6c1ac82c50f86) (w 0x14a44f1874b0e12 0xb1666689f30e5a 0x36fc25f84af0cde 0x150c673862b0f82)))) (q (q (q (w 0x33ae6c286250f9a 0x11843b7897f156d 0xa5c52b82b28edf 0x128432185f88567) (w 0x3402a80f30566 0x33ac00b80bf018a 0x12ec8138bfd0ede 0x18943e68d851b7e)) (q (w 0xb0c17f862b0f82 0x248c1638ef892ff 0x263c3c88b110ee2 0x14b43a587410e12) (w 0x333417f873f0806 0x1dc60798154858f 0x409c5fe876f19d6 0x1f046c28dbf0976))) (q (q (w 0x25fc31287cd0c56 0x2c463378dbe94af 0x54a67ac6490d99 0x33d43db82c702da) (w 0x12fc257800d1622 0x25fc675853f19ce 0x150c25d902714ae 0x36146df8bfd0ede)) (q (w 0x18ac3e086250f9a 0x12bc0a782c699eb 0x150c29f8ce7097e 0x2ff43b78ceb01e2) (w 0x36146df84bb204e 0x18ac3e0897f19ea 0x36fc33786250f9a 0xb1e51987b6829f)))))) (q (q (q (q (w 0x1194256855b029e 0x150c4bf8a5719ea 0x361417f86250f9a 0x1e4a0a7c62b0f82) (w 0x1f2c3e887c91956 0x3c4162476f999a 0x12fc25781551a02 0x53c2ac8b7519ce)) (q (w 0x361405f8ad91b7e 0x1f3431587c108ca 0xc041d845598c4a 0x21042d183bd15b6) (w 0x21244278847107a 0x1d044b287910ede 0x3614666873f0a5a 0x2dd424f85b28603))) (q (q (w 0xb140bb830092ff 0x346c813897f0cde 0x18943e687a10ab2 0x12bc6c28ccd05fe) (w 0x1f046df84bb097e 0x53c67382c30c56 0x40c4509800c8603 0x5b42df8d251a42)) (q (w 0x12fc2578d85058a 0xb0c31587c11b7e 0xb16180814f19ce 0x346c08280bf1a95) (w 0x25fc162455988c2 0xc04404866f199a 0x53c6c285590976 0x18943e682ff1b7e)))) (q (q (q (w 0xb16161862b0f82 0x1dbc42786c5108d 0x14b43a289f112fe 0x202433782c50e7e) (w 0x339c0a783010f6e 0x361466686250f9a 0x36fc25d84bf095e 0x53e161862b0f82)) (q (w 0x5b4162c5bf1429 0x12fc0a787c48603 0x53e6df862b0f82 0x19bc2a185d50019) (w 0x1cfc65587a68edf 0x21545b989f30602 0x1e8619388731106 0x1e844bfc3850455))) (q (q (w 0x2b54440884306e2 0x284e1c28cd88f43 0x24e43ef83010f49 0x2fa421383b11956) (w 0x361431587c1029e 0x8346024301864e 0x2a34384869b03ba 0x2b343c7825904b6)) (q (w 0x168c1808a0b202a 0x53c5f48a3b0ede 0x1f046668d851b7e 0xc9c31287cd0c56) (w 0x106cccd0f96 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,18943669410329915909079727572120764447),(2,3173083187703512645638),(7,17229111589063160728993801),(8,145141507874825),(10,747804643539490373091471999016),(11,1094496220117393614),(14,8670938089180433309847),(16,1121499123834839191),(21,1080987069898670224),(22,8929264581400738447499),(25,4612122900030191558685),(26,623994323613861535828511416337),(27,126456052187152),(29,827043686533867342118183862342),(41,792728652911616139),(43,37782879903088132489469969),(45,9150593972440189042721),(54,1621353596187115559),(62,76171182131347188388020363),(65,5050921700294431971735152407011494),(66,39881180549390833732995647108125417504),(73,6368958884011645846577117779017768),(74,8965964399368870363290),(76,66498742345067554189582476),(77,571996610354788220889556443309),(83,116010826260627),(84,874013476387037888069861900317),(91,123623216985036756824997898),(93,212949565034410780403521675274),(103,117659959279767),(105,9187568539678377894089),(107,1841989291971141638),(108,309519165923789313519502458912),(114,1751932692720738310),(117,1022612225890252600466699935773),(118,279801350429790208583092281358),(119,29319808829438023770046493),(124,10738720915),(136,66499000698567076326113426),(139,71032730812567764683939986),(140,9298240005718076661856),(145,8929264586899236511901),(146,15827815375333176762400),(148,7932924208295196278922),(149,5111781306086415294320222111416352),(150,8670902060383414247575),(151,3752698912905893307607043270770714),(153,67706930240863943483523105),(154,12322825909438941618190),(155,4543690597877144389958563132596246),(156,5111746643766496111482519551737903),(159,304929558831391210225083280264569799442572),(165,968376734893449351),(167,977368534273679392),(172,133603213631566),(173,8855148809891133005857),(174,3579078221848289452046),(178,6125797787819870336855373083172906),(180,40546382737161797752294232702287544349),(183,1094478076094898315),(185,4685689757393953241241532473016346),(187,716158662213771398),(193,8701433523733667265032464413892622),(194,222104838832168),(200,31131758528153741401669642),(201,255032272593907155633241767950),(202,896306371543924372040243961903),(204,8966176068551893704873),(205,96768768680071),(209,1035945575932190859),(215,7932924208295196115082),(216,64987400589598832329089163),(217,7896138809287613046923),(218,824257699600760977),(223,8855419053355559501905),(224,130868618266211813188427790),(226,36271648728984866989113383),(232,7464550728467797665528642026471471),(235,9150666051479267647654),(237,7637740264971633303691),(239,8966158051953823932563),(240,127005875298350),(241,240188176272882659873069162527),(243,11142315338119445266446),(244,13355924648406880313355),(245,96722330575259264895811616),(250,134703060820136),(259,11806997106822568337440),(260,70730646913613845308473515),(261,136903090692231),(262,2810190655469984281018578707262597878245679136),(265,9150566911255912357917),(266,58491792259051910611248842437237645338),(270,824257699667894444),(273,1139545412208287850),(274,1094503917571096749),(277,13893214406),(279,41875428411633556984606132144085139478),(281,1059696320886729280101571313679),(294,86446239720617418101612566),(303,1581239),(305,132503030833198),(306,126457662333006),(308,1085468127255675049),(310,72846045570359781772984464),(311,616567590146571189319584022696),(312,63145348291007673556275872826944610333),(313,64986662715332832934453383),(314,8486511148949247336539),(315,1080969475833340078),(316,9298167922280885215325),(317,129204361674891),(321,18943669410322057190275958781503733807),(322,97318390079534),(323,968375087236817043),(332,41210976806738123073608841993915646098),(333,57124143269711187126960142),(335,279806791223248854758038175773),(338,4612122915974116999197),(340,7707625170669437038695704552898632),(341,1982567),(342,128150416794022560659816468),(344,103916131229862),(345,544749839051600474697813344396),(346,616567288136468207895427080342),(352,851283145722814619),(354,7932820615057198162054),(355,1053944578527281198),(357,1094503917570711699),(360,986406529787338887),(371,896344759624742151614636867626),(373,136352328237113),(374,76473192153242926384005267),(375,1040455771018895529),(377,9150512881256066572303),(378,554660008826812768581927919752),(381,1116998273120755879),(388,94904624852840169098043423),(389,517286689366230118061172669833153459150879),(390,12322933991431280402446),(393,6899906541816393212043),(395,1121499123901980838),(397,10551893412126692392977),(406,74962256293718160435232903),(410,37478951172067865624117276),(411,14508844018487257410519054),(412,105563720744993),(413,10551830369978246414353),(415,9335146978823103701131),(419,111527207249060129654824974),(420,4169432591649756012561),(422,111225787599529899735916561),(425,7362824205291480153206371719323709),(431,136354878062608),(432,34155069282441135797829663),(433,61146921975065661993152149504106299436),(435,100616052662429),(436,216059672625224),(442,26297235985448724523532298),(443,8634098644228005576842),(444,15053002578592818323462),(448,100953275899579284265820174),(455,15100985431),(463,19647221536763092773609498),(464,106390084321065885076414496),(465,8486475169637500330190),(467,131957033328807),(471,6494010606653822566534),(473,2535585955985303143781221217329166),(474,309519165923789306371334471709),(480,7343049349592778218679346689310730),(481,1139531116678127770),(493,309519165923766780676683456544),(495,8634067138824709456076),(501,309514329630138465305336471574),(504,8965964399369407094918),(505,986391135013560455),(511,8966158069548157690003),(512,34155069282443883503075345),(513,1080969473349263407),(520,1121499123834757255),(535,8966176092743297212554),(539,132505379938511),(542,1085485721589465289),(548,123709286916241),(549,579423948580465090505991618705),(550,12987016787981905813536),(551,12416573609),(557,972895731307700371),(565,8929210537655118545042),(566,1103514964244193426),(568,4206258514807447158802),(569,7707909931336695836263705259753531),(571,8966135551550423122054),(572,1884275),(573,8966104024150317392006),(574,599232500292500697545736077446),(579,117658348314654),(582,118209782218911),(583,1094484123408851079),(588,96767426256942),(593,73450877604221746274427030),(602,72544183090809514660061227),(612,1982519),(614,57491484122092335728539755907505143818),(617,121510397894811),(620,4746628607068213612765908798103718),(633,37782879758955350617096239),(644,264946674421302480245042307086),(645,127005874331694),(647,96722588789153246367678496),(648,123158188490785),(649,1040432126820360241),(650,15200626076826045120544),(652,972895730905047175),(653,12322785372643577421855),(654,12987016787981636993041),(655,1491065),(657,12986944727088460570656),(659,109416162059945487457017935),(663,309519165923789295375412863002),(665,37782916774041237999403034),(666,123157516910679),(679,31738103154494604124217358),(681,128658297241706),(684,601708682897692286280908849311),(688,8486470650642897944723),(692,986394433817034909),(695,1058472370967634059),(696,8965964399368870273158),(698,1058466323519627468),(699,309512515282083774287235506198),(701,1085494518957400233),(704,824246153520504977),(705,8855486620552029077654),(710,8080516178031825715357),(712,1022604971449958754996294475818),(716,9298240006267967348906),(717,8670987641972487217325),(719,581900130225930512271197724686),(724,1032515439619671655611281924127),(725,601676641603635984366515249166),(727,8301976199303757439023),(728,33853944816841031007174696),(729,1080990919330308294),(734,1058458625931337901),(735,87421711687819),(737,1080994218401956011),(739,100617126207534),(740,8486488680436113793171),(744,14508844018487257410486286),(746,1135036313881665675),(747,1085496716705521803),(751,1085481321395085451),(755,132502896615563),(757,4612203982417885093917),(760,19646778751849431402987537),(767,117658348609675),(770,74962330121229603585056975),(771,1040455772629491847),(772,1053963273782313099),(773,968376736504078475),(776,1139544311555875029),(777,8634062628076712550547),(778,76473192009125538680750227),(790,15053083658781287170102),(796,911220587444230069240163860512),(798,11142090152090762821673),(799,1020099166546597742856454406176),(802,3579082724898160984081),(810,1094503917571219660),(815,9150688574425945243852),(816,8523382168583599734931),(819,76473524266718036718076043),(820,8486470661088258408595),(821,56523739143566725542404230),(834,213856219643910),(835,1035945575932575878),(836,216055242899462),(837,16644980950),(838,213308745809960),(839,36574175444396339576037408),(840,222652312666118),(841,224851335921670),(842,127005875372207),(843,279807093454649707523289243680),(844,3514655),(845,3547451),(846,15348200029416728420384),(847,1044962120431624238),(849,8929061901823173116039),(850,3350797),(851,3481873),(852,3514641),(853,3547409),(854,309517956997911143298609086504),(855,309519165813032273038830600224),(856,6125540257300004097690147737665578),(857,1053944579668435079),(858,3416349),(859,3514653),(860,4612122915974116933661),(861,18777536180887004683810397234389057567),(864,136354475982944),(865,3547423),(866,7464521003396424265348751452274735),(867,103366643826827),(868,14462787848422581518390),(869,127008023109782),(870,1044962121572802695),(871,532377691032703401500782886926),(872,19647258389713345988214801),(873,12987485171139580911648),(875,3350823),(876,164380478373928),(877,3219755),(878,15827815375332908326944),(880,1072111387911702669827462397966),(881,1058448728715944075),(883,3481903),(885,34155991687194967395319822),(886,1117024664621220021),(887,309519165923789298674753200160),(888,3219811),(889,3383611),(890,15975173127648921772049),(893,3121467),(894,66497856824778177679360139),(895,1013430327111753930),(900,3547457),(901,3219787),(902,279803768429039432424491483185),(903,218258695880776),(904,222656742391880),(905,64685206127272410331078795),(906,224306009833544),(908,30830781564451929039388678),(909,32039633624114613744893962),(910,986391134678147211),(912,34156139261164601313984526),(913,1040455770817552556),(914,3481935),(915,34155733468823776454246414),(917,96718677764131256539545629),(918,5111761502069282085085689812615227),(920,3383639),(922,2842945),(923,1292583126337929242),(925,3514715),(927,1080987069696835665),(931,3023201),(932,37782326473739374294351901),(934,102266997989527),(935,1418702609883955260),(937,279805884528870633537433624608),(941,11142342353119804121105),(942,32644945066125572801159182),(943,32342381650910976496230442),(944,1121523314097250473),(946,8966203116541158547657),(947,9298194926832661831741),(948,11806208973589243494429),(951,75264598447103406737866886),(952,87421711728779),(955,36272091640008665385730100),(956,1094493471136735379),(957,990912328102273183),(958,34156139261156903793066016),(959,27808651527870649867649038),(960,133605831188693),(961,133605831123122),(963,3416445),(964,24181431311140196295327758),(965,115154648939325402485588016),(966,8523391176882903441610),(968,3383659),(972,864786795631353905),(976,103678840581156624518405991727505087785387357768872085172821385248),(1001,117661637238967),(1005,7600923335263932358715),(1006,8634067138824708964486),(1017,8043708259925788049435),(1018,132505379922122),(1026,968390482009923719),(1027,12322934001327489499206),(1028,69823804979456633566838958),(1029,130306356666570),(1030,16644882614),(1031,856711332602670283501880361034),(1032,9150639005139001606187),(1036,15436791990),(1039,15436529779),(1046,136353804664890),(1055,133055269830720),(1061,100616656707630),(1070,133056343687246),(1073,126458468679770),(1075,16644882646),(1076,128657223237738),(1077,126458870521952),(1078,9003105598140916899991),(1079,8855491110951476633678),(1080,138553901891708),(1090,1499200),(1095,16644980966),(1096,12987642854850899345440),(1099,623994324019996184319509495980),(1102,1040455770481967273),(1105,279803768576604364068803043350),(1107,132502896558225),(1108,14832836817),(1109,19647258394225192691089440),(1110,13893189833),(1111,10551947470165694996494),(1112,136355147202666),(1113,1292568830941724704),(1114,102815948218414),(1115,10551947470165694996502),(1116,3383583),(1117,2629919),(1118,343044507239979073989135416893476788502544),(1119,343044507118220237439298888728319677956126),(1120,5801383230797183359292692140400662),(1121,104576031409769848825667615),(1122,539789007449265794708884676622),(1123,1884281),(1124,1058448728246075526),(1125,136354878718048),(1126,113813212446865),(1127,2031846),(1128,8264979067335235330075),(1129,86446239720617418101612558),(1130,1059731987518848873676346228762),(1131,1094503917638443206),(1132,100616052662407),(1133,2031731),(1134,3383599),(1135,136355549855856),(1136,12986944725439260139551),(1137,8486484160886587252763),(1138,9298140900131283918875),(1139,8523224525001234464906),(1140,8966135536155247419546),(1141,8855148803293056737310),(1142,16980426934),(1143,1117024664621293736),(1144,9187320822455069933703),(1145,1044962122311065775),(1146,119311240388806),(1147,139103053766856),(1148,116562259992721),(1149,8966158069546546806931),(1150,1855536378696826912),(1151,2031830),(1152,11806425149669892284448),(1153,1121524412870746278),(1154,129205167055014),(1155,6899911046515867697290),(1156,1121529911972405426),(1157,8855148803294063091727),(1158,1094498968694907027),(1159,2482463),(1160,8855301932278463569979),(1161,136354878406714),(1162,1035927981598785670),(1163,136355549724784),(1164,102815075917963),(1165,86441775180659589822799886),(1166,16644489303),(1167,16644751542),(1168,1040440377856114857),(1169,11142315338119512449038),(1170,1008911880251637793),(1171,71032730763038616022532234),(1172,1094477525801844870),(1173,100617193595030),(1174,123705729663121),(1175,118209782210714),(1176,120408805474463),(1177,11806479192865622130736),(1178,1135043461982617785),(1179,7018308004812538888719964559761467),(1180,309519165923789306921090285597),(1181,13423141001),(1182,118211527385238),(1183,8966176086144348250259),(1184,23879015370781403396653070),(1185,2629947),(1186,1837521980254511180),(1187,1139547611231568050),(1188,188590712389026330344908428194201539144631480236638234),(1189,19647258394216945615552526),(1190,842269349062525062),(1191,8855491084563197567006),(1192,3121439),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,1094498968963309715),(1197,1292586425543950368),(1198,3121473),(1199,120407060603014),(1200,9298212975317508284491),(1201,102814874558598),(1202,3383643),(1203,708171221535739103332985470998),(1204,2842939),(1205,3416379),(1206,2580767),(1207,707150362641645626),(1208,95662813470735),(1209,29319845686888028321480733),(1210,1040449725382910154),(1211,1139531116141191322),(1212,1094495120471548102),(1213,34154552733070276633559054),(1214,123709286916303),(1215,127008023109837),(1216,120407194820742),(1217,94909679945346522674585626),(1218,138555109851260),(1219,6774948801943641015287354764525582),(1220,136353267761230),(1221,117660630564928),(1222,117659959279646),(1223,3547439),(1224,96768768712843),(1225,138552827887740),(1226,1040432131183337622),(1227,1139531116342493384),(1228,2892119),(1229,213310893555784),(1230,136353804435486),(1231,136354878177310),(1232,990912328437588107),(1233,710632896440371636154793197594),(1234,1589806406616612896),(1235,120409073901718),(1236,986407080079843475),(1237,102815008776326),(1238,8265069173412978876431),(1239,102815008735371),(1240,554663635604325655665584472097),(1241,136355683762240),(1242,136352328237120),(1243,136354475720800),(1244,98416693690502),(1245,102816619585650),(1246,39881586512057762335782982190780121114),(1247,39881018525342561399556333858569052186),(1248,1139547611231699122),(1249,842273747645841542),(1250,1094504467595583658),(1251,19647258394225192422604814),(1252,3383631),(1253,279803768576604378913216659487),(1254,29319698112943135964528654),(1255,3416411),(1256,1094503917571162290),(1257,118211460325577),(1258,23879015370789649801011222),(1259,24181431293125797785845777),(1260,29319661219454985995280398),(1261,96718677547955176427749399),(1262,1044962120432017583),(1263,127005875364010),(1264,423402998674928286149736914961),(1265,1134992872366907451),(1266,8486340029205837258813),(1267,19647110820264355939139598),(1268,102816149790859),(1269,14508844000472858901004302),(1270,76171477315281164759933111),(1271,8855446081008020537488),(1272,3481969),(1273,1135030266030686301),(1274,343044507239979073989135101605219794280480),(1275,9298240006266692165771),(1276,1080987070167130256),(1277,127007553347719),(1278,94905289007684416478355482),(1279,11806208971939372072977),(1280,19647110820272602746191886),(1281,8634058125027915120778),(1282,8855301933380122583070),(1283,2974017),(1284,8634062630277010899082),(1285,9298140911124588765262),(1286,37783396411922745173442592),(1287,8486484158686758821927),(1288,1121496924475957398),(1289,1040449725651345608),(1291,118208171532426),(1292,102816753819802),(1293,98967926169768),(1294,1008911880117420065),(1295,19647258443769736931311642),(1296,101716906614956),(1297,8855364983772758269967),(1298,8633918497494601515146),(1299,1135043461982617789),(1300,24181431311140196295327761),(1301,19647258394225192691040270),(1302,100615985488010),(1303,29319845682389374684241934),(1304,114363102060679),(1305,1053944579131490442),(1306,8966135553199758074039),(1307,100615918420001),(1308,111611907031174),(1309,1094493471136538771),(1310,8966176086696251818199),(1311,129207784136843),(1312,2398346971400487747601),(1313,129207314800838),(1314,139100906021032),(1315,990912328974688403),(1316,1040455772025577647),(1317,32644945066126123295170586),(1318,1121529912307933331),(1319,12685009069),(1320,11745444009),(1321,788221204926480523),(1322,109412398870107956041179215),(1324,7416487435123968778406),(1325,1080943079768596527),(1326,14020088508102268911676),(1327,9298276039463032750258),(1328,8486470663288824971398),(1329,75264598230903135491145862),(1330,1094495120404332698),(1331,13577366650333239574576),(1332,599232499111764944048062873734),(1333,127008023109834),(1334,1013431426891849943),(1335,1842040971433844776),(1336,7084252354570109820987),(1337,792729752423358603),(1338,118211594215559),(1339,11806997106822836772896),(1340,1581171),(1341,127008023118031),(1342,1080969475833340048),(1343,123709622509772),(1344,8929206034605582499975),(1345,100616455241779),(1346,12766097227253968789533),(1347,7084387452663326171179),(1348,1094477526070411414),(1349,123709890977992),(1350,93466072195121),(1351,73450729886136376067539078),(1352,8486326530506415587462),(1353,72543814259587258091184289),(1354,1094477526070509718),(1355,1094477526070542490),(1356,123705729695889),(1357,9039899997201130422428),(1358,963886330949066886),(1359,977398780709625990),(1360,29319845722916825407553568),(1361,120407261962397),(1362,39881261948901688282575229592225054749),(1363,1094495120471548054),(1364,842260551895761030),(1365,1094498968963555482),(1366,1058466322915647686),(1367,118211594494102),(1368,118209782145162),(1369,1040451924674601105),(1370,1292586425544015904),(1371,120410617782426),(1372,1094498968359362743),(1373,27808651491856696322809878),(1374,127007620407462),(1375,11806479192865420607517),(1376,986391685037965471),(1377,562188345865896851137014916450586490265679),(1378,13356005721448725102666),(1379,874040981626041832441477595162),(1380,824246153520488583),(1381,7464550728467797728579036809797680),(1382,37782916774043986778521632),(1383,29319698112917294823981078),(1384,29319698112917294823981070),(1385,10551803340134145040406),(1387,64987548258139110620332170),(1388,1040449725517127830),(1389,12765709902292852490266),(1390,9335146991469098057834),(1391,1058470170803470504),(1392,114363102093451),(1393,29319845736440270149648410),(1394,1139539913509396685),(1395,1099011914909311159),(1396,13577312604388663763017),(1397,29319698112943136233275424),(1398,34156139369260889183739936),(1399,7453250304037310570635),(1400,8966176068551893532811),(1401,12987052816778052313120),(1402,38883448298260984596220237280796999711),(1403,8670987639222433071242),(1404,1085491219147350155),(1405,76171292834334579537576138),(1406,8966176068551625236614),(1407,56221766037669437796352171),(1408,29319845736439718850330655),(1409,1058459725509836934),(1410,1058448728716075162),(1411,95665095450673),(1412,118761685926023),(1413,1094495670428688586),(1414,4612172457219889520669),(1415,116009685147786),(1416,2072631),(1417,111225344855148633803726895),(1418,106692315775975040398090319),(1419,8966158069546815512711),(1420,968374537145081902),(1421,136901614297260),(1422,8855365002463449587776),(1423,8966176086146227085451),(1424,9150638968849547518027),(1425,833264349233897640),(1426,1085494518957334663),(1427,1121523315976364201),(1428,1121529913046130869),(1429,73450914556265487358607560),(1430,36271648864101102483046444),(1431,7342856270845887489854323978526750),(1432,601709891971112877298493800648),(1433,1080992019110232231),(1434,1121529911972389045),(1435,9150620974240502358075),(1436,1058466873409683661),(1437,2398328957001978265617),(1438,9298276039463033012434),(1439,29319845686895725909377038),(1440,1085496714893582504),(1441,986403780672577675),(1442,8707921672962785788108),(1443,41210814413745933865844880046157168666),(1444,98416425255046),(1445,1040450275608510671),(1446,76171477315281166639186055),(1447,120960976511003),(1448,34155069282443883503108113),(1449,87971601817739),(1450,309514329630174497402702397472),(1451,8855274878243026100282),(1452,9187537015030876397771),(1453,9003105606939157643476),(1454,111234457600773039487164461),(1455,1032515441575152628765896966170),(1456,8965964399369407144070),(1457,981886983818403975),(1458,1094475876803010707),(1459,623996742166819330510323900585),(1460,960756330244797690802749276192),(1461,38884462527692584542482336373040078880),(1462,1040449725516931207),(1463,1558330689396105298),(1464,4612208486017445355549),(1465,309519165923766794971811274812),(1466,9187573052624927924434),(1467,8486484144393913065499),(1468,160950341171361675045633237014),(1469,74962256293718160435437736),(1470,9298240006267967611082),(1471,76171182131347190535807180),(1472,986402681496109195),(1473,36271648864107700828045352),(1474,11409866798),(1475,1878069771875745852),(1476,13577366650333239771216),(1477,34155991687204313848217632),(1478,968374537144442910),(1479,29319845722916825340444701),(1480,127008760848519),(1481,129204093018158),(1482,827042477460455760500823244872),(1483,127005405601927),(1484,9298086840439994327101),(1485,7969961829223347151006),(1486,136354476007629),(1487,1044962122311065646),(1488,14020088509751939129436),(1489,118761684885575),(1490,6899906538517120073863),(1491,8929206035155875692742),(1492,1121523315976626377),(1493,76171477315286115515269330),(1494,8892389113697330872488),(1495,1094504467595583690),(1496,1139544311555596466),(1497,116008611299462),(1498,1085496717980950733),(1499,923349534779777160),(1500,1008893188419747873),(1501,27506087995559712257204238),(1502,8523368657782637453447),(1503,9334894775043940933771),(1504,1292566082363932698),(1505,120410483581067),(1506,73450729886136926427529366),(1507,1058466873409265803),(1508,1058466873409495179),(1509,134702188298408),(1510,127008761258150),(1511,8966171580347039801491),(1512,11806425149670160793647),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,34155991687204313848209440),(1516,1058449279075721355),(1517,828762947421692051),(1518,777500098112323837167787278395),(1519,8523409193480503353551),(1520,13577312604387052888081),(1521,129204361732241),(1522,1094477526137757862),(1523,121510733349021),(1524,1040450275608092807),(1525,972895730300870791),(1526,181974812164168),(1527,6774587278111916776881606179225670),(1528,37782916796570231252451357),(1529,8560329705972183711912),(1530,8929061901822569136274),(1531,8929264565456209174663),(1532,1121523315238314134),(1533,1085496717980852429),(1534,136903762043084),(1535,1121523315976560841),(1536,1040450275608289415),(1537,12987070831177098764368),(1538,11806479192865622130720),(1539,1094495670428213395),(1540,11806479192865622065184),(1541,986391133134340230),(1542,819746952006787218),(1543,136355146186839),(1544,1753203),(1545,842273746773524627),(1546,1067464173972308107),(1547,842273747646120104),(1548,8043618172539943247899),(1549,1058466323049865370),(1550,8634004010904221769771),(1551,130306826453197),(1552,458071970269077539887304269856),(1553,8043618185727237677083),(1554,544757697290793402271590924428),(1555,1094478076094898330),(1556,8966158060200966676649),(1557,1121529911972421813),(1558,73450729886136926427529384),(1559,12987070831177367224352),(1560,819742003734659211),(1561,87421711761553),(1562,34156139261156903793131568),(1563,1044962122311327951),(1564,1058466323519676623),(1565,1058462474557808840),(1566,118211460325511),(1567,1103511116020621519),(1568,1121530463204868153),(1569,56524071293056340049674378),(1570,279803768576604373966018437152),(1571,986399382491603098),(1572,1099011912359174291),(1573,129206576603275),(1574,279798327561762288056119066655),(1575,1842034374364004401),(1576,34456489031063754745643026),(1577,13577312604387119996975),(1578,120409073868934),(1579,13892198475),(1580,121510599155912),(1581,1121529913046376658),(1582,1121529913046393045),(1583,8855473062466562695215),(1584,129206509478033),(1585,1058460275534569670),(1586,12987016787981905428497),(1587,932353985255563403),(1588,127005338452103),(1589,40379986168199147558125788063388024966),(1590,133605830336563),(1591,2039932),(1592,34156139369260888915304480),(1593,1040455772629557383),(1594,1044962121035858055),(1595,1044962121035997319),(1596,1089990971155439762),(1597,1058460275534086278),(1598,1040449725315375251),(1599,9150666051479267909830),(1600,710606902395427608525661249562),(1601,1589832797848731696),(1602,9187573049875075080398),(1603,19647258430245742634549270),(1604,8966113033551817031834),(1605,856720401243413320762238025787),(1606,8929061902373466005673),(1607,1117024664621359281),(1608,12765561280206010277917),(1609,74962367014719950362837190),(1610,8375664079363223412871),(1611,8966153565948462940307),(1612,57128644878783260614418486),(1613,1085496714557874315),(1614,136353335009462),(1615,309514329630138468605683433504),(1616,1094503917571096746),(1617,70730204169238078947467402),(1618,14020088505352482938909),(1619,118211392749703),(1620,8855419042361449373723),(1621,309519165923712737481087778833),(1622,1117015863561740384),(1623,851283145454321821),(1624,103916399558813),(1625,1842004685268148230),(1626,114859759342597481028821024),(1627,11142342363015744405542),(1628,37781330205425513064038426),(1629,1824007878944710662),(1630,123709890822301),(1631,29319808829428677921341469),(1632,8633940996796946661425),(1633,102816485294234),(1634,1032515441575152628214060523546),(1635,133605831155925),(1636,11584825526706189361181),(1637,309514329630133965006056054801),(1638,1974327),(1639,9150310227519171952656),(1640,981904030141407378),(1641,120960977551507),(1642,86745039536134485736423450),(1643,123705729720474),(1645,1589821252104241226),(1646,29319845736440270149992480),(1647,71032730812578762820239498),(1648,8966158072847431033040),(1649,1094478076094660755),(1650,1121529913046163637),(1651,1581111),(1652,846779546028318867),(1654,10551947455322220896270),(1655,15089945594790528114737),(1656,1058470171138973835),(1657,41875550224940676663520618621694238746),(1659,1360178899908419598),(1660,120410416398475),(1661,972895730300936330),(1662,986407629500252314),(1663,120407194779795),(1665,19647258443765338347929626),(1668,968376736571383955),(1669,8966135548799832473746),(1670,1053962173465280650),(1672,1053944579131490459),(1674,1094498968963571890),(1675,1094498968963571893),(1676,132506185285721),(1677,73450582456316567458594962),(1678,1040432681274695830),(1679,7933036814229268979851),(1680,8523413684433464967302),(1681,32340979549718945017839630),(1682,118208238706823),(1683,27808651491859996669722653),(1684,11806208973588706598929),(1685,120407194779787),(1686,67707557569739948162424879),(1687,1135039063399309484),(1689,1040450824424702118),(1690,1040455773166624934),(1691,120410416431258),(1692,8265006121920630620221),(1693,1058470171944542347),(1694,69823804979453883109982342),(1695,8855446083207043825808),(1696,119311441748175),(1697,1044962121573064870),(1699,76171182131336742020923531),(1700,76171182131347188388020378),(1701,8523382168583801094294),(1702,1040450275608436886),(1703,76472638732920062094139546),(1704,1139531115805270173),(1706,117659959222411),(1708,111612242813067),(1709,8486511180284925698087),(1711,100615380688935),(1713,9335174031210079281335),(1714,129207784546474),(1715,927828394320977935),(1716,126457663111246),(1717,13577312602188029493265),(1719,131956831862896),(1720,129205167055017),(1721,1753143),(1722,1753270),(1724,8966104026350548803723),(1725,1058469622188712090),(1726,1753191),(1727,1884374),(1730,1884215),(1731,1884342),(1732,7600896314770914394139),(1733,12987070831177165439005),(1734,1085496717980573866),(1735,119861130215514),(1736,131956832125040),(1737,138553901629564),(1738,126456052301854),(1739,12322934001327489499150),(1740,8855365002462174257199),(1741,1121530461661241528),(1742,7600923336362504347663),(1743,986391134678106271),(1744,133055739748507),(1745,14508844000472858901004305),(1746,9298276039463032791218),(1747,8523413693231168536710),(1748,1094503917571063974),(1749,1094503917638443174),(1750,102816753819818),(1751,9334894775043940892811),(1752,995415378779332754),(1753,837765749569536138),(1754,1139539913509134509),(1755,102816082665626),(1758,8264857502583775559738),(1759,2031671),(1760,75264598406562216347639958),(1761,91267048939569),(1762,12322906976431257542726),(1763,12322906976431257542670),(1765,118208171556999),(1766,968374537145409671),(1768,101716906614955),(1769,842274846889312426),(1771,2031798),(1772,7969961829223346978962),(1773,96768768532615),(1774,72844680538322124993282214),(1775,132503232192687),(1776,1058466873409249419),(1777,129758144512139),(1780,990912328639144093),(1781,8117553796212875042955),(1782,131957033476281),(1783,109412398870107956040917039),(1788,614090803558139179633424580776),(1789,5030631863957386563715866889134251),(1790,65894353330339971014918343),(1791,1058466322579603590),(1792,1121524412602171542),(1793,981901830581215370),(1794,8892398125847945208020),(1795,8043694749126906568850),(1796,129207314809039),(1797,123708951314577),(1799,136354474958935),(1800,8597218681173656813736),(1801,136354475982937),(1803,309520072249192106574746091552),(1804,1094502817254269082),(1805,8929264587446643253417),(1806,824257699600760999),(1807,129204428857483),(1808,968376736504078470),(1809,70730646931632093517660294),(1811,36271648864107700828045351),(1812,8855364996965891448886),(1813,1008911880251736097),(1814,12987016787981637378080),(1815,91819959640199),(1816,128105185665196),(1817,129207314800794),(1819,9298086833846011830353),(1820,73450582442805770187129014),(1821,1058466873409659027),(1822,114363102224523),(1823,11843372707404541820988),(1824,309519165923789306371401580573),(1825,824246703410618515),(1826,1094475325906346131),(1828,111225787599529898595065903),(1829,96768768565387),(1830,9150666051479267508390),(1831,9187573052624927580329),(1832,8707921672960638042284),(1833,6789226074074862731402),(1836,1058472370632253579),(1837,828762948495466634),(1838,8634098664021563957402),(1839,100615985512595),(1840,8929174493463661822102),(1842,13355924648408021327914),(1843,67706930173310499835478155),(1844,8043492070650799120522),(1845,1982694),(1846,75263639076759851607670918),(1847,136349106462736),(1848,6899906535768945041547),(1849,7464550728467797809687260811755567),(1850,963879732268687506),(1853,500184299868763656465291255862),(1854,129205167063215),(1855,1099011914909573335),(1856,1094495120471548039),(1857,990912328102273181),(1860,1094478076094898346),(1861,1094477526137757831),(1862,6899911046515666509959),(1865,1044962121572728967),(1868,9298240006267967250602),(1869,792357796324581029851909455904),(1871,1040432681274720431),(1872,968375087236694151),(1873,8523364137141049614495),(1875,1094495120404078731),(1876,8523368657784717525126),(1878,828762948898177171),(1879,126458467868762),(1882,126456320385082),(1885,128658296430698),(1886,264946977058585753522872246294),(1887,16242229462),(1888,117659959279639),(1890,1491059),(1891,1982585),(1892,2031858),(1893,16644980918),(1894,136354475171936),(1899,136351925035066),(1901,1094495120403939478),(1902,279803768724178316658479456278),(1904,1139544311555645621),(1905,9298253512116429856951),(1906,8966176069101918019757),(1907,1135043461982658745),(1908,73450914497709894297575559),(1909,11806425149670160719904),(1911,1621361843598065703),(1913,23878056036510077672480790),(1919,1099011913835569335),(1922,136354878455872),(1924,11409891374),(1925,71032730817082911062605962),(1927,1824026575072108616),(1928,1094498968963342483),(1930,98967926202513),(1931,1837537373954220104),(1932,1058470171944280203),(1933,6863017558368784269427),(1934,111234162421339913628229664),(1935,9150666051479267631279),(1936,13577312602188029632529),(1938,1288112508703596570),(1939,14020088512500382269497),(1940,106390084321065885076029457),(1941,8966135553199758000274),(1942,1751930493697449994),(1943,12765583798204147130397),(1947,945838393240854617),(1948,1823983689688825871),(1949,10552519427318371049494),(1953,76171477315281164491440278),(1954,73450914551752541345202310),(1957,1062978718233125037),(1958,129206173704365),(1959,71031291808897980798419078),(1960,1139544311555612853),(1963,86441553765684210439553055),(1965,11142306355109513519118),(1966,309514329630174494103362068497),(1967,9298212975316300472413),(1968,1139531116342124698),(1969,76169411027718040785748122),(1970,14206428078128464511811598),(1971,309517351501898090115840081937),(1972,11812519982),(1976,14942272553111431372815),(1980,136351656190009),(1981,10551893420373096783894),(1983,100617059377297),(1985,1040455772226789511),(1986,23878683284360327426474001),(1987,1062978719373934731),(1988,7600923328665922953231),(1989,279807093454708262015361998880),(1991,34155991763780352463994912),(1992,104576695564622343550132250),(1993,9298140877039728304144),(1994,9298239962829606625341),(1995,8855419025868774957083),(1996,279803768724178326555694850080),(1997,1585388571379499040),(1999,8043708243427744768027),(2001,136351656935452),(2002,6369290704535133481679323430084634),(2003,1914091971288039472),(2004,584374197026853189020225249420),(2005,981871590655615111),(2006,792357796324418850233786949664),(2008,37782510941182860168790047),(2010,136355683876942),(2011,297140974715045566830726447156),(2013,37783396411922745173434400),(2014,37783396411922195417620512),(2015,10551803340134145040398),(2016,9150639005135377129515),(2017,132503433502889),(2018,136354073067610),(2019,7600896314764337471503),(2020,614090803558139169737283010694),(2023,8855491099955487432747),(2024,138555109589116),(2025,91277847339953085911261215),(2026,10551974491763392094230),(2027,842272098110210202),(2028,136351925583930),(2030,1085484072322023622),(2031,136353804828750),(2033,86867928686625),(2034,136355549462640),(2038,9298023790046486437952),(2039,86871888371745),(2041,9298212957725321977899),(2042,136355548913776),(2044,136353804320784),(2045,1753209),(2046,136354073329754),(2047,133605830647955),(2048,9298086840441269624910),(2049,113252852031503),(2050,131947905556559),(2053,123154966519841),(2054,136353804419100),(2055,9298240005716868702286),(2057,1085496716705276043),(2058,940910601039015841510602686524),(2059,131956831314032),(2062,1085487920612253835),(2063,69521167673662056447795350),(2064,1040450275608486038),(2065,138553901154419),(2066,1058470170803527819),(2069,8523368657783106977930),(2071,123705729720470),(2073,11585361481450796834863),(2074,2170378777931900061016850704842769),(2075,76171477315281164759916679),(2079,1094498968694874259),(2080,8670987646369057202315),(2082,11812552750),(2083,11408908334),(2084,968374537212387475),(2086,5030636817228811682747041411915976),(2087,13577312604388730609711),(2088,777488611213829415970521333810),(2090,129205167022126),(2091,8929210537655454359691),(2093,1040449725517127703),(2094,309519165923708233881460408337),(2096,85771571175457),(2097,8966171583096624423118),(2099,114852565058373786924490781),(2100,73450766923757856256327884),(2102,1135009371148263485),(2104,85770296107069),(2107,1058470171273437386),(2108,127005875322926),(2110,128646820257835),(2111,69291121041790809157195973726378098714),(2112,126456320933946),(2118,12765561280206010277919),(2119,136354878570574),(2120,27808651527885493341773846),(2121,126458468417626),(2123,123155906691105),(2124,128658296979562),(2127,123158188507169),(2129,859185698018648258062359674903),(2132,1013428125940572305),(2134,95664692748331),(2137,264943047090355745753244368913),(2138,29319845682389375690997777),(2141,97022716900882642953830431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c1de8cdb0899 0x834424883d1082 0x8366df867b199a 0x17dc25286410ab9) (w 0x15407982b302aa 0x21f41b8829f0f66 0x1e8410688611142 0x19e433d8d0b08a6)) (q (w 0x33345f48a3b0ede 0x317450980170c3e 0x15640a78dbf1752 0x18ac3e082ff1b0a) (w 0x83631287cd0586 0x29cc0b68f2f0fc9 0x1d041248cc112ca 0x211c213844d193e))) (q (q (w 0x225444d8f5f10ee 0x1e84509820d10b2 0x33345f4876f0c3e 0x19e46c285591752) (w 0x114c6df8c5d0cf6 0x1f340a78a3b1a16 0xb0c31587c10c4a 0x2fa451d800d05fe)) (q (w 0x18943e68d85029e 0x284a106c62b0f82 0x194214fcb4b08b2 0x99c015430190da) (w 0x183c1b8818d080a 0x5c2e083010c1a 0x3a9c0f8804b0086 0x156c2aa8245048e)))) (q (q (q (w 0x12a42538b4b06fe 0x1294529402b8cde 0x11cc43e43b18ab6 0x1c0438180eb0f0e) (w 0x1ecc39683250ed2 0x6c4644813d13e6 0x8f4023804b0086 0xadc2b182e508c2)) (q (w 0x113c1d882f90572 0xac2f686510cf6 0x28ec3b7800d0cf2 0x83417f8ccd17d2) (w 0x1f046c28dbf0cde 0x18943e682c30c56 0x5a455240eb829e 0xedc39687a113c6))) (q (q (w 0x187c03c80751a3e 0x924172845908a6 0x16fc3d9846113e6 0x62c075824304fa) (w 0x113c33d83b105f2 0x19e401585ed0ca2 0x34666876f05fe 0x19bc1068a3b17d2)) (q (w 0x1f346c28dbf029e 0xb0c31587c10c4a 0x3544a4872c82d3 0x27cc0b4815118ce) (w 0x90c124827d0b7e 0x113c17c818b01d6 0x114c33d865105ca 0xac1d885ed08c2))))) (q (q (q (q (w 0xbfc666876f0cf2 0x83451d8be9001a 0x53c6c28dbf0cde 0x18ac3e086250f9a) (w 0x3ea40a840eb8586 0x12c02185c104fa 0x91c00b81f1008e 0x155c14f8371048a)) (q (w 0xec407587610afa 0x19ec015846108b2 0x19bc106800d0cf2 0x36fc66682ff0ede) (w 0x53c51d8d8517d2 0x18ac3e086250f9a 0xb8c4958b228057 0x5c472140eb9ca6))) (q (q (w 0x5a61448f2a829f 0x452075c23d01d5 0x6c62a182cb147e 0x3a22106cc830a55) (w 0x3494162423d868a 0x7f474c8e7c8573 0xec634486a0858b 0x3a0a1dbcd3b1e15)) (q (w 0x138459f44738a0e 0x156626f84db0772 0xee43a08f9b09ad 0x3540a387891172) (w 0x39c00745598ab2 0x1c465a8331011a 0x27fc1ad8149028e 0x1c2436186ab0f0e)))) (q (q (q (w 0x139c295874b0e86 0x9b2007c05d04a6 0x2412136c245114e 0x25b47df46418046) (w 0x1a8615789948d13 0x1cb620d804b1a19 0x1da6604873515b5 0x1dbe53f843518c5)) (q (w 0x4046f48d7b2099 0x374a3d0c4bf097a 0x90474f8315044e 0xa246ef486d834e) (w 0x17e2495ce9f0d2a 0x37c3ec41f583ea 0x90612087b69293 0x236a4f1c4bf119d))) (q (q (w 0x27ec00649ff897e 0x1f3428f87bf07fe 0x278c4ba83cb13fe 0x25f425f87cf14fe) (w 0x3b224bac4b90f7e 0x127c5d549ff897e 0x12fc32989ff1926 0x19f44f184b9097a)) (q (w 0x27fe33987d093c7 0x97c28f49e393c6 0x11845ee4a158f9e 0x1e2c7938c3494a7) (w 0x295e2d1842b04ba 0x1e2c38483550a1d 0xd5631a86590f1e 0x3e9a040c2490101)))))) (q (q (q (q (q (w 0x18d632c87050c62 0xd54040878b1266 0x1f242d1861f0f72 0x164040c7bb064e) (w 0x2c343d98a570f26 0x168c3e787bb064e 0x30a2499c7c9077a 0xcf42fc818d093e)) (q (w 0xa445b08a270682 0x187c3e687b9162e 0x1f3224fc7cf0c32 0x18643c284531586) (w 0x13bc199906716e6 0x295c24f87b294af 0x1f3c25c8a7f1266 0x14e429b8975097e))) (q (q (w 0x19f43e586810f7a 0x278c3e486730fa2 0x37a423087a0893f 0x29d452582c68f43) (w 0xf3c67e800d01aa 0x2c2c2308c070772 0xc9c76387bb0f92 0x29fc25e87a10f76)) (q (w 0x1ef429884bf0f9e 0x19f43e585a30d02 0x278c3e486730fa2 0x2021e7c49f0f86) (w 0x17f43c987b91dfe 0x1e145f086590c3e 0x14fc2c587910ed6 0x11841dc83f7167a)))) (q (q (q (w 0xccc30c87cd1616 0x127c3e183cf0f66 0x1ef43e887cb0b46 0x14dc33e85310a72) (w 0x12e453f86810ce6 0x278c3e484bf0f9e 0x12fc3e788c712ea 0xf3e13f8e9e8103)) (q (w 0x36fa1fbc1070cd5 0x123c255449f8cf2 0x2fa43e382ab1b0e 0x285c0408103001a) (w 0x1ee2155ca1702aa 0x19e43e744bd893e 0x1c71084bc8a63 0x27143e642ab8556))) (q (q (w 0x5c27c90688a6f 0x13bc4ff453997be 0x34a438089651922 0x114c3e187b304ba) (w 0x12a408480f30f26 0x12f4063892f2152 0x1f2c15587bb0f7a 0x5522c5c0810cfa)) (q (w 0x39aa3d0c58b142e 0x3408a8be91d02 0x54c0b884a9014a 0x204155858b142e) (w 0xc9c3e841158f42 0xe414080048557 0x19e446d40058026 0x11644c140398f9a))))) (q (q (q (q (w 0x14f43e1844901d2 0x196427085fd14a6 0x19f43e585a314ba 0x1f4419381570072) (w 0x1ed40af87930ce6 0x1ef43dd81150102 0x196463683048503 0x378c3e185a101d2)) (q (w 0xa043e48543163e 0x1eec33987d1064e 0x186c3e38c01001a 0x1f3c30f87b90ef2) (w 0xce43de87b50cf2 0xa0601c8081022a 0x168412a835506ad 0x150c78f8de30f6e))) (q (q (w 0x186c3e387bd0f96 0xd563e7861f0f72 0x18c429e841d1711 0x168c52e865909c2) (w 0x27c438083550f92 0x1f2c14086f70de6 0x19cc3e883270cfa 0x1f1c600800d0f76)) (q (w 0x187c3dc87790c36 0x55c3de86790f9e 0x1e2a140c0390102 0xd543e485a30a26) (w 0x34140878f0e12 0x1f1c3dc87791802 0x19f43e5861b0c3e 0xc9c33c87cf0072)))) (q (q (q (w 0x1eec04086730fa2 0x31bc3e742818f7a 0x3a445b861f19aa 0x2f4c3e187b9015e) (w 0x1f221aace811802 0x172c5bd85a30a86 0x9144f8824903a6 0x375c28781a70e0a)) (q (w 0x159c3e587bd064e 0xa0433e89ff03a7 0xd5e33c87bb0072 0x29541dc8b0b0f85) (w 0x1e443e487bf158a 0x1c046d58d430a7e 0x375c28781a711e6 0xd5c33987d1064e))) (q (q (w 0xe414087bb0f7a 0xd5e33c867d0f96 0x350c1bf8a8b002d 0x74c6eb81a713ba) (w 0x1eec01c82810cfa 0x14e20e9c3570cf2 0xd5c0e987d10a1a 0x2a9a0e9c0810072)) (q (w 0x3d5c7bd87c3015e 0x2bc23d8f3a86af 0xd5c3df90211696 0x1f4460487011172) (w 0x74c3db82550ce6 0x4543da87bd06aa 0x1f2c01c82810f76 0x14c20e9c0810cfa))))))) (q (q (q (q (q (q (w 0x74c140c7c70c36 0x1edc1248e7c83a7 0x2974775835b0f92 0x1af445c87870e02) (w 0x13f40578339028a 0x19f43e58081154e 0x74c08a87b50f7a 0x56425e435589c2)) (q (w 0x74c1aa8017080e 0x1eda1aac0390fa2 0x5646c343578c82 0x74c27e8017080e) (w 0xa4438e800c88f7 0x184a25ece810ef2 0x12f46ec8b9b160a 0xee43df89d50f6e))) (q (q (w 0x29941b9837b015e 0x25e42308aa71516 0x1ecc19c80dd0f86 0x3540e981150f6a) (w 0x10ec67040dd8102 0x13f465e847b002e 0xd5401c80dd08f7 0xccc23d87b28073)) (q (w 0x3763e887bd0072 0x1ecc06e81231cd5 0x1ef43e880390666 0x6946e140398ce6) (w 0x9543db845b001a 0x9543db89e90a3e 0x149c78f40dd8492 0x1ee43e387910f6e)))) (q (q (q (w 0x187c30d876b00d6 0xef406e8a670e42 0x111c3df844b0f86 0x1ed43de84430892) (w 0x20401c81d3022a 0x168c2c386790f9e 0x19cc3e8867d0f96 0x48e4f481ae81bb)) (q (w 0x1f343db87790522 0x375c30c824904aa 0x5e43d983330efa 0x168c06e853d02ae) (w 0x19f43e581d30f7a 0x20401c86730fa2 0x1eda06ec6790f9e 0x6be12482551cfa))) (q (q (w 0x27143bc8c011191 0x186c2d087cd0f8e 0x375c0d7877d0c32 0x55c0bc87b30666) (w 0x19f43e581d30f7a 0x1f3c04086730fa2 0xd5606e87c90cf2 0xa4422c89d10745)) (q (w 0x1f3c28f86190f9a 0xd5429e84430892 0x74c04080dd0f92 0x1f0a06ec6790072) (w 0xa4451e89d1150a 0x1c043e687c712ca 0x6bc1ad86190c36 0x6be3e883330f96))))) (q (q (q (q (w 0xd561ad878b0c69 0x92412a81230f6d 0x1f343bc829106aa 0x6bc3e485a30c32) (w 0x5e43d983331bae 0x37420e853d02ae 0x74c08a87b50f7a 0x19cc3e8867d0f96)) (q (w 0x19e43e780810072 0x150c6f1800c8073 0x1f1c3e487791802 0x186c2d085a30f9a) (w 0x187c3dc83550c32 0x2d8460088c681bb 0xc7c30f87b91d92 0x1f3c12e815f01ba))) (q (q (w 0x57c06e90710f96 0x1f3c01c879304ba 0x74c33987d10cf2 0x2043de81150f6a) (w 0xc6a01cc67d0f96 0xe2040c05f0702 0x116426440dd8d02 0x48e6d487cc822b)) (q (w 0x5e627184e51335 0xd9c3dc82b91ae5 0xd442888fe302ae 0xdc20d7d00b0f8a) (w 0x41a20e9c8f913a6 0xa46282850117fa 0x28f21b3cd150f99 0x28543de44478caa)))) (q (q (q (w 0x6bc3de867b035e 0x112e67387b88893 0x11ee3de845b84be 0x1f3225ecccd0f71) (w 0x17c40b44c98b52 0x17c42f450d8f36 0x95c0c945118f5e 0x64e02e88a11126)) (q (w 0x1f32289c0dd0f81 0x2e428945278bf6 0x14c64a387cc8a27 0x7f46618d711fad) (w 0x14f664b87cc8a73 0x1e0c6718663144d 0xa5614a8fff0bee 0x1eda1f7c3ef0b61))) (q (q (w 0x6bc3de458b960a 0x16a66558898835f 0x16c607483270609 0x27da2fdc3270765) (w 0x1c3438457132e 0x37aa309c3d5115a 0x24e2318c3d517ce 0x222c31887e30892)) (q (w 0x265c41988930c26 0x107447c84571686 0x21fc3438417115a 0x22341ea80071c16) (w 0x9fc0194613a03a 0x4242a385f90ff6 0x222c7198b7f187e 0x20cc1b7888d0a5e)))))) (q (q (q (q (q (w 0x115c4cb88931686 0x21fa019c3d506da 0x40741ea80330dfe 0x1edc1ea80070d0e) (w 0x23e420b40338c26 0xf543f180330c27 0x33c41db463590ae 0x118623087cc8cc7)) (q (w 0x1f32144c2890f99 0xa343e6428b8516 0x183e30787cc851b 0x1f322fbc5f70f99) (w 0x17e43e645f58bea 0x150e2a187cc8bf3 0x152237fc9290f99 0x17bc3e645498bc2))) (q (q (w 0x17ce2f987cc8bdf 0x1f322f6c5ed0f99 0x11643e642238446 0x117622e87cc88b3) (w 0x11ba22fc45f0f99 0x119c3e6446f8bc2 0x119623287cc88cf 0x1f32306c60d0f99)) (q (w 0x178441f42938526 0x1e2e2f089b28e43 0x151a3d0ca650f99 0x2ae43e645478bc2) (w 0x20fe55587cc8f8f 0x1f32464cb3d0f99 0x2bc43e6492995fa 0x251e54a87cc9267)))) (q (q (q (w 0x1f324bacb350f99 0x2eac3e6498395ba 0x27162f08ba69367 0x1f32308c6110f99) (w 0x235c3e647658eca 0x274e5b287cc91af 0x1f323c0c7810f99 0x31743e647838f06)) (q (w 0x278e5d787cc93ab 0x2fda4bcc9790f99 0x2d6c3e64a158bc2 0x1de63bc87cc942f) (w 0x1f3251ecc2d0f99 0x331c3e64a539926 0x34e2f080d294af 0x1f32532cc070f99))) (q (q (w 0x17845344a739a36 0x29fe68b87cc94d3 0x1f32542c5e117e9 0x2bec3e64a959ac6) (w 0x2aae67287cc954b 0x368255ccdc10f99 0x338c3e64ac38bc2 0x2b5662487cc958b)) (q (w 0x1f3256ecda50f99 0x27b43e649c19382 0x297e52f87cc93db 0x1f32578cb2b0f99) (w 0x39fc3e64afb9d02 0x2c1674587cc95fb 0x1f32573cae70f99 0x2f943e64b0d9d12))))) (q (q (q (q (w 0x2cae5b387cc9647 0x1f3259acbb10f99 0x30ac3e64b3d9dfe 0x2d6e68587cc967f) (w 0x1f325b0cea70f99 0x23a43e64b659dd2 0x2d9e77287cc91d3 0x1f325cdce190f99)) (q (w 0x3b843e64ba79db6 0x2eae77187cc9753 0x1f3249fc93f0f99 0x3d443e64baf9e22) (w 0x2ca659487cc9763 0x1f325eecf2b0f99 0x32843e64b5f96be 0x2f867a187cc97bf))) (q (q (w 0x1a2a5f2ce4f0f99 0x178475f468b8bc2 0x89611287cc97eb 0x1812447c5e1111d) (w 0x178442e46058bc2 0x2fde2f08fb490bb 0x3232598cb310f99 0x2a3c3e64c078bc2)) (q (w 0x30ae81f87cc951f 0x39824acc9590f99 0x17845404c2d8bc2 0x11f62f0847c9503) (w 0x1f3214cc5e10531 0xcfc3e64c3fa06e 0x31266bc87cc867f 0x415a62ec5e11c35)))) (q (q (q (w 0x3ffc3e64c638bc2 0x320e2f08eca98db 0x1f3200bc0170f99 0x15c43e64b17962e) (w 0x323671c87cc8ae3 0x1f32648d0630f99 0x5bc3e64b0b9616 0x25604a87cc82df)) (q (w 0x1f32649d0690f99 0x2a5c3e64a3b9476 0xad62f082b4952f 0x1f32484c9090f99) (w 0x298c3e6426f84de 0x27464e887cc94c7 0x1f3264bcdab0f99 0x5643e64c27984e))) (q (q (w 0x20e04187cc82b3 0x1f32650ccc50f99 0xfc43e64a899512 0x31e62f08c7887e3) (w 0xb2251c4a30f99 0x1784236402d8bc2 0xffe1ff87cc88db 0x1f32247c48f0f99)) (q (w 0x17842354c5b98b6 0x30a661487cc88d7 0x1f32644cc890f99 0x2f3c3e64b1f963e) (w 0x243648687cc979f 0x1f325e2cbc50f99 0x16ac3e641998332 0x199e33387cc8b57)))))))) (q (q (q (q (q (q (q (w 0x1f3211ec23d0f99 0x5a43e6442f885e 0xb2e16587cc82d3 0x1f3247dc8fb0f99) (w 0x6c43e646558caa 0x31ae63587cc8363 0x1f322f0c5e10d45 0xa7c3e643018602)) (q (w 0x11de23b87cc853f 0x1f32351caa70f99 0x29343e641df83be 0x2a9e5a687cc949b) (w 0x1f325a6cc850f99 0x2dd43e64a35946a 0x321672287cc96eb 0x1f32495c92b0f99))) (q (q (w 0x7d43e64cbd9e8a 0xa4614887cc83eb 0x1f32223c4470f99 0x244441b4295852a) (w 0x21dc0f28cb68f9b 0x211a488c82f10f2 0x21043f888290612 0x4641938c348613)) (q (w 0x424a61ac8831112 0x3145d24cc195c6 0x207c555818c998b 0x1d4014838b0a8a) (w 0x99c0bf407584fa 0x91448281ef00ea 0x19dc0628153048e 0x1d666286790296)))) (q (q (q (w 0x55c3148cc110fd 0x29d425784530f72 0x1d40d4802719f6 0x1c337867913e6) (w 0x372c08580d50296 0x1d666280c502a6 0x323a0a5c213110d 0x84e5f486cd0bb6)) (q (w 0x33143dc80751b7d 0x6a433d880c80eb 0x9125f4c075198a 0x54c03a8be906ca) (w 0x253418c4075818a 0x1d45544365958a 0x11845044aa98206 0x3405f8154958b))) (q (q (w 0x19aa5f4caa900ea 0x2fa44d78aa900ea 0x4142318d4a80eb 0x29ac6ac800c820b) (w 0x1bf602386fc8cd7 0x230a055c0ab0279 0x2a42954aa988a6 0x21343f484e901de)) (q (w 0x3042054c839110e 0x18843f14be994d6 0x210448887b6991f 0x24460c7825f034e) (w 0x1c321b1c3630b99 0x109c575470d8862 0x330673d87b695d7 0xd2a662c0a30bf1))))) (q (q (q (q (w 0x11644be4cc7844e 0x142266cc4a70832 0x29943ee450980c2 0x22e44e4808099c3) (w 0x2e1e5c387028103 0x2fca671c1dd1519 0x150c1624ce5858a 0x25264a4884099cf)) (q (w 0x33ae3f480df10f5 0x16721d2c3a51a65 0x3e9c3824cf58b42 0x2e9a67eceeb04aa) (w 0x29cc1b38c6d013e 0x70c1518334813f 0x240477587530436 0x1d2c38484271626))) (q (q (w 0x86e716874513e2 0x213a19aca770f79 0x7b2538d06d14e2 0x3242f04a738422) (w 0x2a060648a808bc3 0x31b627385a31f15 0x101c0ac8c6308dd 0x341633b89f89a03)) (q (w 0x3aea66dccdb0a55 0x1884419866303ca 0x18840ac46638a8e 0x3a439b4d079052) (w 0x56418b888e8e6f 0x188449188329a17 0x18e40e249239d76 0x10dc1c98fcf0b9e)))) (q (q (q (w 0x1074491845906e2 0x368c0c78d0b1606 0xa8c17284070be2 0x1c0437389f11676) (w 0x1a9c03782191172 0x107402e833b0d7e 0x7163c98a4104a6 0x1744208bbb1a0d)) (q (w 0x343cf884507aa 0x97c2298407038a 0x37449241c58772 0x1e2c33c8d048433) (w 0x2eec4148159138a 0x101c3cf884100ba 0x3aa41ea83b908a6 0x8ac12f8219038a))) (q (q (w 0x2bc05087b50832 0xcee20d84a10a32 0xb60168abd053d 0x63c3c982531b45) (w 0x714754833b005a 0x8ac20c825f0432 0x1ed425085190836 0x22da0e2c0af0142)) (q (w 0x145c09f433b8e6e 0x19bc22c86791652 0x1b0c12686211226 0x4fe12f82190e7a) (w 0x4f40be848312f9 0x131c60c84e1101e 0x20ca126c453099e 0x114c19d824d027e)))))) (q (q (q (q (q (w 0x63209fc25f0432 0x244c527824d9652 0xcec09f88330c42 0x4fe229825f0432) (w 0x11b410cc651119d 0x8ac3e1813f02b2 0x10645288e11008a 0x277c12382d50a8a)) (q (w 0xf541eb804b0092 0x2842508519001a 0x106c1dc81c50f6e 0x4fe20380af0f6a) (w 0x71625085191765 0xc7475a833b1d5d 0x97c84f82d3015e 0x110c47c802d08b2))) (q (q (w 0x12843da84530832 0xf5409f82d50772 0x12c20d81c50092 0x20ca0e2c41b038a) (w 0x188468588750676 0x114c0578407005a 0x862169c4590942 0x139c41842199666)) (q (w 0x51419d84c711ca 0x263c36189651222 0x20da236c7750ed6 0x11b40e888790676) (w 0x1edc2b3866f063a 0x8644ef8605186e 0x114c05782d305ae 0x120420e84a104be)))) (q (q (q (w 0x10fc84f84590a92 0x106422188f9088a 0x7141dc87b504be 0x12c1eb83d5027e) (w 0x1464006841b0092 0x219a09fc0a10942 0x4fc05080cd0416 0x2af422e8370819b)) (q (w 0x290c518822b0a92 0xf8420d41c58aca 0x11a4237836f0246 0x284066800d038a) (w 0x4fc2ff8b0f027e 0x4fe7d2882c819b 0x28406684a51ce9 0x64e0c987b0819b))) (q (q (w 0x746538906d1051 0x209a10cc2571b45 0x230442641938326 0x1e9c7c9852a8457) (w 0x10741dc8cda85a7 0xf860128a310836 0x32a067c0cd019d 0x116406680a1100a)) (q (w 0x58410c443f819e 0x1fdc3d28879141e 0x220c6ad813682c3 0x86627383e0826f) (w 0x365409b81610326 0x23b43db9097015e 0x8c091843f08a6 0x30f422c84a5086e))))) (q (q (q (q (w 0x33c05080cd0196 0x5862ca8246826f 0x29f414b82230bed 0x58412286750b0e) (w 0x58622c8c3d086e 0x58484982191b25 0x10fc84b84530f8a 0x129420d80230246)) (q (w 0x32c09b8641019e 0x3b1209bc0a1019a 0x12945218137019a 0x34d440f4137819e) (w 0x2c3c55e8a1282c3 0x30320c9c4a50832 0x30c210cc0a1019a 0x582111c0cd0142))) (q (q (w 0x4dc2a480cf0432 0x3346c34137819a 0x4dc22c82230326 0x37406740cd819e) (w 0x11646ba40cd819a 0x129463340cf92fa 0x33e76280ce826f 0x28c420c84a501a1)) (q (w 0x32e2067c0cf0142 0x20b44c2881119d6 0x100c3de81618c3a 0xdb40ab87130f6e) (w 0x11a40a88a9919ae 0x345e18d0115c2 0x19e433e8c7b0f82 0x30c12f80a10ce6)))) (q (q (q (w 0x64e06680cf018e 0x16bc3de906102c1 0x11bc55281b30f6e 0x2684209839102a2) (w 0x3448c8c6716a6 0x19cc33c853b0f82 0x1104221843b04be 0x5864be847f086a)) (q (w 0x1f0210cc62308b9 0x822111c0cd018e 0x8261228991034e 0x30c06381610325) (w 0x33e06680a1019e 0x34da0b0c2090485 0x826234819387aa 0xdb41b78a930e25))) (q (q (w 0x6cc0a881610412 0x284006812d1a02 0x33406380c3019e 0xb5c2ad85f68723) (w 0x254c4488e7287c3 0xcd4382870713e2 0x6bc20e855f0ace 0x24e4427433583a2)) (q (w 0x210c42388491052 0x20c46968c348827 0x29dc38389531122 0x155404182e50826) (w 0x74434183e1066a 0x8142e182210cda 0x30c20d8687009a 0x31c680841d0f6e))))))) (q (q (q (q (q (q (w 0x11fc24084390142 0x1cc12f80cf035e 0x23e422e839102a2 0x1ce06685bf0f66) (w 0x254c263889110e5 0x29dc380870712ca 0x10740e889f30826 0x32b40664083835e)) (q (w 0x2a443d4205819e 0xee4041866f0c3a 0x88c22987b300e6 0x31c680841d0f6e) (w 0x33c2df81af0142 0x11741c880cd04be 0x1ce111862311f2 0x29dc29683251061))) (q (q (w 0x1ccc39887090e82 0x19bc7078885093a 0x1ecc20d8aa506e6 0x38cc1eb8e5908de) (w 0x88c22980af00e6 0x340420e83910f6e 0x6bc21c80a1018e 0x33412f80cf0b7e)) (q (w 0x81439888fc80e7 0x2bc3378e0f093a 0x6bc20e822308a6 0x2102041c25f019e) (w 0x1c244b28a770996 0x2a60d7874b0e82 0x220469681e51a05 0x2a444888431b7a)))) (q (q (q (w 0xdcc04181d113e6 0x11c633846f17be 0x53408481a30092 0x16fc0d7807301aa) (w 0x30c12f80cf08a6 0x340420e83910f6e 0x1ce05080cd018e 0x27e423481090411)) (q (w 0x31c06780a100e6 0x28b40664073819a 0x1272039c0730107 0x1ef2054c52d1332) (w 0x19bc0a6c7d10dde 0x384c3e587c90f76 0x5440ab87c50152 0x2bc20c8ae106e6))) (q (q (w 0x88c12f80cf08a6 0x2840638d010f6e 0xe4406680731896 0x1f240a687ba840b) (w 0x3bc667414d8f96 0x245c4168ffd0866 0x53430e866f1c1e 0x2f0c570815102ae)) (q (w 0x88c12f80cf08a6 0x2840638d010f6e 0xe4406680731896 0x281c60440ef840a) (w 0x19bc08c88890b1e 0x5441dc8157195a 0x210c12a8ae1082e 0x20c40f2888304be))))) (q (q (q (q (w 0x1edc05080c71a02 0x312c07788810722 0x28b406780cd00e6 0x34642964073819a) (w 0x1272077c16b083a 0x3bc20c83731a32 0x1c04383873112a6 0x30244c240ef88a6)) (q (w 0x3bc33886770f76 0x3be680816b04a6 0x3e4a0a6c4450f25 0x1d0429489f31866) (w 0x19dc707849d0e62 0x5441b9867102ae 0x5345e18ae10832 0x88c0678453015e))) (q (q (w 0x536066808300e6 0x1514467846f1651 0x81620d89dd07aa 0x8141b98d190151) (w 0xdb4389841d0bba 0x179c0b0818d0412 0x1edc0968fc30366 0x114c057816b01de)) (q (w 0x34040398223019e 0x28406680c70106 0x1f1412f87bd029a 0x13446d84073819e) (w 0x3be06787c48107 0x129420c8115086d 0x45603987b91ae6 0x2eca0a6c1231031)))) (q (q (q (w 0x5420b0c0cd018a 0x34f41d6866b1526 0x1a3c412416b986e 0x366c6df8fe5136a) (w 0x10743db81ad0392 0xbe46cd8dbe835b 0x19ac5288a7d0f72 0x116414f81d3035a)) (q (w 0xb40b585490bda 0x1d1c794402d94f6 0x19bc6c9816b94ce 0x107447c80370f32) (w 0x116448a8419101a 0x42648498d6f103e 0x1241e5804b005a 0x12940b083d507ae))) (q (q (w 0x33405080c50942 0x4540778073019e 0x20640e28a02805b 0x3554012802300e6) (w 0xb4050807301a2 0xf4c237814c806f 0x3440118025006e 0xb603980a1005a)) (q (w 0xb601680730895 0x1cc01284a51539 0x35d2016c02d0836 0x2ecc06680c500e6) (w 0x1cc09b8d54806f 0x33401b802d02ae 0xde219816a805b 0x62c1788e8d062d)))))) (q (q (q (q (q (w 0x51c08d804e80e7 0x13e354869900de 0x13c374806d0471 0x1c541b486a50eaa) (w 0x17342e785a70b4a 0x13e12b80ed08ea 0x6404683b10021 0x8e40a4814700e2)) (q (w 0x1dd44c786c30d56 0x95c28e852b009e 0x154416781968023 0x2340dc86910daa) (w 0x51c03885cf0032 0x1aac4f882390292 0x1d2c3a2898f0d86 0x4082008c2570022))) (q (q (w 0x2ff4027cb4b005a 0x1be61c8fdc80db 0x2bf41b8848b088d 0x1c62a18765176a) (w 0xf4c027838500dd 0x13c52b880880df 0x22740c640a18a86 0x339c0fe8ba91b6a)) (q (w 0x150c04f80cd8a86 0xf6451f84dc819f 0x3b62db8f4a81a3 0x3b607682690319) (w 0x3322077c4e71419 0x2b5c26d4115864a 0x1e34027411b879a 0x13c25c88f4826f)))) (q (q (q (w 0x302c7a7414d870a 0x23c20b0c1a51e32 0x11a44d9416b80e6 0x16cc5298cfb06da) (w 0x48c2a1867d0cf2 0x6b63398009000e 0xdac552841907b9 0x19cc2ea858511de)) (q (w 0x235c0e6867d0cf2 0x6b42a18d210246 0x294c1b689b28373 0x2f2c6c685bb0cf2) (w 0x7342a185f50a4e 0x71629b812311ae 0x63433c8d8d14a5 0x150c1b6845902d2))) (q (q (w 0x71409188d7039a 0x197c2fb41fd8372 0x3814255857d05ae 0x7140fe846906e2) (w 0x150c29b8d650caa 0x2c0dc88d70246 0x16141b58aa4838b 0x2ca45d887831c0a)) (q (w 0x12c4f18adf0512 0x235c0e68543038a 0x297a0e2c1b90246 0x80c149818b0ce6) (w 0x31fc67d8a35001a 0x6e40d381ad0a86 0x19e433e81c50246 0x1e0c149800c839b))))) (q (q (q (q (w 0x336432f8a1683fb 0x35941ee86551c0a 0x19e40e6853717be 0x6b40dc81c503fa) (w 0x26ca0d6c54311ae 0x2c23486730cf2 0xdc41be837f07ba 0x6b42a18d6517be)) (q (w 0x341eb8af08373 0x61c7268585004e 0x19f40e2c5430b8a 0x2f7c29b845f08b2) (w 0x6e41b681ad1aca 0x2d6a0e6c6790a86 0x39342c282d719ca 0x17140e281870952))) (q (q (w 0x19545ef85370cfa 0x1e0c1b681ad1aca 0x73433c85430372 0x90c0c38df8839b) (w 0xa4c33e85c51d32 0xdb46b28537039a 0x19e42a181b90f06 0xdf461d41b98ce6)) (q (w 0x7f61708296839b 0xe2c101c4650019 0xdac33c89b31bfa 0x6b42a181cd168a) (w 0x6e44f1804b0ce6 0x37ec3918afe839b 0x3433c8293051a 0x2d1433e83891252)))) (q (q (q (w 0x7341b6836f0f06 0x6b42a189e30096 0x19f455241cd8372 0x164c339836f040b) (w 0x2fca104c1b9039a 0x88e2a181890512 0x88c56f81a1052d 0x7f2111c543192e)) (q (w 0xe9c2c281d70312 0x37e20fec5430446 0x7f452f8be10312 0x119400685d50402) (w 0x26cc6fe84a50716 0x150c1b885b50cf2 0x7342c98673035a 0x8120d6c2090372))) (q (q (w 0x7342c9867306d6 0x202c0d641fd8372 0x6e40e6859303fa 0x39c0a341ad8412) (w 0x32bc04a40e780ca 0x7360b682b88373 0x5de2c08ac902ed 0x6c1cb803f0e31)) (q (w 0x228c3938ad1011a 0xfe213806b1396 0x150c4a38ab110cd 0x23c40c689ed033e) (w 0x29047fc41fd960a 0x2c5c0578885133a 0x1edc2a2894700f6 0x27b40cf81cf03aa))))))))) (q (q (q (q (q (q (q (q (w 0x23c40c681fd1ba6 0xcf41a08963160a 0x8f418f8121024e 0x1ee07a80fd161a) (w 0x51a07ec261047d 0x41dc70441219166 0x310a093cb7f07a6 0x352a0cfc20103ee)) (q (w 0x73e33484630182 0x12320eac3d30f41 0x2f040a241fd82da 0x8265f287b6840b) (w 0x34e211ec57f192d 0x8fe18f88890ae2 0x1eda121c8eb117d 0x304330426184ce))) (q (q (w 0x2f4078815484cf 0x1a8c5728654853f 0x19546a642b98a86 0x2f4c10142cf86e2) (w 0xbe65ce82038952 0x3f1466e84e71fa1 0x54c4924335936e 0x19fc19a8157176e)) (q (w 0x294c2da89e30772 0x19245298671035a 0x6ac00f845308c2 0x195446b8123095a) (w 0x2f4c1c5842f095e 0x19bc17c401f800e 0x6b42dc89e307a2 0x150c30882b9059e)))) (q (q (q (w 0x119423b89b28573 0x88a17cc5430016 0x3f2219ac2970dda 0x7fc19a8a5f0312) (w 0xb3c1b58d6507ea 0x342a18b5b08b2 0x12a219ac01f05f2 0x1954167839188b2)) (q (w 0xfd48128334859f 0xb3c2a185b5001a 0x32a219ac01f05f2 0x100c4df8d670b3e) (w 0x26c403f83a78e7e 0xd2c11182ef03b2 0x150c0d68a5f031a 0x7663da825f0f6e))) (q (q (w 0x1ac11d890f11a5 0x26c437e81d113ea 0x63c2fe8a27057e 0x6241448e4d0bee) (w 0x97c49787b503b2 0x32243db85b5066a 0x278c1fd8c4b0086 0x12c0ff81f90402)) (q (w 0x7c17c800d008e 0xb3c6b281dd06de 0x9320ecc1ad0a86 0x1ed2111c543164e) (w 0x55403f8133074e 0x19ec11e81c70396 0x150c51f81ad031a 0x23143bf882e8267))))) (q (q (q (q (w 0x367467e8a22838f 0xce40e88c19038e 0x55415987b513e6 0x183c5f985f70ace) (w 0x114c09981890cf6 0x16d41fd822316b6 0x32242cb87b70b42 0x7fc0fc82010d96)) (q (w 0x2c51f804307a2 0x150c1678d6503ba 0x4ce15c81d9035a 0x34101846516e9) (w 0xae400f81d90266 0x2e9c4dc83668267 0xb3c6b2813316c2 0x2b8a099c543003e))) (q (q (w 0x71e421884109ce 0x72e0a48f710289 0x1eda0ecc7911cc9 0xd0c18c407580ea) (w 0x1ca409a852c83f3 0x80e4ac800c826b 0x1f043dc8c2b0019 0x88e31386210c52)) (q (w 0x48a11ecead1e35 0x7e00f80230716 0x31fa011ca0314d5 0x1246a4424d870a) (w 0xace1008bdf0a86 0x197203ec20100f9 0x56c7ca814712a2 0xfba15cc8a10ffe)))) (q (q (q (w 0x3e5415c811f196a 0x6f435e87870d6a 0x3a6c3f388a1157e 0x1ffc0a388b90e02) (w 0x3a6c15c821706a2 0xd440a388b90e02 0x6f4049411f8ffe 0x1c2434d835b06b2)) (q (w 0xafe2b887b68573 0x4567ea896d0229 0x4ca167c1a71909 0x255c60242ef817e) (w 0x260c77342f989ce 0x2f3c2fc8587149a 0x119451d89d30526 0x270459a82fc866b))) (q (q (w 0x1ee03d8a968687 0xb8a1a5c00b0195 0x50460c43518192 0xeb606088fa874f) (w 0x2e921d8c141146d 0x80433343e18186 0x59e0b3818287df 0x137a0c1c00707ed)) (q (w 0xf540848d2b005a 0xe7c2aa8c4087eb 0x3f3c2458781090a 0x1eb45ef8ab30836) (w 0x1f343688d91122e 0x11c07f815b0fce 0xf5426b84df01aa 0x56441b825f1092)))))) (q (q (q (q (q (w 0x56e1fa87ff080e 0x1b443d688f915c1 0x97c42487ff0f9a 0xe7e0d987b701aa) (w 0x27943d490351115 0x1f8c31a8e5918be 0x97c2038833108a 0x6cc3db80ff01aa)) (q (w 0x5144a7822e87ef 0x19bc08c852d092e 0x22e43798953027e 0x3bac3be87010e0e) (w 0x4fe3e0861d0f6e 0x19bc3d983251071 0x1f0430e813f20da 0x210c02e8010827f))) (q (q (w 0x4fc3cf88470fe2 0x2acc20e897d0806 0x189c1fb8bdf082e 0x3543e083d50062) (w 0x97c19c839f008e 0x5641fa845d01fe 0x11840d987b7080e 0x4622e83d50fea)) (q (w 0x20d209fc3d51159 0x20a441b883b07b6 0x4441fc8ae0845f 0x56400883f50016) (w 0xe7e0c980ff080e 0x351c69f8f4d00a5 0x38242ce817b0ba6 0xe7c1b887810a8a)))) (q (q (q (w 0xf544cb804704be 0x3fc088813f1516 0x5640c980110016 0x210a029c3f5080e) (w 0x254c380852b0a1e 0x8bc18286f90de6 0x138419c80d502b6 0x97c4cb81d11516)) (q (w 0x277c3db8a6b17be 0x17e413f841d008e 0x105c1fc83710916 0x44409f83d500a6) (w 0x101c0ac800b01fe 0x56e0c9801107ea 0x56c33b861d0255 0xdc424585f904fe))) (q (q (w 0x29ac20b87c107f2 0x4fc4cb8a8b00a6 0x3fc00881110672 0x101c0ac83f50326) (w 0x4612f83d50016 0x44608838519f1 0x4ae311801080a7 0xdc421b80551701)) (q (w 0xf5421e863108ae 0x1d2c361896680ab 0x2bc0638a1d0a56 0x115c25d84f70952) (w 0x1074220843710fe 0x224c02a87e31786 0x1f04310888f1066 0x4074008825f0256))))) (q (q (q (q (w 0x43c69b405380a6 0x1fe2029c3d500a6 0x15642187a70da2 0x4ae3ce8bf10f29) (w 0x340c2438a6b0cc5 0x97c1ea87f10fde 0x4fe08480d50022 0x1e746818be90cc5)) (q (w 0x35400883d50da2 0x221412f8403027e 0x4fe12f81d100a6 0x3aec3d48cab1125) (w 0x1ef475a90170c42 0x277c5c089f7083a 0x14c008813f0f6e 0x4fe020804704be))) (q (q (w 0xdc464786210065 0xf5446689df115a 0xce02380d50022 0x20cc44982551971) (w 0x1f0453590170cc6 0x3541ea86230c42 0xcc3db80530022 0x42419c8885027e)) (q (w 0x29a2019c19304be 0x3fc0c94053805a 0x24f420a40338066 0xcc0878192827f) (w 0x12ac5fe888e8067 0x13740168d4f026e 0x43c5a189770786 0xcc00883d518c6)))) (q (q (q (w 0x23dc6a7813e82b7 0x137c26e83c3005a 0x441ea800b08d6 0xeac253413f8066) (w 0x2b0c47b837b0832 0xdec02984d686f7 0xf54005800714d6 0x4fc0ad80330022)) (q (w 0x223a029c0111822 0x34dc02389df0cde 0xf54008803300a6 0x1c02389148023) (w 0xce00883d514d6 0x29ac019881f0f41 0x2a2019c01107aa 0x19ec3e28ec11c1e))) (q (q (w 0x5143da40538f82 0xd6c38088b91d82 0x1ecc09fc1d10826 0x19bc48e415b9772) (w 0x135c229805302b6 0xdc447c83f91772 0x105c20e8373115a 0x43c07f80d50f82)) (q (w 0x9242ef80110212 0x91c2ad8d3b1c96 0xcc343841b008e 0x265a029c3d5000e) (w 0x56e3e086830432 0x38ac0ad866f027d 0x22b402989f904d6 0x43c06a8417083a))))))) (q (q (q (q (q (q (w 0x1ecc2ef80110212 0x34ec725824901fe 0x106c02382470ab6 0xf5400380330d0e) (w 0xcc00887c1071e 0x209c655879a8067 0x208c41088151026 0xf540198d3680a7)) (q (w 0x2074632879a8067 0x3294418413f9046 0x56e08c88890fc2 0xd63cd80351025) (w 0x33ca10cc0111b0d 0x265c304867709c2 0x19bc01a426b88ba 0x9ac559843712fa))) (q (q (w 0x1edc48f862b1026 0x43c07f80d50066 0x1f0420b88ad0212 0xf545ef801114d6) (w 0x188c10c8193008e 0xf5410c8a6b0f82 0x4471d800c8023 0xd605781488067)) (q (w 0x27a0c9c46109b5 0x153c2e74219921a 0xfc416e426b868e 0x7421a3c9bb160a) (w 0x14f21bdc10701e6 0x219a1c7c0bd066a 0xeae091839f8cf2 0xf0e1228a2105c1)))) (q (q (q (w 0x36cc1e182af05c5 0x241417081a5000e 0x32460843d5834a 0x32401283ab07aa) (w 0x7a21d5c1a507aa 0xf418241e9877e 0x2bbc13e43bf8606 0x211a13ec1ff1e9a)) (q (w 0x38bc00643d5950e 0xfde2a18b5a87eb 0x2bb21fdc4270ab1 0x256c45744138b46) (w 0x7fc7c3441589ce 0x13c5ce8574885f 0x19241098244886b 0x84e366838b17d6))) (q (q (w 0x34ba082c0bf0209 0xf640848c150cca 0x84a21dcbc7085e 0x41421d800d0352) (w 0xa8c1ce8b2c820b 0x1d041ad835d1c5a 0x1a8468e42138e02 0xa6e057829a8877)) (q (w 0x6144a582170cb9 0x22e43808cb514de 0x85e0a486bd0f0e 0x10f642080e91051) (w 0x39c45780bb116d 0xa3430785f88177 0xaec15785f8851b 0x10fe06e87c4855f))))) (q (q (q (q (w 0x3312220c54317e5 0x31e4256444788ca 0x3e4c3d3444b8956 0x116c06e81ae88d7) (w 0x9146e8824688db 0x11de557837088df 0x1eda23fc60d0bf1 0x2c7c00644819e2a)) (q (w 0x12ac6a084ac8907 0x121e3e986b2890b 0x1c4fd83891945 0x118c05f84a88917) (w 0x12362708608817f 0x210443e86b910e5 0x6f431e449d8fbe 0x7be0f787b6837b))) (q (q (w 0x1eda250c10f1b5d 0x1d843db44cf9b6e 0x135e191835a89a3 0xbf228cc9550a1d) (w 0x1384294451d889e 0x14e629c87b68a9f 0x6e60dc83410129 0x1d4a066c0cd0f6d)) (q (w 0xb9414143418ace 0x15c646888728abf 0x22222bacc5d16f5 0x2c022c7c5711972) (w 0x34722c9c8771ebe 0xdac1c6459588de 0x20841da88228b2f 0xed640b88130faa)))) (q (q (q (w 0x22e436187410269 0x1e6c214831b00be 0x126c4e6431b8c56 0x143418d849b892e) (w 0x8e218dc62b102e 0x1eda25ac23b096a 0x10ec2ca450d82e6 0x229c2884595834e)) (q (w 0x19c42fd88a48b4f 0x101c0d385a70b5f 0x1edc03585ae8b4f 0x221c02d88390b4e) (w 0x18643c58c8310f6 0x1d3456e45a78282 0x1e722d7c5430266 0x20d402b85b3914e))) (q (q (w 0x20b40d3892b0b5e 0x15c40748c2311ca 0x19142d945b5999a 0x3f6441d81a709ce) (w 0x2c941c645b39062 0x24ac5248bcd0b5e 0x26da2d7c543034e 0x20947e8832701de)) (q (w 0x92412240ef936a 0x3af22dcc2e50242 0x229c05787ab08d6 0x16bc2dc805f0b2a) (w 0x3bc0d388851256 0x101c33885b50b66 0x1f42077cccd0b4e 0x1b02235c7bd0b56)))))) (q (q (q (q (q (w 0x1ac3dd846b087e 0x20c47c8883488d7 0x1edc338846a8b5f 0x16a077c5a701de) (w 0x3bc23687c10c3a 0x1a2a02dc7c30282 0x2bc0b940ef88da 0x16e33e805a88d7)) (q (w 0x15dc2d882e5079d 0x11ac45b86bd12d6 0x1f441e7c0e9064e 0x2e409987c08b4f) (w 0x16c5fb45b3815e 0x16e64a982328b6b 0x12bc3db83b3185e 0x13c07483cf064e))) (q (q (w 0x1e2c4438839114a 0x19c42da86190d16 0x1efa2dacc830cfa 0x2ac456c405b80b6) (w 0x21845058a0c8b77 0x5a4112818c8b9b 0x8962a1800b07ae 0xdc41be857911ad)) (q (w 0x89400682930f06 0x31cc5fd8655009e 0x277a112c5430af6 0x34b45b545d38e5a) (w 0x116456c80af159e 0x29ec20e8445086e 0x13c25780e90282 0x1e7c7ae88428bbf)))) (q (q (q (w 0x29ec2ef8445109e 0x12bc2e987b70cfa 0x16c112804f070a 0x23fc3dd85b50ce2) (w 0x2b3c2bb8888844b 0x11641758ad9015e 0x12bc53d841d086e 0x177e33e80e9009e)) (q (w 0x114c20e905b17a9 0x210c0e38a7b09ce 0x213c074804f095e 0x16d43dd85df01ba) (w 0x16e112805b0ce2 0x1ee405c8f790aed 0x1f0433887bd0fa2 0x1f0c02d87bb044a))) (q (q (w 0x2e61c285d280b7 0x58c33e846d0d81 0x277a02dc7bd00b6 0x1a2c00ec595003a) (w 0x84a0b1c5750a92 0x1b9c2e782370422 0x109c12a86bb13e2 0x18647fa86bf1172)) (q (w 0x58c3db806b1eae 0x58e76687bf0a96 0x71e1e786191149 0x16c76b81630f85) (w 0x89602d87ca82c7 0x2cb20b1c1631905 0xc844f88f21072e 0x2d4435f81210646))))) (q (q (q (q (w 0x22bc12e842b13ae 0x8de07485110f5e 0xc9c7ab88bb0a1d 0x19cc0e388a50f6e) (w 0x3b5c3df8619113e 0x1f0c641816300b6 0x29ac1eb8ab082c7 0x18142a481c78d96)) (q (w 0x320c0b1805b0d16 0x13c1c2876e82c7 0x1ef40778162872f 0x109c10985ce82c7) (w 0x313c4a2862c8427 0x143c19183210426 0x22e427289f10e02 0x22dc5ea8acf0d7e))) (q (q (w 0x109c07482c30a96 0x15de2ca87b68a23 0xb0c2a580038006 0x126c03585768b6b) (w 0x16d444c81330f82 0x221c2138511015e 0x142c31f45d390be 0x22dc45c84270d1e)) (q (w 0x174c30e87c1087e 0x8a4122450b8f76 0x113c2f7818d0cda 0x265444d831f03ae) (w 0xf3c0b98d1d0876 0x1a3c2da87b7034e 0x1f0409980e9084e 0xc44041d78c3a)))) (q (q (q (w 0x142c057813303ae 0x1f0400b82c30a96 0x1efc3dd85d30c3a 0x1440ff804c8007) (w 0xcec00681170772 0x7c646845308ca 0x3712026c1410a86 0x13444c88c31746)) (q (w 0x12bc4e787251f46 0x2b3c35e86bf09d2 0x247c4db88b717aa 0x38b2026cfd901d2) (w 0x1c943a08dc5072a 0x1154461873912ca 0x3cb434981790e5e 0x78c3c484e300ca))) (q (q (w 0x2d40588899077a 0xd843db804d0b66 0x24742a58825046e 0x3a44c489b7084e) (w 0x33bc38a404d9fb2 0x18ec25b863f190e 0x2b3c45c84e309ca 0x14607488b717aa)) (q (w 0x38b4579809108e1 0x22e44e787411186 0x1c9415640b18d7a 0x22462788070642) (w 0x2ec38a8373011e 0x18ec25b84ab1716 0x187c25786370c66 0x13942718051015e)))))))) (q (q (q (q (q (q (w 0x12b2044c42703c6 0x1d041b989651552 0x2c40448e2d15d6 0x20841de81e309ca) (w 0x187c02880af0266 0x24747ec8427009a 0xc4db8989123e 0x1362a18f1e8007)) (q (w 0x1eda001c0030f85 0x16c0014051809a 0x1472001c22502c6 0x2612044cd1d0876) (w 0xc1e786730072 0x6b42a58af50f76 0x1eec16181630006 0x2ee05785948163))) (q (q (w 0x45e193867310c1 0x2bc0f280890f6d 0x22e437988b7060e 0x216408b850f0e02) (w 0x504058882b0fe6 0x58c00181ad044a 0x91412483548113 0x19cc43e83270b46)) (q (w 0x21dc43d882f034e 0x19cc43e40b1835a 0x1ac0f28a2b064e 0x21dc05887b704aa) (w 0x8940448853105e 0xe0b18003035a 0x209466a86731fa1 0xe0018dd68113)))) (q (q (q (w 0x107456780af0909 0x13c1c284af14f6 0x2c665489171106 0x1edc347841d0831) (w 0x31fc2a180b9022f 0x20c4416804f070a 0x168429b41d79072 0xc84358836303ba)) (q (w 0x1c0428789010646 0x1afc45c89f10dce 0x89612a82c30a96 0x8ac057813311fd) (w 0x221c02687b7044a 0x58c00180b103ae 0x13a112c14100b6 0x89430e87c1049a))) (q (q (w 0xc0b1805b0a86 0x16542ff8a32844b 0x5040d380b90453 0x9543588900846f) (w 0xc8411b87b71022 0x1b9c380850f0646 0xb0c2a586bf1172 0x10c42b98752846f)) (q (w 0xc840bc868d049b 0x18c68186850646 0x125c58080b304aa 0x16543e087b71022) (w 0x246c05780130d96 0x3a444382370456 0x58c00180b103ae 0x4e112814100b6))))) (q (q (q (q (w 0x381c022813d0fc1 0x29ac011831f064a 0x23e40f284891a06 0x1a3c4548b6b1102) (w 0x29ec3db841d04aa 0x13c1c283ff0172 0x894009861d0f82 0x50405881d701d2)) (q (w 0x4e001816300b6 0x2292058c14d122d 0x2042059c3270ce6 0x5e618380af0b2a) (w 0x1c0445c86f3116e 0x75e07480b30a1e 0x75c30e80390f81 0x4c0d680b10f76))) (q (q (w 0x4e001816300b6 0x2e408b814d10e5 0x13c1c28c7f0a86 0x4c43d88791ffa) (w 0x4e001816300b6 0x122c365834b0045 0x8c64e89ee8047 0x247c0278c9d0282)) (q (w 0x13c63f8543029a 0x58c02d891f193a 0x26d2001c0130006 0x23fa001c003110a) (w 0x69c114401388da 0xe00980028047 0x16e3db82551fa5 0x14aa058c46d123d)))) (q (q (q (w 0x311a08bc41f09ea 0xd7208dcde10236 0x97409081670e0e 0x1dac109414d80be) (w 0x59e2ba87b682c7 0x7041dc87291b2d 0x23fa0ebc2550b3e 0x1c646d800300e2)) (q (w 0x1ac44f842703ad 0x3fec3088c9283af 0xc2a18ae50caa 0x1343db81d70d06) (w 0x1c603888db0a86 0x58e38084d702c5 0x1c40ebc09f123d 0x1f1446d85430006))) (q (q (w 0x84e06a8d0280e3 0x2d2464b8a3f1735 0x4cc00f836705ae 0x1c43df42258a86) (w 0xc21a868a80e3 0xb2c60d422980e2 0xedc303800d08ce 0x1c400882290a86)) (q (w 0xe4038c7bd0006 0x11c4ef42298d16 0x1c2115c3ab001a 0x20c4d942378cfa) (w 0x20e2a184f916fa 0x39340e281871ca1 0xf340d58123179a 0x25641128af7001a)))))) (q (q (q (q (q (w 0x344026c04d0a86 0x256411b86730106 0x150c0018071044a 0xb2c1fb40718452) (w 0x20e2a1883f08ba 0x8a42a1807103ad 0x50484f80718006 0x3be077807081a3)) (q (w 0x19f405886730099 0x34419c84fd1bc2 0x3bc001814100e2 0x3462528c2c80e3) (w 0x3be4ef804b1465 0x22e4379817915a5 0x36c192850f0e02 0x2bc56941799072))) (q (q (w 0x36c27b81731902 0x99c34541c5864e 0x442a48c73001a 0x320ebc0710006) (w 0x8a6639801104ce 0x3211bc6050d15 0x85a11ec1a7047a 0x12c429289450e22)) (q (w 0x11842dd4217892e 0xa4c0fa42678022 0x24ac006844f08ce 0x32156c0110d66) (w 0xcee008895918e6 0x24ac1728b790f65 0x13841d681108697 0x1d041ac863b0a52)))) (q (q (q (w 0x1edc7bd88b90e02 0x1f3c33881d10696 0x236c0a084610f76 0xd2c85644198006) (w 0x21646c487db040a 0x236c03881410832 0x153c58542058f76 0x250445c83b90e82)) (q (w 0x5cc3db806b028e 0x3cdc3dd867103a2 0xdcc5d380d50f9e 0x118410280af095a) (w 0x5ce3df88db0006 0x24ac22782af05f9 0x2ad47bd420588c2 0x2abc64980af095e))) (q (q (w 0x13845f385010a0a 0x10662308b6d19c2 0x3d842708fbb10c1 0x1edc20c895f0326) (w 0x1f3c0388173040a 0xc2308b6d0f76 0x11ac1a5417391b6 0x26b434489fc8697)) (q (w 0x1f8406d834b0f6e 0x3d9206dc3270282 0x2abc2b180af031e 0x26b40f2857906fe) (w 0x81467087b717ce 0x2204338888901b6 0x5042308b6d02e6 0x1eec46d800300e2))))) (w 0x6dc7cf1ff6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,9150625511933514039327),(2,284752203117718200872092229647),(7,2535541388330094334811160543748113),(8,14698537099),(9,2031649),(10,747804643539490373091471999016),(11,995415378846400626),(14,1058472920454979759),(15,1058472920454586482),(16,1121499123834839191),(17,70730683807090447654183070),(21,788217349924118560),(22,14161666199),(25,1058466873409659014),(26,1288112508703596558),(27,309519165923789312967666040849),(28,15101255872),(29,827043686533867342118183862342),(31,18777475346039407842518329999451488287),(38,41875712499088807383002105371813822578),(39,127008090284239),(40,74962256311735307723489326),(41,41875550224943700085279670314656514080),(42,4543735167950942730439379034308634),(43,37782879903088132489469969),(45,747768376170969011661729914911),(54,1121523315238363340),(55,8892389116448727556303),(56,9150643533478849101855),(57,1121499123834855559),(58,118210050646062),(61,842273747042017394),(62,9298240006267967332491),(64,1022603762376443580140264611857),(65,71032915284526946693070962),(66,39881180549390833732995647108125417504),(68,5821665642516307468922625810759706),(73,6368958884011645846577117779017768),(74,6936818041063652671602),(76,66498742345067554189582476),(77,571996610354788220889556443309),(79,8338914727845095194738),(80,71032915266509249380204658),(83,116010826260627),(84,240186967199498103152342990870),(85,66498779238556251163148428),(88,16644489249),(89,9150598436451156205627),(91,123623216985036756824997898),(92,70730683825120790692946095),(93,127005875363863),(95,986407080079646867),(102,8855495628299160141870),(103,594282251772267059997515833458),(104,64987548226604016281632883),(105,9187460451637516640371),(107,1841989291971141638),(108,309519165923789313519502458912),(109,337600155664735254194238653702822198247455),(110,1843415),(114,1751932692720738310),(115,10551947481160811274251),(117,453139555803097756709925568650),(118,72846451511323793389117610),(119,70730683757550851753107622),(124,10738720915),(126,788225053955506321),(130,72544220187044318847295647),(136,66499000698567076326113426),(138,29318849468124207614500886),(139,12987070831176561827872),(140,9298240005718076661856),(141,581898317464849825274986209434),(143,343044505901186507170323757452610307833870),(144,19647110820264355939172366),(145,1058472919313989746),(146,15827815375333176762400),(147,9298240006267967594703),(148,7932924208295196278922),(149,3772914467097409416087126382215184),(150,8670902060383414247575),(151,3752698912905893307607043270770714),(153,1058472920454709362),(154,1069686582993754852333218693134),(155,1040453024387555530),(156,5111746643766496111482519551737903),(159,871582331471045670604538036256),(165,9150593986731289845789),(166,2292152469458943388017051666980881),(167,1013410532143898771),(172,102816619053134),(173,7707939643711617854771332781965404),(174,3579078221848289452046),(176,71032730817071915745009831),(177,68457675951880885720917222854052151328),(178,6125797787819870336855373083172906),(179,614090803558139171936909811758),(180,68312352552513623454531698),(181,1121499123834781831),(183,846779546564911218),(187,100615985537169),(188,337598992590144851995884051212373990826013),(193,842269348257259659),(194,222104838832168),(200,31131758528153741401669642),(201,990912328974418034),(202,896306371543924372040243961903),(204,8670811988390866919538),(205,96768768680071),(207,71031291813405979613388946),(209,1035945575932190859),(214,1058472921126355058),(215,15033958433),(216,71032915280008501645238386),(217,7896138809287613046923),(218,824257699600760977),(220,6899870505871676227698),(222,1360118426701742121),(223,8855419053355559501905),(224,130868618266211813188427790),(226,38385170492563710346492181302156189725),(227,1058472920455176375),(229,122414291183444772564230166),(230,118208171581585),(231,66196621651694782652825747),(232,1135012671697158205),(233,968390482010407057),(234,8670956121173276180594),(235,614088082589448201095877648415),(236,15237492543926395592746),(237,7637740264971633303691),(239,8523220017003292156018),(240,127005875298350),(241,240188176272882659873069162527),(243,11142315338119445266446),(244,13355924648407215857675),(245,96722330575259264895811616),(247,102815948431406),(250,7748497303803239137394),(252,1139513521673158810),(254,968374535870193809),(257,8338914710249687531634),(259,11806997106822568337440),(260,9187537021624724111406),(261,136903090692231),(262,34155991763780352531103776),(265,46848273857044879218393120),(266,58491792259051910611248842437237645338),(267,1393928619255955493781771574198128146982887438),(268,8338914727844826472562),(269,20605326087138375573040540156894117916),(270,824257699667894444),(273,124254076059751),(274,8671010166568364990578),(276,8523413695980551921847),(277,71032915311532051044458642),(279,41875550224943700084874300167228350496),(281,1059696320886729280101571313679),(283,9150666051479267827827),(286,571984519989683841333472575603),(287,5111721875293160009187239610023997),(288,96768433111086),(289,41875550185329618828039415127968317470),(294,279803768576577352367650185248),(303,1581239),(304,97318121644078),(305,132503030833198),(306,126457662333006),(307,8523382168583600005234),(308,1085468127255675049),(309,34155954793723862473629710),(310,8892339546062943690908),(311,616562451916671906465533198450),(312,63145348291007673556275872826944610333),(313,64986662715332832934453383),(314,8486511148949247336539),(315,1080969475833340078),(316,9298167922280885215325),(317,129204361674891),(318,39881606739990145171234597069579829387),(320,1884385),(321,18943669410322057190275958781503733807),(322,97318390079534),(323,968375087236817043),(324,100617462112370),(325,102816485367922),(326,1121511768084078706),(328,75264155662188648540119154),(329,100617327632498),(330,1117016964952383602),(332,41210936224587150240700897138117329011),(333,57127316186261854995341326),(335,100615985537171),(338,4612122915974116999197),(340,7707625170669437038695704552898632),(341,138542827675707),(342,40047740028862339638392819209530105970),(343,115461137539186),(344,103916131229862),(345,76171182131349937166835826),(346,616564265231618840321659682931),(348,8782565628357388804040473824280608),(351,6936818031165765992494),(352,851283145722814619),(354,9298240006267967332527),(355,1053944578527281198),(357,1058472916428152946),(359,8523220017003560591474),(360,986406529787338887),(361,871585958248666644077842006032),(371,896344759624742151614636867626),(373,136352328237113),(374,76473192153242926384005267),(375,8671010164365583343730),(377,9150512881256066572303),(378,554660008826812768581927919752),(380,309514329630138468605683499040),(381,1116998273120755879),(384,616567892599378012461369319538),(388,6369256037378551627566080588136495),(389,517286689366230118061172669833153459150879),(390,12322933991431280402446),(393,6899906541816393212043),(395,1121499123901980838),(397,510086307623468329112218894367),(406,74962256293718160435232903),(410,7933032297433958342770),(411,14508844018487257410519054),(412,105563720744993),(413,8523413695980014854258),(415,9334894775044410531954),(416,576914214040456032428866527264),(417,76472896883739457244954738),(419,846779546632380530),(420,4169432591649756012561),(422,111225787599529899735916561),(424,968374537145335943),(425,7362824205291480153206371719323709),(426,309521583996838996413585424416),(427,1058448726903808046),(431,136354878062608),(432,34155069282441135797829663),(433,7464223873909382567510261274902572),(434,6936818041062712983666),(435,1017933926738837618),(436,216059672625224),(442,26297235985448724523532298),(443,8634098644228005576842),(444,15053002578592818323462),(445,9298023791699646570557),(448,100953275899579284265820174),(455,8486470648442263855218),(456,972895731307430002),(459,1058472921126330575),(463,15436882134),(464,106390084321065885076414496),(465,8486475169637500330190),(466,127008157278374),(467,981886983817388059),(469,1058469619772547207),(470,1040449723704696946),(471,6494010606653822566534),(472,100615783194655),(473,2535585955985303143781221217329166),(474,39881586467482248629499642078407606304),(475,8670987648569691291822),(479,1414163272303001611),(480,7343049349592778218679346689310730),(481,6752319075129434095766),(487,4685689757393031021134186086137887),(490,8633941019883402027051),(493,309519165923766780676683456544),(495,8634067138824709456076),(496,842273747377578119),(501,309514329630138465305336471574),(503,9335110974215608688754),(504,6936818045460558168178),(505,986391135013560455),(506,752189109372600458),(507,71032915243979706371031154),(509,542281209981927381692559122446),(511,8523364149785433104498),(512,34155069282443883503075345),(513,1080969473349263407),(520,1121499123834757255),(521,309519165923820841466545692704),(522,309514329630138465305336471566),(535,1062978719373975691),(539,132505379938511),(542,8043645209524696244251),(543,1761376),(544,71032952232041246404968562),(547,1098996516981465202),(548,1835041),(549,8043748798918967836787),(550,12987016787981905813536),(551,12416573609),(556,118211795902578),(557,193),(558,120410819158130),(559,117112149532786),(560,120410953375858),(562,118211661160562),(563,120410684416114),(566,1761313),(567,101716906598566),(568,4206258514807447158802),(569,1139531115805499549),(571,968390482211733654),(572,1884275),(573,64),(574,569518312461471699435135221875),(575,1121513419297931378),(576,98967925956654),(577,71032472544623990144024690),(579,8634040110628063273095),(582,1053962723421937757),(583,896319142465953906),(588,96767426256942),(589,29319661219454985995214862),(590,623989487689375270816709279792),(591,1843255),(592,9335038892432046751883),(593,70730241089731879131857010),(602,747788327911460495553596801038),(606,1974454),(612,1032479775902164654429017956383),(614,57491484122092335728539755907505143818),(615,102815948292142),(616,1121523314097201198),(617,121510397894811),(620,4746628607068213612765908798103718),(633,37782879758955350617096239),(644,264946674421302480245042307089),(646,4685689749835030899639020742246426),(647,96722588789153246367678496),(648,21102470570505056346726020890409370481461238685718),(649,123698749366295),(650,15200626076826045120544),(652,106696226800973937059004448),(653,12322785372643577421855),(655,1491065),(657,12986944727088460570656),(659,124258908258418),(663,309519165923789295375412863002),(664,1139547609016713330),(665,37782916774041237999403034),(666,123157516910679),(667,1062978720179241074),(668,129205166882862),(670,8486470661086043594866),(673,129208120270962),(675,15436898419),(676,15705333875),(681,128658297241706),(684,542281209391555010140188172302),(687,30740709862170994265147398127098396719),(688,8486470650642897944723),(692,986394433817034909),(695,1058472370967634059),(696,8265123232001669980187),(698,614090803558139171936910303347),(699,127005875159086),(701,1085494518957400233),(704,824246153520504977),(705,8855486620552029077654),(709,1058448728715903022),(710,8080516178031825715357),(711,343041848662213785122819237991125008777247),(712,1022604971449958754996294475818),(713,5111746641948974820441273131073567),(715,963883583713894534),(716,9298240006267967348906),(717,8670987641972487217325),(723,5111739203733183810180097983643679),(724,41210814262700928316155214492149743633),(725,309519467786282299260091490318),(727,7018293146508572174869041974296602),(728,94905288935630121780789279),(729,8671010108833265868823),(730,38385170430663384205271213388400427039),(732,874005314993922238866702680079),(734,1058458625931337901),(735,87421711687819),(737,1080994218401956011),(739,100617126207534),(740,8486488680436113793171),(742,5111707024241493631745852722085920),(744,14508844018487257410486286),(746,1135036313881665675),(747,1085496716705521803),(752,7932937721842857205875),(757,4612203982417885093917),(759,134705409581170),(761,124808731189362),(762,134155586912370),(764,134154512908402),(767,117658348609675),(771,1040455772629491847),(772,1053963273782313099),(773,968376736504078475),(774,136905641074802),(775,136905640812658),(777,116562125734033),(778,76473192009125538680750227),(790,15053083658781287170102),(820,8486470661088258408595),(834,213856219643910),(835,1035945575932575878),(837,16644751475),(839,36574175444396339576037408),(840,222652312666118),(841,224851335921670),(842,127005875372207),(843,279807093454649707523289243680),(844,3514655),(845,3547451),(846,15348200029416728420384),(847,1044962120431624238),(849,986407080079573106),(854,309517956997911143298609086504),(855,309519165813032273038830600224),(856,6125540257300004097690147737665578),(857,1053944579668435079),(859,3514653),(860,4612122915974116933661),(864,136354475982944),(865,3547423),(866,7464521003396424265348751452274735),(867,103366643826827),(868,14462787848422581518390),(869,127008023109782),(870,1044962121572802695),(871,532377691032703401500782886926),(873,12987485171139580911648),(875,3350823),(876,164380478373928),(877,3219755),(878,15827815375332908326944),(880,1072111387911702669827462397966),(881,1058448728715944075),(883,3481903),(885,34155991687194967395319822),(887,309519165923789298674753200160),(888,3219811),(889,3383611),(890,15975173127648921772049),(893,3121467),(895,842271545871089778),(900,3547457),(901,3219787),(902,34155733450810477121011761),(903,218258695880776),(905,64685206127272410331078795),(906,224306009833544),(909,32039633624114613744893962),(910,986391134678147211),(912,117660630016064),(915,34155733468823776454246414),(917,96718677764131256539545629),(922,2842945),(925,3514715),(927,1080987069696835665),(932,37782326473739374294351901),(935,1418702609883955260),(941,11142342353119804121105),(942,32644945066125572801159182),(943,32342381650910976496230442),(947,9298194926832661831741),(948,2535541388329872973888874172645402),(952,87421711728779),(955,36272091640008665385730100),(956,972895729294139506),(957,990912328102273183),(958,34156139261156903793066016),(960,124259646742642),(961,124259109585010),(963,3416445),(965,136352327688256),(968,3383659),(976,986406529451376754),(995,1017928977057505394),(1001,117661637238967),(1005,7600923335263932358715),(1006,8634067138824708964486),(1029,130306356666570),(1030,16644882614),(1032,9150639005139001606187),(1036,15436791990),(1039,15436529779),(1046,136353804664890),(1055,1017933926604423282),(1061,100616656707630),(1070,126457662562382),(1073,126458468679770),(1075,16644882646),(1076,128657223237738),(1077,126458870521952),(1078,8523238035801391882410),(1079,8855491110951476633678),(1080,138553901891708),(1090,1499200),(1095,16644882547),(1099,623994324019996184319509495980),(1105,279803768576604364068803043350),(1109,19647258394225192691089440),(1110,13893189833),(1112,136355147202666),(1114,102815948218414),(1115,10551947470165694996502),(1116,3383583),(1118,343044507239979073989135416893476788502544),(1123,1884281),(1124,9298276030116244635762),(1125,136354878718048),(1127,2031846),(1130,1059731987518848873676346228762),(1131,1058473471284658290),(1132,100616052662407),(1133,2031731),(1134,3383599),(1135,136355549855856),(1136,12986944725439260139551),(1137,8486484160886587252763),(1138,9298140900131283918875),(1139,8523224525001234464906),(1140,8338770595064497520754),(1142,16980426934),(1145,1044962122311065775),(1147,139103053766856),(1151,2031830),(1152,11806425149669892284448),(1153,1121524412870746278),(1155,6899911046515867697290),(1156,1121511768352768114),(1157,8855148803294063091727),(1158,1017931725836279922),(1161,136354878406714),(1163,136355549724784),(1165,86441775180659589822799886),(1167,16644751542),(1168,1040440377856114857),(1170,1008911880251637793),(1171,71032730763038616022532234),(1173,8892371076209278574706),(1174,123705729663121),(1175,118209782210714),(1176,120408805474463),(1177,8670811988389457387634),(1178,1135043461982617785),(1179,7018308004812538888719964559761467),(1181,13423141001),(1183,8670956105778502721650),(1185,2629947),(1186,1837521980254511180),(1187,842273746773524594),(1188,8043645193032022056987),(1189,19647258394216945615552526),(1190,842269349062525062),(1191,8855491084563197567006),(1193,3514721),(1196,1017933924591100018),(1198,3121473),(1200,9298212975317508284491),(1201,102814874558598),(1202,3383643),(1204,2842939),(1205,3416379),(1206,2580767),(1207,707150362641645626),(1208,95662813470735),(1209,29319845686888028321480733),(1210,1121511768218574962),(1212,986407080079966322),(1213,34154552733070276633559054),(1215,127008023109837),(1216,120407194820742),(1218,138555109851260),(1219,6774948801943641015287354764525582),(1221,117660630564928),(1222,117659959279646),(1223,3547439),(1224,96768768712843),(1225,138552827887740),(1226,1040432131183337622),(1229,213310893555784),(1230,136353804435486),(1231,136354878177310),(1233,710632896440371636154793197594),(1234,1589806406616612896),(1235,120409073901718),(1236,986407080079843475),(1237,102815008776326),(1238,8265069173412978876431),(1239,102815008735371),(1242,136352328237120),(1245,102816619585650),(1246,39881586512057762335782982190780121114),(1248,1139547610090455154),(1249,842273747645841542),(1251,19647258394225192422604814),(1252,3383631),(1253,279803768576604378913216659487),(1255,3416411),(1256,1058472920119394418),(1257,828762947421626482),(1258,1121520566459342962),(1260,29319661219454985995280398),(1261,96718677547955176427749399),(1262,1044962120432017583),(1263,127005875364010),(1264,423402998674928286149736914961),(1266,8486340029205837258813),(1267,19647110820264355939139598),(1268,102816149790859),(1269,14508844000472858901004302),(1272,3481969),(1273,1135030266030686301),(1275,9298240006266692165771),(1276,1080987070167130256),(1277,127007553347719),(1279,1843324),(1280,19647110820272602746191886),(1282,8855301933380122583070),(1283,2974017),(1284,8634062630277010899082),(1285,9298140911124588765262),(1286,37783396411922745173442592),(1288,1121496924475957398),(1289,1040449725651345608),(1290,8523233532200489115763),(1292,102816753819802),(1293,98967926169768),(1295,19647258443769736931311642),(1297,8855364983772758269967),(1298,8633918497494601515146),(1299,1135043461982617789),(1300,24181431311140196295327761),(1301,19647258394225192691040270),(1302,100615985488010),(1303,29319845682389374684241934),(1305,1053944579131490442),(1306,8338910223695779127410),(1308,111611907031174),(1310,69520134538887693346340978),(1314,139100906021032),(1315,990912328974688403),(1316,1040455772025577647),(1317,32644945066126123295170586),(1318,1121514516997365874),(1319,12685009069),(1322,109412398870107956041179215),(1324,7416487435123968778406),(1325,1080943079768596527),(1326,14020088508102268911676),(1327,9298276030114096889970),(1328,8486470663288824971398),(1329,75262532168530987465097330),(1330,990912325082046578),(1332,569508639874179046496250413171),(1334,1013431426891849943),(1335,1842040971433844776),(1337,10994750418568285085706),(1338,118211594215559),(1340,1581171),(1341,127008023118031),(1342,1080969475833340048),(1343,1017933926738862194),(1344,8043748803868984664179),(1345,100616455241779),(1346,6863013045421294633075),(1348,842273745968218226),(1350,93466072195121),(1351,69520134534379144305754226),(1352,8486326530506415587462),(1354,9335174021861613166706),(1355,842273747041992818),(1356,123705729695889),(1357,9039899997201130422428),(1359,977398780709625990),(1360,29319845722916825407553568),(1361,120407261962397),(1363,76171477238713925323776114),(1365,1121520564580032626),(1366,1058466322915647686),(1367,118211594494102),(1368,118209782145162),(1369,1040451924674601105),(1371,120410617782426),(1372,75263971167721363864731762),(1373,27808651491856696322809878),(1375,11806479192865420607517),(1376,986391685037965471),(1378,70730241089747271422132338),(1379,874040981626041832441477595162),(1380,824246153520488583),(1381,7464550728467797728579036809797680),(1382,37782916774043986778521632),(1383,29319698112917294823981078),(1384,29319698112917294823981070),(1386,1098981675721973874),(1389,12765709902292852490266),(1390,9298276030114432434290),(1391,1058470170803470504),(1392,114363102093451),(1393,29319845736440270149648410),(1395,1099002566443196530),(1396,13577312604388663763017),(1400,71032952232058840738758770),(1403,8670987639222433071242),(1404,1085491219147350155),(1405,986407080079450226),(1406,1099002568590942322),(1408,29319845736439718850330655),(1409,1058459725509836934),(1411,95665095450673),(1412,118761685926023),(1413,990912328974811250),(1414,846779546565165170),(1415,116009685147786),(1416,2072631),(1417,111225344855148633803726895),(1418,106692315775975040398090319),(1419,8523364138790316728434),(1420,968374537145081902),(1421,136901614297260),(1422,8855365002463449587776),(1423,8670956121169920614514),(1424,9150638968849547518027),(1425,842274297670320242),(1427,1121523315976364201),(1428,1121520564311597170),(1429,623996741834566266351730892914),(1431,7342856270845887489854323978526750),(1432,581901340000777810079152406642),(1435,9150620974240502358075),(1436,1058466873409683661),(1438,1098993770350174322),(1439,1121511768487010418),(1440,1085496714893582504),(1443,41210814413745933865844880046157168666),(1444,98416425255046),(1446,9187514494833447780466),(1447,120960976511003),(1449,87971601817739),(1450,309514329630174497402702397472),(1451,8855274878243026100282),(1452,9187537015030876397771),(1454,111234457600773039487164461),(1455,1032495794575179479632694444058),(1456,986406527370879090),(1457,981886983818403975),(1458,71032472544640484764606578),(1459,8670816494190054449266),(1460,960756330244797690802749276192),(1462,1040449725516931207),(1463,1558330689396105298),(1464,4612208486017445355549),(1465,309519165923766794971811274812),(1467,8486484144393913065499),(1470,9298240006267967611082),(1473,36271648864107700828045352),(1474,11409866798),(1475,1445724207648178236),(1476,13577366650333239771216),(1477,34155991687204313848217632),(1478,968374537144442910),(1479,29319845722916825340444701),(1480,127008760848519),(1481,129204093018158),(1482,827042477460455760500823244872),(1483,127005405601927),(1484,9298086840439994327101),(1485,1049459124130234482),(1487,1044962122311065646),(1488,14020088509751939129436),(1491,986406526230118514),(1493,9298176929482153582706),(1494,8892389113697330872488),(1495,1017933924859535474),(1502,8523368657782637453447),(1503,9334894775043940933771),(1506,69520134538887693346193522),(1508,1058466873409495179),(1510,127008761258150),(1511,8634044614227690414194),(1512,11806425149670160793647),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,34155991687204313848209440),(1516,1058449279075721355),(1517,828762947421692051),(1518,8338910223695174844530),(1519,1058472919582457970),(1521,129204361732241),(1523,121510733349021),(1526,181974812164168),(1527,6774587278111916776881606179225670),(1530,15436791923),(1531,136353267212366),(1532,1121523315238314134),(1534,136903762043084),(1535,1121523315976560841),(1536,1040450275608289415),(1537,12987070831177098764368),(1538,11806479192865622130720),(1539,6863017558368448749683),(1540,11806479192865622065184),(1543,136355146186839),(1544,1753203),(1545,842273746773524627),(1547,842273747646120104),(1549,1058466323049865370),(1550,8634004010904221769771),(1551,130306826453197),(1552,458071970269077539887304269856),(1554,544757697290793402271590924428),(1555,846779546565034098),(1556,8523287577596651708530),(1559,12987070831177367224352),(1560,819742003734659211),(1567,76171477238698530349047922),(1568,1121530463204868153),(1570,279803768576604373966018437152),(1572,8080642274973436698738),(1574,279798327561762288056119066655),(1575,1842034374364004401),(1576,34456489031063754745643026),(1577,13577312604387119996975),(1578,120409073868934),(1579,13892198475),(1580,121510599155912),(1581,1121520566325100658),(1584,129206509478033),(1588,127005338452103),(1589,38386042735230309766337391595998986354),(1590,2535581007247682051848164851703840),(1591,2039932),(1592,34156139369260888915304480),(1594,1044962121035858055),(1595,1044962121035997319),(1596,981904029939548275),(1598,1040449725315375251),(1601,16644489331),(1602,824250001945419890),(1603,19647258430245742634549270),(1605,856720401243413320762238025787),(1608,8634067138824910782578),(1609,69823546729544850863652978),(1610,8375664079363223412871),(1611,1058473471284396146),(1612,57128644878783260614418486),(1613,1085496714557874315),(1615,309514329630138468605683433504),(1616,1032495794575179479080858001434),(1618,14020088505352482938909),(1619,118211392749703),(1620,8855419042361449373723),(1621,309519165923712737481087778833),(1622,1117015863561740384),(1624,103916399558813),(1625,1842004685268148230),(1626,114859759342597481028821024),(1627,11142342363015744405542),(1628,37781330205425513064038426),(1629,1824007878944710662),(1630,71032915262005098922950770),(1631,29319808829428677921341469),(1632,500184299868538469886584078382),(1633,102816485294234),(1635,9298023808194401697969),(1637,309514329630133965006056054801),(1638,1974327),(1640,981904030141407378),(1641,120960977551507),(1642,86745039536134485736423450),(1647,71032730812578762820239498),(1648,70730278001252016575266930),(1649,62126769446955),(1652,846779546028318867),(1653,9150566931048664883227),(1654,10551947455322220896270),(1656,1058470171138973835),(1658,129206173646957),(1659,1360178899908419598),(1661,972895730300936330),(1662,34156139369243294849949728),(1663,120407194779795),(1665,19647258443765338347929626),(1668,968376736571383955),(1672,1053944579131490459),(1680,8523413684433464967302),(1681,32340979549718945017839630),(1683,27808651491859996669722653),(1684,11806208973588706598929),(1687,1135039063399309484),(1690,1040455773166624934),(1692,8265006121920630620221),(1695,8855446083207043825808),(1700,76171182131347188388020378),(1704,1139531115805270173),(1711,100615380688935),(1714,129207784546474),(1716,126457663111246),(1717,13577312602188029493265),(1719,131956831862896),(1721,1753143),(1722,1753270),(1726,1753191),(1727,1884374),(1730,1884215),(1731,1884342),(1732,7600896314770914394139),(1733,12987070831177165439005),(1735,119861130215514),(1736,131956832125040),(1737,138553901629564),(1740,8855365002462174257199),(1742,7600923336362504347663),(1743,986391134678106271),(1747,8523413693231168536710),(1750,102816753819818),(1751,9334894775043940892811),(1753,837765749569536138),(1759,2031671),(1761,91267048939569),(1763,12322906976431257542670),(1765,118208171556999),(1766,968374537145409671),(1771,2031798),(1773,96768768532615),(1774,72844680538322124993282214),(1776,1058466873409249419),(1777,129758144512139),(1782,131957033476281),(1783,109412398870107956040917039),(1791,1058466322579603590),(1792,1121524412602171542),(1793,981901830581215370),(1795,8043694749126906568850),(1799,136354474958935),(1801,136354475982937),(1803,309520072249192106574746091552),(1806,824257699600760999),(1807,129204428857483),(1809,70730646931632093517660294),(1811,36271648864107700828045351),(1812,8855364996965891448886),(1814,12987016787981637378080),(1816,128105185665196),(1819,9298086833846011830353),(1822,114363102224523),(1823,11843372707404541820988),(1824,309519165923789306371401580573),(1828,111225787599529898595065903),(1832,8707921672960638042284),(1833,6789226074074862731402),(1836,1058472370632253579),(1837,828762948495466634),(1838,8634098664021563957402),(1839,100615985512595),(1843,67706930173310499835478155),(1844,8043492070650799120522),(1846,75263639076759851607670918),(1847,136349106462736),(1848,6899906535768945041547),(1849,7464550728467797809687260811755567),(1857,990912328102273181),(1865,1044962121572728967),(1871,1040432681274720431),(1872,968375087236694151),(1873,8523364137141049614495),(1879,126458467868762),(1882,126456320385082),(1885,128658296430698),(1886,264946977058585753522872246294),(1888,117659959279639),(1890,1491059),(1894,136354475171936),(1902,279803768724178316658479456278),(1909,11806425149670160719904),(1911,1621361843598065703),(1913,23878056036510077672480790),(1922,136354878455872),(1924,11409891374),(1927,1824026575072108616),(1930,98967926202513),(1931,1837537373954220104),(1934,111234162421339913628229664),(1935,9150666051479267631279),(1938,1288112508703596570),(1940,106390084321065885076029457),(1943,12765583798204147130397),(1948,1823983689688825871),(1963,86441553765684210439553055),(1965,11142306355109513519118),(1967,9298212975316300472413),(1969,76169411027718040785748122),(1971,309517351501898090115840081937),(1972,11812519982),(1981,10551893420373096783894),(1983,100617059377297),(1985,1040455772226789511),(1986,23878683284360327426474001),(1988,7600923328665922953231),(1991,34155991763780352463994912),(1993,9298140877039728304144),(1995,8855419025868774957083),(1996,279803768724178326555694850080),(1999,8043708243427744768027),(2005,981871590655615111),(2006,792357796324418850233786949664),(2008,37782510941182860168790047),(2011,297140974715045566830726447156),(2014,37783396411922195417620512),(2016,9150639005135377129515),(2017,132503433502889),(2019,7600896314764337471503),(2023,8855491099955487432747),(2028,136351925583930),(2031,136353804828750),(2038,9298023790046486437952),(2039,86871888371745),(2041,9298212957725321977899),(2042,136355548913776),(2044,136353804320784),(2045,1753209),(2046,136354073329754),(2048,9298086840441269624910),(2049,113252852031503),(2050,131947905556559),(2054,136353804419100),(2055,9298240005716868702286),(2057,1085496716705276043),(2058,940910601039015841510602686524),(2059,131956831314032),(2063,69521167673662056447795350),(2065,138553901154419),(2069,8523368657783106977930),(2071,123705729720470),(2073,11585361481450796834863),(2080,8670987646369057202315),(2082,11812552750),(2083,11408908334),(2084,968374537212387475),(2087,13577312604388730609711),(2088,777488611213829415970521333810),(2090,129205167022126),(2094,309519165923708233881460408337),(2104,85770296107069),(2108,127005875322926),(2110,128646820257835),(2111,69291121041790809157195973726378098714),(2112,126456320933946),(2118,12765561280206010277919),(2119,136354878570574),(2120,27808651527885493341773846),(2121,126458468417626),(2127,123158188507169),(2129,859185698018648258062359674903),(2132,1013428125940572305),(2137,264943047090355745753244368913),(2138,29319845682389375690997777),(2141,97022716900882642953830431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc27f83a51925 0x2db400686090a06 0x3fec0b9c461075a 0x40142ac4205834e) (w 0x340a1d2c06b0697 0x216c0f2841984aa 0xe9442c8d890fb6 0x141c670441f8282)) (q (w 0x11845b6841f08c2 0xc10287b71ff6 0x1f3c46d868300e2 0x1b02102c0db0f76) (w 0x2e9a0b9c1a702e6 0xcdc36080af01aa 0x26b40f282550ba2 0x5cc34144358282))) (q (q (w 0x220444184350f6e 0xc3dd80db040a 0x50484f88db00e2 0x2d605a814881b7) (w 0x3fea06dc0db1bad 0x236c06d817384ce 0x1f3c28f87cf0006 0x36c4da888501b7)) (q (w 0x9540598a2a81b7 0x15d43db881100d6 0x2fdc41c867d113e 0x1c406d85490c32) (w 0x19f406d40b3910a 0x10d633980da840b 0x13e427d8a6d1925 0x128c49a82de8877)))) (q (q (q (w 0x4445588293088e 0x32440c9860919c2 0x4462308b6d0876 0x1c0446e802300b5) (w 0x187419388990a1e 0x3f7c4168917130a 0x81421a81110f82 0xc05980db00e2)) (q (w 0x348a02dc8850282 0x1ac12a875d169e 0xc9c01185a30f6e 0x3f7c41689171132) (w 0x13f40a0861d130a 0x19cc33e846d0f82 0xc06d805b0672 0x16e44280710282))) (q (q (w 0x5e480640b383ae 0x4463e0861d122e 0x99c06d807109fa 0x81400180b300b6) (w 0x1644243881082f3 0x299429f8701001a 0x226419d83270a1e 0x261441689170222)) (q (w 0x99c3e080110c3a 0x16c059820502f2 0x221421a800300e2 0x3422189fa80e3) (w 0x13f453282671ff2 0xec4442815f0022 0xc02d80b300e2 0x1c6641805b81b6))))) (q (q (q (q (w 0x35404485130289 0x147c3dc843b0326 0x16c06d891f1fb2 0x2c43de800300e2) (w 0x13a4693400380b6 0x1e1c18585b080b7 0x1c0438186f312ca 0x2e1c1ac4071864e)) (q (w 0xb84144846e8113 0x2c606481a51b9a 0xe3e78003118d 0x1eda059cbe30369) (w 0x23c62840db8d66 0x17240648dfe8223 0x38720afcba70f42 0x5e616e82e10512))) (q (q (w 0x139c1f58c571575 0x11845578b30836b 0x81633b800283af 0xeca133c66f0005) (w 0x20dc19383cf12e2 0x143a16fc4271142 0x2184505832700e2 0xb7c185c85b1056)) (q (w 0x42ec28742df837e 0x22244418327079e 0xcee418885510e6 0x25c21d8c25b06b9) (w 0x22841d9c415079e 0x2ec567441590f2 0x3d5c45c81628177 0x18bc2d387b704aa)))) (q (q (q (w 0x1eec20a87c30a96 0x10541858852882b 0x99c762833b05be 0x20aa16fc2050006) (w 0x288c2d5430b96ae 0x50445083cf0f6e 0x10d62648702882b 0x109c43083270a1e)) (q (w 0x10ee0df830b082a 0x3e3c3db856711e5 0x20d462781650a86 0x295465a833103da) (w 0x1e443c3850f01ce 0x1504384898f0d86 0x1b6c3a587410e86 0x1b24316852b0de2))) (q (q (w 0x20ac41b84e70002 0xc31781411076 0x1f420b2c2c30a96 0x226a221c0af07d6) (w 0x110c09985b50766 0xf3c5838c9e8767 0x126c05d8970879f 0xecc28887c1092e)) (q (w 0x105407483cf10c2 0x2ee001862f02ca 0xe541ce8b890075 0x51201dc70b06d2) (w 0x125c034899b01ca 0xec36481350966 0x2384295811709e2 0x22e44e489f112a6)))))) (q (q (q (q (q (w 0x1c0438287070e12 0x21f443c83270a1e 0x10ec05d882f10a6 0x152c31782c30676) (w 0xc10282df0cde 0x2b6c39a8c048077 0x246c45b84090592 0x3a421388a119aa)) (q (w 0x40544ae8c048177 0x335445b85b30592 0x282c430832701d2 0x38a40df830b0176) (w 0x39617483b08177 0x1d5c0c28b5d16d1 0x38c65a8cbb0d0a 0x2d603480b481c7))) (q (q (w 0x38c2d785b317a9 0x1e1c07380e5016a 0x1c24361896513e2 0x1d2c3a087450e86) (w 0x20dc40984e70a56 0x2d62a5883b1056 0x1f4417c82c907d5 0x2ec31780b50f72)) (q (w 0x81416f87c30cde 0x22da05ac03b0006 0x250c2d840bb99aa 0x2ec16482cd180a) (w 0x21cc2b88889103a 0x19bc01d80b51062 0xbc4143403b8006 0x2ee0578ac6816b)))) (q (q (q (w 0x408a071c0c10a79 0x2ec1f540e58cde 0x405c05dc427089a 0x3a4072832709ce) (w 0xc01d87bf1d6a 0x39601d8eaf040a 0x1d2c36183810291 0x3e3a073c7411392)) (q (w 0x7fc3288a8d0ace 0x634006860f05e2 0x1e745f18f7f0162 0x20dc22687410102) (w 0x2bc2de81788103 0x59620681490772 0x6fe06a827d074d 0xf440df8f2502f1))) (q (q (w 0x345f18f7f1c3e 0x59402f80b10f3a 0x27240408bfd0c9a 0x11343a587410d86) (w 0xc337883b09ce 0x9541354081906e 0x20dc41581411f8e 0x35fc071808082cb)) (q (w 0x20ac18581650f6e 0x92470f40819066 0x10240588769001a 0x3a421388a10b56) (w 0x13243a1852a82cb 0x594637832709ce 0x2a320b2c66f01c6 0x2c4604800d03fe))))) (q (q (q (q (w 0x218419384c90e06 0x38c337816510b6 0x6fe33788a082cb 0x109c12a826b02c5) (w 0x1ac45c85ab037e 0x30220dfc62f1eae 0x218413ec327086a 0x6fc42d82550cde)) (q (w 0x21c20b2c1650f6e 0x5943e0866f1f62 0x81401d80030102 0x153458a408181ca) (w 0x20ec27384130a56 0x20dc18588350cde 0x3af20b2c8331056 0x50444a89372146))) (q (q (w 0xc9c27380bb01d2 0x594074866f0fa2 0x22dc08885b08177 0x1c24361869b180a) (w 0x2b343c7825b04b2 0x282c193886f14ba 0x19bc42c885b10c2 0x2040b282c30176)) (q (w 0x39410280030076 0x207a040c7c50f86 0x1a7205dc0810076 0x364c19384e70992) (w 0x42043378d691ade 0xc05d82052126 0x2063e280810076 0x1dd205dc1ab1d25)))) (q (q (q (w 0x26c0c640e58382 0x137204dcb290f6e 0x74428c411196fa 0x5962708be7089a) (w 0x1784325827b0479 0x95407285ce837f 0x69c0df40e580d6 0x1f2c21380e50f6e)) (q (w 0x2fb20dfc0030ace 0xe541f283c508ea 0x146c20688e10a56 0x34394874b0062) (w 0x9541fd84630382 0x1f2c00e87b700d6 0x13140df80bb200a 0x760408587040a))) (q (q (w 0x5944ef80ef09b1 0x69c52480d10f96 0x6fe001857d0a92 0x1f2a068c0d10ac9) (w 0x109c0724259840a 0x159c0df87b704b2 0x7413382050102 0x146c1b9855c81cb)) (q (w 0x109c12a81c10e52 0x23cc3db806b0f96 0x81400e80e50a92 0x2d64669401d9822) (w 0x179482840e59352 0x13845f381bf8cb6 0x35408d8d8884b3 0x51400283048237))))))) (q (q (q (q (q (q (w 0x96408d8147060e 0x124416181410afa 0x1e1c38086f31172 0x2184193850f0e06) (w 0xb5432840058cde 0xdfc5fc85fd0ac6 0x138412c865b0982 0x6fa08dc66f10c2)) (q (w 0x3940068de12002 0x1e1c00280bb0236 0x143c38087030de6 0x5043378861064e) (w 0x180c386400590b6 0x19645c48acb09e2 0x1e1c4f88567202a 0x1edc381870511e6))) (q (q (w 0xc9c37785a30a1e 0x152442c866f10c2 0x74608885b000a 0x1eec0408003040a) (w 0x22840e287b6800b 0xa440b287e7083e 0xc337822508c2 0xdb42608c92803b)) (q (w 0x69c07740e586d6 0x1f2c1fd806b0f6e 0x118433b801d1616 0x7600180e5044a) (w 0x325c09180251c01 0x2b7c1ec800d0356 0x150c59389591652 0xa2450d89de804b)))) (q (q (q (w 0x15fc32586951d3e 0xe340038a328237 0x940d3811b13ba 0x7043a581348237) (w 0x1f2c091c42704aa 0x1f0408d87b700d6 0x1400e80030cee 0x3a7a08dc0810f76)) (q (w 0x87c07f8b1b1cba 0x3bc4ef82451466 0x26520b2c1a70a42 0x119c2f9800d0bfe) (w 0x27741c1816507be 0xdb41b5814111e6 0x85c29441658afa 0xae43a58135022e))) (q (q (w 0xc9c515824f0496 0x45e03588a11f9e 0x45c213849b1db9 0x25b4049411780d6) (w 0x1c040f48359016e 0x150415c85910ec6 0x28ac3a8824f0496 0x3f3c78b83271e1e)) (q (w 0x138403588951142 0x1edc0358123022e 0x99c08d839302ca 0xb0c00180250cee) (w 0x1400e87c10a96 0xf0200ec0810f76 0x1c7c1508541077e 0x3c3c38787770ea2))))) (q (q (q (q (w 0x196478e84f509e2 0x1e1c4f88953202a 0x1c1438386f30f22 0x21bc28787010e06) (w 0x216c3378861064e 0x9400e88590cee 0x18bc2a587bb000a 0x1604084c50006)) (q (w 0x11e200ec2f7180d 0xea417a4025800a 0xdc44bc83a31e2a 0x2adc0648e6d158a) (w 0x2d340718ba702be 0x1f72049c46112ea 0x2b3c27084af15f6 0x407a05bc46117aa))) (q (q (w 0x151405b80af1572 0x24c06a81178166 0x25d41fd805f0f3a 0x189c3e0846101c6) (w 0x50441988370616 0x1ea2049c0030cee 0x1a402f8cb3022e 0x2234316842707f6)) (q (w 0x124433b82c30c5e 0x45e230897501c6 0x20423086770695 0x91a08dc003004a) (w 0x2b141b38b6105ae 0x148406484830a8a 0x38c26d8ba7156e 0x48e230866f169a)))) (q (q (q (w 0x1ec421785a10255 0x2cc00684830e7e 0x109c3f3412b8162 0x2bc07f8115016e) (w 0x3542308a610446 0x2de2a2836704fe 0x2bec0648647203d 0x4ac2a28afd016e)) (q (w 0x45c08d805f0246 0x118407189750cde 0x9404980030cee 0x1df205bc081000a) (w 0x7fc2178a8d0b42 0xa240bc82db161e 0x2cc5f1897505e2 0x3543a7830481ff))) (q (q (w 0x17d426d827f0bfa 0x251405441158a4e 0x3840a18cb306ea 0xc12032c06500d2) (w 0x1af4627896b053a 0x2b3c0a28c87128a 0x125c36e88d480d3 0x114c0328069015e)) (q (w 0x138427884f5022a 0x222c2d180d90efa 0x21c419380ff0a8a 0x276402f87a90cde) (w 0x1f046c88627084e 0x19dc0028093016e 0x17e0018081004a 0x19623086770749)))))) (q (q (q (q (q (w 0x276421386771b21 0x1edc03287c100d6 0x94002800300be 0x1e1c80a405f8102) (w 0x52400686bd163e 0x64c05780c909c2 0x50406a8d89174e 0x92462487b680cb)) (q (w 0x3241ad8eeb001a 0x51c45c89a30e02 0x2184193885b00ca 0x2c7c42c40659056) (w 0x3243db800d0dde 0x3546c48ba70246 0x19bc43080e31056 0x2bc8008bd480d3))) (q (q (w 0x2cc53084830e7e 0x24e07184610162 0x138432d86fb0609 0x149c08a85fd04fe) (w 0x11842a2886f15fa 0xb82054c66f10c2 0x12a42fc8a750c8e 0xc14057827f14c2)) (q (w 0x1c0434c86f3028a 0x24c3db8eeb0466 0xc9c03280690152 0x19dc42d866f10c2) (w 0x50423080e312ea 0x215c6be882b0006 0x204002802500be 0x9676280058f8a)))) (q (q (q (w 0x2745ea848d0019 0x18346498ab701aa 0x25e405785550602 0x2bec2a184610d46) (w 0x1c244ed8ace80bf 0x38b455b874b01aa 0x31bc02f84af17fa 0x1efc23087cb084e)) (q (w 0x1ee404f86770f76 0xc01280050102 0x1d22012c0051aea 0x17e5b884ef0bca) (w 0x19602784bb1425 0x1a60168b490a4d 0x2063dc846d1ae5 0x159c049c3730ac5))) (q (q (w 0x8e46b5830d031e 0x3e41fa8d10813f 0x3ca444940a982a2 0x20ec7948836816f) (w 0xda070c82f0f3a 0x4143db40ff84ae 0x4565c88152820b 0x45e41780ff0f39)) (q (w 0xd2412b80611eb5 0x34e06980648237 0x48e2d184f71949 0x2292095c26d0f6d) (w 0x1eda09ac83904e2 0x6943db414383e6 0x57e0d487b68293 0x1eda0b2c1fb0f6d))))) (q (q (q (q (w 0x7c43db4179833a 0x6964f487b6833b 0x1eda0d3c7130f6d 0x293c3db41a98b36) (w 0x71613d87b6837f 0x1eda0f4c2311479 0x8c457b41f1992a 0x7ee1188a6883e7)) (q (w 0x34820ffc2311521 0x36cc3db42058462 0x87e22787b6842f 0x1eda111ce530f6d) (w 0x376c3db42259cb6 0x91675187b68467 0x1eda123cb650f6d 0x3c7c3db424f99d2))) (q (q (w 0x9661188e5084af 0x158212dc231151d 0x8c41db42678462 0x9a613487b684db) (w 0x1eda138c9f70f6d 0x175c3db427b9936 0xa467e187b6850f 0x1eda14ec5d50f6d)) (q (w 0x8c45124095812a 0xb265cb87b68543 0x1eda166cbbd0f6d 0x4a43db42d58d9a) (w 0xb7e5a087b68253 0x1eda174c2310cd1 0x8c430a42f5920e 0xc3667887b68617)))) (q (q (q (w 0x1eda13bc23104ed 0x1c743db433b98d2 0x76e0ed87b68693 0x1eda0d9c1b30f6d) (w 0x8743db42c18582 0xd2e74f87b6843b 0xbb21bacddd0f6d 0x4b43db42ed8462)) (q (w 0x66e0cd87b6825b 0x1eda1bfc2311789 0x8c45a341998332 0xe0e1188c6a8703) (w 0x1eda015c02b0f6d 0x60c3db40eb81d6 0x77e0ef87b68307 0x249a162c2c50f6d))) (q (q (w 0xf843db43958462 0xe9643687b68747 0x1eda19fc33f0f6d 0x25343db43a79256) (w 0xec671887b68753 0x1eda1d9c6070f6d 0xd943db43b79322 0xefe68887b686cb)) (q (w 0x1eda050c2310141 0x3b43db40cf819e 0x5860b087b681db 0x1eda0dcc1b90f6d) (w 0x8c40e740fd81fa 0x8fe11f87b6839f 0x1eda167c2cf0f6d 0x11bc3db43c18786)))))))) (q (q (q (q (q (q (q (w 0x8c611884408787 0x1eda1d5c3ab0f6d 0x743db40b38166 0x3be07787b6803b) (w 0x1eda11ec23d0f6d 0x8ac3db40a98152 0x2e605c87b68457 0x1eda156c2ad0f6d)) (q (w 0x8c3db43c58bc2 0x2c605887b68047 0xf721e7c46d0f81 0x8160f982050b2e) (w 0x1ed202fc5eb00bd 0x321e8c45b0006 0x116c84f40bf817e 0x4cc177838287bf))) (q (q (w 0x2f7a1c1c543003e 0x90c3fc43e199be 0x16841b143f588b6 0x24e0c780928813) (w 0xdc2209c45f18b5 0x4cc209826f0352 0xecc186800d00d2 0x150c5ff81270412)) (q (w 0x1a40508d7280d3 0x18941618dbf0cde 0x9441840a19b0a 0x262a0d4c45b1052) (w 0x2c741f58841019e 0x35ca137c843109e 0xb0c6c28625019e 0x19bc22d826f0076)))) (q (q (q (w 0x6a42d982c31b7e 0x361431287b50142 0x220c1b088548077 0x28401d847b004a) (w 0xee6c2845b0f6a 0x1eea050c3831ae5 0xec050803b0056 0x19e41618d850c4a)) (q (w 0xe541b8403b9b7e 0x962050c00b0826 0x62c1b780cf8b8a 0xfdc5ee829708d2) (w 0x49c5ff80690142 0xea0d4c5430cde 0xb2c0a8425987be 0x96414e8115001a))) (q (q (w 0x36146df85430cde 0x19e401d81570c4a 0x42408841159b7e 0x61c067410987b2) (w 0xf341b8857d0462 0x19bc041810903e6 0x62c44b40838a86 0x2f74234829706de)) (q (w 0x812067c54307ee 0x150c06780090016 0x20c33c8258819f 0x11b40d48115019e) (w 0x36146df866f0076 0x36fc33b86250586 0xb45fe84a68077 0x33e653838705a2))))) (q (q (q (q (w 0x4562d1833106c5 0x21243cf84330d89 0x1b64bf806c8353 0x920f9cb110fa1) (w 0x361423d845b00da 0x1ed46df862b0f82 0x963e287bb0056 0x9540f984f30f91)) (q (w 0xec012847b0f76 0x28a2012c4490f96 0x200c43087b112c2 0x333424f80248057) (w 0xee0af8c74804b 0xf020f9cbe714c9 0x5242e3821714fa 0x116c0b680f1001a))) (q (q (w 0x267a0b6c15502a6 0x2e12102c45b0006 0x240a485c701d6 0x1dc40b64009800e) (w 0x5b601287b881d7 0x5b410bc12d0aed 0x320a118c8cf07a2 0x233c118854902ce)) (q (w 0x9be02887b884b3 0x5ce01281730fd9 0x20040b980b91339 0x233c12c826f0fda) (w 0x5ce012845b0006 0x254c181852d1061 0xd6c38087070de6 0xd2c09e827f063e)))) (q (q (q (w 0x29f44fc83c3015a 0x107403c817f1a7e 0x38f40a882491c26 0x3da406381dd0086) (w 0x41e416383bf01de 0x78444282cf0aee 0x964137817302da 0x5ce012845b119e)) (q (w 0x6346048143208d 0x3427380b500e2 0x211444987fb10ea 0x116c6bf86211066) (w 0x49c105866f003a 0x5cc33782710a8e 0x5fa093c86b103e 0x894059c2f10166))) (q (q (w 0x19bc0a980eb04e2 0x116c093816d025a 0x19bc0b9412782e6 0x107465587a88287) (w 0x2ff41e384170c26 0x4400689a90976 0x338c56642598416 0x21d447184e70a66)) (q (w 0x224c19385a304b2 0x1fec22d88451066 0x405c5fa862110fe 0x49c0b981431d76) (w 0x33fc006412782da 0x1eca0a1c011145a 0x224c43a80eb00be 0x2fd431080c71066)))))) (q (q (q (q (q (w 0x82c093866f0286 0x35fa093c17302da 0x19bc138800d149a 0x5b40b9820b024e) (w 0x80e008820284b3 0x92424080370f39 0x8761db821c84df 0x20ec418826f105d)) (q (w 0x1faa137c835106e 0x4ea14bc9f312e6 0x1140f184e102fa 0x4ee22d83b91c0e) (w 0x11441fe817d0131 0x22b420b8d3f13f2 0x1ec421982970276 0x26622d884f10fa))) (q (q (w 0x211c3cf80371081 0x21dc1a687a48277 0xf9c1cc84cc82fb 0x327c70b8acd14ba) (w 0x139c074876916aa 0x25943c389f102fa 0xc9c38087030e0a 0x116c04c813b1812)) (q (w 0x2661fa8031080e 0x1da465c85891599 0x21e44508ca909ce 0x116c04c8849112a) (w 0x1204137843f07ea 0x3410e8249198e 0x2ca4337845b179e 0x9642a2820b0406)))) (q (q (q (w 0x35fc0b68173024e 0x3e407580b28133 0x9c4006812d044a 0x2ce105866f08b6) (w 0x54c07581db02fd 0xcd4063892f001a 0x3092075c20b08b6 0x17e40bf860d0a2e)) (q (w 0x12045c2802d05ae 0x1141e58155198e 0x68c0a8821d0096 0x3ac3438e230016) (w 0x50c05985451652 0x2640b6820b0cde 0x1160b9845b024e 0x3042038c0711811))) (q (q (w 0x8f204cc5491a6a 0x3da45c98a1b05e2 0x2ce0f0801d20f2 0x5cc022816d0416) (w 0x1140b681e10132 0x1e6c21980528133 0x14e012882308b6 0x119c1a5821f03e9)) (q (w 0x44006845b0526 0x17fc16340eb8416 0x1a407580b90aee 0x1140b6866f03c2) (w 0x4f2075c1730132 0x34fc0bf80ad198e 0x10c03c89f914fa 0xb1c07781511c7a))))) (q (q (q (q (w 0xb3c1df8b851ed2 0x784337806901d6 0x5cc022809902da 0x4b40a9404588b6) (w 0x116c03cd09f00d3 0x9402287b902ae 0x2a40d181508133 0x427c054c46d02ae)) (q (w 0x266022845b0132 0x8a03cc15700f1 0x943dc807908da 0xefc0a8402388b6) (w 0x78403c8023015b 0x1140ab87b90132 0xa04011c02508b6 0x1e6001899c808b))) (q (q (w 0x114011839708b6 0x11410b80230cf2 0x15240b3409982da 0xd541248f6881d7) (w 0x19cc401894f064e 0xc40087ef0ffe 0x22140f0802308b6 0x19e404c804502da)) (q (w 0x14ec0a840f98046 0x2e1416383bf1c7a 0x5b40f0809901f2 0x1e207cc0450046) (w 0x11b4011845b0cf2 0x78404c80ad01f2 0x11407c81570f72 0x19dc1024023804a)))) (q (q (q (w 0x76c73340458046 0x1e60638153125e 0x8c04cc677111d 0x634131821c81f3) (w 0x32093c0230522 0x11fa09dce23179e 0x212c16f413d88be 0x8940528c85055e)) (q (w 0xa1c0aa8009001a 0x1e40b44009825a 0x50c09d800b024e 0x2406d85450cfa) (w 0x3e4022802308b6 0x8c4163400b82da 0x116005816d03c2 0x1147b485dd034d))) (q (q (w 0x15245cf8d35179a 0x2c0f080230462 0x116011867702da 0x1b02004c0090f69) (w 0x1c1c27089530a52 0x384c095835d0156 0x54412484370562 0xf0c1638af90086)) (q (w 0xefc7b480ef082e 0xab405c83d1170a 0x221422d80030012 0x1141d382e503c2) (w 0x19dc0b680230016 0x1a44cf400b8046 0x2a4102406982ae 0x9400587b900d2))))))) (q (q (q (q (q (q (w 0xf42034c45b0006 0x1a400481e1015a 0x55c011845b0006 0x114012800b0f72) (w 0x2d8a001c0230cee 0x2606181551592 0x24bc0ff80a303f5 0xa4c0ff400b818e)) (q (w 0x39640068023817a 0x1a622d83d4808b 0x1b2a03cc1c70d15 0x5b447f80a3818e) (w 0xf3a054c8cf07a2 0x188442240ab8c46 0x2a205cc45b015b 0x139c03840db8cde))) (q (q (w 0x188412a88751126 0xc2a3826d202e 0x3e631087fa80e3 0x36c07c807110d5) (w 0x1ae2038c7bb0172 0x25bc4d487d7095e 0x131400881d5001a 0x116c41480a90416)) (q (w 0x27544058de28173 0x159c18040f987ae 0x116410684a9024f 0x105c1b8841d0c1a) (w 0x4ae0548bfd115a 0x107421c800f0f39 0x9541eb84170256 0xc22d8829106e)))) (q (q (q (w 0x3e41d882f09ce 0x2e40078a4d0019 0x36c41d86270f82 0x20cc3f7883104aa) (w 0x82c22d8829106e 0x1c400180a902da 0x77420c87bc801f 0x7442908c1f0b3a)) (q (w 0x4f460d80d501f6 0x1f2c006829308ce 0x116c00883d30066 0x2e6054820b0006) (w 0x3ee5fe839103a5 0x183422c86af024e 0x105c1b8841d08a2 0x9540548bfd115a))) (q (q (w 0xf5c43e81278006 0x4ac13e87d08257 0x2ff43bc800d0172 0xc12a80a90416) (w 0x4ac09388888257 0x2ff43bc800d07ae 0x82c007847b1afe 0x1c406d80a902da)) (q (w 0x2bc07d890a8257 0x228443c81b50b56 0x35fc054812b1106 0x1c405c800308f6) (w 0x3ee06d800f02da 0x3ec3ff81271005 0x2ff43bc800d07ae 0x11ec6bf80a90416))))) (q (q (q (q (w 0x36c007816d00e2 0x1ec44f0859c81f7 0xf241b78c611016 0x49e12a880310fa) (w 0x1e942ce81dd0eb5 0xf241b78c611016 0x237438183270992 0x4ae12a8c090e02)) (q (w 0x116c0958c610485 0x152095c003024e 0x4ac3fc857118c2 0x11ec22d8127064e) (w 0x36c0b680b90006 0x15607d8071001e 0x21e42d58c611215 0x1543ff88831142))) (q (q (w 0x36c05c847b01f6 0x5b40018071001e 0xcc09b8c10801f 0x2a40b6820b07a6) (w 0x34c3e04033801e 0xcc00780a90c46 0x2845818ade8067 0x150c5938bff1652)) (q (w 0xc007803300ab 0x19e4054816d0416 0x19e4054400f8152 0x116c84f800e8067) (w 0x80a007c0a90cf2 0x1514054816d0416 0x612038c479001e 0x79c11a8f3904a2)))) (q (q (q (w 0x25a418440a18322 0x20a4048808f211a 0xc22047c45b1082 0x424435e809712d6) (w 0x10f4414808f028a 0x11c2047c45b1082 0x2b6c2948ae90776 0x273c4a9876b0996)) (q (w 0x28437286e911ba 0x14cc1958329011e 0x36c42785a309ce 0x1f045e7800d0062) (w 0x210c21e88410c4e 0x2124422884700d2 0x2a4105845b1052 0x3c23c80710006))) (q (q (w 0xaa4294408f82da 0x10b44a98787012f 0x8343b9876d0862 0x24426540a18b96) (w 0x3ce445c89650396 0x25a048c0671976 0x25e3a087850a2a 0x25c46e80910969)) (q (w 0x15442b6856b030a 0x8bc198832f0142 0x36c41d85a309ce 0x20cc418882f04aa) (w 0x18bc22d8835106e 0x1332048c0030152 0x385c218842d12ca 0x327c01880e90e02)))))) (q (q (q (q (q (w 0x3d7c43b8c09064e 0x25e440889b001a 0x163c00186ef0fa1 0x35fc5e7809703ca) (w 0xc203825501b6 0x23c04880a90416 0x5b4007847900e2 0x19bc40140718f96)) (q (w 0x1ffc3fc87fd0dde 0x1c4047c7ef0fe2 0xc00780a908b6 0x1f642708a6480e3) (w 0x1e443c281231742 0x17e442785fd1bde 0x2564233853f0a62 0x82c008800d0526))) (q (q (w 0x28615181148123 0x188c5ff80650f81 0x3c03880a90a92 0x13dc53287e480cb) (w 0x1c0c3c3865b09c2 0x220444d83271812 0x34e1558a2a8173 0x2acc3d886ef0f4d)) (q (w 0x2e40f280d300ba 0x119c2fc85fd0c1a 0x82c008800d0526 0x17600182550152) (w 0x1f4205cc6ef11c9 0x7942c780b91972 0x2a41058407012e 0x36c02e800304aa)))) (q (q (q (w 0x1c423d80650f76 0x220204bc16d001e 0x93438a40d38b26 0x61427284e3128a) (w 0xc841918b010d26 0x21f403380631e72 0x2e465c83371a06 0x1f0406981e50b1e)) (q (w 0x17404b808707fe 0x5b412a87bb01b6 0x11ec0388003001e 0x116c04787cb00ca) (w 0xcc001800f0152 0x39241538fb6801f 0x210c7398bd10cb2 0x292c27384eb07ca))) (q (q (w 0x1bdc4f885a30a66 0xc1c37987850e02 0xf7c007403383ca 0x2a433b80a90cf2) (w 0x16fc2c0800c801f 0xc0058bf480bb 0x2a440f820b001e 0x18e0bb87d88017)) (q (w 0x202a032c4650519 0x11c2ce84a90976 0x5541eb80f90be6 0xcd4063800d03fe) (w 0x5b410580450416 0x2a4005800f0006 0x1bbc3378826808b 0x204c40e88231042))))) (q (q (q (q (w 0xc012845b102a 0x6a2023c0450152 0x211c427812300c6 0xc22d88291092) (w 0x14bc3ec4063801e 0x1e7c0aa817701aa 0x21043e080ff018e 0x211442780910c4e)) (q (w 0x20a442488471086 0x2a4007800308b6 0x2c022804701b6 0xdec273822e80cf) (w 0x443e0892f105e 0x20c441d800d0c4e 0x3c001845b1066 0x11c06d80a90416))) (q (q (w 0x8543f34071808a 0x3eb4775835b02b6 0x254c37987010f0a 0x23544f983050d6e) (w 0x354079837b04fe 0x19c063892f03fe 0x1c40068011001e 0x11c105804501b6)) (q (w 0x21e22d80030152 0x189c193827507b5 0x36442a9887110c6 0x3400880870f82) (w 0x2a4105800300e2 0x19c022804701b6 0x2c023820b0046 0x2e00780a90006)))) (q (q (q (w 0x8e311806d0f81 0x82c02a80a90016 0x2c054800302da 0x7444a48032808b) (w 0x210407f879f02ee 0x21244238843109e 0x44317845b1052 0x3c03687c10c46)) (q (w 0x5b410580db001a 0x2c0548003008a 0x16fc0e8822e8067 0x20d4417811709ce) (w 0x3c001845b1076 0x1c6c26340478022 0x10c421684930962 0x21dc7af8c9f16aa))) (q (q (w 0x302438089650dde 0x101c12a80470fa2 0x1f0400880310006 0x3cbc2498d8a808f) (w 0xae43f3873d0e96 0x188c52d824b0b7e 0xfa43564055864e 0xe6425881b7054e)) (q (w 0x22ac1418acd1c2e 0xc9c02a8c9f16aa 0x22847e7889509ce 0x94023883710f2) (w 0x188c008800f0006 0xe6c71340478f82 0x1df467e84ed09d6 0x79419388ab159a))))))))) (q (q (q (q (q (q (q (q (w 0x2204439888904aa 0x11c41888830232 0x34008806d0066 0x2c2a5862f01b6) (w 0x5b41058003008a 0x1e1403140338152 0x74418340478ed6 0x1bcc72f80d501e2)) (q (w 0x116c4148069008e 0x32da023c00f0006 0x240438088dd20fa 0x274c64282e5031e) (w 0xc02387bb0c46 0x28c3e080db0f96 0x2c022816d0066 0x157c4e94047801e))) (q (q (w 0x222412a8623064e 0x11c41888431102 0x1f2c06d80a30f82 0x152c022816d0066) (w 0xc012845b0016 0x19e40548677001e 0x19e40d740038152 0xe054845b0006)) (q (w 0x5b400180050f69 0x103a002c47b08b6 0x31c2005c2390126 0x31c2bb400f807e) (w 0xc3df4033919e 0x5b4019868a807f 0x7341da4045800a 0xc012882700a6)))) (q (q (q (w 0xa7405f4047800a 0xad417282f910ea 0x19bc4498547018e 0x235406a815480a7) (w 0x14c2578e2d12a6 0x18844198893064e 0x11ec001858310ba 0xf14022866f003a)) (q (w 0x2cc0b68005018e 0x760b683c5008a 0x7421380b310b9 0x5b41e280450006) (w 0x26040aa401d9822 0x2944974053818e 0xc530805308fa 0x5b400280c7078a))) (q (q (w 0x34432784a880ab 0x1540f08245173e 0x1140b68005018e 0x1f2c608801d0a92) (w 0x156c820401d8f8a 0x31c542800d0896 0x25ca022ca1500a6 0x11414f87e90296)) (q (w 0x5b450a883900a6 0x41241714045800a 0x3f0465b818f150a 0x9540b188dd008a) (w 0x223c31084271072 0x116c5fb86190f16 0x140638003003a 0x2854029404582da))))) (q (q (q (q (w 0x100c7c48cf680a7 0xa7c0bb898f150a 0x17c22687d90e96 0xc41e882909ce) (w 0x14c420405588b6 0x2114337884f00aa 0x14063801d08b6 0x156310804502da)) (q (w 0x8e471689e50b71 0x35446e84af01ee 0x58c0c784ab0896 0x20cc5428027125e) (w 0xc17481fb10ba 0x9e12a8621018e 0x154002862f00a6 0x14e022801d02da))) (q (q (w 0x17e0018c1d1055 0x3e7c02f87db1a05 0x18e001845b1056 0x11342298c8b1055) (w 0x12bc4b289530952 0x3bac55087010e0e 0xc22d89f303a2 0x3cc497406784aa)) (q (w 0x19bc033829f001a 0x1540138a1500a6 0x7406380450c5e 0x1f2c608800502da) (w 0x2c4530401d8f8a 0x2dbc497402788c2 0x1160638a6108a6 0x11343a089650162)))) (q (q (q (w 0x20ac41d882f09ce 0x113442940538006 0x235439d8953008a 0x1dc41bd80d513e6) (w 0xc22d800d125e 0xb9450f4045818e 0x88c06a827f064e 0x1c6e58b190fa2)) (q (w 0x9c3378053008a 0x31c23d8003071e 0x1400e816d0066 0x140b680c70aee) (w 0x13845c7882c804f 0xce6a884dd0f66 0x38b444c81d90e81 0xcc7ef861d1ffa))) (q (q (w 0xefc6e181dd1c1e 0x95c29f907901de 0x78401387c108f6 0x233c0b68051000a) (w 0x116c3418003003a 0x1160138d7e8067 0xc2a182090135 0xc0454f84d080a7)) (q (w 0x17cc2f78a1b0762 0x67458d834b0512 0x369c1638f6920f2 0x78402985770186) (w 0x9c0b68033008a 0x9e00e80050006 0x2a82019cc450f7d 0x151459c81d109c2)))))) (q (q (q (q (q (w 0x2ae423b84af01ee 0x11843518ba7203e 0x2d34063845b0cde 0x327c43040458006) (w 0x14e001882b10a6 0x9ac3a580b710e9 0x22f402980610dc2 0x19bc03381fd0e7e)) (q (w 0x233c23d8255008a 0x1422d816d018e 0x1160018027003a 0xc132405390ce) (w 0x12cc24a8bee80ab 0x16b44a98e2d1806 0x30244e486970e0e 0x1bbc64f8163064e))) (q (q (w 0x19bc31388711066 0x11ec12a8055084e 0x1143e080530c5e 0x2db44c04045804e) (w 0x2e9a029c461174e 0x7f403187db0426 0x217c02f868f0e7e 0x954001845b1056)) (q (w 0x11ec0b680c70266 0x11400e8005004e 0x6f40dd8bd680ab 0x1b5c46e8015196e) (w 0x20e43168fc102c6 0x4cc02a84270d1e 0x11ec12a816d018e 0x9c00e8005004a)))) (q (q (q (w 0x5624880450a96 0x11a029c0c700a5 0x11400a83830cde 0x11e002801d004e) (w 0x2164377866f10c1 0x5f202ac0031056 0x1dd44c380e1193e 0x18437087290e96)) (q (w 0x19bc03381fd117a 0x14c0998055084e 0x11ec12a8047018e 0x9c002845b002a) (w 0x5600e80450006 0x303a023c0031fbd 0x1ac40ee81e50a6e 0x2c4c15183230b42))) (q (q (w 0x1c244c789f11dd6 0x38b43dd874b0e8a 0x940238e0f188a 0x1f04022854b003a) (w 0x9c23d8255002a 0x2084041881a808f 0x19bc41386ef193e 0xc01288131c52)) (q (w 0x954022801d000a 0x16023802708f6 0x15612a89c902c5 0xdcc24a834111ad) (w 0x2ca456f83b90816 0x17e2138543164e 0x19bc3e886ef0f91 0x152c3dd805500be))))) (q (q (q (q (w 0x11c002803f0c5e 0x11400a87c108f6 0x1f143e5801d004e 0x30245038194800b) (w 0x40cc16d401584aa 0x1c04172818f0de6 0x95477582831156 0x374002401d83ca)) (q (w 0x19e41e8402797ea 0x30c817403f800a 0x5c40a78b53001a 0x11e0e48342808b) (w 0x411416e8a7d05f9 0x2e4c14e85f31096 0x343398a61038a 0xe3c001845b0756))) (q (q (w 0x1e4a02ac0c7125a 0x15445889ff20ba 0x237c48980c7125a 0x5b484788671e0a) (w 0x9c002800308b6 0x9e0028679007e 0xfe00286790409 0x232202ac1751261)) (q (w 0x75c25c85450ce6 0x17e23080c70d46 0x12033c1711545 0x5b443380c7205e) (w 0x46c3d74069807e 0x357c4e340718c36 0x1ea45bb8061060a 0x1c0446e86f300e2)))) (q (q (q (w 0x42a40348b371dd6 0x244c063805f04aa 0x219c8478f0511be 0xc002845b111e) (w 0x19e40b6803f004e 0x8ac1df4027800a 0x144968a99017a 0x13201fc02703c2)) (q (w 0x150c0d686730212 0x1032026c027000a 0x10ac03086e10e52 0x954001882b0f3a) (w 0xc94675850c80bf 0x20e43f48105018e 0x221430c80eb0d16 0x141e88045004e))) (q (q (w 0x187421585a8808b 0x3f7c4168ff9130a 0x19cc2bb80c70f82 0x221401f804500a2) (w 0x9c002800302da 0x1fa201fc7cb07a2 0x11602a81fd026a 0x11473782f3013d)) (q (w 0x27244b2878713e2 0x1c0c38288dd0de6 0x5b44528c090e02 0x1a2c0018bf704aa) (w 0x11633986191072 0x20d41de90a900bd 0x14c063882f035a 0x5b4001882b105a))))))) (q (q (q (q (q (q (w 0x114026816c80a3 0x9c01f83d108f6 0x19cc4c2404d800a 0x187444c801500bf) (w 0x42a43e08fdf1ffa 0x1440b6800300aa 0xfc1e8847b008a 0x560268005004e)) (q (w 0x1bcc0c78a830609 0x37c0308701138e 0x1eac43b83251a52 0x10ac28440558fca) (w 0x7419287950fbe 0x954012806300aa 0x1402980c7205e 0x17a00ec0270a96))) (q (q (w 0x187421588991956 0x743e08fdf1ff2 0x114028804d002a 0x14001816d08f6) (w 0x1f2c1e8803f004e 0x7659787f6802b 0x1600286790029 0x19e422440158026)) (q (w 0x19dc002c005002a 0x236a012c3d1002b 0x11b45fa4015802a 0xfe0638ba6804f) (w 0x540b680f710ce 0x3540974045804a 0xfc80f8a6114ea 0x219c59b80c708c2)))) (q (q (q (w 0x116c0228f051226 0x940b680150006 0x94004805c808b 0x1463388004809b) (w 0x543b880b10019 0x21d202ac025018e 0x17630d88931f7a 0x1ebc4528ccb10f5)) (q (w 0xc847805100ba 0x734489845b1e0a 0x114433838f00aa 0x17e0b68015004a) (w 0x30bc045842308e1 0x47479785230a56 0x235435b873b12a6 0x22943f4887b19d6))) (q (q (w 0x2cdc02889f300ba 0x219c06388cb00be 0x1148478f051226 0x5b400a800308b6) (w 0x116002867d004a 0x632028c2530a11 0x378c49785b702d2 0x142a181b10af6)) (q (w 0x9400a89d311ce 0x5402988fe80bb 0x14e012816d008a 0x20b47fc842905f1) (w 0x1b047ef89851ffa 0xb3c02a888505ca 0x543388003074e 0x1340128005008a))))) (q (q (q (q (w 0x211a02ac16d00a6 0x1f041de80c70266 0x3e2430e84e7145e 0x210c420884f0f3e) (w 0xc22d883d109a 0x1402280150ce2 0x5b4029804d004a 0x31c099405f80aa)) (q (w 0x1b04665882c80c7 0x3f7c4c28ffd1ff2 0xc9c2e640698006 0xc415885f10c2) (w 0xef427390b480e3 0x20bc41a883b0f3a 0x1ec471b80508107 0x3e4a028c87d1136))) (q (q (w 0x1eba043cf5f2166 0x21c506887b1996 0x1c40418051064e 0x3d9c44040518006) (w 0x20c442a88890f4e 0x17c034806300a2 0x19c4001804d00aa 0x5b40028045002a)) (q (w 0x4032026c053004a 0x3ff44168e13197e 0x3da465680c70492 0x9444281e10aee) (w 0xbec0048cbc80a3 0x1740318add00d2 0x19c4001845b0a86 0x11ec0128005002a)))) (q (q (q (w 0x283441d400980a2 0x3fcc02d40159072 0x963f5887d12c2 0x283443d8ceb0701) (w 0x4e40388015004a 0x27cc028847b0012 0x19c4029804d03a2 0x114001845b02da)) (q (w 0x4c002867d000a 0xbfc001c0050cee 0x151c33782c4800b 0xa004c003119e) (w 0x91c40c40158a72 0x15bc00a810d001a 0x32004c0030012 0x24fc160822702d6))) (q (q (w 0xb142a38b0d152e 0x233c004866f0ade 0xa004c00320aa 0xcf400140258516) (w 0x1360fb8002808b 0xa028c2010005 0x1bfc0014053a0aa 0x16e087800280ab)) (q (w 0xa02ec10d0005 0x42c001405f8202 0x1a6083800280c7 0xa038c3110005) (w 0x40c001408381ea 0x22e18a8002810f 0xa047c3190005 0xc740014091868a)))))) (q (q (q (q (q (w 0x25e00281ec8127 0xa04dc9bb0005 0x594001409f83de 0x2a614780028147) (w 0xa058c30f0005 0x69400140b39356 0x2e63e38002816f 0xa05fc6c70005)) (q (w 0x251c00140d19266 0x36e5e4800281a7 0xa06fcbd90005 0x7c400140e183d2) (w 0x3ae64c800281d3 0xa077ca950005 0x2aac00140f19a92 0x3d656a800281e7))) (q (q (w 0xa07bc4cf0005 0x286400140f99826 0x3fe6d6800281f7 0xa080cc170005) (w 0x2b9c00141039982 0x41e5868002820b 0xa084cb230005 0x2cf4001410b9656)) (q (w 0x43e59f8002821b 0xa08ac8e90005 0x93c001411796ce 0x4765d580028237) (w 0xa091c3130005 0x31540014127975e 0x4b652280028257 0xa097c8b50005)))) (q (q (q (w 0x32c4001413592c6 0x4e612d8002826f 0xa09dc2670005 0x3424001413d9b5e) (w 0x52e61f80028287 0xa0a7c9af0005 0xafc0014155962e 0x58e0b7800282b7)) (q (w 0xa04ac0950005 0xa8400141659ec6 0x5a6741800282cf 0xa0b6ca970005) (w 0x1b8c001416f85ea 0x5ce2c5800282e3 0xa0bec58d0005 0x9cc00141858ef6))) (q (q (w 0x65618580028323 0xa0cecbbf0005 0x309c00141a394c6 0x60028000834b) (w 0xa0d3ce710005 0x56400141a9948e 0x6b61a4800282b3 0xa0d8c4110005)) (q (w 0xc5c00141b587e6 0x860108002837b 0xa0e2c3750005 0xfc400141c79512) (w 0x72e13c80028393 0xa0e6cac10005 0x123c00141d185da 0x756614800283a7))))) (q (q (q (q (w 0xa0ebc90d0005 0x66400141d986fe 0x76e1f780028333 0xa0c1c1830005) (w 0x15a400141e3858a 0x79e481800283cb 0xa0f4c3a30005 0x1f4c00141ed946a)) (q (w 0x7c61ab800283df 0xa0fac60b0005 0xe9400141f7852a 0x7f6661800283f7) (w 0xa0ffc33f0005 0xea400142019b3e 0x816002821a8407 0xa002c00514e5))) (q (q (w 0x1d4001420986ca 0x1ce039800280eb 0xa066c0cd0005 0x270c001416182c2) (w 0x5ae0b58002841b 0xa0dcc1b90005 0x67c001407b80f6 0x84e4d38002833f)) (q (w 0xa10ac4730005 0x7e40014217847e 0x86e159800283f3 0xa03ec07d0005) (w 0x1284001421d868e 0x87e784818c8007 0x320cdc2610335 0x88e2308219154e)))) (q (q (q (w 0x441b380cf00a9 0x242a2880d1032 0x1e0430440cf903e 0x2bf423082230c2e) (w 0x30c45d3422394fe 0x190c57d422b958a 0x88c115805b00aa 0x151410c836715fa)) (q (w 0x23b4067881f0012 0x17404940cf9032 0x219a10cc20d001a 0x1514447809b06ce) (w 0x6f2111c009019e 0x2fd2115c2f71096 0x80c4ac818d016a 0x242a2809f02d6))) (q (q (w 0x8be06782230456 0x46008820b0431 0x1745fa8b190019 0x33c1178093035a) (w 0xc7c72088928433 0x1ea20fcc08f03f2 0x52407e82e5029a 0x7e402d820d02de)) (q (w 0x3aec42287fb0fc6 0x84080862110ba 0x1f2c12f80090432 0x8bc008822b02fa) (w 0x4643580cf0446 0x3411381490481 0x41c59481ad069e 0x4404d80ef12b2)))))))) (q (q (q (q (q (q (w 0x88c115822f02fa 0x33c12f80090a8a 0x26067825f213e 0x582008c80d0cee) (w 0x5cc0b681c50a8e 0x52416c40cf80a6 0xd3c07f800d03e2 0x98c080808b025a)) (q (w 0x33c02d805d208a 0x97c029826902fa 0x26c08a8a5e819f 0x151444786770ce2) (w 0x440048677019e 0x26604c800881df 0x3404c86710295 0x1514077805b00ba))) (q (q (w 0x240088677019e 0x24d470180ec8013 0x29416e810d056e 0x1a0c13d800d1cd2) (w 0x1ec2038fab025a 0x26c0b68199020e 0x24029888f02b2 0x289a008cd8704be)) (q (w 0x38c006816303fe 0x41420387831632 0x223c0ac809b03da 0x361c00480110a8a) (w 0x19bc33b81e28023 0x28c0d980928133 0x8ac0978e230202 0x38fc1ad40cf8416)))) (q (q (q (w 0x2dc09182490ece 0x82c05a800d0406 0x97c422866f1126 0x1ea412e8036816f) (w 0x139c05b818d025e 0x3aec43a8893108a 0x8ac12f8bf50c42 0x1f2c33785470132)) (q (w 0x11b40678924816f 0x19dc05b40cf84be 0x442a38099019e 0x2de43580091b0e) (w 0x33e04f816b0405 0x29544b285e9098d 0x36422683530e82 0x224c42283bd09ce))) (q (q (w 0x188442e8ebb10ea 0x2412f87cb0cde 0x442a38099016e 0x21ac00886771b0e) (w 0x2a341ad4027804e 0x1c2465088410133 0x27cc226874b0e86 0x1f443d980d5063e)) (q (w 0x19bc0b9810700f6 0x26c0ac825f00a6 0x1a7205bc6770f96 0x35418f89f320fe) (w 0x33c0b6810700f6 0x7b405c80e308a6 0x2405b85451382 0x1f2c0ac84070136))))) (q (q (q (q (w 0x361c00880270cee 0x32843818098816f 0x1f443d980d5063e 0x19bc0b9810700f6) (w 0x19dc3e5809b00a6 0x5b40e58b7280a7 0x114c04f800d042e 0x6343e880e31632)) (q (w 0x3cc4e081ed0172 0x210c02985451102 0x97c00480b710e6 0x564203809b0456) (w 0x4401386770f96 0x361c12f909f1b0e 0x2403a88668013 0x2403a88188023))) (q (q (w 0x14e5168212804f 0x53c10640998146 0x6d404c82010042 0x15145fa81ec8043) (w 0x9c0108075002a 0x2fd200ac0090022 0x89c822402180ea 0xbc40108107031a)) (q (w 0x1a40438225019e 0x44013822b002a 0x3dc10f40098012 0xa04004401183fa) (w 0x1f140f28fee8013 0x862338a08802b 0x210441e80571085 0x9e423884f0f3e)))) (q (q (q (w 0xce403886810029 0x176c34f401580be 0x42407d83c280af 0x321c4ce409983c2) (w 0x543e887b30666 0x170c234866d00be 0x1614269836b06da 0x7542b182af0576)) (q (w 0x2c400681d30786 0x4a404c80d503be 0x7ec05782e50146 0x150c04d80d30212) (w 0x784442825711b6 0x8ca00ac0091bae 0x77c00681d300ae 0x34c0fd80a30132))) (q (q (w 0x78400a88db0136 0x207200ac0091bae 0x2084413881701b2 0xdc3cb40579046) (w 0x28143fc87fd0fee 0x87a01bc7ff1006 0x9847b44099825e 0x264c0008d8e816f)) (q (w 0xe143e081f30003 0x134433d866f06fa 0x2e60048ec5002a 0x1c1c200895305a5) (w 0x370c3be835b201e 0x2dc01b873f004e 0x17e432184a9015e 0x19e433787cb08ca)))))) (q (w 0x2400a81790cf6 0x363c0758056819f 0x1f0429a831f0c56 0x2e401080cf0cf2) (w 0x82402a831f069e 0x33433d866f0406 0x27c0c680a31d8a 0x10c009002a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,623987674153071910581485363232),(1,1139531114530275467),(2,1342132619454013450),(4,1884206),(5,6775072593529606585026371066912782),(7,18777536193268218797529601841205346335),(8,11409768494),(9,2031649),(10,16644292654),(11,995415378846400626),(14,7342856270845887760103287439351838),(15,1058472920454586482),(16,4868228969458672160952337631133728),(17,136904701501555),(18,12148170866),(19,5111746643766496111485817281052703),(21,41875428490876227125304793127796867098),(22,14161666199),(25,510065451919045489337372631072),(26,1288112508703596558),(27,41875550224953372672473251762615353374),(28,15101255872),(29,1044962121035604014),(31,8080642278820653777010),(34,12685058205),(35,76472896883739457244946546),(38,15772000427),(39,127008090284239),(40,15771984011),(41,120408805466250),(45,14698111115),(46,14698111123),(47,14698127515),(49,14698143899),(50,1121514516863148146),(51,123709756268701),(52,10671579275),(54,136904701567183),(55,8892389116448727556303),(56,12013887643),(57,136901480063111),(58,14429708334),(60,9150643533479855710323),(61,100616723734642),(62,1135039063265132683),(64,1490977),(65,10671595675),(66,39881180549390833732995647108125417504),(67,10671579283),(68,37783211994006760236449824),(69,12617924778),(71,12617859226),(72,16980091037),(73,11946770586),(74,846769099258085422),(75,1342130966025822218),(76,98967456194606),(77,12282388594),(79,11611234350),(80,61147023404446352143336132103339712560),(81,11476754478),(83,116010826260627),(84,12282388627),(85,942113),(86,126456723038272),(88,12684976283),(89,10671579270),(90,1121514516997644435),(91,92919873806382),(93,1044962121572868231),(95,12617924747),(102,1080993118688264238),(104,1058446528081911922),(105,100616455241842),(107,1841989291971141638),(109,129207382007947),(110,1843415),(111,129205234016395),(112,8486331036854419079215),(114,9187519000632232583282),(115,874050957662197947152369704974),(116,1022413883913068590),(120,9298240006267967193242),(121,136904365744242),(122,134153036259442),(124,100616455241875),(125,12416622746),(127,12416622762),(129,61057469068393686743040046),(130,134155586691186),(131,103366375325810),(132,101167352037490),(133,76171477274725678100848754),(134,134154512949362),(135,136903292002418),(136,76171182131347190535766170),(139,1058449278807416946),(140,9298240005718076661856),(141,103365704048686),(142,1135031363327942770),(143,343044505901186507170323757452610307833870),(144,19647110820264355939172366),(146,15827815375333176762400),(147,124259511984242),(149,14698111110),(150,16980091048),(153,1058472920454709362),(154,10537361542),(155,12684951709),(156,8486326515110568149039),(157,1035946124077326383),(158,1139511322314227851),(159,871582331471045670604538036256),(161,118209849516179),(170,1040449723704598642),(172,12281856078),(173,846763050601955374),(174,3579078221848289452046),(175,127004801294382),(177,103366375071858),(178,9298023803246062305434),(179,1053940179675463727),(180,120960977551517),(181,136901479989383),(182,100616723710066),(184,129204562944139),(187,100615985537169),(188,127004935774254),(190,986388935117963421),(193,87421308985390),(194,120960977551519),(200,7932928714642528886919),(201,990912328974418034),(202,9335106444225487724591),(205,92918464438318),(206,1139511322314268811),(207,8670798477591716356242),(209,9187293785461324038258),(210,103366375194738),(211,824252201572737163),(212,120960977658003),(215,15033958433),(216,136901479964807),(220,756691059396722734),(222,136901547188390),(223,12684992558),(224,130868618266211813188427790),(227,100615649935474),(228,846777345394131058),(229,1135030261802688605),(230,120409141166239),(231,66196621651694781310591023),(232,9335106464018643181615),(233,109413688991858),(235,124259243548786),(236,8486331036853211119663),(237,1139539913844285554),(240,127005875298350),(243,136904835522726),(244,100615985356846),(245,96722330575259264895811616),(246,1017933376915955826),(247,14362992823),(250,118209782210699),(251,136354609651826),(254,12148097178),(256,120408470012063),(257,94018043166766),(258,2515298594621383736943424573800476),(259,11806997106822568337440),(261,136903090692231),(262,100617327558790),(266,139102919409821),(269,9298240006268302483570),(270,103366442541170),(271,98967590617134),(276,8523413695980551921847),(283,9150666051479267827827),(303,1581239),(304,97318121644078),(315,1080969475833339951),(322,97318390079534),(332,41210936224587150240700897138117329011),(333,57127316186261854995341326),(338,4612122915974116999197),(344,103916131229862),(346,616564265231618840321659682931),(356,127005405274158),(358,8523368657782637125678),(359,8523220008206661992494),(362,1044962121572474926),(371,896344759624742151614636867626),(372,8486470661088258187311),(373,136352328237113),(375,8671010164365583343730),(397,510086307623468329112218894367),(406,74962256293718160435232903),(413,127005002620974),(424,968374537145335943),(431,136354878062608),(432,34155069282441135797829663),(433,7464223873909382567510261274902572),(436,216059672625224),(443,8634098644228005576842),(444,15053002578592818323462),(463,15436882134),(464,106390084321065885076414496),(470,1040449723704696946),(471,6494010606653822566534),(481,101716906524718),(496,581901642269121693334019063922),(509,542281209981927381692559122446),(513,1080969473349263407),(516,7464513553994379998260925821222956),(549,8043748798918967836787),(550,12987016787981905813536),(556,118211795902578),(557,193),(558,120410819158130),(560,120410953375858),(563,120410684416114),(566,1761313),(572,1884275),(588,96767426256942),(590,623989487689375270816709279792),(606,1974454),(616,1121523314097201198),(667,1062978720179241074),(673,129208120270962),(675,15436898419),(676,15705333875),(716,9298240006267967348906),(744,14508844018487257410486286),(774,136905641074802),(775,136905640812658),(837,16644751475),(839,36574175444396339576037408),(840,222652312666118),(864,136354475982944),(865,3547423),(871,532377691032703401500782886926),(873,12987485171139580911648),(876,164380478373928),(880,1072111387911702669827462397966),(883,3481903),(885,34155991687194967395319822),(890,15975173127648921772049),(912,117660630016064),(915,34155733468823776454246414),(917,96718677764131256539545629),(927,1080987069696835665),(943,32342381650910976496230442),(958,34156139261156903793066016),(963,3416445),(965,136352327688256),(968,3383659),(976,986406529451376754),(1030,16644882614),(1036,15436791990),(1055,1017933926604423282),(1070,126457662562382),(1075,16644882646),(1076,128657223237738),(1090,1499200),(1095,16644882547),(1099,623994324019996184319509495980),(1105,279803768576604364068803043350),(1109,19647258394225192691089440),(1116,3383583),(1127,2031846),(1132,100616052662407),(1133,2031731),(1134,3383599),(1139,8523224525001234464906),(1152,11806425149669892284448),(1156,1121511768352768114),(1163,136355549724784),(1167,16644751542),(1168,1040440377856114857),(1175,118209782210714),(1181,13423141001),(1189,19647258394216945615552526),(1193,3514721),(1202,3383643),(1210,1121511768218574962),(1213,34154552733070276633559054),(1221,117660630564928),(1222,117659959279646),(1225,138552827887740),(1234,1589806406616612896),(1238,8265069173412978876431),(1246,39881586512057762335782982190780121114),(1251,19647258394225192422604814),(1252,3383631),(1253,279803768576604378913216659487),(1256,1058472920119394418),(1267,19647110820264355939139598),(1269,14508844000472858901004302),(1272,3481969),(1273,1135030266030686301),(1277,127007553347719),(1280,19647110820272602746191886),(1284,8634062630277010899082),(1285,9298140911124588765262),(1288,1121496924475957398),(1297,8855364983772758269967),(1302,100615985488010),(1308,111611907031174),(1324,7416487435123968778406),(1335,1842040971433844776),(1340,1581171),(1341,127008023118031),(1342,1080969475833340048),(1344,8043748803868984664179),(1356,123705729695889),(1357,9039899997201130422428),(1366,1058466322915647686),(1371,120410617782426),(1375,11806479192865420607517),(1378,70730241089747271422132338),(1381,7464550728467797728579036809797680),(1384,29319698112917294823981070),(1390,9298276030114432434290),(1391,1058470170803470504),(1392,114363102093451),(1393,29319845736440270149648410),(1400,71032952232058840738758770),(1412,118761685926023),(1417,111225344855148633803726895),(1421,136901614297260),(1422,8855365002463449587776),(1424,9150638968849547518027),(1455,1032495794575179479632694444058),(1473,36271648864107700828045352),(1474,11409866798),(1477,34155991687204313848217632),(1478,968374537144442910),(1480,127008760848519),(1482,827042477460455760500823244872),(1484,9298086840439994327101),(1485,1049459124130234482),(1494,8892389113697330872488),(1513,1040450275608019079),(1514,29319845686869884500394006),(1515,34155991687204313848209440),(1517,828762947421692051),(1530,15436791923),(1531,136353267212366),(1534,136903762043084),(1536,1040450275608289415),(1544,1753203),(1552,458071970269077539887304269856),(1559,12987070831177367224352),(1568,1121530463204868153),(1570,279803768576604373966018437152),(1574,279798327561762288056119066655),(1577,13577312604387119996975),(1580,121510599155912),(1590,2535581007247682051848164851703840),(1595,1044962121035997319),(1596,981904029939548275),(1598,1040449725315375251),(1601,16644489331),(1616,1032495794575179479080858001434),(1622,1117015863561740384),(1640,981904030141407378),(1654,10551947455322220896270),(1658,129206173646957),(1661,972895730300936330),(1687,1135039063399309484),(1692,8265006121920630620221),(1714,129207784546474),(1721,1753143),(1722,1753270),(1731,1884342),(1733,12987070831177165439005),(1740,8855365002462174257199),(1742,7600923336362504347663),(1763,12322906976431257542670),(1771,2031798),(1782,131957033476281),(1801,136354475982937),(1803,309520072249192106574746091552),(1811,36271648864107700828045351),(1812,8855364996965891448886),(1814,12987016787981637378080),(1828,111225787599529898595065903),(1847,136349106462736),(1872,968375087236694151),(1885,128658296430698),(1888,117659959279639),(1890,1491059),(1894,136354475171936),(1902,279803768724178316658479456278),(1909,11806425149670160719904),(1911,1621361843598065703),(1913,23878056036510077672480790),(1934,111234162421339913628229664),(1972,11812519982),(1981,10551893420373096783894),(1985,1040455772226789511),(1986,23878683284360327426474001),(1991,34155991763780352463994912),(1995,8855419025868774957083),(1996,279803768724178326555694850080),(2006,792357796324418850233786949664),(2038,9298023790046486437952),(2042,136355548913776),(2044,136353804320784),(2046,136354073329754),(2049,113252852031503),(2057,1085496716705276043),(2059,131956831314032),(2069,8523368657783106977930),(2071,123705729720470),(2082,11812552750),(2087,13577312604388730609711),(2104,85770296107069),(2111,69291121041790809157195973726378098714),(2127,123158188507169),(2132,1013428125940572305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2541667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18ac02ac31b1039 0x263433c873f00af 0x15c01b40b98f82 0xe2c05c40578e7e) (w 0x134401083890336 0x2400a809f031a 0x18ac09f40118022 0x3b040a288b90e82)) (q (w 0x1f0402e803713e6 0xe1405b820302b6 0x19ec33c866f0076 0x15fc0bc80b101aa) (w 0x542688ec5019a 0x98452c40218012 0x12a43e0838d00ae 0x3d402e89090c86))) (q (q (w 0x19bc101809d014a 0x2c4066867b0cf2 0x5e400a84d100e2 0xee76280210012) (w 0x1f0431580551319 0xec0cd838b0e7e 0x27c0c684d10042 0x4400480150cf2)) (q (w 0x3b045ea87c48043 0x2b840e58037083a 0x6fc08d800d00b6 0xcec04c821f00da) (w 0x5433d86790cde 0x3540048ec5019a 0x269201dc0210022 0xac013852b0666)))) (q (q (q (w 0x16c0e58037137a 0x89c39f811b001a 0x543378249050a 0x1ecc10f904501aa) (w 0x5433d8679026a 0x840088009019a 0x8419d8ec50076 0x1f02008c0810012)) (q (w 0x19423380018002 0x43c33d866f001a 0x5400881fd0146 0x1dc53e40219d8a) (w 0x3da44fd802d0052 0x1efa013c15f0712 0x159c4f987c51f1e 0x3343e582d5158a))) (q (q (w 0x38a42d1877c8053 0x264c4c58823103a 0xa43e0862b10d2 0xa604a831f019a) (w 0x9c014824901d1 0x7f40dc80a30042 0x62433d86790cde 0x4408780f30012)) (q (w 0x7aa010cec5002a 0x12bc381849d15c6 0x155c20d865120fe 0x2e14124831f0ab6) (w 0x126405f81cb01fe 0x4d4101812b0092 0x19ec33c866f0346 0x183c01280f30012))))) (q (q (q (q (w 0x43c05280d508a6 0x51400e82e68053 0x1dd43b586c30f22 0x1014057841d0b9e) (w 0x19241b88bd300b2 0x116400b85670afa 0x5433787cb05aa 0xb24124800707c6)) (q (w 0x29f416640178012 0x416a80170c92 0x11402f808b03ba 0x19bc0c585c1004a) (w 0x9c06a80f30a7e 0x43c06680210052 0x2400a867b0022 0x40c3be40019d8a))) (q (q (w 0xccc411881d1c52 0x1f044c9898b0c56 0x5c12482c8802f 0x1ecc089846109aa) (w 0xa400380270002 0x19ec33c8021014a 0x543378011021e 0x427c0048ec5019a)) (q (w 0x19dc00a86790cf6 0xbc41e14001802a 0x40f08015037a 0x1d460840018012) (w 0x1d46ba40118002 0x60c00640158002 0x4416780d303d2 0x24000801503c2)))) (q (q (q (w 0x84436c80048003 0x23744e4800a800b 0x24045eb87010ace 0x1442ce400984aa) (w 0x141b1400b87b2 0x65c0c08096800b 0xf434886d50dbe 0x954626897b0242)) (q (w 0x561dc8cf48023 0x5e38088b919d9 0x3422684e101b5 0x118c2138c0101ce) (w 0xe4c1bc401d87f6 0x8543d984c301ae 0x272c568801b0772 0x7425788a30e4e))) (q (q (w 0x421383fb08ae 0x6e3e0866f0a96 0x32460082990175 0x76054820d0356) (w 0x221c000806b0035 0x18643118ff517ee 0x40aa00dcec50cde 0x50c04884af01be)) (q (w 0x57417287e9040a 0x18643c5887b0012 0x194c12f806b084e 0x3b3400087bf0cde) (w 0x3fd400d8ec50cde 0x6e337868b0cde 0x2c047822d1a5d 0x2e06d805b00a2)))))) (q (q (q (q (q (w 0x860d581e70175 0x84006805d039d 0x1a0c0058c110002 0x2e762825f0036) (w 0x2bc0a18c790d9d 0x139c0738edd0c9a 0x97c42788410742 0x492012c42700d6)) (q (w 0x8e40d386e913e6 0x340c781a1033e 0x241728143037a 0x1ac213802504aa) (w 0x97c34180210002 0x156c05280f0804b 0x63425584a9009a 0x50c05a8a110c9a))) (q (q (w 0x3410680c101f2 0x37c5cc40218042 0x5432e4027863e 0x178c4b28787098e) (w 0x3bac70b87010e06 0x36644298a0b004e 0x40128861107a 0x97c341802100a2)) (q (w 0xbdc0d081bc802b 0x210c00b872a804b 0x5444489ad10e6 0x69c3d9800b0002) (w 0x1a0c0108051004a 0x56762801b04be 0x288c4248f97023d 0x1440d389f3002a)))) (q (q (q (w 0x2c2c380010042 0x97c00d8683004a 0xd42005cc111d8a 0x3b1200ac00d0356) (w 0x1ac5fb4017910a 0x50c0c782e512f6 0x6e06080f90f96 0x5633c801d0029)) (q (w 0xcbc19881b70009 0x252c77985d113ce 0x1ac12a81c10eea 0x23400c8010800b) (w 0x95403581211402 0x271c0d390708023 0xb94170818f0342 0x229400280af0022))) (q (q (w 0x161c16182550c32 0x1ac02880310a96 0x6c00a8bf71fea 0x19e43398001002e) (w 0x19e43458ec50016 0x2c22002c7b50016 0x35945fe83dd09aa 0x5ac56f804d01e2)) (q (w 0x1f400681b100e6 0x1409d85470cde 0x144478ec50002 0x40aa002c00517ea) (w 0x210425781d10006 0x1ca43a58dc71c5a 0x158a001c25f108e 0xe2c6008ea11bda))))) (q (q (q (q (w 0x65409e800d0356 0xc361814701aa 0xc012878a8007 0x210c58e8721015a) (w 0xe12f883d1b3a 0x16940e1839d1705 0x14ac62985cf08ea 0x1d2c3ba80090a5a)) (q (w 0x226444381c1084e 0x152c12a806b0c32 0x19bc447800b8f7e 0x140008ec50006) (w 0x28e40be40038f96 0x3fb442081a902d2 0x39c22683a109c2 0x168c00784af1802))) (q (q (w 0x213c4238843163a 0x1244035854b04be 0x254c36982b4801f 0x1bac37480af0ace) (w 0x6f40c7823913d6 0x1ac213800905ca 0x2844bd400984aa 0x222008c255138e)) (q (w 0x18043ac82e514de 0x389c77781bb037a 0x10942108011031e 0x7043ba8c53209e) (w 0x2408c88811112 0x152c317800f04aa 0x26608806b004a 0x389c30084f10cad)))) (q (q (q (w 0x314c78e8011085a 0x1d2c3ba878f1596 0x243df400f8382 0xc00280011d8a) (w 0x21fc2d1800e8013 0x1ac75d86211126 0x24056885d04aa 0x4762825f0c5e)) (q (w 0x1e2a001c003000a 0xc447825f0016 0x1f2c00280011d8a 0x1b0c01a86e08007) (w 0x180453786588013 0x3bbc0dd8e270eb2 0x4482784250842 0xa005c5a31c92))) (q (q (w 0x2c452400f8cf2 0x1dd43c788990ce6 0x95403580090c32 0x3b142a580170f7e) (w 0x3c00180050002 0x1ed43e5800f111e 0x24a001c8db0cee 0x1650484df0096)) (q (w 0xa004c07d0019 0xa005c4790046 0x3e762800b00f2 0xc0078549046d) (w 0x3e005888f0016 0x221c43d8c2f1149 0x31f407d82fc8023 0x83400689210286))))))) (q (q (q (q (q (q (w 0x1d2c37a8e6f2026 0x13c03784af0022 0x1864345878b070a 0x19f4338825f0002) (w 0x2a042ec8aac802b 0x541c48c7703de 0x39bc2228a7a802b 0x19c4008874b0dea)) (q (w 0x13c257825f0f16 0x8a433e86190d16 0x400a85490d16 0xc007800b1d8a) (w 0x2ac3da800b111e 0x2e1c5844a8007 0x81a007cbdb11cd 0x24bc3e0401185ca))) (q (q (w 0x5676280030c46 0x1c84432808510a1 0x447382e50016 0x188c0018a2d001a) (w 0x21fc6108190802f 0x21745fa9017108a 0x27cc310800d002e 0x1a40318083010e)) (q (w 0x43378ec5002a 0x2cc00a40178006 0xc00b8ec50416 0x5e6418015835e) (w 0x54001892f0d15 0x2c4474019802e 0x1a2c0618063010e 0x5c0348087001a)))) (q (q (q (w 0x5600a80030032 0xa00bcc830cee 0x19dc3458017125e 0x18c0054017802a) (w 0x223c34580c5010e 0x1a400a8677001a 0x29e40018017010e 0x32a001cc1101ba)) (q (w 0x2e2a1813303ae 0x56001866f101a 0x19bc00a801f1019 0x56337891f0006) (w 0x279a005c01f0015 0xcb200bc2552006 0x76c0fb800d1722 0x6600186710a86))) (q (q (w 0x4840ee80d502d9 0x5643da806b189a 0x6e00082550006 0x76410e806b0535) (w 0x95400d82e50f6a 0x1f2c00181590002 0x71a00dd09f0f7a 0x3dec0a380af01aa)) (q (w 0x1ac00181590002 0x7600181590002 0x19c400c86730035 0x5a00ac66f002a) (w 0x14da00bc7cb1d82 0x83c15189f10812 0x17444a586bf03ba 0x152c001806b1ef6))))) (q (q (q (q (w 0x1efc3e5800104aa 0x1ed400087bd002e 0x427c001800b1d82 0x2c48f862f0cee) (w 0x19e448f40178006 0x361c001800b002e 0xaf45d685988017 0x42410e819f0342)) (q (w 0x2744082811d014e 0x5e001809b0a86 0xd3c11d81dd00f5 0x8740c48187031e) (w 0x400180e10212 0x3240b588668037 0x8ec0c780d30392 0xc7c083811703ba))) (q (q (w 0x1c0400d82e506b2 0x7435f88b90dce 0x4001815900d6 0x427c3de87b5002e) (w 0x6a010c0150016 0x22e437387010022 0x4035801d0d7e 0x1ef43da800302b2)) (q (w 0x8433e8015002e 0x11b41cf40118016 0x2c00b80210022 0xd843dc400b802a) (w 0x1efc25e80010f96 0xe43da87bd213e 0x63c08440119aea 0x954480823905ca)))) (q (q (q (w 0x1f2a00ac0030002 0x1c043de80150ce2 0x1ac35f88b90dce 0x440ac8001003a) (w 0x863da909f0006 0x10465083af0f49 0x7740b680d500b6 0x4dc11d817b0f66)) (q (w 0x94c084810b031e 0xd641ad82e50492 0xeb40068163063e 0x1af43e8809b02aa) (w 0x1c0400a87cb0cee 0x7435f86e71172 0xc0ac800100d6 0x2b7400d4023a13e))) (q (q (w 0x1f2c33b80230a8a 0x26c00587bd002a 0x564000806b0042 0x1c0435f86e70006) (w 0x4484f801d1172 0x1ef400a87ca8037 0x1afc37388b90e02 0xc0ac806b003a)) (q (w 0x19dc0008011213e 0x5a402581668047 0x3ff4270807b00be 0x362c61785290f66) (w 0x6c0118e130d82 0x2c00e88b90e82 0x1f4484f809b0002 0x1ed400180110042)))))) (q (q (q (q (q (w 0x6e44280108017 0x22e437387010029 0x400e806b0d7e 0x1ed400ac00302b2) (w 0x6c236867d0f96 0x2a00dc00b0022 0x19f448b401d8cf2 0x2c00e8013002a)) (q (w 0x1ed43de80110036 0x19bc00f80088017 0xc33b854305de 0x7c0ed800c8013) (w 0x246c3401185de 0x3e0c0c640098016 0xf34026800d06e2 0x3c40798127107e))) (q (q (w 0xc2a1821b0222 0x2433780631032 0x15fc57840138016 0x13444b818d06d6) (w 0x86c1f0854301e6 0x19bc00988190a86 0x42004c0030012 0x2c341880d0006)) (q (w 0xcc3e540118012 0x4e70987c5035e 0x1ef400482eb0022 0x31047cc40098002) (w 0xdc42708c590c1a 0x3940c98b9b156e 0x403184610f42 0x1f0a008c46d0006)))) (q (q (q (w 0x443e887c918da 0x19bc3e5846d0002 0x2c3de80090f8a 0x466ba8d870f7e) (w 0x6143e1868f1641 0xda438b8b950772 0x13841f68475073a 0x3e645898e2d1716)) (q (w 0x272412a8491084e 0x27c438389530e02 0x1efc23689010e0a 0x1ef4005854b0f8a) (w 0x4417580090002 0x4c008880d0f96 0x1ef4000801105d6 0x35cc01c8dd70cee))) (q (q (w 0x311448b40098f72 0x68408482e5195a 0x564337819d1c26 0x1fa008c0010006) (w 0xfe40c48277005e 0x44290834f06d6 0x5fc54d81050a8a 0x6140a8845d0262)) (q (w 0x8840258043000a 0x6bc01f800701a2 0x14c10081cd038e 0x1ef4005800100c6) (w 0x1e00180090136 0x243378019119d 0x21c1bb80468023 0x31c0b380d305ba))))) (q (q (q (q (w 0x26c005800103ea 0x1b02009c0030012 0x567098917188a 0x42410e81a10259) (w 0x7b42a2801505ca 0x4008866f0026 0xc00481590f7a 0x34e46504011800e)) (q (w 0x1c0c7cc87e110e6 0x20c172835d13e6 0x71c16e825501aa 0x406380138f96) (w 0xc3e881590136 0x26c0098000802b 0x4400187d102b2 0x2c3de8009000e))) (q (q (w 0x25d466886508027 0x4240c685570c1e 0x1a0c0f68b1b004a 0x5c40b685450442) (w 0x2f40e48a2d00d2 0x540f680130186 0x26c3de800b0022 0x6bc00380030012)) (q (w 0xa945af8872800f 0x2afc19984af0e06 0x74c4f987b319f6 0x71c09c80d50106) (w 0x40638b8d01a6 0xc3e8809b0282 0x5c33b886700a6 0x46001809b02e2)))) (q (q (q (w 0x41456e864719f5 0x21c006837703a6 0x31c0b380d305ba 0xc04d800103ea) (w 0x63c12488aa8027 0xfe4158893b00fe 0x14840bf816506d6 0x11740c281510262)) (q (w 0x7740258043063e 0x14c10081cd000a 0x4001809b00c6 0x2400386710022) (w 0x1b02002c00b0f7a 0x1d7c44c4015854a 0x4342298ffd0c3a 0x6940b281dd057a))) (q (q (w 0x14fc0ac809b02da 0x1a4007401983da 0x1ecc00a801905ca 0x7b42a287d113e6) (w 0x3e00987c10006 0x77418f8f850f25 0x20c03d8177034a 0x1433b8e13001e)) (q (w 0x1ef400580110026 0x1c338800102b2 0x160d780030012 0x12fc1af40078ce6) (w 0x74c4bd8cfb00c2 0x34854818f05ca 0x1f2c17480d305ba 0x56404d8001018e)))))))) (q (q (q (w 0x189c3d1400d8006 0x237411c80610f52 0x3eb40ba87010806 0xb740c782e502a6) (w 0x3451680d3205e 0x56404d8171002e 0xac2006c0030002 0x100c1a788ab031e)) (q (w 0x774110831f00ce 0x18c10081cd1532 0x3e00080030136 0xc7c54c8f851ff1) (w 0x5640b681a503ba 0x34a000c0010006 0x1a40438a2d06ee 0x3c0f686790002))) (q (q (w 0xc003800d0026 0x1400487bd0016 0x1633e80048003 0x55c0a888d90165) (w 0x2c00480050002 0x35d2002c06d0003 0x14001840702b2 0x5646eb40058002)) (w 0x40028003080e 0x420381591b0e 0x45b0006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h59 h61 h71 h76 h95 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2541667 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3979,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1069,(R u98 Z1949 98),Z2971⟩,⟨⟨(R Z403 u71 71),Z4136,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1254,(R u98 Z2151 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z654,Z1455,Z2362,Z3614⟩,⟨(R u18 Z890 18),Z1781,Z2693,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z2014,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),Z2200,Z3352⟩,⟨Z700,Z1501,Z2381,Z3680⟩,⟨Z952,(R u34 Z1815 34),Z2753,Z3906⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4069,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1177 u95 95) u119 119),Z2045,(R u128 Z3108 128)⟩,⟨Z554,Z1337,Z2257,Z3465⟩,⟨Z724,Z1534,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩,⟨(R u18 Z984 18),(R Z1874 u33 33),(R Z2801 u114 114),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨Z310,Z4113,Z310,Z310⟩,Z1211,Z2102,(R u128 Z3215 128)⟩,⟨Z630,(R (R Z1392 u95 95) u123 123),Z2329,Z3525⟩,⟨Z786,(R u128 Z1650 128),(R Z2644 u123 123),Z3808⟩,⟨Z1027,(R Z1903 u97 97),Z2912,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u81 81),Z1962,(R Z2989 u50 50)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,(R u98 Z2158 98),Z3319⟩,⟨Z659,(R (R Z1473 u31 31) u61 61),Z2367,Z3619⟩,⟨(R u82 Z907 82),Z1791,Z2710,Z3875⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4050,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1115 82),Z2020,(R u63 (R u59 Z3036 59) 63)⟩,⟨(R (R Z483 u2 2) u12 12),(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨Z706,Z1507,(R (R Z2458 u47 47) u64 64),Z3688⟩,⟨Z962,(R u98 Z1829 98),Z2761,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2055,(R u128 Z3114 128)⟩,⟨Z558,(R u59 Z1351 59),(R Z2298 u47 47),Z3491⟩,⟨(R (R Z749 u31 31) u47 47),Z1540,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨(R u82 Z998 82),Z1881,(R (R Z2880 u55 55) u64 64),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z318,Z4119,Z318,Z318⟩,Z1215,(R Z2112 u97 97),(R u128 Z3219 128)⟩,⟨Z634,Z1399,Z2333,Z3542⟩,⟨Z793,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3823⟩,⟨Z1043,(R u34 Z1917 34),(R u59 Z2926 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),(R (R Z1984 u47 47) u55 55),Z2997⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,Z2170,Z3325⟩,⟨Z665,Z1490,Z2371,Z3635⟩,⟨Z924,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,Z1129,Z2028,(R u59 Z3073 59)⟩,⟨Z524,(R u82 Z1319 82),Z2224,Z3445⟩,⟨Z713,Z1515,(R u128 Z2473 128),Z3716⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),(R Z2776 u50 50),Z3917⟩⟩,⟨⟨⟨Z275,Z4103,Z275,Z275⟩,Z1189,Z2063,(R Z3121 u123 123)⟩,⟨(R Z562 u76 76),Z1369,Z2307,Z3498⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1606,(R u59 Z2603 59),Z3773⟩,⟨(R u82 Z1008 82),Z1888,Z2897,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨Z378,Z4123,Z378,Z378⟩,Z1222,(R u34 Z2119 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z645,Z1424,Z2341,Z3568⟩,⟨Z807,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2665,Z3830⟩,⟨Z1052,(R u98 Z1932 98),Z2948,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1093 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1286 u81 81),(R u59 Z2186 59),Z3337⟩,⟨Z671,(R (R Z1497 u95 95) u125 125),Z2377,Z3651⟩,⟨Z948,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R u59 Z3080 59)⟩,⟨Z531,(R u82 Z1328 82),Z2250,Z3458⟩,⟨Z720,Z1528,(R u128 Z2480 128),Z3738⟩,⟨(R u18 Z973 18),Z1852,Z2787,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,Z1197,Z2093,(R (R Z3199 u61 61) u64 64)⟩,⟨Z620,(R Z1388 u95 95),(R Z2324 u111 111),Z3517⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2630,Z3800⟩,⟨(R u82 Z1012 82),Z1898,(R u128 Z2902 128),Z3946⟩⟩,⟨⟨⟨Z399,Z4129,Z399,Z399⟩,Z1232,(R u34 Z2132 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z650,(R Z1441 u76 76),Z2356,Z3595⟩,⟨Z818,(R Z1770 u33 33),Z2679,Z3849⟩,⟨Z1059,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1070 u81 81),(R u98 Z1950 98),Z2972⟩,⟨⟨(R Z404 u71 71),Z4137,(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1259 u17 17),(R u98 Z2152 98),(R u128 Z3316 128)⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),Z2363,Z3615⟩,⟨(R u18 Z891 18),Z1782,(R Z2696 u114 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z2016,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),Z2205,Z3372⟩,⟨Z701,Z1502,Z2435,Z3682⟩,⟨Z953,(R u98 Z1826 98),Z2755,Z3907⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2046,(R u128 Z3109 128)⟩,⟨Z555,Z1341,(R Z2275 u76 76),Z3467⟩,⟨Z735,Z1535,Z2525,Z3759⟩,⟨(R u18 Z985 18),(R Z1875 u33 33),(R Z2802 u114 114),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,Z1212,Z2103,(R u128 Z3216 128)⟩,⟨Z631,(R (R Z1393 u95 95) u123 123),Z2330,Z3536⟩,⟨Z787,(R u128 Z1651 128),(R (R Z2645 u119 119) u123 123),Z3809⟩,⟨Z1032,(R Z1904 u97 97),(R u59 Z2915 59),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4025,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R (R Z1979 u47 47) u55 55),Z2992⟩,⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,(R u98 Z2160 98),Z3321⟩,⟨Z660,Z1478,Z2368,Z3620⟩,⟨(R u82 Z910 82),Z1792,(R (R Z2721 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4053,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u82 Z1119 82),Z2021,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z504,(R u18 Z1308 18),(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨Z707,Z1509,(R (R Z2459 u47 47) u64 64),Z3697⟩,⟨Z963,(R u98 Z1836 98),Z2762,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1184,Z2058,(R u128 Z3115 128)⟩,⟨(R Z559 u76 76),(R u59 Z1356 59),(R (R Z2299 u47 47) u61 61),Z3493⟩,⟨(R (R Z750 u31 31) u47 47),Z1548,Z2594,Z3764⟩,⟨(R u82 Z999 82),Z1882,(R (R Z2881 u55 55) u64 64),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨Z320,Z4120,Z320,Z320⟩,Z1216,(R Z2114 u97 97),Z3222⟩,⟨Z637,Z1401,Z2335,Z3543⟩,⟨Z797,(R u98 Z1735 98),Z2653,Z3826⟩,⟨(R Z1044 u17 17),(R u34 Z1918 34),(R u59 Z2928 59),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z1985,Z2998⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u59 Z2173 59),Z3327⟩,⟨Z666,(R Z1494 u95 95),Z2374,Z3639⟩,⟨Z935,Z1799,Z2736,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4059,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1132,Z2031,(R u59 Z3074 59)⟩,⟨Z525,(R u82 Z1322 82),Z2228,Z3451⟩,⟨Z717,Z1516,(R u128 Z2475 128),Z3724⟩,⟨Z970,(R u98 Z1840 98),(R Z2778 u50 50),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z276,Z4104,Z276,Z276⟩,Z1190,Z2064,Z3177⟩,⟨(R Z563 u76 76),Z1370,Z2309,Z3500⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1620,(R u59 Z2614 59),Z3774⟩,⟨(R u82 Z1009 82),Z1892,(R u128 Z2899 128),Z3940⟩⟩,⟨⟨⟨Z394,Z4124,Z394,Z394⟩,Z1225,(R u34 Z2125 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z646,Z1425,Z2342,Z3589⟩,⟨Z811,Z1746,Z2666,Z3831⟩,⟨Z1053,(R u98 Z1936 98),Z2958,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u59 Z2190 59),Z3339⟩,⟨Z680,(R Z1498 u125 125),Z2378,Z3661⟩,⟨Z949,(R u34 Z1811 34),(R Z2749 u119 119),Z3901⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R u59 Z3081 59)⟩,⟨(R Z536 u12 12),(R u82 Z1329 82),Z2252,Z3460⟩,⟨Z721,Z1529,(R u128 Z2481 128),Z3739⟩,⟨(R u18 Z974 18),Z1860,Z2788,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨Z307,Z4110,Z307,Z307⟩,Z1200,Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨Z621,(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3519⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2636,Z3801⟩,⟨Z1021,(R Z1899 u97 97),(R u128 Z2903 128),Z3949⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4131,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1233,(R u34 Z2137 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z651,Z1442,Z2357,Z3596⟩,⟨(R Z826 u76 76),Z1777,Z2680,Z3852⟩,⟨Z1063,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4017,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1071 u81 81),Z1955,Z2977⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,Z1262,(R u98 Z2154 98),Z3317⟩,⟨Z657,(R (R Z1470 u31 31) u61 61),Z2364,Z3617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,(R Z2699 u114 114),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2017,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1302 18),Z2211,Z3380⟩,⟨Z704,Z1503,Z2446,Z3684⟩,⟨Z960,(R u98 Z1827 98),Z2756,Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4073,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2047,(R u128 Z3110 128)⟩,⟨Z556,(R u59 Z1345 59),Z2276,Z3488⟩,⟨(R (R Z747 u31 31) u47 47),Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u18 Z986 18),(R Z1877 u33 33),(R Z2805 u114 114),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨Z315,Z4115,Z315,Z315⟩,Z1213,Z2106,(R u128 Z3217 128)⟩,⟨Z632,Z1394,Z2331,Z3538⟩,⟨Z791,(R u128 Z1652 128),(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨Z1038,(R u34 Z1910 34),(R u59 Z2916 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4028,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1077 18),(R (R Z1982 u47 47) u55 55),Z2994⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,(R u98 Z2161 98),Z3323⟩,⟨Z663,Z1479,Z2369,Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4054,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u82 Z1120 82),Z2025,(R u59 Z3042 59)⟩,⟨(R (R Z509 u66 66) u76 76),Z1311,(R (R Z2222 u111 111) u123 123),Z3417⟩,⟨Z711,Z1510,(R (R Z2460 u47 47) u64 64),Z3703⟩,⟨(R Z964 u81 81),(R u98 Z1837 98),Z2767,Z3914⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4077,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1186,Z2061,(R u128 Z3116 128)⟩,⟨(R Z560 u76 76),(R u59 Z1357 59),(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨Z751,Z1551,(R u59 Z2596 59),Z3765⟩,⟨(R u82 Z1000 82),Z1886,(R (R Z2883 u55 55) u64 64),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨Z353,Z4121,Z353,Z353⟩,Z1217,(R Z2115 u97 97),(R Z3228 u125 125)⟩,⟨Z638,Z1412,Z2337,Z3553⟩,⟨Z805,(R u98 Z1736 98),Z2654,Z3827⟩,⟨(R Z1048 u17 17),(R u34 Z1922 34),Z2946,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u59 Z2178 59),Z3328⟩,⟨Z669,(R (R Z1495 u95 95) u125 125),Z2375,Z3641⟩,⟨Z936,(R u34 Z1801 34),Z2745,Z3896⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4060,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1151 u31 31) u55 55),Z2039,(R u59 Z3075 59)⟩,⟨Z529,(R u82 Z1323 82),Z2229,Z3452⟩,⟨Z718,Z1525,(R u128 Z2477 128),Z3733⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2782,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨Z282,Z4105,Z282,Z282⟩,Z1191,(R Z2088 u33 33),Z3197⟩,⟨Z618,Z1375,Z2320,Z3505⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1623,Z2623,Z3794⟩,⟨(R u82 Z1010 82),Z1893,(R u128 Z2900 128),Z3944⟩⟩,⟨⟨⟨Z396,Z4127,Z396,Z396⟩,Z1227,(R u34 Z2128 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z647,Z1427,Z2343,Z3591⟩,⟨Z812,Z1751,(R Z2671 u50 50),Z3832⟩,⟨Z1057,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1095 18),Z2011,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z443 65),Z4162,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R Z2192 u47 47),Z3341⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),Z2379,Z3663⟩,⟨Z950,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4067,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2043,Z3085⟩,⟨Z550,(R u82 Z1332 82),Z2254,Z3462⟩,⟨Z722,Z1532,(R Z2483 u111 111),Z3741⟩,⟨(R u18 Z981 18),Z1866,Z2789,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨Z308,Z4111,Z308,Z308⟩,Z1202,Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨Z622,(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3521⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨Z1023,(R Z1900 u97 97),Z2904,Z3950⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4132,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1234,(R u98 Z2145 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z652,(R Z1446 u76 76),Z2359,Z3602⟩,⟨(R Z828 u76 76),Z1778,Z2681,Z3854⟩,⟨Z1064,(R u98 Z1944 98),Z2965,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4019,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u81 81),Z1958,Z2978⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1264,(R u98 Z2157 98),Z3318⟩,⟨Z658,(R (R Z1471 u31 31) u61 61),Z2365,Z3618⟩,⟨(R u82 Z906 82),Z1790,Z2700,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2019,(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨Z705,Z1504,(R (R Z2456 u47 47) u64 64),Z3686⟩,⟨Z961,(R u98 Z1828 98),Z2757,Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2052,Z3113⟩,⟨Z557,(R u59 Z1350 59),(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨(R (R Z748 u31 31) u47 47),Z1538,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u82 Z997 82),Z1880,Z2878,(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨Z317,Z4118,Z317,Z317⟩,Z1214,Z2109,(R u128 Z3218 128)⟩,⟨Z633,Z1395,Z2332,Z3540⟩,⟨Z792,(R Z1653 u95 95),Z2647,Z3816⟩,⟨Z1039,(R u34 Z1911 34),Z2922,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1081 18),(R (R Z1983 u47 47) u55 55),Z2995⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u98 Z2163 98),Z3324⟩,⟨Z664,Z1481,Z2370,Z3633⟩,⟨Z917,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4055,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1121 82),Z2026,Z3071⟩,⟨Z512,(R u82 Z1316 82),Z2223,Z3427⟩,⟨Z712,Z1513,(R Z2461 u64 64),Z3706⟩,⟨(R Z966 u81 81),(R u98 Z1838 98),Z2768,Z3916⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4078,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1187,Z2062,Z3117⟩,⟨(R Z561 u76 76),(R u59 Z1361 59),(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨(R (R Z773 u95 95) u111 111),Z1552,(R u59 Z2602 59),Z3767⟩,⟨(R u82 Z1007 82),Z1887,(R (R Z2884 u55 55) u64 64),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨Z377,Z4122,Z377,Z377⟩,Z1218,(R Z2116 u97 97),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z639,Z1421,Z2339,Z3560⟩,⟨Z806,(R u98 Z1739 98),Z2664,Z3829⟩,⟨Z1051,(R u34 Z1924 34),Z2947,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1282 u81 81),(R u59 Z2180 59),Z3335⟩,⟨Z670,(R (R Z1496 u95 95) u125 125),Z2376,Z3644⟩,⟨(R Z941 u17 17),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2040,(R u59 Z3079 59)⟩,⟨Z530,(R u82 Z1325 82),Z2240,Z3456⟩,⟨Z719,Z1527,(R u128 Z2478 128),Z3735⟩,⟨(R u18 Z972 18),Z1850,Z2783,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,Z1192,Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨Z619,Z1381,(R (R Z2323 u111 111) u125 125),Z3506⟩,⟨Z777,(R (R Z1628 u31 31) u64 64),Z2624,Z3799⟩,⟨(R u82 Z1011 82),Z1894,Z2901,Z3945⟩⟩,⟨⟨⟨Z398,Z4128,Z398,Z398⟩,Z1230,(R u34 Z2131 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z648,Z1429,Z2345,Z3594⟩,⟨Z817,Z1764,Z2678,Z3848⟩,⟨Z1058,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z2013,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1293 18),Z2198,Z3351⟩,⟨Z695,Z1500,Z2380,Z3665⟩,⟨Z951,(R u34 Z1814 34),(R (R Z2752 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1176 u71 71) u95 95),Z2044,Z3091⟩,⟨Z551,(R u82 Z1334 82),Z2255,Z3464⟩,⟨Z723,Z1533,Z2488,Z3756⟩,⟨(R u18 Z983 18),Z1868,(R Z2800 u114 114),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨Z309,Z4112,Z309,Z309⟩,Z1210,Z2100,(R u128 Z3214 128)⟩,⟨Z628,(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨Z785,(R u128 Z1648 128),(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨Z1025,(R Z1901 u97 97),(R u128 Z2905 128),Z3951⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4135,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1235,(R u98 Z2148 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z653,Z1447,Z2361,Z3613⟩,⟨(R Z829 u76 76),Z1780,Z2682,Z3857⟩,⟨Z1065,(R u98 Z1948 98),Z2966,Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
