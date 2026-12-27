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
private def s2541667 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956831289446) (lf 90119) (lf 90119)) (lf 1360113478899417126) (lf 133605361361107) (lf 2072817)) (node (lf 10805715081) (lf 3825655831) (lf 53332555817045) (lf 3473729)) (node (lf 120409073868939) (lf 106115557073053) (lf 66528037642343) (lf 3506557)) (node (lf 127005875314855) (lf 120410282221707) (lf 133605898215603) (lf 131953073193006))) (node (node (lf 13356032135) (lf 62126769446953) (lf 14832804051) (lf 3350935)) (node (lf 12013756563) (lf 35737953558569) (lf 139103053766861) (lf 3539279)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 7046766601) (lf 15906480331) (lf 139104664576213) (lf 119859250413626))) (node (node (lf 42333143965709) (lf 11289920813158069854226) (lf 119311441649815) (lf 3408159)) (node (lf 118209782210711) (lf 103916399648939) (lf 1843297) (lf 3539297)) (node (lf 35736342749201) (lf 127008023044231) (lf 68727060930637) (lf 1982578)) (node (lf 10994520702001000833034) (lf 1712209) (lf 8121131113) (lf 138551351017536))) (node (node (lf 11745353867) (lf 4094107701) (lf 136903762043081) (lf 3326251)) (node (lf 50031738740763) (lf 68723570860077) (lf 16242229475) (lf 3408241)) (node (lf 1008911880453062800) (lf 14564335817) (lf 1657386792527921232) (lf 95668115193886)) (node (lf 4094009387) (lf 132505178595529) (lf 1121530463204868280) (lf 136353804124246)))) (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 133605092909203) (lf 2040033)) (node (lf 1204243) (lf 101717107957927) (lf 68725718605853) (lf 3178821)) (node (lf 8043618172539877081226) (lf 35738221944865) (lf 13282196222757367775272) (lf 85771570872336)) (node (lf 127005338427527) (lf 129206509461643) (lf 1099011914909499570) (lf 113261912113206))) (node (node (lf 1138699) (lf 132503030849709) (lf 16443449557) (lf 3383707)) (node (lf 116560313360530) (lf 136901614297269) (lf 123709890928797) (lf 3359067)) (node (lf 1288047087694594070) (lf 1745101) (lf 129207851638955) (lf 1294366)) (node (lf 15637749927) (lf 14027432077) (lf 991347) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 118761685827734) (lf 3178789)) (node (lf 963870386419851410) (lf 846779546229620890) (lf 1585320401323032608) (lf 3342691)) (node (lf 53328528777233) (lf 1646665) (lf 132507057873101) (lf 100066027552796)) (node (lf 129204361732267) (lf 62127843434569) (lf 8121032761) (lf 126457662455886))) (node (node (lf 13892837511) (lf 12416622771) (lf 1558296054712647706) (lf 3506479)) (node (lf 120407194837147) (lf 68723839311917) (lf 7047274567) (lf 3539313)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 132507057856721) (lf 113260301500446)) (node (lf 7315365933) (lf 132505178595473) (lf 1711436585663037500) (lf 128657491050586)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 35737416622125) (lf 1089990970819895442) (lf 1843393)) (node (lf 5570224147) (lf 828762948696850582) (lf 68725987057693) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 136904835915977) (lf 102264245534736)) (node (lf 1384489) (lf 1053962173263995018) (lf 68727329415253) (lf 126456051843126))) (node (node (lf 1155211) (lf 106114751783057) (lf 1761367) (lf 3326221)) (node (lf 30238650327047) (lf 9150449853405433594024) (lf 139103053717661) (lf 3539291)) (node (lf 88521357615255) (lf 118211393167559) (lf 129758144315562) (lf 1572928)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 942183) (lf 117660629778496))) (node (node (lf 11745239179) (lf 133602945163411) (lf 53332287348809) (lf 3309861)) (node (lf 17044376608779) (lf 846779546229620890) (lf 15101304993) (lf 3359083)) (node (lf 106113677910173) (lf 7047094345) (lf 130307900154029) (lf 117658213859356)) (node (lf 129205167055019) (lf 62128917192781) (lf 16712114409) (lf 136353267253326))) (node (node (lf 927828394321723526) (lf 12685090997) (lf 121510733439131) (lf 3391803)) (node (lf 120407060603019) (lf 106115557187757) (lf 128108608643239) (lf 3252619)) (node (lf 12081004712) (lf 58829174300683) (lf 7852679251) (lf 126454441230366)) (node (lf 11611234445) (lf 8855446076609906966672) (lf 16980549853) (lf 138553095848026)))) (node (node (node (node (lf 1368199) (lf 138555109113976) (lf 1368199) (lf 1368199)) (lf 35737416622097) (lf 7852466261) (lf 3195139)) (node (lf 14161191059) (lf 101167352037526) (lf 139103322218715) (lf 3359055)) (node (lf 103914654638229) (lf 12953559201) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 7046766631) (lf 7315628109) (lf 13724918087124272185396) (lf 138550679928886))) (node (node (lf 1663115) (lf 8855301943827497320592) (lf 5839151127) (lf 3375389)) (node (lf 118208171532435) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3408225)) (node (lf 1318945) (lf 127007083520135) (lf 62129722712141) (lf 1835104)) (node (lf 58827831877675) (lf 183623811194950) (lf 843831) (lf 128655746220096))) (node (node (lf 13892722823) (lf 1482805) (lf 123709622509781) (lf 3162411)) (node (lf 32437673615379) (lf 35738222026797) (lf 1859683) (lf 3539307)) (node (lf 106113677893777) (lf 14027399367) (lf 1135037413930401964) (lf 128653330300956)) (node (lf 1053937981860438154) (lf 123709085573325) (lf 16712016089) (lf 126458199326806))) (node (node (lf 1187857) (lf 9002857885867424759956) (lf 120960977617050) (lf 3277117)) (node (lf 102815008776331) (lf 103916399599773) (lf 1044962122311188646) (lf 3375485)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 7718199347) (lf 138549069316126)) (node (lf 12684992653) (lf 12470512451469814947858) (lf 16980353213) (lf 133055940280416))))) (node (node (node (node (node (lf 155655) (lf 133056342933606) (lf 155655) (lf 155655)) (lf 166029477404714) (lf 133604958691475) (lf 2072801)) (node (lf 11879587985) (lf 3691405351) (lf 53332555817037) (lf 3506497)) (node (lf 6862900449933387776138) (lf 9298023808194401697964) (lf 62129454243913) (lf 3539325)) (node (lf 127004935774343) (lf 129206375243915) (lf 134156727894226) (lf 136351119769646))) (node (node (lf 1188989886728839174) (lf 62126769446929) (lf 16443416787) (lf 3482023)) (node (lf 14161240211) (lf 66524816023607) (lf 121510733389981) (lf 3162451)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 11879653543) (lf 13758980237) (lf 139104664576181) (lf 123157785346106))) (node (node (lf 9887797121271134789642) (lf 102816619602099) (lf 118211661586583) (lf 3473695)) (node (lf 118209782145159) (lf 103916399648923) (lf 53332555800657) (lf 3162467)) (node (lf 53328528793617) (lf 963883583378350214) (lf 68727060930605) (lf 2031736)) (node (lf 10994736881380184383498) (lf 53331750412365) (lf 8121131097) (lf 117661569302606))) (node (node (lf 13892837515) (lf 7852204085) (lf 1117015867454554312) (lf 3359023)) (node (lf 87421711769747) (lf 68723570860061) (lf 16242262243) (lf 3457393)) (node (lf 368681) (lf 15638077641) (lf 1657386792527921200) (lf 100066161770526)) (node (lf 7315234859) (lf 114912858284177) (lf 2072701) (lf 138552827412566)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 11745452199) (lf 133605361344659) (lf 2040001)) (node (lf 5570207763) (lf 101717107957911) (lf 68725987057749) (lf 3195205)) (node (lf 1286173) (lf 35737953509409) (lf 136905372803303) (lf 86871082516496)) (node (lf 127005875298439) (lf 129207314768011) (lf 133605831098546) (lf 117659958689846))) (node (node (lf 1812045835) (lf 106114751783081) (lf 14564368533) (lf 3178761)) (node (lf 116560313417877) (lf 106115288719529) (lf 139103322218701) (lf 3391835)) (node (lf 157232310509594) (lf 14228750536) (lf 129758144512202) (lf 1425454)) (node (lf 12416589993) (lf 15906611405) (lf 991335) (lf 136351925076026))) (node (node (lf 774704907479523466) (lf 133602810945683) (lf 118211594469526) (lf 3195173)) (node (lf 963870386419851398) (lf 103366643826858) (lf 1585320401054597152) (lf 3211625)) (node (lf 53330676293661) (lf 5973286983) (lf 132507057873069) (lf 102265050841116)) (node (lf 102815948431499) (lf 62128917192783) (lf 8120901689) (lf 128656685744206))) (node (node (lf 13892968583) (lf 12685058227) (lf 1558296054712582170) (lf 3522863)) (node (lf 102814874558611) (lf 68723839311901) (lf 7047274535) (lf 3309941)) (node (lf 1417385) (lf 1663051) (lf 16175145169) (lf 117658348077086)) (node (lf 7315234829) (lf 123709085556881) (lf 1711436585662906428) (lf 131956025983066)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 62125695688749) (lf 5973385299) (lf 1135043461647171776)) (node (lf 3422773267) (lf 101167352135846) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 136904835915945) (lf 105562780467216)) (node (lf 3288670247) (lf 1053962173398212746) (lf 68727329415221) (lf 128655075131446))) (node (node (lf 11476770955) (lf 132503030849681) (lf 5973401683) (lf 3457297)) (node (lf 47830836371463) (lf 1116998273120764072) (lf 139103053652125) (lf 3244381)) (node (lf 10805829787) (lf 127007486189767) (lf 129207784521898) (lf 1687630)) (node (lf 8560118009301034123400) (lf 1695823) (lf 942167) (lf 119859653066816))) (node (node (lf 13892722827) (lf 133603213598867) (lf 66526963769431) (lf 3326245)) (node (lf 32437673631771) (lf 102816283967642) (lf 15101272273) (lf 3391851)) (node (lf 123705863954589) (lf 7047159881) (lf 132507057627309) (lf 119857237147676)) (node (lf 129204361715851) (lf 53331750395921) (lf 16712114393) (lf 138552290541646))) (node (node (lf 927837190414745734) (lf 16443187381) (lf 120410684874907) (lf 3473723)) (node (lf 120409073885339) (lf 106115557187741) (lf 127008828350631) (lf 3342711)) (node (lf 1368103) (lf 12175256455500821782538) (lf 7852679219) (lf 128653464518686)) (node (lf 15906218155) (lf 8855446076609906933904) (lf 16980549821) (lf 126458870415456)))) (node (node (node (lf 1630343) (lf 62126769446959) (lf 5973385237) (lf 3285391)) (node (lf 10403111059) (lf 100617260679318) (lf 123709890977949) (lf 3408207)) (node (lf 121508719763613) (lf 12953526449) (lf 1117024664621220008) (lf 123154966773776)) (node (lf 3825606697) (lf 7315496973) (lf 139104933028083) (lf 105565599039546))) (node (node (lf 11476885643) (lf 8855301943827497287824) (lf 5839052823) (lf 3391773)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3473761)) (node (lf 18144022470673) (lf 127008023109831) (lf 62129722712109) (lf 1884262)) (node (lf 58827831894059) (lf 183623744045126) (lf 712759) (lf 131954281152576))) (node (node (lf 11745353873) (lf 3825639475) (lf 136903762043093) (lf 3195179)) (node (lf 50029859659795) (lf 35738222026781) (lf 194621209362531) (lf 3244397)) (node (lf 123705863938193) (lf 14564270279) (lf 1135039063399170220) (lf 131951865233436)) (node (lf 1053944578930204810) (lf 132505178595533) (lf 16712016057) (lf 128657222615126))) (node (node (lf 10035389090458612408332) (lf 1499191) (lf 120960977551514) (lf 3350935)) (node (lf 120407194820747) (lf 139100906021037) (lf 127558852591782) (lf 3391869)) (node (lf 100617059377319) (lf 129206509478091) (lf 134706483716307) (lf 105564793733166)) (node (lf 15906349229) (lf 120410953392339) (lf 139104664395965) (lf 136354475212896))))) (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 166029477404710) (lf 133605361377491) (lf 2072769)) (node (lf 14027071633) (lf 3691405335) (lf 68725987057755) (lf 3522881)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 66528037642313) (lf 3383707)) (node (lf 100617059360903) (lf 129207314800843) (lf 134156727894194) (lf 102266795671606))) (node (node (lf 109960827576454) (lf 106114751783085) (lf 14295916693) (lf 3514795)) (node (lf 14161436819) (lf 66524816023593) (lf 139103053766813) (lf 3277139)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 12416524455) (lf 14832771277) (lf 1135041812513849524) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 118761685926086) (lf 3490079)) (node (lf 819742003734659206) (lf 103916399583387) (lf 1585320401323098192) (lf 3195235)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 2064508)) (node (lf 102816082665643) (lf 62127843434573) (lf 8121131065) (lf 119860592590926))) (node (node (lf 13892968587) (lf 7852236853) (lf 1794139) (lf 3408175)) (node (lf 87421711769739) (lf 68723839311925) (lf 1892455) (lf 3482023)) (node (lf 434217) (lf 15638143177) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 4094042157) (lf 132506252353743) (lf 68726792364093) (lf 123159932829786)))) (node (node (node (node (lf 9799024774) (lf 136355146301546) (lf 9799024774) (lf 9799024774)) (lf 96768768688294) (lf 981902380739747986) (lf 1974497)) (node (lf 1812127763) (lf 101717107859607) (lf 53332555767837) (lf 3227973)) (node (lf 51129237069837) (lf 1441187618913452080) (lf 132506789404873) (lf 95667175669776)) (node (lf 819750800968704134) (lf 981897982156300426) (lf 2007157) (lf 119858981978166))) (node (node (lf 2885902347) (lf 97318524493969) (lf 16443482325) (lf 3211529)) (node (lf 1237015) (lf 136902151184567) (lf 123709890863261) (lf 3473755)) (node (lf 157232310509590) (lf 1630279) (lf 129758144512170) (lf 1490998)) (node (lf 15637815465) (lf 14832738445) (lf 991319) (lf 138550948364346))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 1777753) (lf 3227941)) (node (lf 1269787) (lf 103366643826842) (lf 12986944727638820388896) (lf 3309929)) (node (lf 53330676293649) (lf 7047028807) (lf 139104127639757) (lf 105563585773596)) (node (lf 129205167038635) (lf 53331750412305) (lf 66528306077785) (lf 131955220676686))) (node (node (lf 13892968607) (lf 12148170901) (lf 1558295504352788506) (lf 3162419)) (node (lf 120407060603027) (lf 95509714816837451367415836) (lf 6912794663) (lf 3342709)) (node (lf 1482921) (lf 58829979623499) (lf 1085497268139327664) (lf 119857371365406)) (node (lf 11879686315) (lf 123709085524113) (lf 1711436585126035516) (lf 133055537627226)))) (node (node (node (node (lf 1122439) (lf 138554572243056) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 7852433491) (lf 3162371)) (node (lf 5570453523) (lf 101167352135830) (lf 123709890978005) (lf 3162443)) (node (lf 121506572230805) (lf 12953559225) (lf 136904835670185) (lf 113259361976336)) (node (lf 3825541159) (lf 6241755211) (lf 68727597867093) (lf 131953610063926))) (node (node (lf 1269899) (lf 106114751766673) (lf 5973401671) (lf 3490065)) (node (lf 47832447049751) (lf 1531963) (lf 9298167940976811344076) (lf 3318163)) (node (lf 10805829783) (lf 127008023060679) (lf 1941613) (lf 1753174)) (node (lf 1400875) (lf 1504246261309063238) (lf 942135) (lf 123158187999296))) (node (node (lf 10671497351) (lf 837769598330101906) (lf 66526963769417) (lf 3211559)) (node (lf 50029859676187) (lf 1548349) (lf 15101272225) (lf 3457387)) (node (lf 106113677910161) (lf 5973286921) (lf 1135039063399416012) (lf 123155772080156)) (node (lf 129205167022219) (lf 62128917192777) (lf 16712114361) (lf 119861129461846))) (node (node (lf 927837191354318986) (lf 12685058197) (lf 120960977617098) (lf 3506491)) (node (lf 102815008776339) (lf 103916399665309) (lf 127558852821190) (lf 3187075)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 64329148424243) (lf 131951999451166)) (node (lf 12685025453) (lf 8855446076609772716176) (lf 16980484317) (lf 128657893703776)))) (node (node (node (lf 11208417415) (lf 62125695688721) (lf 7852433429) (lf 3293443)) (node (lf 12013723795) (lf 1515577) (lf 139103053766869) (lf 3457359)) (node (lf 6936696433977169445004) (lf 12953526433) (lf 1925227) (lf 126453501706256)) (node (lf 7046832169) (lf 14027432139) (lf 136905641320661) (lf 113262180548666))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 119311441748167) (lf 3490077)) (node (lf 100615985488007) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3490145)) (node (lf 35736342749213) (lf 118211393151111) (lf 68726792478797) (lf 1917034)) (node (lf 58827026554891) (lf 13893198023) (lf 13798705061769037660214) (lf 133053792796736))) (node (node (lf 13892837521) (lf 4094074931) (lf 123709622509769) (lf 3244331)) (node (lf 32437673615371) (lf 68723839311931) (lf 133606435250403) (lf 3309933)) (node (lf 1008911880453079196) (lf 15638012103) (lf 1974385) (lf 136349911810076)) (node (lf 1053944579064422538) (lf 114912858316945) (lf 16711884985) (lf 131955757547606))) (node (node (lf 10035389090458612408328) (lf 3825655859) (lf 120410617757850) (lf 3375425)) (node (lf 120409073901723) (lf 139100906021021) (lf 127008761233574) (lf 3416479)) (node (lf 127005338443943) (lf 113813212455051) (lf 134706483716275) (lf 113261375242286)) (node (lf 15906218125) (lf 133605092925651) (lf 1139544861982818492) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 166029410254886) (lf 120410953375891) (lf 2040049)) (node (lf 7674638256168252833928) (lf 3691307031) (lf 53332555816989) (lf 3547567)) (node (lf 8043618171440365453450) (lf 1581121) (lf 66528037642281) (lf 1179664)) (node (lf 127005875364007) (lf 120410416439435) (lf 134156727763122) (lf 105565330604086))) (node (node (lf 109962438189190) (lf 97318524526737) (lf 14832836821) (lf 3547567)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 139103322218709) (lf 3211609)) (node (lf 1302559) (lf 1745097) (lf 130307900137643) (lf 1277980)) (node (lf 11342766217) (lf 15906513101) (lf 1135043461982617780) (lf 128655343566906))) (node (node (lf 112710479093899) (lf 133602945179827) (lf 118761685926038) (lf 3522847)) (node (lf 963857191810515078) (lf 102816351084699) (lf 1585320401323098144) (lf 3309923)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 13429788191944845393964) (lf 86871887822876)) (node (lf 96218878664843) (lf 53331750412361) (lf 8121032793) (lf 123159127523406))) (node (node (lf 11745353863) (lf 7852171285) (lf 1558296054712647754) (lf 3457327)) (node (lf 102815008792731) (lf 35738221912093) (lf 7047274595) (lf 3506545)) (node (lf 434221) (lf 15638012041) (lf 1657386792259289136) (lf 105563719991326)) (node (lf 7315267629) (lf 123709085573265) (lf 1711436585663037532) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 138554169589866) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 1089988771796639890) (lf 1974465)) (node (lf 3422740499) (lf 100617327796375) (lf 68725987057741) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 132506789404841) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 1053955576194228362) (lf 68727597867123) (lf 123157516910646))) (node (node (lf 5033385995) (lf 132503030849705) (lf 14832803989) (lf 3178765)) (node (lf 47830836371475) (lf 136901614297257) (lf 139103322218653) (lf 3490139)) (node (lf 157232243359766) (lf 12027736550504451858438) (lf 1062978719843958954) (lf 1523770)) (node (lf 15637881001) (lf 15906480269) (lf 991287) (lf 113262583201856))) (node (node (lf 10671497355) (lf 133603213631667) (lf 53332287348821) (lf 3260709)) (node (lf 17044376608787) (lf 103366643761306) (lf 15101305049) (lf 3342697)) (node (lf 88521357631633) (lf 5973352521) (lf 139104127639725) (lf 113260167282716)) (node (lf 102816082649227) (lf 62127843434513) (lf 66527500640313) (lf 133054732320846))) (node (node (lf 783713206245867654) (lf 16443154611) (lf 121510733439179) (lf 3359035)) (node (lf 102814874558603) (lf 106115557187765) (lf 128108608643271) (lf 3211639)) (node (lf 1482925) (lf 58829979639883) (lf 1990771) (lf 123155906297886)) (node (lf 12684992683) (lf 8855446076609906966728) (lf 16980549869) (lf 136354072559706)))) (node (node (node (node (lf 1237127) (lf 136355683172466) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 6241853525) (lf 3187075)) (node (lf 10134659219) (lf 828762948696850582) (lf 123709890977997) (lf 3244363)) (node (lf 121508719730843) (lf 12953559217) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 2751782921) (lf 7315529805) (lf 68727597867061) (lf 136351656640566))) (node (node (lf 1400971) (lf 106114751733905) (lf 5973401623) (lf 3522833)) (node (lf 100615985488019) (lf 33539064422427) (lf 8265136760400524181660) (lf 3375457)) (node (lf 87971601793174) (lf 118210990497927) (lf 68727060930667) (lf 1785946)) (node (lf 32438747504683) (lf 183623811194954) (lf 843863) (lf 126456722931776))) (node (node (lf 11745239175) (lf 1089973376486105234) (lf 12691900403601495457864) (lf 3309863)) (node (lf 50031738724379) (lf 35738222026805) (lf 1013430876934635680) (lf 3506539)) (node (lf 123705863954577) (lf 7047028745) (lf 1135039063399415980) (lf 126454307012636)) (node (lf 837765199746654346) (lf 62128917192721) (lf 136905641107641) (lf 123159664394326))) (node (node (lf 927837191354318982) (lf 16443220149) (lf 990912328639266970) (lf 3522875)) (node (lf 120407194820755) (lf 139100906021045) (lf 127558852821158) (lf 3219847)) (node (lf 56628003266567) (lf 12175328519691929477130) (lf 7718330451) (lf 136350046027806)) (node (lf 15906250925) (lf 1728595) (lf 16980484285) (lf 131956428636256)))) (node (node (node (lf 13355901063) (lf 62126769446957) (lf 14564368595) (lf 3326211)) (node (lf 14161207443) (lf 35737953558581) (lf 121510733455517) (lf 3490127)) (node (lf 8117288054694580748428) (lf 12953460897) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 7046897705) (lf 14832738507) (lf 136905641320629) (lf 117660227125306))) (node (node (lf 13624500363) (lf 1466419) (lf 119311441748119) (lf 3359007)) (node (lf 118208171532423) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3514795)) (node (lf 53328528793629) (lf 127007486173319) (lf 68726792478765) (lf 1966192)) (node (lf 58827831861259) (lf 114363102478534) (lf 2039929) (lf 136352327729216))) (node (node (lf 13892968593) (lf 7852171315) (lf 136904298930391) (lf 3309867)) (node (lf 50029859659787) (lf 68723570860085) (lf 15705358563) (lf 3375473)) (node (lf 1008911880453079184) (lf 13490512009) (lf 62129454063665) (lf 138548935098396)) (node (lf 3288703019) (lf 123709085573321) (lf 136904835801273) (lf 133055269191766))) (node (node (lf 14026940557) (lf 3825655847) (lf 1810525) (lf 3408193)) (node (lf 120409073868947) (lf 106115557138589) (lf 1908841) (lf 3473789)) (node (lf 100616656707719) (lf 129207314784459) (lf 134706483585203) (lf 119858445107246)) (node (lf 1433647) (lf 118211795902611) (lf 2072825) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dee10e82230ef5 0x1dec386821b0e25 0x1dee1e583b48e1b 0x206e40987fb0fa2) (w 0x1f8240ec3610655 0x16e43cb481f8b6e 0x1c1431f4821900a 0x4a4412c67d1047)) (q (w 0x20a6382867c904f 0x32415c8250621 0x20be05d882d806e 0x514418c0e10251) (w 0x20ce3f787770f56 0x1fea41ac5ab0e75 0x1ba41bc7f30b56 0x7540064839806e))) (q (q (w 0x20f604d82cc9077 0x2082342c6270d09 0x18943414821906a 0x208241fc6450626) (w 0x1d0a420c00d0176 0x1e8a421c73b0b56 0xd84231484581c2 0xefc2bd8445108f)) (q (w 0x17bc30185ff0a56 0x137427a48498b42 0x2136204800c9097 0xd942228449002e) (w 0x21463828662909f 0x214e40985ab1001 0x210a42ac1450995 0xcac42784f50bfe)))) (q (q (q (w 0x21241c485a106f6 0x215e00b800c909f 0x208c35b4859813a 0x204a42ec12d10b7) (w 0x5c420485f8b56 0x213c26e857b0896 0x21062ff88490712 0x1adc337c7050cdd)) (q (w 0x20041eb871c9093 0x1dd41eb870a909f 0x218e2ff882090c3 0x7240c748658676) (w 0xa6c14a81a502e2 0xcf419d8865105e 0xcac1bd85ef0a62 0xdec295857d0662))) (q (q (w 0x17bc42083310656 0x198a417c5a30b42 0x20bc39a48419052 0x21961c28474905f) (w 0x146a433c29d0529 0x6a428d486986c6 0x20be417873c90d7 0x1b7a436c0390019)) (q (w 0xf8c195486f8e0a 0x13cc14d43e387ba 0xcaa438c2510b16 0x16b43a1487386fa) (w 0x191a43bc5ff10eb 0x1bc436d48798c4e 0x5a42a3864d10f7 0x151c43d868c90fb))))) (q (q (q (q (w 0x1afc31a45478646 0xb3a43dc6e70c6b 0x93c14a487f836a 0x220e42886de9103) (w 0xc4a417c877105d 0x1b9432148778436 0x16ac3d548858cce 0x16b440948878f4a)) (q (w 0x222e2d687fa9113 0x1f62446c5b70f49 0x20123ecc5ab0b5a 0x4aa3ecc7d9103e) (w 0x223e0a2881f81c2 0x22462d685bb0f2d 0x22443f085af0f15 0xe1c01a847a9123))) (q (q (w 0x13ec0d782929127 0x6ec10148958302 0x1d863b08765112f 0x22660a281410e35) (w 0xc4c26585cf0acd 0x173e33e86b70dbe 0x3244dc18909f5 0x13743f3489d84a6)) (q (w 0x1fb62d485ab0fda 0x90432486f50cd9 0x10a42c1424182d2 0xc32336c3fd088e) (w 0x9cc2d3489f85ba 0x165c16f85e89143 0x85c28385629147 0xd641b08448842f)))) (q (q (q (w 0x229e01c8530914b 0x952454c8850255 0x19bc33e48ab84d2 0x186c3278168915b) (w 0x193e0c384f68c37 0xc44457c8250259 0x22ce0e7800c9163 0x22d616682cf049a)) (q (w 0x22de37d86fd0d71 0x1af245cc6290df1 0x22f634188bb8d7e 0x1b9434e48bf8992) (w 0x19a435f869e8d3b 0x230610283b90d3f 0x132245cc8b90c7d 0x1bf433f48c390b6))) (q (q (w 0x3c400648c58df6 0x3bc00648c781da 0x1aa2465c0eb1193 0x233e35b88cd8e0a) (w 0x19c2468c6250ce9 0x235632088d38dfa 0x1e82468c8d10d5d 0x1be2463c8cb118e)) (q (w 0x22fc18848d7919a 0x236e072800c91b3 0x194c19186210d21 0x237e1ef832a91bb) (w 0x237a470c33b077d 0x129c19548df892e 0xde423d44a78956 0x101422248e38942)))))) (q (q (q (q (q (w 0x1dfc03687c491cb 0x199e31186668eff 0x32473c681040a 0x198c10248e980c6) (w 0xf6419546638c52 0x23b607d800c91d7 0x8fc15d48ef81ee 0x1f8c2d6881891e3)) (q (w 0x18fe437863e91e7 0x23d62b386270dd1 0x23de3e885af0f11 0x23e63d885bb0f0d) (w 0x23ee3b185bb0ed5 0x1e6247ec6270cd5 0x61c14d48ff8b76 0x240e250832a9203))) (q (q (w 0x191237dc6fd0df5 0x222c3eb46258c4a 0x222e11281708c8b 0x1eaa482c6890645) (w 0x1dda3cfc79f0b5a 0x1dda483c76b0b5a 0x194a484c7630b5e 0x11ea310c1690c42)) (q (w 0x8ac4454653870e 0x192e32581689117 0x242e166803b0595 0x1ada486c03705a5) (w 0x2446102890f90a2 0x111a489c8bd0621 0x3d40064915880e 0x744106491781f2)))) (q (q (q (w 0x246e0e885309233 0x24763df85a90f79 0x247e3c385af0f7d 0x24863c785af0ff5) (w 0x1ec63d885b30f79 0x13323dec24f0e81 0xe1c0064923916e 0x249e2cd8584924b)) (q (w 0x14b2494c24d0019 0x239c188492b89ba 0x24be07b8136925b 0x1adc498c7050d31) (w 0x1aaa49ac3b91267 0x13742c549378dfa 0x24ee34e86429273 0x1ba49ec12d0772))) (q (q (w 0x11d249fc3bf0072 0x61c27d4941870e 0xb7416d875e9287 0x1e9416d8756928b) (w 0x252641f812c928f 0x252e10288850259 0xdec0e485510a5d 0xf6c2a9856c8a5f)) (q (w 0xffe1ff84468aa7 0x1e943b880d30ead 0xbbc12182ca929b 0x254631186e2929f) (w 0x1d543fe84890fc9 0x7bc0fd853092a7 0x255e1d3855a92ab 0xaf2382c7050da1))))) (q (q (q (q (w 0xc4a4acc2e30376 0x20a4368495b91ce 0x11f41cf838e9053 0x46c182495d88f2) (w 0x17ac462830e92bf 0x258e38286f892c3 0x4da4b2c3fb0655 0x2e4006496781c6)) (q (w 0x2fc4764969817e 0x9c416648ed8136 0x22b415d496b84d2 0x7bc0ec496d861e) (w 0x18524b7c2cd05a6 0x5a400286490dea 0x25ce02c800c92e3 0x81a4bac06d0e55))) (q (q (w 0x210418849778376 0x185400249798406 0x2dc00646158c2e 0x1b442904617817a) (w 0x1bec37046d18c52 0x25f637e866492f7 0x108425f46718ce2 0xa8e151874292ff)) (q (w 0x1e0a4c0c8ad0579 0x323c1c7ab0376 0xf841954983807e 0x261e04d800c930b) (w 0x1be2313c6270ced 0xf429946778cde 0x14d429649898076 0xe4299498b836a)))) (q (q (q (w 0x21bc34c498d806e 0x1b8c31186808d33 0x1b8e10e82008c47 0x240a437c0670019) (w 0xbec0b84903893a 0x3fc23c498f85ee 0x264e37286d49323 0x9524cac1bb0a45)) (q (w 0x220c101499784d6 0x1b4e4be86d29107 0x1a2634486f50d45 0x237a34ac6f50d29) (w 0xd740d946a3892a 0x86439048df86be 0x7fc10d87818f02 0x1e06386878092fb))) (q (q (w 0x16124ccc5370bd9 0xd6c1a2499b8b4e 0x267e2258447133b 0x11224d0c0a30019) (w 0x11f24d1c45d0662 0x14dc2b249a5880a 0x26a612b8294934f 0x1d324d5c4970655)) (q (w 0x8422549ad85c6 0x109c19549af803a 0x26ce19883be9363 0x26d622c845d0655) (w 0xa6a4dbc33d0895 0x5ac15949b9847e 0x26f60dd879a9377 0x26aa4dfc4210655))))))) (q (q (q (q (q (q (w 0x5ac11c49c1892a 0xf7c47542398476 0x23ae44185648477 0x19aa1f2c3e5077d) (w 0x6940c7466b91ea 0xa6c4e1c29511eb 0x18a437c85ec938b 0x271e13b85a68c53)) (q (w 0x268422345fb8bf6 0x272e127829a9393 0xb4a1f6c3ed0655 0x23740b449cd849e) (w 0x273e1ad834291bb 0x12ea4e8c913098d 0x132a25cc4b90652 0x1afc37344bb87ae))) (q (q (w 0x27560d2817093a7 0x160a4ebc405088d 0x100423c89d9885a 0x277600c800c93b7) (w 0xe141df49df806a 0x112c1ad844693c3 0x2ec061800c93c7 0x279e0f588dc93cb)) (q (w 0x4a44f4c85b098d 0x11f41cf847893d7 0x27be127858a93db 0x19024f8c4f309c1) (w 0xd6427d49f38dfa 0xf41c749f586c6 0xc3a4fbc47908ea 0x3f416649f985d6)))) (q (q (q (w 0x119c31486a893f7 0xedc49984c48c53 0x14dc28f46a98796 0x27fe21b84c693fb) (w 0x20c4355c9f30d55 0x11aa4f9c0e108d6 0x1ab2500c36f01aa 0x149423386d50dca)) (q (w 0x71c0b846d586de 0x280e0c4817d001a 0x281613782770595 0x4ac503c85b0995) (w 0x282e06981289413 0x28363fe85ff0ff5 0x283e19583fb0719 0x2846383813b0e4d))) (q (q (w 0x560438015004d 0x11aa509c33b0895 0x20bc2c34a15890a 0x18443018304905f) (w 0x286646784c6942f 0x15342954a1b88d2 0x1af64e986bc943b 0x16124e9c2210ac5)) (q (w 0x1a9c22b4a1f849e 0x115e191868b0dee 0x1a9e28183d50ac1 0x4a2283c50713a5) (w 0xf2c2b049d3940e 0x28860ea89cc940f 0x143e0c0850f09ed 0x131a511c3c70995))))) (q (q (q (q (w 0x7cc0eb4a258d72 0x1a463488322944f 0x14ca514c8c50bd9 0x4a2515c55b03e6) (w 0xe240064a2d90b6 0x1b0434289f8945f 0x111400f84469463 0x28d600d83be9467)) (q (w 0xaea51bc017136d 0x5bc2ad4a3985c6 0x28cc1a284449477 0xefc51a8346947b) (w 0x28fe1e58564868f 0xa54520c01d031d 0x5b45204a438526 0x22842d38293052a))) (q (q (w 0x291646784c89483 0xa62523c2af02e1 0xaac1494a498356 0x293604f82949497) (w 0x144c527c18109ed 0x167c123858494a3 0x1a36346832294a7 0x295627b80210685)) (q (w 0x13f252bc33f09f9 0xa52435c4f510d6 0x38415f4a598bae 0xdfc24b8474857f) (w 0x167c123858694b7 0x297e070846a94bb 0xc8a530c4630889 0xdfc23a468f8d1e)))) (q (q (q (w 0x163426c858294c7 0x162c13785a694cb 0x1bac2cc4a678b06 0x2b4323812c8dd7) (w 0x24cc26446478d0e 0x1a241914a69876e 0x29ae49a84ca8d13 0x11f2357c6bf0d5d)) (q (w 0x116451e4a6d8202 0x28c651884c694df 0x14b4295803f0719 0x29ce04e800c94e3) (w 0x111a53ac33b0889 0x19dc2f54a7794e6 0x29ee010829a94f3 0x1e0253ec32d0771))) (q (q (w 0x10b42fd4781860e 0x187630e80048bf7 0x1230fc61f0009 0x19240b440058c32) (w 0x192632681688c33 0xc8a0b4c65102d1 0x1bbc2de43238d16 0x16f637985bc8c9b)) (q (w 0x18ca31dc6fd0c75 0x1afc31e46338dca 0x18de34386368c7b 0x1962328c6f50d85) (w 0x1bdc36246598dea 0x196e37b865a8d0f 0x192a002c6f70009 0x1bdc191464b8dee)))))) (q (q (q (q (q (w 0x192637886488647 0x1872345c6f10d19 0x1ad4347461d8d6a 0x18c633d86308d1b) (w 0x187a330c67b0cc1 0x9e40b8461f8cf6 0x19ee2cf817084f3 0x22aa347c0d71471)) (q (w 0x19dc2f446b58516 0x1b0e00c829a8d7f 0x762362c1f502e1 0x27c4e246e58076) (w 0x28c4b746ef8012 0xadc29146f18016 0x1bd631185648de7 0x276237bc38108f5))) (q (q (w 0x108c2c546fd8842 0x24ec09548ab8b0a 0xe4251cc3bb13b3 0x2bc30f43918072) (w 0x1882057c12d0166 0x3e400640b385d2 0x17b446b846a94ff 0x2a06171848901ae)) (q (w 0x1592541c18b0019 0x27c2064a8592a2 0x2a26052840c950f 0x762545c4d90b15) (w 0x1bd41884a8d806e 0x2a3e1fb85868deb 0x2a2a4ecc9d9076d 0xa52545c23f07ee)))) (q (q (q (w 0x219a548c251016e 0xd040064867847e 0x2a56204844a9527 0x11a254bc3410895) (w 0xdbc3144a9991ae 0x1aac2344a9b8a6e 0x35c54c85ea953b 0x1a741dd4a9985c6)) (q (w 0x1a3c2ba8468953f 0x20941874aa18bd6 0x2a960f9855a9547 0x1122553ca2b0a55) (w 0x13c0064aa9815a 0x1b32556c0551557 0x1a3436e4aaf8d1a 0x122454c46dd8a8a))) (q (q (w 0x150c2a088dc9533 0x2ac637d85e891bb 0x1a3a559c5370ac1 0x12242bc857114f2) (w 0xdac066847a8af3 0x2a9e1c28aa694f3 0x2a8624480d71541 0x2ad618986230acd)) (q (w 0x2ade06a848908d1 0x112a377c0a50ddd 0x1a241fc4ab98036 0x2aee1e383c30d13) (w 0x131255ec36f08cd 0x12cc1954abf9176 0xca42314ac18962 0x2b160da892a9587))))) (q (q (q (q (w 0x2b1e19683f70889 0x1042564c77b08ce 0x2b2e2248445013e 0x13d22a2c6db0a89) (w 0x13d236dc3350a1a 0x137436d4acd866a 0x2b4626e8a66959f 0x14aa569c5950bcd)) (q (w 0xff42c14ad589ba 0xcd427d45a18b42 0x168e2d1858495af 0x124a56cc09f0019) (w 0x14aa249c68b0d66 0x2a5a359c54906fe 0xd6c2314a978186 0x161c225842915b7))) (q (q (w 0x18843674add8176 0x2b8619a844495bf 0x2b8e2f588b7098d 0x2b9618788bd098d) (w 0x11ea573c0f11349 0x2bae0808ae98716 0x13da576c26f02e1 0x762577c4fd06ba)) (q (w 0x29c2578c2d305f6 0x2bce26e8ad5073e 0x2b0a57ac3410891 0x230c0944ac3864a) (w 0x2be607782ce95ef 0x28414a4afb83aa 0x161c06688f095fb 0xa9444f4aff88f2)))) (q (q (q (w 0x2943784b018442 0xa94110830c8de3 0x17ac2cb859511ba 0x15042b042a58bda) (w 0xc9c19a8aca8b2b 0xe3e1c7847a91bb 0xa4a581c27113a9 0x2a740944b05849e)) (q (w 0x1bb631086ec953b 0x2c1e251849f0655 0x14ac29983ab1549 0x2c2605f8af4954b) (w 0x1122585c6951209 0x2abc2844337866e 0x132445b85ec955f 0x632586c49105c6))) (q (q (w 0x2c3e27b84f50042 0xa6c14c826904ad 0x2c4e05e818b1623 0x2c5619a84610891) (w 0x14aa53eca7d0891 0x116c1954b178a92 0x144427a4b1988c2 0x2b362888acc9637)) (q (w 0x207258ec0c315e9 0xc3a40ec427074a 0x3b423c4b1f85ba 0x2c8e16e83109643) (w 0x3250ec37f1439 0x19640e04b2581fe 0x13fc27a4b278c32 0x2cae126829a9653)))))))) (q (q (q (q (q (q (q (w 0x2742596c0350019 0x90c0b84b2f85ba 0x11aa599c1811663 0x29642c24b35919e) (w 0x2cde205858a94b3 0x2b2649888cd1591 0x2ce61d583a108e9 0xcaa59dc8bb0dad)) (q (w 0x93c1664b3d874a 0x2d061e58ab2967f 0x2d0e2cf82490b0d 0x2a262c18a890b09) (w 0x3125a2c24f1485 0xb8c5504b47800e 0x2d2619d84f49543 0xcaa5a5c41f10c9))) (q (q (w 0x5c2244b4d86f6 0x325a8c33d169f 0x2d5602c8b5380a6 0x1a56482869506e9) (w 0x2196216842310c9 0xb32482c29d0bc1 0x1af42b24b5784ee 0x2d6e583847a96b3)) (q (w 0x2d7619383311595 0x2d7e1c480370a65 0x2c5a5a5c4271695 0xc9c25b4b1786f6) (w 0x87c110862096c3 0x2d9605a812c96c7 0x17825b3c25b0481 0x1a343754b69887e)))) (q (q (q (w 0x2dae1cf89b08dd7 0x1baa2ccc6ed0b31 0x111a132c2650832 0x160a376c4090176) (w 0x2dbe1fe8b6d8b3a 0x9962f682650bcd 0x2dc620580ff08f9 0x26125b9c37b077d)) (q (w 0xf844d943db87b6 0x2616204844687c3 0xb4a1c8c39111c1 0xe7c4df49b384a6) (w 0x2dd611f8584937f 0x15845bbc6bd0995 0xdce1b9851e96f3 0x295a0dfc1bf0a49))) (q (q (w 0x102c5904b7b8316 0x2df619f84fa9643 0x107c2084b7f8316 0x112404f8a749703) (w 0x26c5094b838676 0xd944354b858146 0xccc58d4b8789ea 0x2e2635e85669637)) (q (w 0xb325c5c3d70976 0x2dc09b4b8d913a 0x2e4646882bc971f 0x5c25c9c23f0525) (w 0x2d6425d4b9585de 0x35c2344b5987ae 0x2e6627f8566972f 0x169a5cdc4dd10d5))))) (q (q (q (q (w 0x2b622f7c5ef1476 0xcf42244a3b803a 0x1e6417e8748973b 0x2cba5cfc485090e) (w 0xcec4104b2f890a 0x12445184ba19122 0xbac24889d09463 0x2e9649a84c49747)) (q (w 0x112c226832d14d5 0x7441694ba7888e 0x121445f8b229753 0x2eb626e85329757) (w 0x2c8a5d7c2e30bd9 0x7541694a299452 0x2ece31189a69763 0x5c25dac8410405))) (q (q (w 0x2ee617c8bb785ea 0xb9418782630bd5 0x84410a861884c7 0xb744c08b229777) (w 0x36c06f861c977b 0x12b4254832a977f 0xb3c13582d29783 0x2f162048a129787)) (q (w 0x160a594c4d91651 0x5c25e3c429083e 0x2f2e17f8bc98602 0x2eaa5e6c1d1059d) (w 0x13125e7c14d0432 0x2f1a59ac0e1166a 0x1ac0064bd189ba 0x107c2064bd380ca)))) (q (q (q (w 0x26ae21389aa97ab 0x2f5e23d80a308e9 0x2a1a5ecc17d09ed 0x233c2334a87883e) (w 0xe841c64bdb898e 0x2f7e2998bdd8a5a 0xb32499c933076d 0xd9c00a4be184a6)) (q (w 0x28aa0d8c0870362 0x1612515cad509ba 0x179a5f1c2490b3e 0x6c22445cd8b9a) (w 0x2f9e0be820c97cb 0xb2a5cac2f11729 0x1325f4c2cf0142 0x13608f812103f2))) (q (q (w 0x4aa5f5c0d712b1 0xccc1954bed81aa 0x26c5964bef91c6 0x2fce0a4874697e3) (w 0xb8c4ac86771331 0x2fd648184788cef 0x11da5fbc1730409 0xe1c1df881d006a)) (q (w 0xf5c491899897f3 0x111451d84489247 0x19ae335820497f7 0x220e4d381bb1105) (w 0x2ff6195842708f1 0xc124c0c9810621 0x30060fa8bff84d6 0x2cf2601cb810891)))))) (q (q (q (q (q (w 0x2cf623e847b0842 0x162c2c1826f04a9 0x301e0f98170980b 0x267a497c0b9125d) (w 0x10142c54c09880e 0x160c137858a9817 0x7844b84c0d880a 0x303412a858a981f)) (q (w 0x27b45fe4c11880a 0x88c5d98b2297fb 0x304e0c382989767 0x13d427e81a90319) (w 0x305e33882bc982b 0x306616d81470621 0xcf44db841f0891 0x1fdc1f4871a867b))) (q (q (w 0x156a60dc21b0432 0x19c415c4c1d8756 0x14cc513852a8ce3 0x1b4e3698522944f) (w 0x13ea60fc0b9026d 0xcec27e4c2186ca 0x309619a832a9847 0x26a2613c33b1829)) (q (w 0x2c440c7816d034a 0x5dc0ba89709353 0x269c35e84cc82eb 0x133610e871082ef) (w 0x8024b8c6590c31 0xdac29248419082 0x30ae19d84fa9853 0x30b61b2835d0891)))) (q (q (q (w 0x2672617c2e30eb5 0x267622584470036 0x156a618c30f0e61 0x645884c3383f6) (w 0x6c27e4c359352 0xcd45fe4c378032 0x11225fec44b088e 0x238c1954c39866a)) (q (w 0x30ee00f84fc91c7 0x11ea578caf10599 0x30f6536840f0842 0x80415c81731725) (w 0x29ca5c9c8fd0c4e 0x30fe14c8293017a 0x161a620c421081d 0x10045fa4c43813e))) (q (q (w 0x5cc4dc4c458656 0x14b41d08532988f 0x31262db87b68743 0x312e3c485b90f91) (w 0x2002626c3cf0acd 0x2de2627c7950b72 0x16e43c34b798796 0x24cc2654c518f6e)) (q (w 0x1cd2629c3cb1267 0x315e3968c558b76 0x1c4a62cc2eb0ea9 0x316e3da87670286) (w 0x1cec2db85b90f15 0x31762db87348f17 0x12143a24c5f8e76 0x1cea631c73718c3))))) (q (q (q (q (w 0x319e3968c658b72 0x1e743b480d30e9d 0x31ae24884c698d3 0x1f52636c54b0a59) (w 0x2002637c78d0b76 0x16e43cc4c718b6e 0xf2c1db4c73900e 0x31de10d87ae98eb)) (q (w 0xb3a638cc710fb9 0x30ce1d0852d1866 0x83263cc0fd05a5 0x3e416749df93be) (w 0xb3c5f489de98f7 0x31fe0b881c518fb 0x5c2640c699076d 0x22ac4504c83838a))) (q (q (w 0x1844374c858b0a 0x9a414482b090df 0x2bbc1a142b1834a 0xd9c1af84fa990f) (w 0xd9e26e84fc86bf 0xb2a644c4dd09ed 0x6941064c8b84e2 0x10842064c8d8356)) (q (w 0x3246050829a991f 0x322a649c54f0a59 0xf5c3e64c8b84d2 0x121c3af4c95879a) (w 0x2a5c4ce4c97890a 0x326e20281069933 0x160a64ec2a702e1 0xeda64fc4470bae)))) (q (q (q (w 0x1b2426d4ca19262 0xdbc1da46218c42 0x32961b783b69947 0x267a653c0e3183d) (w 0x3d460f4ca98812 0xcb454f86ac983f 0x61414d4a9f88ce 0x2e0c2ef8b489957)) (q (w 0x6c6018c98995b 0x3e407e800d00d2 0x32be07e82ce9807 0x1fc264ec2ab1939) (w 0x325e64b87530922 0x3e4658c037059d 0x32d65e38a669967 0x216665988590599))) (q (q (w 0x13da659c0391349 0x25ac4ea4cb789fe 0x2f7e0e88bde93ab 0x2a3a65cc1d10a65) (w 0x32340b84a8f8b1a 0xc9419384bc9977 0x254e64b8952997b 0x32fe5f080a30b0d)) (q (w 0x312660c5370ee5 0x32661c4471466 0x331e02b8cc580a2 0xfba1f6c3eb07d9) (w 0xd8e1d383630ad2 0x8bc2b4c22902e1 0xe2c078847a9993 0x14b401f852a9997))))))) (q (q (q (q (q (q (w 0xd540078022999b 0xfc419283f2801f 0xfc61e584c88047 0x5ac646803703b5) (w 0x40e01e810287e7 0x1dc2667c36f08d5 0xd9428d450b8a16 0x80a668c5df035e)) (q (w 0x2ed41864cd390a2 0x6ec6694cd58376 0x33660dd852099af 0x212a66dc4850ed9) (w 0x13da66ec36506b6 0x242064cdf8a26 0xe2c0064ce18686 0x33962ed829899c7))) (q (q (w 0xcaa673c3290719 0x1ce22a4c5490a1a 0x33ae3a18ce988a6 0x324605b8c91171d) (w 0x203a676cceb0e69 0x2ec0064cef86de 0x11141ae8a3c99e3 0x33d601b820c99e7)) (q (w 0xa64149809d04ad 0x33e60bd817099ef 0x142a67dc1d3114d 0x142e3b189090b72) (w 0x33f605b824d0529 0x1dba67fc199155d 0x226644c870b029a 0x34063ca83cb0f11)))) (q (q (q (w 0x132a681c1b50a61 0x52c46c4d058796 0x11744d548d985b6 0x2a1e21f8a869357) (w 0x1cd244cc89918b5 0x65c0074c5b99d2 0x32ae0618caa801f 0x2e8a589c0091625)) (q (w 0x5c64c4ba38296 0x1d400380769933 0x32400480ca80eb 0x3262308b5c80ef) (w 0x15e2065c253197d 0x22ac4cd457985c6 0x2ae600b8ab89337 0x29525aec1851621))) (q (q (w 0x131a52ac84b09ba 0xf343924cbf9176 0xdbc5404ce98fa6 0x34261808c9c9a0f) (w 0x1122685c26b0529 0x5c14c4d0d868a 0x291e1548a469a1f 0x344635c86fb1331)) (q (w 0xa6a689c0e3171d 0x148268ac0b704a2 0x2bbc28d4d178a6e 0xcb44a14d1989ee) (w 0x2bf45c74d1b89fe 0x240c37b4d1d816e 0x160427046f7988a 0x14ac01f81d6988b))))) (q (q (q (q (w 0x2b7c2844d1f8a5a 0x30fc0c2800c95bf 0x1c6c1e787c69a43 0x14b41d0855a9a47) (w 0x321e64384fc9a4b 0x2d6257ec0b715f9 0xdbc2364d278a6e 0x34ae1b785249a53)) (q (w 0x32696c09b0209 0x235c2f54d2f99ea 0x3ac0064d31956e 0x253c37282cc9a67) (w 0x3212177c2ef02de 0x60426f46e5849e 0x12b44da494f9336 0x34de00f80c69a6b))) (q (q (w 0x169243dc87b00f9 0x186c33c44238846 0x34e60e88c7c8cf3 0x28ca69dc4050b05) (w 0x33c30f4d3d880a 0x34441f840cf81a2 0x11ea688c49101a3 0xe2c5364d3f81e6)) (q (w 0x26644bd89a69a83 0xb3c17c8b3092f7 0xdac2984d4385a6 0x351e12782ca9a8b) (w 0x93c582801d0529 0x5fc59882949a93 0x1af44d34d4b803a 0x353e5b186909a9b)))) (q (q (q (w 0x26c25f8c01717e1 0x26c6223844b06b6 0x13ea678ccab19e1 0x354e26f8d518682) (w 0x1692687c0191a1d 0xb4a2d2c24f0486 0x343c0064d55806a 0x34940fb852c9aaf)) (q (w 0x356e05d82949ab3 0xa626aec1870525 0x17aa599c2951666 0xa62547c469151e) (w 0x3fc4ef4d5f8186 0x358e0608c129ac3 0xb3265dcc8b1975 0x2d5c50f42f785ee))) (q (q (w 0xec01f89a496af 0x359e5c1800c9acb 0x2fa26b4c43b0259 0x9141494be9838a) (w 0x35b62d887e69ad7 0x207c6b7c0d30ea5 0x16c43d24d718256 0x6ec36988969ae7)) (q (w 0x6ec06987588da7 0x190446982b90576 0xdbc3f24d759ae2 0x13b41dc4d778f8e) (w 0x35e62d887fe89db 0x3846b7480b9016 0x35ee1b789f29adf 0x1cd42d985b71005)))))) (q (q (q (q (q (w 0x16d42dc88029afb 0x2d439a4d7f8e5a 0x16c42da87909b03 0x360e0a487068f23) (w 0x1d026c2c5b50e59 0x36263a18d878b52 0x361c40b85b50f2d 0x36362d487fa9b17)) (q (w 0x3843a34d8f8ff2 0x36043964d9181ae 0x1e4c65287889b03 0x80c442881e9b27) (w 0x243e48782029b2b 0xeda3fcc5a90ff1 0x1eaa34fc2030d3e 0x32fc3344d978b52))) (q (q (w 0x366e06b87269b33 0x10144f689b108f1 0xd741b288e49b3b 0x341c38cf286bb) (w 0x23942c384ef013a 0x2dac21686fd1a7a 0x36744d2835d0656 0xd76202847913da)) (q (w 0x11ea679c85d07e1 0xdc01a85310bea 0x31141694d9f8716 0x29b408081d50a66) (w 0x368612485a2988b 0x27ba649c1cd1925 0x2dc420582d30a52 0x175450f4da381fe)))) (q (q (q (w 0x7346a34da58dca 0x36a621488a09b4f 0x4da6d5c4051571 0x86c1884dad802e) (w 0x36c605e86c29b5f 0x36ce1288c430529 0x156a621ca731885 0x66428443af875e)) (q (w 0x1c343dd4db589d6 0x227c3dc4db792fa 0x14dc66c4db9901e 0xbc40e58d4699b3) (w 0xbac2448d309b77 0x36f612785869a63 0x26ea6dfc09d088d 0x2e4423549bb82de))) (q (q (w 0x370e0dd8d949b83 0x2ca6e2c48b0d19 0x216409b40b385ca 0x16561e8859490b3) (w 0x28126e3c253166d 0x122c3484dc98076 0x16345ba4dcb891e 0x37361c5853296eb)) (q (w 0x266c51d81d51409 0x93c4f78881160a 0x288a440c6e5143e 0x123c6e24a0588aa) (w 0x19c633882009447 0x18826e2c56f19ed 0x295a2c7c58f0b2e 0x5c69745978312))))) (q (q (q (q (w 0x2b7a310cc13030e 0xd4c2654a57833e 0xa4a6e7c3d50ac2 0x18863108c13013a) (w 0x61c68c81ad035e 0x17342624dd18c9e 0x35526e9ca230b9b 0x34cc1664dd5839e)) (q (w 0x17142f44dd7913a 0x2b1629a8ac49bb3 0x76a2a3c3990a8d 0x121426441db9376) (w 0xcbe349832e9bb7 0x346c1dc461f8c3e 0x1a345118ad28d27 0x1b7c2b0859507aa))) (q (q (w 0x14146e945958df2 0x141637c85950abe 0x1be428288a302d1 0x336436b87051176) (w 0x261a109c2130a6e 0x3112282c2cd1216 0xe1c51d455f8716 0x228e1c28a348b2b)) (q (w 0x32fa51acc6d02e1 0x17ac4b087010b96 0x17142e18ae492c3 0x29e4292496192c2) (w 0x2b4e3378705057a 0x34572c0191395 0xc6418f8c7c988b 0x37606e8614997f)))) (q (q (q (w 0x137466fc17d19bd 0x151632485449a37 0x374e2c588ab0819 0x2a3e37d8937151d) (w 0x4aa6edc3d71bb5 0x34c15d86750c4a 0x121457b4ddd85c6 0xf446a74ddf81c2)) (q (w 0x28063558a009a9f 0xaea6f0c487172d 0xae26f1c30f04fa 0x214433782010506) (w 0x9f413f86709bcb 0xb746f2867d113e 0x36606c80dc8ce3 0x269a06ec4850bd5))) (q (q (w 0xd442844de5843a 0x7940f485650ac6 0x37a644282029bcf 0x37ae24280e1151d) (w 0x321a6f6c36f1b81 0x23c46f54def89ba 0xdbc52f4deb81c2 0x37ce0e485309be3)) (q (w 0x7b60f681f70a61 0x86c1888cd70cf9 0x6ec15c4cd785ba 0x59c12f86dd1beb) (w 0x17ac1cb84190dd6 0xd3c33786fb0bda 0x2eac597867d0cfe 0x59e24282dd0622))))))))) (q (q (q (q (q (q (q (q (w 0xaf415c809316cd 0xe5e0c386208127 0x293a310c5a90fbd 0x91c2d147df835e) (w 0x37de2e48562949f 0xa4a6fcc01101b1 0x26526fdc26b04e2 0x5ec67b499586de)) (q (w 0x37fe27582049bfb 0x305e0dd8c17112d 0x38062d685b3102d 0x380e40c84850fdd) (w 0x2be2702c85d0995 0x7bc1824af9839e 0x81a703c2cd05a6 0x1902442c12d110a))) (q (q (w 0x10e45164e09951e 0x2a72516ca1b098e 0x28b65168433086e 0x21e44988d690771) (w 0x24f254ec6c10d6e 0x2a742658437086a 0xbb633c82ec927b 0x1d3a2a8c5510a61)) (q (w 0x7342a8467985d6 0x382e10c88b0953b 0x325438a83cb0e41 0x27ae06a89ea8e2b) (w 0x169264ac51309f5 0xa8c3964e0d885a 0xa8e15187309c1f 0x2bba6c0cd810e51)))) (q (q (q (w 0x121c4f54e118306 0x384e10c897893d7 0x28fa542ca850c85 0x1af41f84a3f8436) (w 0x1af45034e15947e 0x2e241f84e1787e2 0xdbc50a4e198796 0x1c9424287189c37)) (q (w 0x336e66d87789c3b 0x387e3ad82eb1029 0x38863ad80d50fd5 0x388e1f888bd10ed) (w 0x28b2712c47f0991 0xf345e74a2d81c2 0x1f1406b874e979f 0x33de0c08cf69c4f))) (q (q (w 0xc4c0b9829d0531 0x16bc3ae4e29840a 0x6045824e2b8e92 0x38be4a885629c5b) (w 0x38c600380090209 0x38ce18788771c3d 0xbde0b88b3105ed 0x42600380090211)) (q (w 0x203271ac2191b85 0xbc1ba47838f06 0x9fc140894a86eb 0x19f414386629c6f) (w 0x38e62d487ce8cc7 0x208c469867d1bc5 0x69427b4de38c82 0x38f607a8a829c77))))) (q (q (q (q (w 0x188670086210fc1 0x1dd23f0ca8309bd 0x142e27f850b1682 0x1f32541c485100d) (w 0x1f8a700c7cb0a6e 0x16ac3b848ff91fe 0x12143f44e3f8eee 0x7e408f4e41901e)) (q (w 0x145419543038606 0x390e1928b9a8a2b 0xafa722c13f0e99 0x34c09542bf8376) (w 0x1d4c09f8d709c8f 0x2032724c7a10eda 0x2fb2725c7ab0376 0x1e32726c4871186))) (q (q (w 0x1c22727c7ef0b5e 0x1fba728c13f0286 0x203440c875d17d6 0x2fb47244e538f56) (w 0x1ea40dd88089cab 0x1c9444187209caf 0x206272cc7110e3e 0x1de272dc7990b5e)) (q (w 0x1c2a285c7730a16 0x1ea25f9ce5117e6 0x39543a544cd899a 0x1eaa72acd711ca3) (w 0x6ca72ec7850b5e 0x14d44754e5f82e6 0x4ec3aa48eb836a 0x398e2d687d09cc3)))) (q (q (q (w 0x297c70e8143103d 0x1cc2732c6af0c4a 0x5143944e67828a 0x1e542d788129cd3) (w 0x39b62d987409cd7 0x21d439a4e6f8e6a 0x39c6696829490eb 0x1ca4739c13f0e4d)) (q (w 0x39de04e8d369ceb 0x39e6388881f0e31 0x39ee3d4881f0fd5 0x132439983cd0e0d) (w 0x1c8c2d687169cfb 0x3a062d687349cff 0x1f563ea85ad0fdd 0x1c9a731ce630f85))) (q (q (w 0x7cc56a4d839b06 0x39443b24e83975a 0x23cc248875c9ca3 0x1f4a742c4310b5a) (w 0x39f2743c74f0922 0x38e43e84c6198c2 0x39f609687289c73 0x1cfa744cbed0ebd)) (q (w 0x13243998e8b8796 0x1c1c0a187289d1b 0x204c491880c9d1f 0x16dc4034e918e46) (w 0x16b43a84e938fc6 0x2fac3ed4e958eba 0x1e7c47987d50ea2 0x1f4a5f5ce530b5a)))))) (q (q (q (q (q (w 0xa2468c4e539c02 0x222644487dc9d2f 0x19d445d84c50796 0x254c3ec892b17d6) (w 0x38042f64beb8982 0x10bc0544e998fa6 0x31a217c11d0246 0x290c14982950316)) (q (w 0x56411a83209d37 0x349e10e8d26846b 0x369a440c4dd1101 0x39dc27e4e9d85e2) (w 0x60426e82990526 0x11f42c08aa49cef 0xa3c6054e9f88f6 0x137468c8ad10cda))) (q (q (w 0x844cf4ea1880a 0x3a32751c2990896 0x33423f812910b6 0xe442dc47d08ea) (w 0xa546ad80ad001a 0x3a32752c405152e 0xe044fb847f10ba 0x101454b800d10b6)) (q (w 0x13cc65a4ea784a2 0x2b414c89d70896 0x182c2028ea51d4e 0xca421689f69d4b) (w 0x338c42d4ea79142 0x3a8c05680c30176 0x29cc6b28d2490b7 0x2a5c26e8a4b0532)))) (q (q (q (w 0x1014155816b0302 0x216e20282ab10b6 0x338e1eb821d1105 0x290c14c803514e5) (w 0x21944504ea9831e 0x161c1288b2c90cb 0x182c7508ea910ca 0x183c1c28a37134a)) (q (w 0x2fe40064865880a 0x284c19d8a750176 0x29cc6054a37952e 0x19b437e8d3d1282) (w 0x28dc26f8a67178e 0x219620288650c16 0x21e472888311c91 0x13044a98e8d0d82))) (q (q (w 0x39e410e8e7a9c93 0x1b0443c8e549ca3 0x395626089531d1a 0x17ba73ccc610e6d) (w 0xa542c284431c86 0x39e2721c4dd07fa 0x2f2c190485d90ba 0x21740ac894b041e)) (q (w 0xa5414980ad02e6 0x8d618082349797 0x13f2180c4f30895 0x10a42c44e7b8886) (w 0x39ee2c08e7a8853 0x132c27d83c10361 0x1ea2754c44d0882 0xf2c40a87eb1bd6))))) (q (q (q (q (w 0x3aa4222832d0772 0x234c34e86b71cf6 0x1904321882305aa 0x1140ac812d0642) (w 0x1ccc7248a73046e 0x2b4525860f10ba 0xaac0c082990186 0x21c4ab88a69d53)) (q (w 0x6d47248159008a 0x69c26f82070c1e 0x5b4525899b02e6 0x199c42e823702d6) (w 0x231a453c12d0c86 0x33415d87ad090a 0xff42158a3c92af 0x255c08f80a9064e))) (q (q (w 0x564022832105aa 0x183c7468e4908fe 0x234c35b88a7047e 0x8dc09686411046) (w 0x30c05d885d001a 0x3aa4155816d015a 0x3944102485d8c16 0x39e436088fd10f2)) (q (w 0x22944238d0c914f 0x229c0ac8045010e 0xff4006860f1caa 0x5cc0d3817f0346) (w 0xa5414c8ea304a2 0x3aa415584c110ba 0x3843f840458c16 0x217c42741a78f5a)))) (q (q (q (w 0x2d4a42ec4cb0976 0x112242fc0bb0186 0xcec2c088a7970e 0x253c52549579426) (w 0xd4510494f82da 0x352439a8d5b001a 0x292e1278e9d193a 0x13cc0c5884d0895)) (q (w 0x5c46dd89e51396 0x1cd4305899b09be 0x21361278a4b05de 0x19de24880d30ced) (w 0x200e2d485ab1005 0x217442785ab0e45 0x217641186b70996 0x1c8a23bc0f108ed))) (q (q (w 0x37743ae4a4b8b52 0x2042686c7ab1032 0xcec4534e498b52 0x1eb40dd880e914f) (w 0x23742ca88e09ca3 0x2e1c435886914ea 0x165668c833b1692 0x205e40b85b11009)) (q (w 0x1bbc58880211351 0x21ae0b68cf690d3 0x3812401c803102d 0x392440948178796) (w 0x204a67bce390796 0x16c44004e058b52 0x1f3a408c8111c93 0x32823e7c7c90b62))))))) (q (q (q (q (q (q (w 0x1122650c6b7079a 0x16c44034e558676 0x3aa60ea85329d3b 0x2b6e2238adb0895) (w 0x32755c3351551 0x3a5c6424ead963a 0x179c170858e9d2f 0x1bec66c82171332)) (q (w 0x1aec35c870512a2 0x3abe29b84c70d6e 0xa5251bc405146d 0x1b9242fc85f12ae) (w 0x273a758cda709be 0x39d2759c01f0882 0x244217fc17105fe 0x31a75ac4bb043a))) (q (q (w 0xa542c5800b1c86 0x349468f824703ae 0x137468c818b02e2 0x1c9c11f8ddc9c87) (w 0x390c0b782351336 0x34640b98eb50e0e 0x1d1439781ff09ba 0x3a9275ac60f0e7e)) (q (w 0x2c841238e9b10ca 0x121411a873702e2 0x3abc383872708fe 0x3ad439e8ce30cee) (w 0x1d1439784e503fe 0x183c39f860b0e86 0x308c42d804490cb 0x1160c084dd1cee)))) (q (q (q (w 0x16b439a8a371d49 0x1cf475784850e6e 0x1d0c2728865008a 0x1d14307873f0c16) (w 0xf2c399485b8e5e 0x1b7c39a89a710be 0x5cc10088510b5a 0x1cf410782930376)) (q (w 0x5c47218321048e 0x1d143a181ff05fe 0x4e4307873f0e5e 0x6c217fce75046a) (w 0x347c0eb803306c6 0x39dc6928c2309ee 0x29920d8c18109ba 0x1cd466c85e91cf6))) (q (q (w 0x19bc2d689930df2 0x1cf429b8df50ce6 0xc8411f82d50362 0x60411b82990526) (w 0x39d4383823505fe 0x1cfc42d81390286 0x7fc39787450e86 0xd8e307860b0982)) (q (w 0x216e3a580d50f41 0x3622432c5a90e85 0xd8e1b18a378c16 0x3a0c39b836b1cc9) (w 0x15947218ea10dce 0x50c1eb821d008a 0x1cfc39781ff0e0e 0x3466685350c1e))))) (q (q (q (q (w 0x182c6768b1d0dda 0x13741b1844d0982 0x390c11b81b0808b 0x182c022823502b2) (w 0x11630784c103fe 0x6c65c18a2f11c1 0x28da532c60b10c9 0x15cc3754045808a)) (q (w 0x17ac62d841b04ce 0x18ec37d81b1021e 0x19041e083d107aa 0x33cc0948af70e66) (w 0xa4c14a818b015a 0x34c1718ddd047e 0x11473987270922 0x130439787450e7e))) (q (q (w 0x1163078363089a 0x1cfc39e8ce30e0d 0x2f2a0d8c72f0e8a 0x5c417f8ea5048e) (w 0x8d42608ced10be 0x1cbc39f86770e4e 0x182c0d887450e7a 0x8d6307804506c6)) (q (w 0xb546fa85c30d7d 0x8dc4a78321047e 0x14dc3938159046a 0x1cfc39e87430cee) (w 0x182c0d8872f0e8a 0x36241b1860f008a 0x16c43a040458c16 0x24c4276820482b3)))) (q (q (q (w 0x6c637486df11fa 0x210a11ac21d189a 0x3432022c60b008a 0x269a11bc75d027e) (w 0x114394426787ae 0x85c1098202808b 0x1b6438288fd0dbe 0x1cf40dd853719b2)) (q (w 0x1d0c74b84d909ba 0x1cbc3a282ab055a 0x20d4022860f0e7e 0x361c02282ad0e86) (w 0x181402282ad0e86 0x84e10e8b8a808b 0x5c210bc60b0e85 0x38b442642ff9b76))) (q (q (w 0x7fc2d485ad0e82 0x85c41a8217008a 0x361c2d6884c86c7 0xd8c155821703fe) (w 0xbfc0064045808a 0x93c440894f05de 0xbbe4548202842f 0x11217fc5b10e75)) (q (w 0x16cc3b540458c0a 0x1ffc2db87da86c7 0x2e4c4d38c2e8837 0xf5c3ad44ed8376) (w 0x26643f545c38e12 0x1d5c2db87508cef 0x16dc49187168d7f 0x1244171841b18e2)))))) (q (q (q (q (q (w 0x2c3238bc84f0b86 0x31c435f87518a6e 0x1ea238bc7170836 0x1c5c38887a71a4e) (w 0x360c2608ced1d26 0x1d6c10e84ec8e2f 0x201a276c7090eb2 0x1a3a3b5c8190b56)) (q (w 0x213639b8de111a2 0x355a276c5c309d9 0x379242fc13701ca 0x1c8c409880d12a2) (w 0x132c47985ad0d76 0x217c06088749153 0x182c0228a9102a2 0x1b045628b9290bf))) (q (q (w 0xf5c10e82e3161a 0x1c8c3ae8813098e 0x248e3cf85ad1d0a 0x62c562c98d0019) (w 0x137454880c10532 0x33b449188f2961b 0x183c2608b0d0e6a 0x217c6c1860b008a)) (q (w 0x3a8c4db88e89247 0x262c1004b0d8182 0x1c624c5c21d16b2 0x262c3888709172e) (w 0x1b0435b88fd119a 0x10142c08953098e 0xa640b98b0d07ee 0x1f6442980c1052a)))) (q (q (q (w 0x182c0228a910982 0x183c491885f1b06 0xfdc11f884c9317 0x304586829513ae) (w 0x1d14393872f19da 0x1304491898b089a 0x217c30580451522 0x248e03488e8909b)) (q (w 0x11439a88a90e2a 0x262e3078d830c16 0x37d43f480cd1b39 0x13b4171868f0576) (w 0x189c14a823f0e5e 0x3944371881489db 0x23f44a884ed0e4a 0x1c5426586c10d76))) (q (q (w 0xa5414c895702e6 0x2a44305898b0182 0x213442f8d83008a 0x212434744ed8c1e) (w 0x8fc4ab87371cf2 0x33b4060829513ae 0x11343a287270e5e 0x183c02284c109da)) (q (w 0x13b642f8d830c16 0x1a3e34788d1172d 0x254c39787270e6e 0x8fc1fb84050ed6) (w 0x304336829514ce 0x2134276871709be 0x183c02284c110be 0x30fa276ca370c16))))) (q (q (q (q (w 0x1cca336c00d0316 0x1b8e2608ced17d6 0x13b402a8a911555 0x344c55544ed808a) (w 0x1dae0aa871780aa 0x32276c4ed146d 0x212602281511a26 0x3940188d09085d)) (q (w 0x21360a88d13054e 0x217e27682ad10e9 0x1fba4abc4dd1d2d 0x233423487e70b56) (w 0x13d463184c50d6e 0x113466883f70b02 0x1c5443a84491572 0x6400d829b0c1e))) (q (q (w 0x1a409b80cd01d2 0x5444268849017a 0x212627682ad008a 0x112c56d84f30851) (w 0x213607d8d9c8853 0x13e24c5c5ab1019 0x26dc7534a378b02 0x13b256dc4051a76)) (q (w 0xb8c7484b0d863a 0x170c47985ad1d0a 0x1cd44ab872f1152 0xaac15684c119da) (w 0x183c27688491b06 0x1cc5c2800c9153 0x326c54b4b8b806a 0x4dc01a8b8b0012)))) (q (q (q (w 0x1140ff88a90182 0x3242454cb0d1092 0x325c9c009031e 0xd40838bcb9b56) (w 0x2e4c3ec80c1026e 0x7fc4248b0d1152 0x13b415582ad008a 0x3407b8b8e820f)) (q (w 0x554424c055009e 0xca42aa86e29153 0x28c2c3805d1142 0x7740068251171e) (w 0x22a40aa805503fe 0x255c02281070ed6 0x13b415682ab0c1e 0x7760228107009e))) (q (q (w 0x102437684291921 0x7740608aad04a2 0x55427682ad0982 0x2aaa0eec045020e) (w 0x55402a81dd1726 0xaac02281ff020e 0x2a843f7410789da 0x3045c5813683bb)) (q (w 0xc45e4842e8853 0x1556689800d01ca 0x7fc58984290c41 0x41c27682ad008a) (w 0x2e4c61a46e3961a 0x1b8c3ec876b8182 0xab402281ff161a 0x1b8e08384ed0556)))))))) (q (q (q (q (q (q (q (w 0x15560aa80550aa9 0x2e92454c2ad0c41 0xcb42268e3919ee 0x28c5c2844b088e) (w 0x4dc49789530ed6 0x155442f80c1155a 0x41c37181550c1e 0x13b415382ad0556)) (q (w 0x41e02284c103fe 0x36da0aac1fd075d 0x27441e41fd83fe 0x13b61218b56875f) (w 0x310a2aac2531b45 0x9c468546e38012 0x20f60a08e0a8ed7 0x160a42fc1631bcd))) (q (q (w 0x4fc4f5492f89ba 0x27ae0a58a3092af 0x4da09fc13f1c99 0xb32518cc1f1806) (w 0x93c14a81310632 0xca41c74131863a 0xe3e4ae840f0842 0x4c4207c60b0c41)) (q (w 0x253a098c045020e 0x345a280f91442 0x2a446a4824f042e 0x1140ff840f0c16) (w 0x103e4548217820e 0x216407a8db10019 0x93c64e82f11b76 0x1140988217081e)))) (q (q (q (w 0xc641674131820e 0x934687800d006e 0xc7409980c1052a 0x28c40988107008a) (w 0x11409880c1020e 0x3ac471e82cc842f 0x327415682f11b76 0x85c12789cb052a)) (q (w 0x11408381310182 0x1c642438708808b 0x4c63028044820f 0x355a10bc8cf1d19) (w 0x30409b80351a3a 0xbc629b87f4855b 0x1c7a098c1310e71 0xc660dd8e57043a))) (q (q (w 0x1fc43af813b17d9 0x1ca2207c7790e4a 0x184409848a99422 0x220e1e788828263) (w 0x1f9a4a7c1fb1a49 0x2462508c75701ae 0x61c68c491982f6 0x2a8611b87769463)) (q (w 0x1dba586c3970e55 0x2d5e5f9871b1cc2 0x325c5c485098d 0xcb45544b939a96) (w 0x2e961eb8e1c9553 0x28f25e4c3fd1479 0x296e2028a5b136a 0x16525f5c16d1bf9))))) (q (q (q (q (w 0x2d2461188a70352 0x220e10e88828b2b 0x2a3a453c40508e9 0x34c15d4bf38912) (w 0x326c55c4c0385c6 0x1622617c0350012 0x94422584f31b52 0x342048c910dda)) (q (w 0x30409b8035185e 0x334451b829a8b13 0x2ae457a818b0682 0x344c09b80e5001a) (w 0xcaa51bc0c1055a 0x24c43494ae195c2 0x1c5439986b71c32 0x1a4e39f87f91cf2))) (q (q (w 0x16261568a370b11 0x5e23fcc6fd14cd 0x192c12086550006 0x81c0f2825d0326) (w 0x6ec44b82bf057a 0x190432188d30cce 0x1d843b9400381c2 0x79624387ee8327)) (q (w 0x333a12ec1b302e1 0x35c24383f1119e 0xe001881e8ec3 0x1caa467c24d1ab5) (w 0x22cc65f41318262 0x31fa51bc31d1a1e 0xc54155831b054e 0xa4c10482ca985f)))) (q (q (q (w 0x826112822b1662 0x28dc12685050529 0x82610483211a1e 0x33d41498a730531) (w 0xc5c5ca8d0f02f6 0x8260988c2f0412 0x356a282c0650e29 0x277c6594a3784a2)) (q (w 0x1a4c5504b959aca 0x156c1d5847b192e 0xe408e853116ae 0x74c0328031006a) (w 0x1844302800d00c2 0xc7c107823f0412 0x9b418b8231044a 0x274445824709c6))) (q (q (w 0x374414983971826 0x210c3078131030e 0x4740618620823b 0xe5c609888b048e) (w 0x210c09881870526 0xe5c44582471b1e 0x184442181870526 0x4fc393411d8262)) (q (w 0x5542178e3f0fda 0x71c67d850513be 0x321464e84df00a2 0x33d45ca80610512) (w 0x4c43078605001a 0xc5418e831b054e 0x55640187d9023a 0x1024376825115b9)))))) (q (q (q (q (q (w 0x1f644018155038f 0x2ec48a41558c22 0x5560aa8742844b 0x16ac71f881f0fcd) (w 0x1124202844d10ba 0x5c58887d91932 0x19c747801b0012 0x61402b872f00d6)) (q (w 0x183c10481550262 0x42456d87d88463 0x7c411b84df085e 0x8c40b887770392) (w 0x2c4414d8067047e 0x240c28017041a 0x824098860502aa 0xaac18e831b054e))) (q (q (w 0x3a020aac11d062a 0x7242718611038e 0xc6c0c3820d193a 0xaac09881551462) (w 0x3a020f8c60f023a 0x5c14d8581152e 0x138c67a81f1001a 0x61c1068c9d0392)) (q (w 0x4c40aa8a310636 0x1d0c307811d0556 0x7c6308883702ab 0x3414d8581152d) (w 0x138c32281c713ca 0x28c467a820d0392 0x5540b881f1030e 0x474153831b0556)))) (q (q (q (w 0x47630786110262 0x4c67338e690ecd 0x137c0aac4ed1335 0x272a0f8c24f1442) (w 0x7c2104c24f1386 0x53c5c7423181f2 0x347447a8c90846f 0x93405d89c48513)) (q (w 0xaae1c28bd6854f 0xc5614d80a51621 0xbda18bc0f116b5 0x375218dc2cf05f6) (w 0x72c17b431d849e 0xcc447142f78636 0xc7e07388588637 0x14160da82d512f1))) (q (q (w 0xc42349c2d3059a 0x1a1443b47ed9082 0x21765bb85669083 0x217436085c91081) (w 0x21da420c21b0996 0x171c2e585670c46 0x16ac3db488b8436 0x23d61c28a2691c7)) (q (w 0x1cd248ace450ecd 0x114e2268453088e 0x11ac23484150d29 0x1a560e98dcc88d7) (w 0x172618985c90acd 0xb4a4e1c0bb1655 0x1d1a550c1d1049a 0x245648a814b028a))))) (q (q (q (q (w 0x2b6e3d781450ed1 0x2b763db81450ee1 0x23025bbc0610019 0x492274c4e909d6) (w 0x94459b426d84da 0x2a86550800c9183 0x74426f860102a9 0x25820aac24f05a6)) (q (w 0x2e3e2428b3785ba 0x8be117817b0419 0x2932617c11b02c1 0x1bbc4d44a4d814a) (w 0x7c60f8800c987f 0x16ac3db8b37100d 0xf6c1df4c43910e 0x1f04248874c87b7))) (q (q (w 0x310c54187e698b7 0x28c2c54a838b56 0x5343834c438142 0x31fe37e84b498c7) (w 0x37aa64bc037195d 0xaea64dc8d305ba 0x1a0c33a830f10ce 0x219e11f8df48ceb)) (q (w 0x352264ec2db0e4d 0x8422446e58dca 0xa5c5998256995f 0x146c668816d02d6) (w 0xcf420889b69667 0x334414b433d8012 0x1046611858109f6 0x162a659c1cf05a5)))) (q (q (q (w 0x2bc265fc2510812 0x40461e4af1849a 0xe0423a4c3d8016 0x338e203886c99b3) (w 0xaf2604c0bb1811 0x86c4734cf78c4e 0x81439548e790ee 0x344f28a9499f7)) (q (w 0x101c4c84a9589c6 0x336666c89f69323 0x2432684c21b0ac5 0x1e72685c24f01f2) (w 0x34363b4874f1806 0x34764fb838b08e9 0x10a2435c7df10d5 0x7443954429955a))) (q (q (w 0x349e1c38c3c9a4b 0xe426abc33f0019 0x2a926b2c8e1073e 0x26fe37e8a67137e) (w 0x1e146c1c3cf1765 0x1e643c487930e1e 0x51c3834d8f8f2a 0xca420089f69b47)) (q (w 0x36de60f800c9b63 0x1c9a4c2c0b91309 0x88c4bd4da39b46 0x2ba607d8ae89b77) (w 0x23926e6c2eb1331 0x37343d64de5984a 0x379e3a587a70f52 0x21626fec9450e5d))))))) (q (q (q (q (q (q (w 0xbac3934e0b922e 0x3405f8be49c5b 0xd661ac844497cb 0x2a2311c6230619) (w 0xe9c2954e3d8132 0xa8e15187869c87 0x1fc2722c1bb0e79 0x393640787d3199e)) (q (w 0x39863c285b90f49 0x11a433bc6770fd1 0x393637d89371c9a 0x77c352819b0c35) (w 0x10541fc8b2304c6 0x2d3a0efc30f0bd6 0x86c39f43f98036 0x1a9629b8d068c37))) (q (q (w 0x1ecc3dc87af0f82 0x1dd25a7c7bb0e9a 0x1da43b987470d4a 0x2540ef46a58eda) (w 0x341e15e8e4d0576 0x19f437d88d3128a 0x35bc6b886411046 0x4f43844e658d4a)) (q (w 0x16bc4064e738282 0x39de07084689ceb 0x39ee3e885ab0f91 0x3a0e41886ab1ced) (w 0x203440482dd0549 0xdbc37d867d0f72 0x20c44f986411046 0x1ac443c812a854b)))) (q (q (q (w 0x2b422383f71cee 0xd12152c0e1054a 0x27ce060844907f2 0x3a163c685b90fcd) (w 0x1322748c1390991 0x3a5e3fe87c1029a 0x1f1a747ce8f0e71 0x5143dc4adb95b6)) (q (w 0x5143d94e9b8fea 0x3a9609887389d43 0x36ea73ace750f25 0x1fd438d82dd1a46) (w 0x9026ddc7b50fee 0x87c12d8281011e 0xc3c41882bb0336 0x1a1443c86271646))) (q (q (w 0x38416e8e990e06 0x1da43e687c50f5e 0x297c46b899884b7 0x1fd46bb876f05ba) (w 0x35de3da87f70fca 0x3a9e05686af0ce9 0x1dca750cea10ed9 0x23346674eaf9d36)) (q (w 0x39967328b4e9d63 0x233437c89991cd5 0x1be44cc873e9d6b 0xdbc6c88dc09d6f) (w 0x35c1718dc09d73 0x333c39e4ebb86de 0x1eec1e581769d7b 0x14fc2cc4177965e))))) (q (q (q (q (w 0x3742f6819b082a 0x105616e8263163e 0x1eec4cc85370de5 0xdbc2338177082a) (w 0x23343608685199e 0x1ae437d86b70e0a 0xb7433b4177898e 0x2afc38044158f66)) (q (w 0x1fac20a83cb0cef 0x1f4c56d825a882b 0x297c5c7876684b7 0x1adc466836f02ee) (w 0x2440ef4abf898e 0x20c473b82dd057a 0x2afc3b987b901c2 0x21e431388cd0df6))) (q (q (w 0x1b0435b86b90d0a 0x19dc4cc41df898e 0xb740a287750796 0x1d9c1e58b348cef) (w 0x3abc1b786770f76 0x77e260841503be 0x13063f58df10ee9 0x23341b786f3199d)) (q (w 0x8a439546778e0a 0xeac37e84bc8453 0x3aea55fcaf309ba 0x6ec75c4b358376) (w 0x207c11f8e089be3 0x1dcc3ac813d1aea 0x35d616e8d911be2 0x37c60dd82dd1c25)))) (q (q (q (w 0x59a704c8f1151d 0xfe40064167971e 0xc9419384b49d5f 0x3aee0dd8e129d73) (w 0x37d42928a8b08cd 0x2334337836f0376 0x59c3fa45258e0a 0x15bc591867d0a4a)) (q (w 0x13c5f2416785ba 0xf3465084c89517 0x16bc63087fa97cb 0x383c58f86831176) (w 0x26144374c618e5a 0x1c6c5c787229943 0x1cac0b38219155a 0x26142ae847f1942))) (q (q (w 0x1cdc30387330c1a 0x1576631873882cf 0x318e40687831bd9 0x26140b38aad0ab9) (w 0x29ea0b3c7310c1a 0x2bcc29583450b02 0x108425a83ab073e 0x3ae406084470892)) (q (w 0xd146308736868b 0x261430686071516 0x2a2c2ae416782ce 0x1cc44c2860d02ce) (w 0x1c920b3c7450c1e 0xd163fe8ce91d2e 0x29ee3e389610fa1 0x2bcc26e83ab18fd)))))) (q (q (q (q (q (w 0x23c647885869517 0x19f433f866f1c11 0xf34461812a98c3 0x61c58e8d2e98ff) (w 0x35ec7538cce9943 0x34be07087f51242 0xa0435786750f2d 0x35ec6678b1f015a)) (q (w 0x258464d880d0cfe 0x1ca40708a7b1a5e 0x8cc6504a7b85ba 0x6ec37687f30e56) (w 0x37043fd89210b56 0x3a6c070814506de 0x29ec44c8adb0e52 0x207a53dc47f05ba))) (q (q (w 0x333c35888790262 0x1ed43b387b901c2 0x181c23f8a7b0f5e 0x3845c88e7694f7) (w 0x382616e8e3f1bdb 0x3824471c8e30f7d 0xeac1cf8531036a 0x28f41fb8421096a)) (q (w 0x3ae423f8a7b1516 0x29ee303860d02ce 0x1ecc7508b370fdd 0x11fc3038a7b0fca) (w 0x1fe20b3c1670c1a 0x183c0b347f989b2 0xb7474c41678e8a 0x360c3914a7b8f5e)))) (q (q (q (w 0x39ac6c785af101a 0x162259bc2b5123e 0x2cde15a8b3709a2 0x51c38f8eb5199d) (w 0x39d26c7c2dd01ae 0x12b457083f71536 0xb746c78e2b0952 0x4e42c4891f1cd6)) (q (w 0x59c39982b5166e 0x12b46124b3788fe 0xfdc71584450952 0xdbc29b8a9b1502) (w 0x247c73582dd1cea 0x55c2c44c2588fe 0x1ccc61282b5166e 0xfdc570458982ce))) (q (q (w 0x12a425682dd1536 0x1a943ba87670ee6 0x59c23f87330b12 0x10b412c85a68b13) (w 0x2541fb85870482 0xaec73b81b9047e 0x189c4668b01057a 0x16bc38186f90d0a)) (q (w 0x1ebc3e88a7b05ba 0x15bc23f87cd0f96 0x39cc73241b981c2 0x1c1a120c1270ade) (w 0xd2415282598282 0x90425484ad0656 0x9060b3847f0862 0x11fc6ba8cc50e55))))) (q (q (q (q (w 0x1124056812e854b 0x39343208bc1066a 0x12a42568ae107ee 0x11fc16e8241054a) (w 0x2c74070812702ce 0x644518412f8dda 0xb8426c858f0e56 0x2a6c28f89950bce)) (q (w 0x23341fb89930df2 0x14dc6678ae10d5a 0x1ee425484ad06de 0x4bc5a787bb0f7e) (w 0x162407081b9184a 0x4be0b3847f09ca 0x236a0dcccbd13e5 0x6e40a9813707f2))) (q (q (w 0x2dd42f541b98182 0xb7447142418576 0x233431386f90482 0x38fc0708e770d62) (w 0xfdc20488210372 0x4bc26f86fd14ce 0x328a097c73708fe 0x11144988241865a)) (q (w 0x2a6c4cc83f70df2 0x39ac73a82a58796 0x4bc30945899242 0x1a96308812f82ce) (w 0xd4c0ce85cd15bd 0x1be42628561134e 0x14dc33b86b70dbe 0xb7c17083cb09ca)))) (q (q (q (w 0x24844108e6b1cea 0x1a94399811d0b12 0x1586097816708fe 0x15842c4c11d1c9d) (w 0xdac314412f825e 0x171458f456187ee 0x1ca4342813d1a62 0x10245cb81b90d62)) (q (w 0x20843ab87b707ee 0x11fc65e8abf147a 0x15820dcc12f0b56 0x2bcc5708a2b0a6a) (w 0x12a4256873b08fe 0x59c09785ab0372 0x5bc147899a8ac3 0xcd42ad8aef0892))) (q (q (w 0x1edc5e08af309ba 0x12b42b082dd123e 0x59c09785ab0372 0x261455641b98e86) (w 0x2a0c0a68add0e3a 0xad42d587f30f6e 0x158635c83f0829b 0x6e4545814d0e85)) (q (w 0x6e6308814d825e 0x6e4545811d1041 0x4be39b812f029a 0x4ba0a6cdad1059) (w 0xd4c56f41b98c12 0x1ae43138d068c53 0xfc445b83f10d82 0x13241e386888d4b)))))))))) (q (q (q (q (q (q (w 0x1a0c46688bb08ce 0x66c2cc482d8cfa 0x20b458f8b2304c6 0x14fc1b781770832) (w 0x14f62f685eb0a7a 0x132429fc4131575 0x1c0446688bb08ce 0xdbc0bb853d0df2)) (q (w 0x30426c8c048a7b 0xfdc382844713fa 0x1cfc4cc8a9b0df2 0x1cf44c282b506de) (w 0x67431447018e66 0x1b7c4d384c51682 0x14dc33b83cb0d6e 0x1ebc3dd87b90f6a))) (q (q (w 0x67616e82df05c2 0x18a62df84e50e02 0x14f4313808f0575 0x51435886411062) (w 0x1dd426080e11936 0x10c415287bb0ade 0x51463086a48a7b 0x20243dc877301c2)) (q (w 0xcb459446778ade 0x2544651851f1682 0x1be437f89310e0a 0xdbc4cc85370796) (w 0x14f629e86768d4b 0x6743148d7704b6 0x10c427281b91516 0x16fc0b3856f08fe)))) (q (q (q (w 0xb74628425b825e 0x19de04e86b48c53 0x2eac35ac2230e39 0x11a2416c139029e) (w 0x20b40a680cd1722 0x1fcc40087b70796 0x1cb429885b9036a 0x26140b3847f0e02)) (q (w 0x12d41cf83ab07ee 0x27cc6258a3d0842 0x96c0dc84b91d72 0x3ae412d89f30c52) (w 0x14f46bb414d8372 0x1ca229ec5bf0862 0xe7c29881b51bda 0xfdc21084b50756))) (q (q (w 0x4bc23f853d147a 0x5343998eb904b6 0x333a29ec1670372 0xfc2314c99911ae) (w 0x39dc46686b71cce 0x1d9c3da8a3d07ee 0x1ccc29e82dd0f76 0x96c0dc8eb9029a)) (q (w 0x1c0a0a6c16708fe 0x234c6f5416799ee 0x1dd212dc6410373 0x182c0a6453d9982) (w 0x4be3a28737025e 0x5360a28a4514bd 0x4ba380ccab0e55 0x4f4393482d899e))))) (q (q (q (q (w 0x77e0ef8d76916f 0x118a46bc5810535 0x20b409784271d72 0xbc617887f691b7) (w 0x67439e85251d6d 0x105620a87e4948b 0x1cfa53dc05b1b75 0x1cac53d873d0d4a)) (q (w 0x77c20a819d148a 0x236c2df86070e66 0x11fc21884e51516 0x20b4097844d0ade) (w 0x2b6c64d8a24833b 0x23446fa44158ed2 0x16141fb823f08ce 0x1be42f5858d0b06))) (q (q (w 0x1fd416e836f0a4a 0x29ec39545258f6a 0x5dc39e45258a4a 0x32fc55641778b7e) (w 0x11fc0bb855d18ce 0x5de26f844d0ade 0x1eec354c36f0d51 0x14940bb8a258f72)) (q (w 0x67426f87330c0e 0x4bc226882d11b6 0x1eba0bbc73708fe 0x10563e387c5082a) (w 0x77a292cabd0ee5 0x10c40bb84150c0e 0x20b4226856f08fe 0x24a0bbc12f11b6)))) (q (q (q (w 0x79c68182b904fa 0x1bec58f85ed0336 0x1b0435c86850c4e 0x77e16e84c713a2) (w 0x4e42ae871718cd 0x1cc4226847f03be 0x5dc25c856f0e72 0x12d41d5839f033a)) (q (w 0x10560978427105a 0x11341cf83ab03bd 0x177475141df88fe 0x16e405683f70f0e) (w 0x1d9c3db88311cee 0x21e446681df0f66 0x4c426386c10d6e 0x236c0bb84150e72))) (q (q (w 0x11342b7847f033a 0x4bc213882d096a 0x5de29b8994825f 0x4be097860b11b5) (w 0x6763e283cb0fd5 0x27f20efc4c11011 0x4bc3a2441586de 0x51450c8a5e825f)) (q (w 0x111c0608c048983 0x16ac3ae482d930a 0x1da246dc94705b6 0x1ffa4a3c7c51d06) (w 0x180c09747ff9316 0x247c0a58e2a9317 0x27cc41049959242 0x137c2d084b7064a)))))) (q (q (q (q (w 0x2866300812e93e7 0x3041b78a9f0891 0x1cdc23f88210ffe 0x1d844904a458e66) (w 0x297e7358e2b1cea 0x235e0c388d71ba1 0x10a4006804f02c1 0x297c060844711ae)) (q (w 0x370252fcb09130a 0x1cca53dc0d705b6 0x111a52fc73714be 0x2614060842911ae) (w 0x4e44ca88d79612 0x37843a7499594be 0x26544f94a5f8f8a 0x265650c898b025e))) (q (q (w 0x27ce1f88ac90d6d 0x39ac73a892106de 0x112419a8ac09507 0x2a7e23f8a830182) (w 0x1cb455dc5af0e85 0x2a7c09c88d7157b 0x28644c587370e66 0x29124cac12f132a)) (q (w 0x265426f882d07ee 0xb6c697482d856a 0x26563da87550ede 0x291635b88cd1d79) (w 0x26566c889951d1a 0x1ed43aa813d0edd 0x26543994915922a 0x19d47274995922a)))) (q (w 0xfc457b88bb015a 0x1fac16d8d6f0796 0x1ecc3a987e50eda 0x286448a89950f8a) (w 0x2456416898b08fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459644815663473045342135779359),(2,216055242899462),(7,145141507874825),(10,62871522110316105037914252),(17,1080987069898670224),(34,1135013221251162159),(38,544755278406032920444406988938),(58,113261375897744),(59,117659959279767),(73,6368958884011645846577117779017768),(87,15090724729618744729610),(89,1842040971433844776),(100,9187568539678377894089),(101,1099011912359174291),(103,1841989291971141638),(104,309519165923789313519502458912),(108,1751932692720738310),(110,14020088509750865256508),(129,7490215850328657715346),(131,8043483056850581823504),(132,981886983952621703),(142,16644579511),(151,76171292748756839694975035),(152,105563720261665),(159,436899197002965021),(166,240188176272882659873069162527),(170,614091710621456779331247661210),(172,1982567),(179,1715904447336759322),(180,222104838832168),(186,31131758528153741401669642),(187,896306371543924372040243961903),(201,91282533294896197566595102),(206,8855419053355559501905),(211,9298140900131283918875),(216,13614161041145035358255),(220,1032515439619671655611281924127),(223,13355924648406880313355),(227,9150679558429120848019),(237,74962034757126900354998410),(238,63145348291007673556275872826944610333),(239,7018308004812538888719964559761467),(242,9150566911255912357917),(246,129206173704365),(248,5111781311830436381587432015020166),(254,1080969473349263407),(260,73450729886136376067539078),(265,34155991763778151293124625),(267,12803121364321205714976),(274,986407080079843475),(276,132503030833198),(279,1085468127255675049),(280,623996742166801316111747113099),(282,34155991790795353158443025),(283,6752224489640446550161),(284,1080969475564880016),(285,123709286916303),(288,12323321316393806856271),(300,79169199546399),(301,710651029405472784137509625887),(302,70124486750212318741971080),(305,114859759342597481028821024),(306,7707625170669437038695704552898632),(307,111225787599529899735777297),(310,66497856869826268782346380),(316,73751411801024293963628692),(324,69519986919886462005698694),(337,1116998272918487097),(338,35893516913776679601333252806903717948),(339,69521167570066619963170950),(341,1058466873409659027),(342,968375087236645023),(344,1116998273120755879),(351,94904624852840169098043423),(374,37478951172067865624117276),(375,1771099123350495289370),(376,8855491120847081283680),(379,9334894775043940892811),(383,1884275),(384,8523418197380820164758),(385,41875144472763757057525538908229812372),(394,8929174493463661822102),(395,986399382491603083),(396,594281947880267333963476230187),(397,76472638732920062094139546),(398,1094477526070583435),(399,846779545021571229),(401,216059672625224),(407,15053002578592818323462),(411,972895730502123655),(414,8929206034605582499975),(418,871585958248612627274888347740),(419,8486466158589753508040),(428,972895731106586825),(430,1094502817254269082),(431,127007083249801),(433,117658348314654),(435,1094503917571063974),(441,7343049349592778218679346689310730),(442,12175328513094859710491),(455,599233709255209296722970951818),(456,70730683825120790760251596),(459,1040432681274704047),(464,129207784546474),(471,103366643605651),(493,1085484072322023622),(496,1085485721589465289),(497,116562259992721),(498,1085491219147604166),(502,123709286916241),(504,12987016787981905813536),(505,1053944579802652841),(508,14497276039),(511,972895731307430035),(519,86447494243330726261031036),(520,330794342172799683370721218246018749218966),(522,109412398870107956041179215),(525,128658297241706),(529,1135041812513841332),(532,571993284664942018605995933830),(535,56826155070416369027793036),(553,945838393240854617),(555,4427619445341766123592),(565,57491484122092335728539755907505143818),(571,8117553796212875042955),(585,37480131907821365445066780),(595,139103322218696),(604,1135030266232520860),(605,12987016787981636993041),(608,240188176272918688670088126495),(614,8855274904080005603375),(628,3874280170226392105007),(630,8966135536155247419546),(642,6973639411135840378912),(643,13577348635934797078569),(645,7464550726654371997607293113458718),(647,1085494518957400233),(650,1121524414548639913),(658,856725235175516114528133308446),(663,8670987641972487217325),(670,8855491084563197567006),(671,282279648692100157757910016018),(674,33853944816841031007174696),(675,37480722275694266527842348),(676,8892398125847945208020),(680,1058458625931321514),(681,8892375592454766067885),(682,8966176086144348250259),(686,123154966519841),(687,1058472370967634059),(688,15348200029416728420384),(692,1085466478122492072),(700,4612203982417885093917),(708,136354073157722),(711,37783396502000237560561704),(714,74962330121229603585056975),(715,1040455772629491847),(716,36272091640008663774887976),(720,1139544311555875029),(721,1139544311555596466),(722,9298262511619103187123),(734,15053083658781287170102),(737,8855139796093801996316),(740,911220587444230069240163860512),(742,7708187196958688130282974519984208),(743,1020099166546597742856454406176),(759,9150688574425945243852),(765,136355885326525),(778,213856219643910),(779,100615985488010),(780,213308745809960),(781,131945757810735),(782,222652312666118),(783,30830781564451929039388678),(784,16644980950),(785,1661864000654606384),(786,3514655),(787,3547451),(788,309519165923766794971609792538),(792,3350797),(793,3481873),(794,3514641),(795,3547409),(797,3416349),(798,3514653),(799,3023135),(802,136354475982944),(803,238054401114143),(804,218256548134952),(805,216057524879400),(806,14462787848422581518390),(807,1044962122311065775),(808,3187043),(809,990912328437547147),(812,3186987),(813,3219755),(816,3350827),(817,1445685720177303575),(819,3481903),(821,4169432579003291918374),(822,8523224525001234464906),(823,3383611),(824,37781330205429361757511722),(826,1059731987518848873676346228762),(827,102266997989527),(828,7600761188634916823101),(829,1121531013698519208),(834,3547457),(835,3219811),(836,34457559077345613054541842),(837,218258695880776),(838,222656742391880),(839,37782326473739374294351901),(840,224306009833544),(841,56523849801464234482458656),(842,1058470171944280203),(844,3023183),(846,3481935),(847,2951834876849242365994),(849,1013431426891784399),(850,4685546137609459657245335354990652),(851,13577312604388663763017),(852,34156102444244795526938703),(853,2842911),(855,3514715),(857,1085496717980950733),(858,8486150854381987700785),(862,3023201),(863,126458199769116),(865,100617260548231),(866,103915929870504),(872,1860046026913366058),(873,3984978645767281836079),(874,32342381650910976496230442),(877,1085494518957662409),(878,33853944816845430664527916),(881,1099011909875818634),(882,76171477315281164759916679),(885,36272091640008665385730100),(886,1094493471136735379),(887,1035943925054292115),(888,1053958323832209555),(889,109411771653769707727052827),(890,34156139261156903793066016),(891,9335146996416430424203),(893,3416445),(894,133605831188693),(896,968374537145081902),(898,3383659),(902,864786795631353905),(906,1080977169931051089),(907,824246703410618513),(936,309519165923789306921090285597),(944,279806791223248854758038175773),(949,103916131229846),(957,12322934001327489499206),(959,981872135981613102),(960,1080959577744744497),(961,9150639005139001606187),(965,15436791990),(968,15436529779),(975,136353804664890),(984,133055269830720),(990,102816619585650),(999,133056343687246),(1002,136354073329754),(1004,16644882646),(1007,1040455771153162409),(1008,8634098644228005576842),(1014,19647258394225192691089440),(1020,9298276039462697451619),(1023,136355147202666),(1025,16644980966),(1029,133056612319338),(1032,133057014972528),(1035,34155733468823773904101398),(1037,827018908498896205596313862214),(1038,14832836817),(1039,1288079525166710815),(1040,16644882614),(1041,3383583),(1042,2629919),(1043,1445673074652561430),(1044,2974017),(1045,1292568831210160160),(1046,337600488032574005221589211821247311372347),(1047,9335146991469098057834),(1048,10551947470165694996502),(1049,5801383230797183359292692140400662),(1050,1884281),(1051,136354878718048),(1052,783720354011021446),(1053,1058448728246075526),(1054,2398346971400487747601),(1055,1292568830941724704),(1056,299615645240530850851462701088),(1057,2031846),(1058,8264979067335235330075),(1059,1117015867454554321),(1060,986388934446801041),(1061,1094503917638443206),(1062,8966104026349407748235),(1063,8855473062466563088465),(1064,3383599),(1065,136355549855856),(1066,12986944725439260139551),(1067,10134634634),(1068,846779545021571226),(1069,8043618171433854951451),(1070,34155991763778153507848224),(1071,111234457600773039487164461),(1072,8855148803293056737310),(1073,16980426934),(1074,2031731),(1075,11585361481450796834863),(1076,599232500034174211926862971030),(1077,8929264587446643253417),(1078,13624295558),(1079,11745353874),(1080,73450766883216111613165715),(1081,954876934080757899),(1082,2031830),(1083,11806425149669892284448),(1084,3547423),(1085,13614057440758265421832),(1086,37480722275684918531293224),(1087,103366643630123),(1088,76171477315286115515064503),(1089,37783101309046414865981457),(1090,1734183115005916078102),(1091,136354878406714),(1092,136355549724784),(1093,36574175408367542557073440),(1094,126456320155706),(1095,10551974509357860085791),(1096,16644751542),(1097,120960977592459),(1098,1040440377856114857),(1099,1360145915297792047),(1100,1008911880251637793),(1101,1044962120431952007),(1102,1094477525801844870),(1103,11806479192865622130736),(1104,1135043461982617785),(1105,1058466322915647623),(1106,118211527385238),(1107,1094495670428688586),(1108,86871888756769),(1109,133605831123122),(1110,2629947),(1111,176473763995670),(1112,2398346971950310744086),(1113,842269349062525062),(1114,6936818045462168944774),(1115,85766269313055),(1116,3121439),(1117,3514721),(1118,2892097),(1119,1445708812874547232),(1120,1094498968963309715),(1121,1292586425543950368),(1122,3121473),(1123,707150362641645626),(1124,842259452384133254),(1125,102814874558598),(1126,3383643),(1127,968376736571383955),(1128,2842939),(1129,3416379),(1130,2580767),(1131,5030639293108779505488052882768031),(1132,29319845686888028321480733),(1133,74961887156136212185980987),(1134,8929264583050610270409),(1135,7416487435123968778406),(1136,1040449725382910154),(1137,136354878455872),(1138,1094495120471548102),(1139,4169256925423617753120),(1140,113810124980358),(1141,8744526868602383892527),(1142,986406526565703831),(1143,120407194820742),(1144,94909679945346522674585626),(1145,138555109851260),(1146,71032730817082911062605962),(1147,136353267761230),(1148,117660630564928),(1149,117659959279646),(1150,3547439),(1151,138552827887740),(1152,1040432131183337622),(1153,139103053766856),(1154,1121530463204868153),(1155,136353804435486),(1156,136351656951838),(1157,103366643826827),(1158,102816283836555),(1159,194067023913002),(1160,194067023912998),(1161,1589806406616612896),(1162,337600488032574005221589211821247311347771),(1163,102815008776326),(1164,8670811988390934077609),(1165,1062978718233223343),(1166,136355683762240),(1167,136352328237120),(1168,136354475720800),(1169,13892837522),(1170,986402131471908998),(1171,1139547611231699122),(1172,842273747645841542),(1173,1094504467595583658),(1174,2398346971951317434400),(1175,1099011915513651410),(1176,3383631),(1177,3579064711052628934688),(1178,194069171658822),(1179,3416411),(1180,1094503917571162290),(1181,2744607),(1182,3579060207453001220127),(1183,62871780463815627174445190),(1184,990912328639307915),(1185,1044962120432017583),(1186,1134992872366907451),(1187,4422075372648214174119228535472150),(1188,2398328957551801262102),(1189,1771099121151472033814),(1190,8486340030308973068315),(1191,76171182140359338062487722),(1192,3481969),(1193,1135030266030686301),(1194,129206173802669),(1195,3579078226246335963158),(1196,94905289007684416478355482),(1197,2398328957552807952416),(1198,8634062630277010899082),(1199,76170480961397262013268129),(1200,37783396411922745173442592),(1201,3121515),(1202,986406530055766216),(1203,720663362091008147),(1204,118208171532426),(1205,102816753819802),(1206,19647258443769736931311642),(1207,8633918497494601515146),(1208,164380478373928),(1209,113809252556938),(1210,13892837422),(1211,1360145915297783846),(1212,2398346971951317467168),(1213,37783101309053563100954672),(1214,1080943079768596527),(1215,9298167940976341516444),(1216,19647258443765338347929626),(1217,111611907031174),(1218,1094493471136538771),(1219,85222285721734),(1220,129207784136843),(1221,73450545571837270508027963),(1222,15772434571),(1223,139100906021032),(1224,990912328974688403),(1225,3481963),(1227,851282596369686674),(1228,14020088508102268911676),(1229,9298276039463032750258),(1230,1035946125889749142),(1231,8486470663288824971398),(1232,116008879734918),(1233,1013428127551529110),(1234,1094495120404332698),(1235,13577366650333239574576),(1236,599232499111764944048062873734),(1237,1013431426891849943),(1238,7084252354570109820987),(1239,118211594215559),(1240,995413729243398294),(1241,1094477525197996179),(1242,123709622509772),(1243,968389382498336903),(1244,100616455241779),(1245,136352328261805),(1246,7084387452663326171179),(1247,623996742166846378499186073800),(1248,123709890977992),(1249,968376736504135827),(1250,8486326530506415587462),(1251,1135043461982617789),(1252,7969961798984629567622),(1253,1094477526070509718),(1254,1094477526070542490),(1255,977398780709625990),(1256,29319845722916825407553568),(1257,29319698112917294823981078),(1258,842274846687944858),(1259,1094495120471548054),(1260,2951834876848168493082),(1261,1094498968963555482),(1262,11208376458),(1263,792729753094414482),(1264,1058466322915647686),(1265,118211594494102),(1266,118209782145162),(1267,32946327979816185804161037),(1268,1292586425544015904),(1269,4612122915974116999197),(1270,120410617782426),(1271,1094498968359362743),(1272,133056142303399),(1273,4381532822761387011935585539014688),(1274,127007620407462),(1275,8634067138824709456076),(1276,11806479192865420607517),(1277,986391685037965471),(1278,13356005721448725102666),(1279,12986944727638752886807),(1280,86744375574962615928217629),(1281,8523206506205483950226),(1282,12987052816778052313120),(1283,13577312604388730871887),(1284,3579064711049474465818),(1285,10551803340134145040406),(1286,123153624793184),(1287,64987548258139110620332170),(1288,8486484144393913065499),(1289,1040449725517127830),(1290,12765709902292852490266),(1291,1013413832088191132),(1292,73451135867647629213679675),(1293,29319845736440270149648410),(1294,1139539913509396685),(1295,1099011914909311159),(1296,8966176068551893532811),(1297,1824026575072108616),(1298,4868357718846804883949692541067328),(1299,8670987639222433071242),(1300,309517654212968340240143351840),(1301,76171292834334579537576138),(1302,29319845736439718850330655),(1303,1058459725509836934),(1304,74962256293718160435437736),(1305,118761685926023),(1306,8892389113697330872488),(1307,1094492919300546707),(1308,2914918868503589281818),(1309,116009685147786),(1310,8486475169637500305608),(1311,111225344855148633803726895),(1312,623996742240588306150480822446),(1313,8486331036855090659496),(1314,13024455208935390568474),(1315,136901614297260),(1316,824256049930616982),(1317,136349106462736),(1318,116010826260627),(1319,1139544311555612853),(1320,1121523315976364201),(1321,1121529913046130869),(1322,73450914556265487358607560),(1323,36271648864101102483046444),(1324,75264598406563314047271062),(1325,601709891971112877298493800648),(1326,1121529911972389045),(1327,856720401243413320762238025787),(1328,74961665925842512922607814),(1329,1058466873409683661),(1330,1581171),(1331,9298276039463033012434),(1332,3579082725451138416672),(1333,3579064711052628901920),(1334,986403780672577675),(1335,69521536631065378811396296),(1336,8707921672962785788108),(1337,98416425255046),(1338,1040450275608510671),(1339,7969961829223145488518),(1340,120960976511003),(1341,27808651491859996669722653),(1342,12323397936965059477583),(1343,842260551895761030),(1344,4612172457219889520669),(1345,337599989572083012913872633198320449871904),(1346,1292595222710714416),(1347,119861331779735),(1348,9003105606939157643476),(1349,623995230714383416589069009102),(1350,128654538801323),(1351,1032515441575152628765896966170),(1352,1094475876803010707),(1353,1040449724778430602),(1354,70730536237648054674604166),(1355,1040449725516931207),(1356,4612208486017445355549),(1357,309519165923766794971811274812),(1358,1058458625931436205),(1360,71031291808897980798419078),(1361,1292568831210225696),(1362,9298240006267967611082),(1363,76171182131347190535807180),(1364,118761684787223),(1365,87420973490310),(1366,10671505553),(1367,36271648864107700828045352),(1368,1878069771875745852),(1369,13577366650333239771216),(1370,34155991687204313848217632),(1371,12765709898993713274909),(1372,14430126215),(1373,2031671),(1374,2031798),(1375,623995230714383414939600142492),(1376,139103053611165),(1377,136354476007629),(1378,129207784063110),(1379,118761684885575),(1381,8929206035155875692742),(1382,1121523315976626377),(1383,8966203116541158547657),(1384,76171477315286115515269330),(1385,1022604971449958754996294475818),(1386,1094504467595583690),(1387,1044962121573015718),(1388,116008611299462),(1389,8265069192108837552161),(1392,8523368657785053659340),(1393,37783211944482009621430304),(1394,1094477526070378631),(1395,8966104026352293486731),(1396,1058466873409265803),(1397,1058466873409495179),(1398,134702188298408),(1399,127008761258150),(1400,626468388938756412872705859722),(1401,73450951463264434129682638),(1402,1040450275608019079),(1403,29319845686869884500394006),(1404,846779546028187787),(1405,1058449279075721355),(1406,828762947421692051),(1407,777500098112323837167787278395),(1409,103916265373863),(1410,1094477526137757862),(1411,121510733349021),(1412,1040450275608092807),(1413,181974812164168),(1414,1040432681274703918),(1415,8560329705972183711912),(1416,8929061901822569136274),(1417,8929264565456209174663),(1418,1121523315238314134),(1419,1085496717980852429),(1420,136903762043084),(1421,1121523315976560841),(1422,1040450275608289415),(1423,11806479192865622130720),(1424,1094495670428213395),(1425,11806479192865622065184),(1426,986391133134340230),(1427,17531343052985563827470346),(1429,842273746773524627),(1430,10403070086),(1431,309514329630174497402702397472),(1432,842273747646120104),(1433,337600322000798704219003710184697560744082),(1434,309517351981630540618521763869),(1436,130306826453197),(1437,2974049),(1438,986403230916870298),(1439,1094478076094898330),(1440,111225787599529900205940815),(1441,1121529911972421813),(1442,73450729886136926427529384),(1443,819742003734659211),(1444,1044962122311327951),(1445,1058466323519676623),(1446,1058462474557808840),(1447,5111761502069282085085689812615227),(1448,118761685901447),(1449,113809252556934),(1450,13892731025),(1451,1008893188419747873),(1452,34156139337730741036646417),(1453,986399382491603098),(1454,73146875099735434166681735),(1455,129207784562827),(1456,8265136760399987286172),(1457,1842034374364004401),(1458,1288077325875019807),(1459,34456489031063754745643026),(1460,75264635327071961598066839),(1461,121510599155912),(1462,1121529913046376658),(1463,1121529913046393045),(1464,1094495119531794579),(1465,1058460275534569670),(1466,133605830336563),(1467,96217938935942),(1468,34156139369260888915304480),(1469,1040455772629557383),(1470,1044962121035858055),(1471,1044962121035997319),(1472,1089990971155439762),(1473,1040450275608486035),(1474,1040449725315375251),(1475,9150666051479267909830),(1476,1589832797848731696),(1477,12987070831177367224352),(1478,8965964399367460831366),(1479,37783396411922195417620512),(1481,56524071293056340049674378),(1482,73450324183863695800156299),(1484,1657452763560935472),(1485,74962367014719950362837190),(1486,972895730904776839),(1487,57128644878783260614418486),(1488,136353335009462),(1489,4612122915974116933661),(1490,76170370064718250629636177),(1491,64987511112390551941013536),(1492,1058448728716075162),(1493,309514329630138468605683433504),(1494,1094503917571096746),(1495,14020088505352482938909),(1496,1058448728715903115),(1497,309519165923712737481087778833),(1498,176474837868586),(1499,851283145454321821),(1500,103916399558813),(1501,1747432393037717551),(1502,37781330205425513064038426),(1503,1824007878944710662),(1504,123709890822301),(1505,102816485294234),(1506,8966158069548157419667),(1507,133605831155925),(1508,73450730016758360065032392),(1509,1094495120403873930),(1510,1058449279075868826),(1511,309514329630133965006056054801),(1512,1094503917571219669),(1513,13892968594),(1514,981904030141407378),(1515,120960977551507),(1516,1044962122311000233),(1517,29319845736440270149992480),(1518,71032730812578762820239498),(1519,71032730812578761746538634),(1520,1094478076094660755),(1521,1121529913046163637),(1522,3579082724901046714385),(1523,1040428282691272873),(1524,846779546028318867),(1525,8929061902373466005673),(1526,1288079523354763293),(1527,76473081472792229632860314),(1528,1269911),(1529,1032515441575152628214060523546),(1530,1139531116342476954),(1531,166037463367727),(1532,8080651300866537078923),(1533,972895730300936330),(1534,8523382168583801094294),(1535,9298023808193931870364),(1536,9298023808193931911324),(1537,11585118260681968443421),(1538,8966135548799832473746),(1539,130304208887976),(1540,69521315270132644193656966),(1541,1094498968963571890),(1542,1094498968963571893),(1543,18438037404183536125165574),(1544,73450582456316567458594962),(1545,1040432681274695830),(1546,8523413684433464967302),(1547,3947873480190300905498),(1548,11806208973588706598929),(1549,67707557569739948162424879),(1550,1135039063399309484),(1551,968376734960574611),(1552,1040450824424702118),(1553,1040455773166624934),(1555,69823804979453883109982342),(1556,1630414672719790122),(1557,1044962121573064870),(1558,128107534688406),(1559,8265136746105329164432),(1560,1441257437901815840),(1561,76171182131347188388020378),(1562,73148498426729119146492050),(1563,15503999111),(1564,1040450275608436886),(1565,1040455769877831815),(1566,8929210537655118815371),(1567,599232500034115663481835536518),(1568,1089992620221554834),(1569,133605830647955),(1570,8965959893568541835402),(1571,100615380688935),(1572,126456722808896),(1573,126457663111246),(1574,13577312602188029493265),(1575,131956831862896),(1577,4169401058206027431968),(1578,1753143),(1579,1753270),(1580,8264843975289668640829),(1581,9298023790046486437952),(1582,1753191),(1583,1884374),(1585,337598991677406690229001257338119525982234),(1586,1884215),(1587,1884342),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,1085496717980573866),(1591,119861130215514),(1592,131956832125040),(1593,138553901629564),(1594,1504264404458922058),(1595,7600923311624432263215),(1596,986391134678106271),(1597,846779545692659851),(1598,846779546095444138),(1599,29319845682366284873023505),(1600,202865264681034),(1601,842272098110234792),(1602,9298276039463032791218),(1603,8523413693231168536710),(1604,1094503917638443174),(1605,102816753819818),(1606,101716571013289),(1607,995415378779332754),(1608,824250002012627091),(1609,1139539913509134509),(1610,1121523314097201318),(1611,986391685037809803),(1612,968389382431498375),(1614,85766269542459),(1615,75264598406562216347639958),(1616,69823436044559214376771730),(1617,12322906976431257542726),(1618,1504261105521393743),(1619,968361891486474387),(1620,73450730012249808406995078),(1621,968374537145409671),(1622,75264155684704447117074579),(1623,972895728220422279),(1624,103366643630219),(1625,842270998598467723),(1626,9298276039463033053394),(1627,127008760971369),(1628,1058470170803527855),(1629,842274846889312426),(1630,1135028616763613340),(1631,1094498968694874259),(1633,7969961829223346978962),(1634,96217066512518),(1635,11745247377),(1636,132503232192687),(1637,1058466873409249419),(1638,129758144512139),(1639,12765628834750780792858),(1640,131957033476281),(1641,227052372746282),(1642,32341164021669329658839087),(1643,37783101309038718284587040),(1644,8634067138824709456011),(1645,9298140884736309698590),(1646,1094503917571219657),(1647,1121523315976298665),(1648,65894353330339971014918343),(1649,986406530055757958),(1650,1121524412602171542),(1651,981901830581215370),(1652,9298086833846011830353),(1653,136354474958935),(1654,136354475982937),(1655,9298212923638247186507),(1656,7932924208295196156042),(1657,34155733486838172413583382),(1658,96768768655499),(1660,824257699600760999),(1661,166037933129766),(1662,842274297670262931),(1663,36271648864107700828045351),(1664,8855364996965891448886),(1666,12987016787981637378080),(1668,13577312604388730609711),(1669,1094477526070452363),(1670,777488611213829415970521333810),(1671,12349530247),(1672,309519165923789306371401580573),(1673,824246703410618515),(1674,1094475325906346131),(1675,13356005721448725102634),(1676,9150666051479267508390),(1677,9187573052624927580329),(1678,8117553796213143863435),(1679,8707921672960638042284),(1680,6789226074074862731402),(1681,8265069165717538734161),(1682,129205167022126),(1683,8929210537655454359691),(1684,12765628834200420999194),(1685,13355924648408021327914),(1686,8043492070650799120522),(1689,842259452384067718),(1690,1013431426757615773),(1691,963879732268687506),(1692,1058449279075877039),(1693,1099011914909573335),(1694,1094495120471548039),(1695,990912328102273181),(1696,1058466323049701515),(1697,6899906535768945041562),(1698,129758144053323),(1699,1094478076094898346),(1700,1094477526137757831),(1701,6899911046515666509959),(1702,13023964328121953026096),(1703,279803768429039432424491483185),(1704,1044962121572728967),(1705,8634121186418619629703),(1706,102816283967627),(1707,1040445326731919498),(1708,9298240006267967250602),(1709,968375087236792467),(1710,1040432681274720431),(1711,968375087236694151),(1712,8080516174183870578843),(1713,8523364137141049614495),(1714,70730683838633239379574991),(1715,8523368657784717525126),(1716,1288077326948761631),(1717,828762948898177171),(1718,126458467868762),(1720,10552519480646496944159),(1721,126456320385082),(1724,128658296430698),(1725,264946977058585753522872246294),(1726,16242229462),(1727,16242229430),(1728,117659959279639),(1729,309519165923708233881460408337),(1730,1491059),(1731,1982585),(1732,2031858),(1733,16644980918),(1734,136354475171936),(1737,100953939941889617062133814),(1738,27505239328232134907527199),(1739,136351925035066),(1740,1364644019581943840),(1741,85768014356507),(1742,1094495120403939478),(1743,139103993290891),(1744,1139544311555645621),(1745,85771571175457),(1746,9298253512116429856951),(1747,8966176069101918019757),(1748,1135043461982658745),(1749,133605361377415),(1750,87971601793159),(1751,11806425149670160719904),(1752,8966171583096624423118),(1753,1099011912090706067),(1754,1621361843598065703),(1755,7932942212797027139718),(1756,792357796103220073476047437872),(1758,1099011913835569335),(1759,972895731106341011),(1761,32342123247851515010088991),(1762,6863017558368784269427),(1763,1094498968963342483),(1764,1103484725190942859),(1765,1837537373954220104),(1766,114852565058373786924490781),(1767,111234162421339913628229664),(1768,9150666051479267631279),(1769,8966135553199758000274),(1770,102816284008587),(1771,8965964399367662157958),(1772,14020088512500382269497),(1773,106390084321065885076029457),(1774,4611951758295341195293),(1775,309514329630138465305336471574),(1776,12765583798204147130397),(1777,86742825904327642453377050),(1778,73450766923757856256327884),(1779,7707939643711617683618049972248634),(1780,157783140196394),(1783,73450914551752541345202310),(1784,37782879758955350080094225),(1785,1062978718233125037),(1787,13577348635934797013040),(1788,14351832623166603354135),(1789,103916131229862),(1790,1135009371148263485),(1791,1360144818738954287),(1792,8855491110951476633678),(1793,9298276025712023183453),(1794,136355548913776),(1795,76169411027718040785748122),(1797,846779545021571206),(1798,9298262516566905512115),(1799,136351656190009),(1800,1040455772226789511),(1801,2398346971401226027025),(1802,279807093454708262015361998880),(1803,34156139369260889183739936),(1804,34155991763780352463994912),(1805,104576695564622343550132250),(1806,9298140877039728304144),(1807,9298239962829606625341),(1808,8855419025868774957083),(1809,279803768724178326555694850080),(1810,1585388571379499040),(1811,8043708243427744768027),(1812,792372905794208187097280798752),(1813,136351656935452),(1814,85770296107069),(1815,1914091971288039472),(1816,981871590655615111),(1817,792357796324418850233786949664),(1818,264946673867810079443064709137),(1819,2103176548773827706911),(1820,136355683876942),(1821,1044962122311082153),(1822,116562393989269),(1823,136354878177310),(1824,9298212975316300472413),(1825,1058470171273437386),(1826,128646820257835),(1827,1288061931168718877),(1828,131956831314032),(1829,9150639005135377129515),(1830,69291121041790809157195973726378098714),(1831,136354073067610),(1832,9298212957725321977899),(1833,9298240005716868702286),(1834,1040450275608486038),(1835,8855491099955487432747),(1836,5111761502068101214180215605288976),(1837,138555109589116),(1838,136351925583930),(1839,8560118009301033877543),(1840,126456320933946),(1841,136353804828750),(1843,105559626096671),(1844,86867928686625),(1845,136355549462640),(1846,1982551),(1847,1982678),(1848,539797474468438131381311332490),(1849,702640711069343775),(1850,136355146809450),(1851,12765561280206010277919),(1852,106394770266998495117058080),(1853,136354878570574),(1854,157240766234646),(1855,136353804320784),(1856,1753209),(1857,27808651527885493341773846),(1858,126458468417626),(1859,9298086840441269624910),(1860,86447493964088853303394335),(1861,131947905556559),(1863,123155906691105),(1864,1585355586030764112),(1865,138553901891708),(1866,136353804419100),(1868,940910601039015841510602686524),(1870,138553901154419),(1871,623995230898868868974619549850),(1872,8043645194133748531233),(1873,69521167673662056447795350),(1874,123158188507169),(1875,859185698018648258062359674903),(1876,1058470170803527819),(1877,1040450275608436759),(1878,8523368657783106977930),(1879,118761685401738),(1880,15237492540627860709402),(1881,119310837670039),(1884,1135030266232520905),(1885,32341164021669329054728209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541667,get4 s2541667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c602809d0b15 0x2b047558d7a932b 0x11fc3e387f50ede 0x251c7558ac0953f) (w 0x39dc292494788fe 0xfdc54f8947042e 0x4bc25984b115c2 0x1dec400421788fe)) (q (w 0xcb440d85ab0fe6 0x2b435684490d3a 0x3841b78d7b199e 0x85c73d8e3f0ffe) (w 0x20b44c58ea508fe 0x1caa10bca19122a 0x1724107821b1942 0x1a144a886ed0fce))) (q (q (w 0x1b0435d8e4f0b56 0x1fac75083cb07e2 0x1f143f787b30fca 0x262c4168a19042e) (w 0xc39e421788fe 0x17d457944b18e56 0x172615a88da8a4b 0x12da2fac4af0e71)) (q (w 0x2bcc26e83ab0b42 0x1dee1928b60896f 0x4bc10b85251085 0xcde0618336842f) (w 0x282a292c55d0e61 0x17fc10b48019546 0x7460a4217825e 0x206e19a8aef0892)))) (q (q (q (w 0xdbc63a482d89ba 0x181410b48db8ee6 0x11742534217825e 0x109c3bd8462894f) (w 0x129e0978217094e 0x39aa2fac12f0bea 0x1aa673a88f70d52 0x243a3bdc9431085)) (q (w 0x286c26289d1056e 0xfdc0fe87150aba 0x11fc06089b1155a 0x207c46d81de856f) (w 0x1adc43c8931119a 0xadc73484c70d82 0x1dec3958a2508fe 0xd6c35481c70e66))) (q (q (w 0x113423f846306ca 0x12bc50c8217084e 0x17d409784a70966 0x118c66e8842838f) (w 0x12bc10b81c7084e 0x181439b812f094e 0x17fc09741c7825e 0x16e43a4412f838e)) (q (w 0x287c1278a40838f 0x22dc39442179042 0x183425c42b78e62 0x299c26c8414894f) (w 0x1be41fb84af8e0a 0x1ea41758de71536 0x1e9c3d6874b0f36 0x373471544b38f3a))))) (q (q (q (q (w 0x1bec72d8e751cd6 0x247c707830f0cfe 0x2a3c06686928beb 0x1cfc10d83110cfe) (w 0x1de45008e888c0b 0x1a4e3e9875f101e 0x1d343b380d50c51 0x18143d787bb0f72)) (q (w 0x13c38346058d26 0x18a63938147001a 0x18a4349c0551b45 0x1aa648f8629983e) (w 0x2c242fa82d51c15 0x19e43e9477b91ae 0x38ac1758e5a8cf3 0x17d623f891f0bea))) (q (q (w 0xb546ea86050e55 0x2c74127800d1216 0x12cc3bd85f50dda 0x134423f812f094e) (w 0x32302c4b9099e 0x7c450f899b1b92 0x10242fa824f0dca 0x32f430284df147a)) (q (w 0x11fc09784a70966 0x1cc22fac4b9099e 0x13442fa82b70c52 0x4bc25384b30972) (w 0x4f448444b388fe 0x37322fac91f1c56 0x1e6c3d4841512c6 0x1e743d387ad0e96)))) (q (q (q (w 0x134626884b88c0b 0x17d2314c77b1985 0x36f426886290d52 0x161c26c809d0c0a) (w 0x1bf422c89b1147a 0x12cc1948421085a 0x32f4097847f094e 0x4bc39744a78972)) (q (w 0x17d62108a6e8967 0x18164e58caf0411 0x208406082311889 0x290c4104231983e) (w 0xb3450b816d12d6 0x2a742c081d5020a 0x28f42048aa50a62 0xe7c259891b0c1a))) (q (q (w 0x2afc2fa84bd0756 0x133c2538cbd0972 0x129c55f84b30462 0x184439b84d10972) (w 0xf3c34f42318972 0x1ee43dd871306de 0x342c00644a783fa 0x13464628dae897b)) (q (w 0x8c625c86090461 0x1e8c2fac36f17c9 0x18a63ce87a70e22 0x24842d78be50e45) (w 0x1cb4399873d06de 0x18a425e86070d53 0x118a25ec9851612 0x18a675c84270c0e)))))) (q (q (q (q (q (w 0x53c31484bd0e6d 0x183409c812f08fe 0x92464144bd8462 0x22de6df8cc28ef7) (w 0x2e3246bc01715e9 0x235c39788db95f2 0x8c4089811b025e 0xc4c1318bba9213)) (q (w 0x233432886850df2 0x1b5423384db0d62 0xfdc7078e7506de 0x93c45b87310e66) (w 0x1cbc16782cd036a 0x1394097856f08fe 0x181c089811b0272 0x242425e872b0462))) (q (q (w 0x1d1430686290e6e 0x307c6d68b76897b 0x1dec166462981ce 0x11fc3544651859e) (w 0x73c65d46a98c1a 0x2c1405d800d1376 0x93c0c38cab0536 0x181c25986a90ef7)) (q (w 0x3420485868d53 0x5f45f38cf50582 0xbe417a85fb02e2 0x15c30388cb11b6) (w 0x12cc35482338466 0x8cc44c46a98462 0x12f425986290d52 0x393a119c2310c1a)))) (q (q (q (w 0x4bc3d086070ef6 0x17d438942338466 0x25ba25ec7af0f72 0x16bc39645f5913a) (w 0xedc29f84c68c53 0x24dc34e86b708ce 0x14fe32086431046 0x1aa60c580c31395)) (q (w 0x351c59f803b1a65 0xbe454682d29213 0x93c3548909022e 0x12cc1198231157a) (w 0x243e41082338c0e 0x243c0aa86e51191 0x299c2048231110e 0x8cc26f86fd025e))) (q (q (w 0x221c26f821682ab 0x137c37e812f02aa 0x2a1c52c41558466 0x55630381548467) (w 0x5461798151063d 0x163a0aac60f02a9 0x1be420a85e70a0e 0x1ab446689511326)) (q (w 0xdbc54d846705d2 0x34d4570431f8a6e 0x2d02283c4a9095a 0x22ec36f86f90b9a) (w 0xf2c29b86d70e0a 0x163c3fc84148b1f 0xc7c1fb85070f46 0x1eb43cd87a90f56))))) (q (q (q (q (w 0x139423f879d0f4e 0x17365848b76863f 0x39ac35689930829 0x396c73a836f08ce) (w 0xfdc23f84d911ee 0x5f45dc8af88c1f 0x2f0419a8aef17f6 0x133c570860f099e)) (q (w 0x12a625684a90ef6 0x2a543bdc0ef1219 0xcd42c0860f0d52 0x2f02283cbc10a0e) (w 0x141c2548d351036 0x287c2fd89088953 0x12a628384a90d52 0x141e57c8d3311b5))) (q (q (w 0x184a307c42708c5 0x8c40aa831f0952 0xf2c404431f825e 0xfc418489a68953) (w 0x1b5c38288bb0dbe 0x3ac436f43098796 0x2d8c0e089a7005a 0x148c26d86c90cc2)) (q (w 0xba4172830913fa 0xdbc35285370796 0x1eb43cd87a90f46 0x7fc272879d0f4e) (w 0x17364c285cc8daf 0xa7c10f80df164d 0xc3c18881290a42 0x64434288790e0a)))) (q (q (q (w 0x3a640b887030df2 0x2b428382d505f2 0x7fc5a184471466 0x1f4c70087cb09b2) (w 0x144c13c41918f9a 0x226c08a81c50bb6 0x141c16682cb0682 0x1be40da86d0822b)) (q (w 0xb5408b8e9905a6 0x6442c0857b022a 0x38043c48adb0ed2 0x13643e987af0f96) (w 0x15bc30486d70b9a 0x258c4cc419188fe 0x1ff43fa87f7082a 0x22429f812c84f3))) (q (q (w 0x2f943908051001a 0x15bc21889f30eea 0x1dcc67988088113 0x9e4098808906de) (w 0x28cc056850705aa 0x1364304847f088e 0x160408a40898b9a 0x354c00641158af6)) (q (w 0x5c40e78a030a26 0x45c17a82f905a6 0x4562048581022a 0x1b5c08a80890321) (w 0x22623f856f0c12 0x2e9a0c8c3411135 0x314098822d0e2a 0x1840b8827917ce))))))) (q (q (q (q (q (q (w 0x3416a82f90582 0x94c39981910a0e 0x2242e985d90b0e 0x1b5c08a8b4309b2) (w 0x22623f856f0c12 0x36f40c385d51609 0x182436b81150112 0x1cf2044c47f0ade)) (q (w 0x5f464a41158daa 0xd040c484fc853f 0x14fe66f81708a43 0x2f8c290850705f2) (w 0x15bc23f86d70112 0xc7c3048155025e 0xc244bd40898462 0x1cac20a821b0796))) (q (q (w 0x1eb43cd87a90f46 0x22722bdc79d0f4e 0x1b4616582cf01de 0xc4a36bc1cb1bad) (w 0x4e40fe84a7176a 0xa74661842f009e 0x242c019857d0bc2 0x2d0c1d781d901de)) (q (w 0x1b5c0da872b088e 0x1ccc51989090da2 0x13642bd844509de 0x55411886090112) (w 0x1b4618f847f025e 0x1adc3828d2b0e79 0x6d409c8739098e 0x3407782cf085e)))) (q (q (q (w 0x2f8236bc44d09b2 0x12a236bc6d701d6 0x12a61dd83b906de 0x182423f86d70e65) (w 0x2ae458c83ad1686 0x22426c857b0da2 0x554118831f0c12 0x1cca368c47f025e)) (q (w 0x232c16881b5022a 0xbc43fe46d789b2 0xbc409884c685e3 0x1adc39e836f0a3e) (w 0x11a435688cd1326 0x452356c0cd01ce 0x1ccc35682d1036a 0x160436b83f9089a))) (q (q (w 0x13642bd86d107ee 0x8c418f86090112 0x45623f812f02aa 0x2b6c09b804f12d1) (w 0x25ec34287151b5e 0x1df474c821b0e06 0x1f4c3d787cb0f9a 0xa943dd42d18f8e)) (q (w 0x1adc18683450f72 0x12a435089310d0a 0x11142f0832d053a 0xb4c0fe85810afa) (w 0x26140068a8d009e 0x1ab639584d904f2 0x330c45b800b12dd 0x1604486800c8da3))))) (q (q (q (q (w 0x4bc2bd86d10812 0x144c356847f09b2 0x1364097857b05a2 0x60414942d188fe) (w 0xb44356c24f148e 0x11fc09784d90af6 0x9fc18687b885a3 0x8141db8d9306de)) (q (w 0x1adc34288fd1262 0x7f438a84c50d82 0x131660f800d009e 0x16346958ae3101d) (w 0x1c141698587036a 0x12a236bc4c70d6e 0x94c062844b065a 0x1adc49882d50dae))) (q (q (w 0x36bc40446d7898e 0xfdc5ed836f0f72 0x131c36086850dae 0xb5426c84c50262) (w 0x1f046d78814898b 0x1ccc26282788daf 0x45c16a82d1089a 0x5c4356872b0236)) (q (w 0x15ec08a82f905ea 0x554118860909b2 0x22418f847f025e 0xd040c184fa84f3) (w 0xbe40b8851304f2 0x13642bd811505ea 0x18240aa812f08fe 0x4560448231063e)))) (q (q (q (w 0x242213cc4d11331 0x348c34f42d18d52 0x13163fa87f706de 0xc4c100829d1cbd) (w 0x3a44360868511fa 0x5c428984c50e2a 0x22740da81cb094e 0x4e411c81fd004a)) (q (w 0x21640a782cd059e 0x1782253c72b01ce 0x144c661857f1c76 0x22740e5817109a3) (w 0x232c5f082cd059e 0x86c70c457b97c6 0x2f8c253857a8aff 0x11fc304872f0e66))) (q (q (w 0xd045fd84fc894f 0x1cbc16884a7000e 0x1fdc2ae827885a3 0x129e3fe87f50f6a) (w 0x12f626489130979 0x1cfc39e82a50f81 0x129c38a84bd0aba 0xb4c44e804f03fa)) (q (w 0xb4a152c72b151a 0x5c401b800b09a2 0xb541528be30bea 0x29440b842a585f2) (w 0xa9617c8be3054a 0x5c45fd851309f1 0xbe415280070682 0x2f8c39982d1022e)))))) (q (q (q (q (q (w 0xa9623f86090e5e 0x80a168c8cb0be9 0x9043dc44a78436 0x81c0b984a709f2) (w 0x23f4498873f0796 0x1ce426386c10d6e 0x72c09c81710a26 0x2c167842f036a)) (q (w 0x1ccc5f182d11196 0x131a120c44d0e56 0x39c39c8131148a 0x12f62268733019a) (w 0x6d42628d990405 0x4e40a782cf03fa 0x33cc1438d92898b 0xf2c0b984f90a16))) (q (q (w 0x134443f820689a3 0x23f449889510e7e 0x131c36086b70d76 0x10bc09c84c50e72) (w 0x1aa43958733097a 0x11fc12080090682 0x11345f183ad0c12 0x22ec2f583448483)) (q (w 0x81433286690df6 0x144c2c684f902e6 0x13c0b8858303fa 0x4dc2fa8441150e) (w 0x1ee21a2c72b17c6 0x1b5c39f8daf1332 0x1b0435c86850df6 0xd1439c8131098e)))) (q (q (q (w 0x27ba098c44d0e56 0x13e2119c24f0466 0xd040b885130306 0x45c17c811b0262) (w 0x2f8c152824105aa 0x45437e84b50e5e 0xc7c3048eb90112 0x554118812f08fe)) (q (w 0x45645d83f08113 0x702044c0890e6d 0x1024330800d0052 0x1bf453385210d92) (w 0x148c26c84db03c2 0x14dc352858f13fa 0x1ea43d587a306de 0x11fc3ce87a70f5a))) (q (q (w 0x46e0ff84e50ade 0x44c16685811571 0x146c11581af0642 0xd040c4852109f6) (w 0x184408d82f30a0e 0x1cac0228e5c8227 0x183c36840458f46 0x46e17982cd0b02)) (q (w 0x10ba098c1391505 0xb44167803317c2 0xbcc46582cd0492 0xcc23181308067) (w 0x11fc08d86fd11ee 0xbcc48481511196 0x184475c8113008a 0x8c4044812f02aa))))) (q (q (q (q (w 0x3ae430783f88067 0x162401980890c22 0x50c5f240338112 0x2243058032808b) (w 0x141c37288208067 0x8c401984df110e 0x287c4104089825e 0x85a089c4df0bf6)) (q (w 0x1bf444381130112 0x226097803309be 0x319a089c89d05a5 0x22cc169411b8066) (w 0x93c6558909022e 0x30c3bd800c8263 0x32fc098824f0c0a 0x1cbc08d823309be))) (q (q (w 0x137c09782310112 0x18408940338066 0x2f7a044c0e700ce 0x2be41658a330b02) (w 0x22da089c1d10a0e 0x26cc16981310b02 0x22408981171866 0x8c4256860d136a)) (q (w 0x246a044c03303a2 0x2082089c3ab073e 0x12d4210842d1b7a 0xcc0448a8b0226) (w 0x34d441640898966 0x183441084dd137e 0x44e04482310066 0x1bb419b88cb03e1)))) (q (q (q (w 0x44c4408d351782 0x44e25980330462 0x45e21084271479 0xcc0898a8b1041) (w 0x279423186048237 0xeac1cf853103aa 0x2a2c75c8117096a 0x10b46de412f8066)) (q (w 0x4bc08d41318842 0x22625980890226 0x2a2c63341138c12 0x20ea08dc0330226) (w 0x2a745238d49119e 0x546655800c825f 0xe7c298812f0965 0x22408b84b50756))) (q (q (w 0xcc0898a8b1d72 0x51c38540338236 0x5143bb40898e8e 0x17fc55e41138ff6) (w 0xec6a341178066 0x1aa4006411b967e 0x287c6de84df0812 0x93c2fc85f11216)) (q (w 0x4be08b80330966 0x22c20a2c6030065 0x12dc421415585aa 0x4be0978033028a) (w 0xbf448480c315c9 0xcc08b84b3025e 0x222019c0330bfe 0x34d446e40899ce6)))))))) (q (q (q (q (q (q (q (w 0x33c414d41179782 0xa7411f896c825f 0x61c60981458536 0x70633d8a888307) (w 0x359a0f8c37911c1 0x23841ee80531632 0x8ae1fc8d66842f 0x86c43b86631291)) (q (w 0x17aa118c21b1c6e 0x2aa41dc423385d6 0x92611188b08483 0x1a7a08bc49b022d) (w 0x151a152c36f0376 0x209458f42d18902 0x83c58642f3903e 0xc446d7830f053a))) (q (q (w 0x3064412812a863f 0x9146ad432181a6 0xcde05d83fe848b 0xd1620984330d11) (w 0x1b7c26483990ac9 0x2e721cfc3d10d6e 0x120c26443ad8186 0xf5c03e43dd8786)) (q (w 0x111c137842287ff 0x145a137c5ff052a 0x3cc6a14413985a 0x10be6f4812c884f) (w 0x1106003800b018d 0xb40088195181d 0x4ac1028203011a 0x98443c88fd025a)))) (q (q (q (w 0x12ce2038a12895b 0x12d600486ef133d 0x210225bc14f026d 0x12b418844bd9116) (w 0x38a2256c6850626 0x1782262c68511fa 0x3e45d8426f84de 0xe9e1d3853089a3)) (q (w 0x29aa285c54d0a61 0xbac6d745178796 0x142e1bd850a8a47 0x27822bdc21b13a1) (w 0x80a2c4c36106b6 0x3f423d458f843a 0x17d636189c48be3 0x17e6126809b05a5))) (q (q (w 0xa6414a81851251 0x183e2ea85868c0b 0xa52330c2d51331 0x61c27e4663855e) (w 0xa540f78b028cf7 0x93c4e589cd167e 0x1a7e59d84148d13 0x21e0fa81f9010d)) (q (w 0x11b20fcc36f1019 0x370c3b7446d8d56 0x277c39546ab8fea 0x7a40f182bc8d5b) (w 0xa8e70782a28d93 0x207a368c64f0e55 0xaf2236c0e108da 0x86c55a46d791aa))))) (q (q (q (q (w 0x1dee0758dd28ddf 0x20323bec2230ac9 0x10e409447f98b5a 0x206e2d987348873) (w 0xb9c0ca804110f9 0x81403d856504c2 0x1b7c29188770622 0x24c434288fd0c6e)) (q (w 0x11f2020c1470d42 0xdbc0224147870a 0xb9e14e8e22808b 0x20b63ed85bb0f25) (w 0x355a420c9a11685 0xb3c5f0829f039e 0x2ed443b48598ca2 0x105c4f3487d8436))) (q (q (w 0x132403d81a106ae 0xffc25d866b0aca 0x22ec31a83d7073e 0x81442886df0cd2) (w 0x12141f841a1843a 0x21fe1eb84c886af 0x2772133c22304cd 0x2cf423e89f50816)) (q (w 0x161c21683e29103 0x3407b80a100de 0x22061df888108e2 0x27d427d856b07e9) (w 0x220402c80190d46 0x1332440c3bf074a 0xc6610282070632 0xd439689a518a9)))) (q (q (q (w 0x114434844cd9102 0x18cc35d4881889e 0x11e2319c07b0996 0x8f2081c4750206) (w 0xc3a11eccf500a2 0x137c4f7488b904e 0x74458281871476 0x3843d448b7839e)) (q (w 0x182c08e48c98fd6 0x236e2028d7e823b 0xfd2100c21b0401 0xb5c5b1436186c2) (w 0xe240e9853291bb 0xf5c542812a83a7 0x243633e8dae9217 0x2572487cc810ac9))) (q (q (w 0x1bc600580ff0de2 0x1f4a48ac1d518f5 0x11f248dc7fd18ea 0x4aa4a3c47b12fe) (w 0x92438e482b9056 0x35f2124c1590f6e 0x5643b84963947a 0x93c45a82d50492)) (q (w 0x226401a8017015a 0x1cfc030811d00a2 0x156a124c1cf045e 0x178429885a50652) (w 0xa7c28984e31d66 0x5ac117824919be 0xe40e7828b049e 0x7d411e424980ca)))))) (q (q (q (q (q (w 0x22d614788b519ea 0x22d42b4c5690419 0x5c14782430492 0x92608e8035039e) (w 0x15a6121822f0ad1 0x39ba124c6090491 0x22d612789290186 0x37211ac3cf0469)) (q (w 0x269a4b6c311118a 0xe741d3497b8436 0xe9e0ac873a873b 0x350a4bfcb19018d) (w 0xbc4684498b81de 0x39ba4c9c7b50fee 0x22c24d0c0c1049e 0x26ce3b487af0cf2))) (q (q (w 0x26fe3dd8e1f0621 0x1d9a4eecc770f99 0x1dd43b4876f0afe 0x1d6c4ab87ea8aff) (w 0x24343da47698fee 0x243609688171046 0x1d3c3e389570f89 0x15fa3b4c769121a)) (q (w 0x1eda2bfc76f19b6 0x56433e89579b5e 0x15fc408812d1046 0x1bec2f5840e93bf) (w 0xeec350869b10f2 0xdac04381fd1366 0x138c4aa802702ba 0x258c27d84f7065a)))) (q (q (q (w 0x93c4a98bff02d6 0x9e16a828f015a 0x21e096893b0775 0x1db41ddc21b12d9) (w 0x1dd43b787670ef2 0x1ebc1dd87c4881f 0xeee3e687d30f8e 0xcb42718d45010d)) (q (w 0x1cd451e844514a2 0x156c20783bb1cda 0xb0c01382f91a86 0x182c00380ad05aa) (w 0x17442e9858d1342 0x3474193860907de 0x90c21185a50652 0x93c2ff8e0d116a))) (q (q (w 0x22d401a82cf0c0e 0x5c45288962804f 0x9c0ea81cb09c6 0x108c2d283270ba6) (w 0x93c2ff88b50486 0x17fc12488b4804f 0x13fc28989de8397 0xca46a1897f0bc2)) (q (w 0x92616782d5015a 0x13fc4ef85131a85 0x9721ddc2cf05aa 0x2a408f80810106) (w 0x2b423d82490776 0xb3c17c80750e56 0x2a648688108107 0x1dd43b7857b0ecd))))) (q (q (q (q (w 0x92405487ce8493 0x17842268eb309f6 0xb3c16a80ad0776 0x178428a8d428153) (w 0x29b461e849f087e 0x20c23f80a90946 0xd401c872b000e 0x57400a40838062)) (q (w 0x12e44a38325074a 0xfc425487ea8153 0x1a7435b8e991326 0x208c19686fb12a2) (w 0x4b427e86410c86 0x576271857f13be 0x178422687690491 0x11ec4a9815d09fe))) (q (q (w 0x2ffc0b589550152 0x93c01380831802 0xa2c0568243049a 0x17fc3048607051e) (w 0xc401c860b0e56 0xb544d081cb00ea 0x3a9445a8035059e 0x9e304860b1342)) (q (w 0x1fda03acc590f69 0x26fa041c7151a46 0xdc01340a98ace 0x86c6a64027916a) (w 0x1fcc3db88070992 0x5760ac880b1022 0x1cd2124c0371169 0x39b40ae825d9846)))) (q (q (q (w 0x9e43fa415d89c6 0xeee3fb8a0d0f6a 0x9e41f7c0530e25 0x14c39044a987ae) (w 0x2b43ba87bb107a 0x1456029871e8973 0x145425480530e49 0xb541dd84b907ae)) (q (w 0x12a60ae8035059e 0x564736825d100d 0x404077895284bb 0x308c29b880a81df) (w 0x39b44a887350ac6 0x138c10d8daf0d02 0x14564928d3e8973 0x15ee23f8c5b0f66))) (q (q (w 0x12e43f585150eb5 0x11fc24284910af6 0x1fdc25c87b48a2b 0x3bc16782d50a2a) (w 0x16fc27184a904ba 0x1cac2ff8609000e 0xb3a254c4ff0c16 0x144c0b8803503f6)) (q (w 0xe242988ea909c2 0x93412782490952 0x181c45a828f0486 0x9260e580271342) (w 0x138427d833b018d 0x93412783891d52 0x9c45a8007051e 0x92063c2491342))))))) (q (q (q (q (q (q (w 0x8e46be81b30192 0x182c0038d4300a6 0x564427815c804b 0x944a983bb00a6) (w 0x9c45a828b0b7e 0x72c305872b0c12 0x138c27b85ff0c0e 0xa3c124824f018e)) (q (w 0x2da2012c2c305aa 0x17fc5368c3d0846 0x22d41458243004a 0x2042012c24f0492) (w 0x1c0c342815912ae 0x121429b87ea8193 0x17ac2f482f11c82 0x25fc2f0858d0192))) (q (q (w 0xb54012838706fa 0x22d4003828b049a 0x97412484f70c12 0x72c39580c709c6) (w 0x2684013860b0bfe 0x96127828f0c0e 0x31e45a80351961 0x9606382c10049)) (q (w 0x9444c8053004d 0x22d430589a10c12 0x9e4c48c32804b 0xee2063ce230fb9) (w 0x121402240c9886a 0x1f1c59a8754808b 0x1e8c3f287f50ffa 0x10e455b415992a6)))) (q (q (q (w 0x576466882301aa 0x39c20e5c67d0e52 0x2cfc6a3824f0076 0xa7459182d50e96) (w 0x1d6c719821b1b5e 0x166201dc6070bc6 0x98c2f681eb083a 0x1be4088810f0466)) (q (w 0x1ca406a815d0c72 0x66c24485ad0b66 0x1cc44fc82eb0622 0x4a43ba415d8396) (w 0x72e342887910ee 0x351c0da8d170e7d 0x93c2188dd309b2 0x39b459f80eb08ca))) (q (q (w 0x1dcc413887683d7 0x72c36c81eb1012 0x62c14e89cb015a 0x1cac303800d1a92) (w 0x351c06680eb038a 0xbe46d38b3f0236 0x1cc40ae87271cda 0x2cfc26f877a81d7)) (q (w 0x10c435f82f91b4e 0x35220e5ce6d049e 0x1d7417c89090566 0x11942d681cb01d6) (w 0x5ac0b78e6d02ba 0x72e113872a81d7 0x11a429b869706e9 0x10cc132868b08ce))))) (q (q (q (q (w 0xfc41e883d5089e 0x1b0438184c9098e 0x12142d685b30d62 0x16ec075872c83d7) (w 0x8e61e783b881d7 0x9262b1835114ad 0x40e1853712f6 0x192432a865d02f2)) (q (w 0x252c17281950c96 0x86c43b8daf085e 0x208c33e864312a2 0x2f8c29f4001825a) (w 0x16b4304879684bb 0x198442c428b8b76 0x145c35c87890df6 0x35a421b89ff019a))) (q (q (w 0x7ac43c812d0256 0x39b4145878f090a 0x10c43c585ad0f2e 0x181c3ca41eb8b76) (w 0x13743c981eb0517 0x16b43cb8e6d04ba 0x7ae2dd84310f16 0x360400082e91161)) (q (w 0x16b43b185b70436 0x1cac14585bb0862 0x16b43cb876303d6 0x181c3ae40018b76) (w 0x5c410d82f50eb6 0xb540b981810fda 0x19f401d41eb836a 0x4b40c388230e56)))) (q (q (q (w 0x2b435f87470eba 0x10c46a482951196 0xee736824f0b5a 0x20143ae818b1195) (w 0x16b42db803b148e 0x1d7400b88ca8077 0xec58289cb148e 0x1dda01dce6d0b5a)) (q (w 0x291c056830f115e 0x97658289cb053a 0x1cac44281eb0ee1 0x275414a88b7015a) (w 0xb540da825d02e6 0x93c01d8b3f139a 0x16dc73680eb0002 0x1cc40ae84650b5a))) (q (q (w 0x30dc64340018e5e 0x61c395403b830e 0x3944217877881d7 0x7ae2db87c882bb) (w 0x3720c7c019031d 0xaec06ece770aea 0x190446989370df6 0x976242881f01c2)) (q (w 0x3552145c0250531 0x112a160c24f006e 0xd4619d84090176 0x181c160800d10ea) (w 0xa6a1bac6071086 0x93c3718db313aa 0x28c59f89cd03de 0x7c4e543bb9b7a)))))) (q (q (q (q (q (w 0x5c361441d8042 0x1ccc1ba8423849e 0x17e40f783ae86eb 0xebe1d7800c8867) (w 0x93c2c285f31b49 0x9cc2ea82b28873 0xb0400683bb0953 0x93c14d8295034a)) (q (w 0x10e451d8b048973 0x4c408f443993de 0x1fe04283e300fe 0x1d9c2078e690edd) (w 0x4b47338738810b 0xc9c2d38609010a 0x19a4312807f068e 0x1554294806f040e))) (q (q (w 0x5cc0c0872b03b2 0xb540568b05116e 0x163404b80b713ca 0x10cc0b885f9036a) (w 0x26c12785f31c0e 0x10e400683bb04ee 0x1fe16084b9075e 0x14a41a383e700dd)) (q (w 0x30c2042c1d909ba 0x4e473e88230cfa 0xca4042805f009a 0x17ec2d38613064e) (w 0x381c03f829d0baa 0x25c21982770be6 0xeec2fc809b016e 0xb5421c89e5001a)))) (q (q (q (w 0xb0425c80ad075e 0x93c08e84230e66 0x21dc39f404d86ea 0x2161628d6080ff) (w 0xa4a098c0ff15e1 0x2c098428b8516 0xc9c1fd8bf48263 0x5fc157828a8583)) (q (w 0xf9c1fd89f6868f 0xc0426f437587da 0x24fa180cc0b080a 0x86c72b43bb80a6) (w 0x1d9c09d871287c7 0x1d02044c0890e9a 0x2c371440f8b6a 0x10e62cd85828867))) (q (q (w 0x8da153c009054d 0x24604423781c6 0xebe08d83ae8973 0x2bc228ac94119b1) (w 0x2414445298016 0x14fe0a18c7e8513 0xc82052c0a5088d 0x1c1dd4321827a)) (q (w 0x10462088a128777 0x2922bac21d1215 0x4cc15640a5813a 0x15ee0058b948267) (w 0x104225ac0bb0969 0xd9459944118676 0x15fe24286a486cb 0x34122ccc2191055))))) (q (q (q (q (w 0x404659459b889a 0x112c07b8a928b4b 0x1746202884d1b3a 0x322eac81d11c1) (w 0x30dc61345f98a2a 0x18e60bd872a8bf7 0x1fca324c3cb0ea1 0x19dc2c3464b8b62)) (q (w 0x197608e87308cab 0x96e16e825b111d 0x482330c55b14e1 0x6b45f341218606) (w 0x2eac38c430397b2 0x19de38887130e4a 0x1d943bc8bab0ecd 0x384694469b8eda))) (q (q (w 0x1ac61a381708d4b 0x1b0e6b8885b0255 0x1b8e20482530b15 0x1c20d1c1a31491) (w 0x1fc2038c0090016 0x205448d872199de 0x189433a47638fa6 0x44e08987be8ed3)) (q (w 0x18fe40f863f147d 0x1f1c3fb8d2313b1 0x1f1c3fa836f0ede 0xa0458f477b8fca) (w 0x1c6c38a86768f8f 0x1dd4111870a8cef 0x1a6e34d87158ece 0x5ec48c81ab1609)))) (q (q (q (w 0x24c41dc873282f7 0x201624287d28357 0x1f12405c3f7156d 0x22ec33a4805900a) (w 0x158c1e58e529023 0x310423e481d8ace 0xb74514482788f6 0x14ac60385329057)) (q (w 0xc5e1c38316907b 0x1eba426c21b0e55 0x2b9a42cc7bb0796 0xf2c3d4485b8716) (w 0x15460e48550915f 0x11e245ac37f1631 0x28cc1c58447130e 0x186245bc8a7080a))) (q (q (w 0x66c2f6826303ce 0x1ca2485c311061e 0x243614e82950182 0x82248cc03907c1) (w 0x37dc186491b9a92 0x1c0c37f868512a2 0x59e0b385ec8dff 0x10241a884df0b15)) (q (w 0xe4470492584a2 0x24ee53a84210476 0x1d3e3a782db0f5d 0x1caa49fc1bb0f95) (w 0x10741a149419286 0x2c140d784fa928f 0x4f43ad49578302 0x188c2b2413d8eea))))))))) (q (q (q (q (q (q (q (q (w 0x258e1e7877c8c47 0x359a4bfc21b0ac9 0x261e5a888e10072 0x32a24c9c9a50065) (w 0x183444c49a18012 0x814141878e9367 0x234c333811d1806 0xc8432086430f6a)) (q (w 0x1d543b7821d1c8e 0x1e45ab87fd0fee 0x1adc63588148507 0x391c504882307ae) (w 0x18ba4efc72901a6 0x10c102812d1bf2 0x282447e88790056 0x1b042a185410c66))) (q (q (w 0x1d7c25d821d16b2 0x277c3ad85c30e8e 0x150603c8b570506 0x10641e9834f0db9) (w 0x2ebc2f584c9036e 0x12444ac82bd10fe 0x1bec46980d305c6 0x391c41186b70c82)) (q (w 0x12341a98546857b 0x21fc2b388970d92 0x20541eb821d0aea 0x254433386b7057a) (w 0x1904321882311a6 0xaf639480d31c8e 0x3c00880d90c55 0x814096812b07fe)))) (q (q (q (w 0x87447e88790c6e 0x142408e81c681b3 0x68449681650e9a 0x179451186cd1b6a) (w 0x159c2b285c706a6 0x36436086e910fe 0x170c3a3875f043a 0xa0c2a082bd0eb6)) (q (w 0x36d206cc07916ae 0x21ec2b341658b8e 0x1ea0d0c35306aa 0x18d445d887f021a) (w 0x26c48041c787ae 0x1374621428384a2 0xb8e3ef8d18857b 0x29da1a7c1410b31))) (q (q (w 0xd561fe88ab178e 0x1cc21e9c1bb0ce1 0x52e39387390296 0xcaa1ffc5bb0f1d) (w 0x1caa20ccb4b0b12 0x126c15b448d80d6 0x150644e8ba88a13 0x14ca284c5091d49)) (q (w 0x1cc2295c52b11d6 0x17645c3453384b2 0x3374195454389ea 0x226c395457597a2) (w 0x170e0748dac8b13 0x18ae3dd81fd134d 0x39ba317c2190959 0xa2a319c3b3009a))))) (q (q (q (q (w 0x14cc39446718bb6 0x1b2614e828a8a67 0xa6414d81af1661 0x1d1e1bd8a268dbb) (w 0x16dc3d28cd7100d 0x106e39a8c710836 0x2dfc0c5801719c9 0x2bd4208833c8fbf)) (q (w 0x10460c5800713ca 0x21ee58f88251061 0x1cea44dc00916b9 0x17741d648eb8fbe) (w 0xa640bf818e93bf 0x16dc39a80c313be 0x1cac47581ff0fbe 0x12ec3dd417f80d6))) (q (q (w 0x21720c7c7b50e26 0x30c4db47df8436 0x28c04f868890bb 0x23ae12789ef1ba6) (w 0xe244dbc0370a61 0x27c04d814693bf 0x27ce08e82b693cf 0x27fe51b85dd0dd9)) (q (w 0x2eb42fb803d059d 0xb3c6fe45f79256 0x32d45194a0185aa 0x7600e8c3a9407) (w 0xb8e0c582e30531 0x6be27b81af1a31 0x21c620488710895 0x22f643b88bd1a09)))) (q (q (q (w 0x1eaa4a7c94f0a59 0x110c6024a0b98c6 0x2f140064a0d982a 0x285e034806312d2) (w 0x1d12497c5d3125d 0x181c55d4a198bfe 0x289616e8de29437 0x261c6b28cdd16d5)) (q (w 0x28a6019833b077e 0x116e193845b1791 0x2aea1acc3591479 0x366c15d4a378c16) (w 0x189c187827d0e6e 0x131c4a286c10d0a 0x9f650d8953169e 0x2aec22f844d0bfe))) (q (q (w 0x137451b85bb0e6a 0x251663285b50e82 0x10142e888ed13d9 0x9544cb826c91db) (w 0x10fc2e9858684db 0x3402380e504da 0x251401980b9017e 0x2aec50b8b1911da)) (q (w 0x1cd42da874118ca 0x11e13d82b50b76 0xc6444b827f1b71 0x132c360868511fa) (w 0x286c15a808303fa 0x1cac02785ff04db 0x28dc22f844d00c2 0x319455d8a1709ba)))))) (q (q (q (q (q (w 0x16d43a085bb0e6a 0xc662ff8aba84ff 0x9b24cbc5d90321 0xc644cb872b00aa) (w 0x28dc22f844d001a 0x2aec26e8a1704fe 0x1cd42da874118ca 0x12dc136427f8b76)) (q (w 0x137451b845f089a 0x2c64476894501c6 0x9fc6328abb142e 0x1d042dd8735008e) (w 0x38e55d85ff0b6a 0x20c26581ab0d6d 0xcb4071872b00b6 0x11c13f84090896))) (q (q (w 0x286c2da8741142e 0x2aec22f844d18ca 0x1c92023c5bb0e6a 0x2c7c18988150446) (w 0x1cf45d9870681c7 0x6ae50d873f0e8a 0x1ebc2e88ca30f65 0x1adc49881ab0f72)) (q (w 0xcb402d80830996 0x112c49784391426 0x16d43a084090172 0x117c2268c651436) (w 0x28dc2dd87351576 0x1bcc2bf426d808e 0x1ecc29b836f142a 0x1eec3e087b90f5e)))) (q (q (q (w 0x1adc46687050356 0x319450d80830996 0x24bc21e854284ff 0x17fc555827e8873) (w 0x9b4608806d0872 0xad42da87410a42 0x117c2268c651436 0x9ec2dd87351576)) (q (w 0x32136c047146e 0x15460a8eb312ce 0x319413e814f009e 0x1cd455d845f089a) (w 0x11c51b827b0b76 0x2e45fe427d84da 0x9fe2028c1101ee 0x17fc50d843904f9))) (q (q (w 0x319413f826d0bf6 0x1d0415a8abb008e 0x9ec2dd87350b6a 0x1f0431587b884fb) (w 0x1aec4a884390356 0x17fc13e80830996 0x11c136872b0bf6 0x286c2da8741146e)) (q (w 0x2aec22f844d18ca 0x1ce413d85bb0e6a 0x2aec2dd873508be 0x16d43a08c650b9a) (w 0x1782023c5bb0e6a 0x54c68941ab8caa 0x9f61238dd284db 0x132213fc6991899))))) (q (q (q (q (w 0x329c00644399712 0x34e225bc055009e 0x14860e8894f1ab2 0x15fe10e891110fd) (w 0x23d2002c0050c59 0x129469f45cd931a 0xdac23f8a688ba3 0x11d2316c47d08f2)) (q (w 0x208c1b586b71c4a 0x18b4066812b13b2 0x195646a8e4688eb 0x2caa34cc2691201) (w 0x12cc00646f3830e 0x23d64f3800c91db 0x26d41ecc3d916e5 0xb2c0fa8cba928b))) (q (q (w 0x259e0c3820d1aba 0x8e20edc11d03b5 0x91c664427f84fe 0x161a4cbcd5d072e) (w 0x7f444b44a98952 0xdec470883493cf 0x1ccc22f8743136a 0x28f6106872a9477)) (q (w 0x2192520c45f1085 0x26cc71a4a4388be 0x104439587290e0e 0x34035806900b2) (w 0x1341a887310e5e 0x1cdc399873d023a 0xde452187410c52 0x26d452088e106fa)))) (q (q (q (w 0x1ccc11d845f0e86 0x1ccc11d8a3b08b2 0x964394405988b2 0xdf622f8d8884b3) (w 0xdf45cd843d15a1 0x116422e845f0bc6 0x1d121bec60d1482 0xdf61be84118c06)) (q (w 0x26ce3a1811d0c51 0x188a51dc40515fd 0xf3c11186ff1bb2 0xc2c18f46238a6e) (w 0x17a438186ff0d0a 0xfcc1cb430b8b8a 0x83c10d80150e56 0x1a042e08e2e802b))) (q (q (w 0x1bfc44f85c58bd2 0x16bc396830b002a 0x1cbc16e873d0a6e 0x188c3838049002b) (w 0x1cbc16e8a810e4e 0x1cf41b785370e86 0x5c421e89568c47 0x271c17c82f50b0e)) (q (w 0x1cb4354824f1212 0x1d0c2d485af0e82 0xfdc257874085eb 0x373454d85a90df2) (w 0x1c9a21ec48905d6 0x1174311843d05ea 0x117c3a18459136a 0x1cc426a84d300b2))))))) (q (q (q (q (q (q (w 0x1d14306873f0c22 0xbd61be873d0c06 0x229c59083811795 0x117c3a189b51b0e) (w 0xe0617a8737099e 0x1c1c3968dbd0029 0x258c2f485af0b1a 0x147c38286df0df2)) (q (w 0xdac1d18a6709b2 0x16a43a088a7080a 0x1cdc1c0872705d6 0x1d1439f853705ea) (w 0x183426784d50e62 0x1174308860309a6 0x117c3a18459136a 0x20d402c837d0e7a))) (q (q (w 0x357200ac45f0e86 0x1bcc7564059847e 0x1b413f873285eb 0x1cec30487430a02) (w 0xcb4383822305ea 0x304224806100b6 0x183439f80150e5a 0x182455d427f8e62)) (q (w 0xa9a13fc27f05eb 0xfe400680731706 0x1cc5c18c6486fb 0x1e41be872d0012) (w 0x54757801504fe 0x55c02a8db680f3 0x1cb203cc0790e0e 0x4dc060838185ea)))) (q (q (q (w 0x28621d1c07901f2 0x24c402086df134e 0x86c3968abb14fa 0x10639983cf0e62) (w 0x10426286a114f9 0x4d40318733079e 0x10609c87310436 0x1c9a09ac6090e85)) (q (w 0x1c1c1d181530082 0x9fc3958079009e 0x106306873f002a 0x379203cc92b0e81) (w 0x9fe49d8033092a 0x29f409c84c50d41 0x103a1d1c0c1026e 0x2eb4207443d934a))) (q (q (w 0x10f439b82a50e7a 0xe8c39685b90e76 0x1ccc3958781079e 0x18401a80370e0e) (w 0x5401c804f00c6 0x1cbc398860d0e7e 0x55c03943a38082 0x111c43481370456)) (q (w 0x16d439683f90892 0x25a402080150e82 0x3aba115c1ff0746 0x24c453e440f930a) (w 0xf3c3938c190cfa 0x4dc383873302a6 0x8ac395805b00da 0x183439f8015081e))))) (q (q (q (q (w 0x25a4020872f0e62 0x1cfc11180418746 0x102036c7310c1a 0x1c1c02d872b0436) (w 0x1cc4306873f00da 0x1b61fc89c88083 0x102115c2dd0e89 0x541d1896900da)) (q (w 0x1b630488648083 0xff447843a38e82 0x135c39b83ed01c2 0x17a423f858d1476) (w 0x183439f85371332 0x1d1416e81390746 0x1ca40a087070c06 0x1cc43978041002a))) (q (q (w 0x17a45ba82ba881f 0x333439b853501c2 0x103c39e84dd10b6 0x1cbc301874505ba) (w 0x16ac39d8b1d001a 0x1d0c2d7872d0dda 0xadc39887290c12 0x103e1d180150082)) (q (w 0x14d410d830b0619 0x13746e88ccd0e56 0x16ac39d87310e7e 0xc2e3a185af0e5a) (w 0x170426b83c11565 0x14dc4cc85e908fe 0x254433e830b0e7a 0x1cfc20786730cde)))) (q (q (q (w 0x180c3a282dd0c1a 0x1cec58e800d0e5e 0x16bc39686ed0b56 0x4e439886090e86) (w 0x33d2186c3a3002a 0x83c10d872b030e 0xc2c39e85370dfe 0x3418687030d0a)) (q (w 0x1cec39686ed163a 0x183439f85ab0b5e 0xb7430487430746 0x1cbc00a86030e8a) (w 0x28643a1430b8e62 0x38441885af144a 0x2bd439b872d015a 0x1cf2186cd3d163a))) (q (q (w 0x158c518853709ba 0x33d44a8820f035a 0xc7c0c3800d0d02 0x1cc416e8abd0dda) (w 0x10440d6c4ff0e7e 0xe8c185860d061a 0x1cc402087290e5e 0x1cda207c609002a)) (q (w 0x27f420a836b114e 0x1364382873d0e66 0x193c33e8c891856 0xb7455e831f030e) (w 0x1cc420786030e8a 0x1cfc1d1830b0e5e 0xca207c6090c1a 0x250c61583351382)))))) (q (q (q (q (q (w 0xc340d68abd030e 0x1cbc1d1830b0c1a 0x5439880410e52 0xca0d6c40f0c12) (w 0x12ac24c827f1ace 0xc3420781ad0e8a 0x1ca439783a30616 0x6b600a87310082)) (q (w 0x4b439b80ad13ad 0x2c8c33e8823103e 0x1cac10d86030e8a 0x1043948731035a) (w 0x1cfc1d1830b0e5e 0x4d20d6c0150c1a 0x6b409ac73b0b56 0x35046b08540835b))) (q (q (w 0x1cf4395820f03a2 0x19f44cc8daf0622 0x4a432088230df6 0x275c24d80ad056e) (w 0x1cfc00a8d3d080a 0x10439487310c1a 0xe0213fc47f035a 0x9fc01983b3009a)) (q (w 0x9fe1d18745035a 0xcc1d9804d18cd 0x1cca185c1ad0936 0xcc4056836b010e) (w 0x275c4e089a5065a 0xadc06a873711ca 0x33402087290e4e 0xf7c5144087802a)))) (q (q (q (w 0x126c5e0830b0066 0x9fc1d1808701ab 0xbac06a8726810f 0x3563a28731010e) (w 0x1c9c06a8117074d 0x1cc43a2808705d6 0xcdc75740878c06 0x86c39580510c52)) (q (w 0xdd439b836f121e 0xf9c1f683eb0e66 0x1d0c00a80870e62 0x1cfc29b851d0c12) (w 0x35630187450c1a 0x93c08bc05102a1 0x86c3a0872b0dda 0xbac37a8abd0b52))) (q (q (w 0x135c09c815b0e4e 0x6b4398853701aa 0x180c3a2860d0e7e 0x18243a18015010e) (w 0x112437689f081ab 0x15c4f2820d001a 0x1cac29081d100a2 0x20ea0a8c20f0436)) (q (w 0x1cec49586ed163a 0x16a42d585350e82 0xbac55e81510dea 0x1cc409c815b0e4e) (w 0x1d14306873f035a 0x18243a180150c06 0xd6213fc0d50e7a 0x1d0412783fd1272))))) (q (q (q (q (w 0xfb43a186290b52 0x1cf413f84d707ce 0x21c0d6801501aa 0x202c39b40d58c12) (w 0x233412788b71272 0x16ac33e87410e76 0x1cfc0a883110b52 0x17120a8c74505d6)) (q (w 0x1caa13fc3110dfe 0x93c13f821b022e 0x14dc2d487410dda 0xbac55e81510e7a) (w 0x135c09c815b0e4e 0x1ca439880d50782 0x183439f81ad0082 0x5404386030e8a))) (q (q (w 0x32043c6090e86 0x1bb458e84dd199a 0x14dc3a0873b0e7a 0x9fc2d485ab0a6a) (w 0x20d206ac5af0e5a 0x1cb46c48909163a 0x50406a82d50b5e 0x38b439f87430446)) (q (w 0x1c1c111814101aa 0x1d143048743010e 0x10439481ad0c06 0x183439f80150e62) (w 0x106120812c802b 0x1d02043c6110029 0x12dc62a40d586ce 0x39a409c87170e5a)))) (q (q (q (w 0x157439c83070296 0x52e6058740822f 0x1cc20a8c575116d 0x1cc430581171366) (w 0x28dc396415b822e 0x90639881ad823a 0x1d02127ca1b0e59 0x1a841dc41b98372)) (q (w 0xc362ac856c8617 0x391a19bc0870e69 0x4ee069813b0dae 0xcda1acc58b0e81) (w 0x26843a04337816a 0xdd62f989c686cf 0x310c2c288ab17c2 0xe6c2a2438184a6))) (q (q (w 0xe8e5d4872a8737 0xaea08bc1170e61 0x9721d3c0e105ba 0x2c1c23b425d85ba) (w 0x1941dd43df870e 0x270435180630662 0x74c2e643e79126 0xfb6202874087d7)) (q (w 0x1d0212bc56f04ad 0x92c3a04247848e 0x10162cf87408497 0x1d02207c5850e81) (w 0x161c3a0443d8b06 0x11de26e874088bb 0x138a24cc89d0e81 0x15f43a044ab8ade)))))))) (q (q (q (q (q (q (q (w 0x133e2c08740895f 0x1d021fec3fd0e81 0x100c3a044018802 0x102e20587408807) (w 0x1d02204c4090e81 0x94c3a044d38b3a 0x946128874084a7 0x247226bc56f0f61)) (q (w 0x26943a044dd8ade 0x13862b784e089c7 0x1d02280c9ef0e81 0x299c3a0451f93b6) (w 0x156651087408a8b 0x1d022aec9cb0e81 0x20bc3a0456d94ba 0x160656887408afb))) (q (q (w 0x1d022c1c56f1595 0x2b3c3a045858b42 0x162e42587408b0f 0x1d022ceca910e81) (w 0x22ac3a0459f8dfa 0x16e65b787408b43 0x1d022e0cad50e81 0x15bc58945c591ca)) (q (w 0x184654487408be7 0x1d02311c6ed0e81 0x2dc43a04673968a 0x1bb65cd87408daf) (w 0x1d0237ecb210e81 0x15bc4d446ff9822 0x1cee60687408e2f 0x1d023d8c56f1621)))) (q (q (q (w 0x2f8c3a0480b9456 0x20ee2b78c34905f 0x1d02425cc9f0e81 0x32c3a0486997c2) (w 0x227664287408197 0x1d0244fc9270e81 0x29543a048ab9336 0x239669e8740916f)) (q (w 0x1d02478cd3b0e81 0x35243a046f78dee 0x243e50f87409213 0x1d0248ecd470e81) (w 0x168c3a04927960a 0x24ae6de87408b47 0x1d0249dcb430e81 0x36ac3a04969980a))) (q (q (w 0x13b627687409337 0x1d024d0cda70e81 0x36743a0435d86ba 0x26a66d08740934b) (w 0x1d024d9cda50e81 0x371c3a045558aaa 0x10ce2198740938f 0x1d024e4ca4f0e81)) (q (w 0x374c3a049cb94a6 0x27be547874093b7 0x1d024f8cbad0e81 0x15bc31049fd9a36) (w 0x287e2b78d7c8c43 0x1652401c56f1005 0x15bc3e745958ade 0x28862b78e388f9f))))) (q (q (q (q (w 0x1d02514ca5b0e81 0x15bc5f54a2b9d3e 0x8261048740946f 0x30fa460c8c10e81) (w 0x15bc18a4a3b8ade 0xcf62b7833c862b 0x1d021b2c56f06c9 0xc743a046e58dca)) (q (w 0x15ee2bd8740863b 0x1d02435c56f10d5 0x15bc6934a419a16 0x291662187409487) (w 0x1d02524c56f1b15 0x1aa43a040338066 0x141e28387408d53 0x1d024cac9950e81))) (q (q (w 0x229c3a04a4f9b62 0x46e08d8740914f 0x1d02328c6510e81 0x26143a04a539bca) (w 0x27364e68740930b 0x9ba1c7c56f071d 0x183c3a0426f8ade 0x7060e087408c1f)) (q (w 0x1d02420c8410e81 0x32243a049399272 0x1336266874094ab 0x1d0252ccb3f0e81) (w 0x2fcc3a0404d809a 0x1a26344874094b7 0x2e021d7c3af0e81 0xc043a04a5d8ade)))) (q (q (q (w 0x108e21187408603 0x1d021a8c3510e81 0x2db43a0441d883a 0x209e2b7882694cf) (w 0x1d024abc9570e81 0x216c3a049939326 0x2496492874090b7 0x1d02371c6e30e81)) (q (w 0x251c3a0491b9236 0x5ee0bd8740928f 0x1d0212dc25b0e81 0x9f43a045f78bee) (w 0xaf615e874084fb 0x1d02438c8710e81 0x285c3a045758aea 0x28365068740942f))) (q (q (w 0x1d022b7c56f1135 0x15043a041ab8356 0xd561aa87408a83 0x1d0244dc9d70e81) (w 0x27fc3a042838506 0x27fe501874093af 0x1d0222dc45b0e81 0x24bc3a048eb91d6)) (q (w 0x280e68a8740925f 0x1d024cbc9970e81 0x12a43a04a699bde 0x5460a887408953) (w 0x33ea1c0c3810e81 0xafc3dc470d8e1a 0xafe3d987670f36 0xb3a0f2c1e50ff5)))))) (q (q (q (q (q (w 0x29fa3a0c8691166 0x2572537c0f500ce 0x9d40554a7787da 0x111c053842b0232) (w 0x307c12988690812 0x19c2da800d0172 0x82c16940a794de 0x2e4396824d1656)) (q (w 0x29bc03380a7001a 0x101c5fe40a780c2 0x16c43ab40ab81ee 0x466124856481ef) (w 0x1172124c3d51a9d 0xff411d42538142 0x17e213ac445130e 0x2ac433f442b8dfa))) (q (q (w 0x21a62908b0e8bf3 0x1fba537c4770a41 0x308253fc75d01ae 0x14d4298435b86b6) (w 0x86c71786809503 0x2744d24a839b5e 0x27637f814b148a 0x7a40cf826105d9)) (q (w 0x28fc43b8daf0fbe 0x254436086850796 0x132a0f4cd050d76 0x181c04142ed889a) (w 0x2a1670187fa8dff 0x26b66fe89ad0f81 0x15ba543c1e30385 0x30c19e4a898186)))) (q (q (q (w 0x121429b8e14867b 0x1df61eb877c9517 0x9d2547cb531131 0x158a548c33b087e) (w 0x21cc1ed4a938a6a 0x27c5aa48739232 0x158c29b81c29233 0x1e9430c84eb0cb2)) (q (w 0x13ac54946199646 0x5760ae88070a62 0xefc29a83c10ac9 0x221c44b87ff0a62) (w 0x78430c815d0bfe 0x10bc1308029032a 0x36bc41c806f1296 0x25440ff897d10ee))) (q (q (w 0x208c33e86430cce 0x1944f2415d825a 0x1cc412c815c8c33 0x1cac1d6811d015a) (w 0x1cfc1ed83b3009a 0x2e64615415d87b6 0x5cc72b895104b3 0x4b44a5842f0c86)) (q (w 0x261c4f88ea50782 0x2b4026815d1522 0x7f421f83ad1072 0x4741d986190e56) (w 0x5761ed87291232 0x19664c389f51679 0x1e941f581bb1af1 0x1b241f5c4e10b62))))) (q (q (q (q (w 0x196440187b71292 0x252c21781730b62 0xf9c44c4659823a 0x57401a85830cb2) (w 0x1864395806f03fa 0xeb408e80ad07b6 0x5763948919087e 0x20622c1c6011401)) (q (w 0x1d743f78603156e 0x22c416a81250c12 0x4b4320893707ee 0x1eda30cc0ad0e52) (w 0xf9430c87bb04b2 0x4b43218951023a 0x16c4395894b02e6 0x19401a80310b52))) (q (q (w 0x1ca41fd84250842 0x9660ae83fd015a 0x1ecc3da813f0e99 0x18642c188b08c33) (w 0x9640af83f5023e 0xdc018811d0782 0xfec2128421006a 0x24640ae83270652)) (q (w 0x9661df8729015a 0xfd609c811f0111 0x306c10c81070991 0x57c1e0811f0c32) (w 0x7f435b83e5077e 0xfd409682591046 0x19401a80310e56 0x1ca448c811d015a)))) (q (q (q (w 0x574210842507f6 0x10fc1d6809f001a 0xeb404f886c820f 0x215a083c107087e) (w 0x41e0838441013e 0x57638980d90f35 0x34da12cc7810621 0x41e04f81070886)) (q (w 0xeb64d68dfd0f35 0x1da1f2c8330f7d 0x2d440624077820e 0x1dc21f809f020e) (w 0x5c0318ad880ef 0x1d443e0407780ee 0x1ed43dc87bb0f36 0x11bc647409f8e9a))) (q (q (w 0x269c35e8dda87eb 0x109646d878a8843 0xa2a210c3d70841 0x10fe0b782a91a96) (w 0x2d943dc811d0f25 0x21fc36088790c5e 0xfb423d87db08fe 0x10a0a1c14308fa)) (q (w 0x189403d812b021a 0x59410240438c6a 0x18c436580430cd2 0x14ec29c86910646) (w 0x68420b85650ace 0x140074043843a 0x4ac03e8011011a 0x21e431b8205025a))))))) (q (q (w 0x132402186e911fa 0x5e2002c21d0976 0x187432b84eb050e 0x159c008808d032e) (w 0x814096812b00fa 0x23f443c863712a2 0x87400286c10d76 0x19a431a807a800b)) (w 0x6f4177858f0056 0x7c005043a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,2312459644815663473045342135779359),(2,2292177233700448645678195575758858),(7,279806791223199297568139108369),(10,15101255872),(14,127008760848519),(17,1080987069898670224),(18,1121499123834839191),(19,76171182131347188388020363),(25,995415378846400626),(29,8523413693231168676015),(32,827030392408698227366784401439),(34,37782879903088132489469969),(35,788217349924118560),(38,102816619053134),(44,1040432681274695731),(54,1843315),(56,113260302065808),(58,8265006121920630620221),(59,14161666199),(60,1062978720179241074),(63,11806997106822568337440),(65,1080987069696835665),(66,8080525187430506422427),(67,1843415),(68,864778000343892001),(73,6368958884011645846577117779017768),(78,8338914727845095194738),(79,41875550224953371713215537228148113440),(82,118761685672083),(83,118210050777247),(84,61150978801173621121371667219259719712),(85,8523382168580378509459),(87,15090724729618744729610),(89,1842040971433844776),(99,39881180549390833732995647108125417504),(100,1504251209648308303),(101,1098981675721973874),(103,1841989291971141638),(104,309519165923789313519502458912),(106,1058472919313989746),(108,623994323613861535828511416337),(110,517286689366230118061172669833153459150879),(113,792357796324364807038459904032),(117,127005875298350),(119,9298167922280885215325),(123,126454307119132),(129,66499000698567076326113426),(131,950373333110866071),(132,981886983952621703),(137,9150593972440189042721),(138,15827815375333176762400),(139,15033958433),(140,7464223873909382567510261274902572),(141,846779546564911218),(142,1581239),(144,5111711971772808855189187672096916),(151,7932924208295196278922),(152,76473192153242926384005267),(153,968375087236636827),(154,1884385),(157,2213875024314985848849),(158,8855148809891133005857),(159,436899197002965021),(161,318540687151811073802031997648903717773329),(162,3752698912905893307607043270770714),(163,1058466323049865370),(165,1017933926738837618),(166,240188176272882659873069162527),(168,71032915289033846801662066),(170,6973162020228416397334),(172,5111746643766496111482519551737903),(173,1835041),(174,41875550200184899299463985026981953583),(179,37782916774041237999403034),(180,222104838832168),(186,31131758528153741401669642),(187,896306371543924372040243961903),(189,8670811988390866919538),(191,136903090692231),(193,4685689757393953241241532473016346),(199,871582331471090706600543387680),(200,1044962121572802695),(201,91282533294896197566595102),(206,8855419053355559501905),(208,34155438284886500071178257),(209,100617193595030),(211,9298140900131283918875),(213,616567892599378012461369319538),(214,193),(215,9150666051479267647654),(216,13614161041145035358255),(220,1032479775902164654429017956383),(223,13355924648406880313355),(224,616562451916671906465533198450),(227,1062186709440144929813533253649),(229,97318390079534),(233,1058470171138973835),(237,74962034730104752700743818),(238,63145348291007673556275872826944610333),(239,7018308004812538888719964559761467),(242,9150593986731289845789),(244,20605326087138375573040540156894117916),(245,126457662333006),(246,129206173704365),(248,8523382168583667310797),(252,9150638968849547518027),(254,1080969473349263407),(256,11142342363015744405542),(260,69520134534379144305754226),(265,34155991763778151293124625),(267,75264155635160452833616006),(274,986407080079843475),(276,132503030833198),(277,138542827675707),(279,1085468127255675049),(280,4169256924873861890079),(281,14020088509750529499165),(282,4169432591649756012561),(283,824246153520504977),(284,1504264403250888721),(285,123709286916303),(286,72542633514826559015665803),(288,64),(290,968375087236817043),(291,100617462112370),(292,34155733450810477121011761),(293,99517816004722),(295,1974454),(296,100617327632498),(297,1098993768202395762),(299,837768498751094899),(300,96722920790031218923503648),(301,37783138157505163483897887),(302,309519770017737202917385175071),(305,114859759342597481028821024),(306,7707625170669437038695704552898632),(307,111225787599529899735916561),(310,1013410532143898771),(311,616564265231618840321659682931),(314,69823768090473735042678898),(316,309519165923766780676683456544),(318,68312352552513623454531698),(319,309521583996838996413585424416),(321,8523220017003292156018),(324,8486326528306452881555),(325,1121499123901980838),(335,1121523314097250473),(337,136352328237113),(338,32342123342444150420537391),(339,8486470650642897944723),(341,1058466873409659027),(342,968375087236645023),(344,1116998273120755879),(347,105563720744993),(350,1058472916428152946),(351,6369256037378551627566080588136495),(352,1139531116678127770),(360,307042076882505450743671619628),(369,74962256293718160435232903),(371,458071970269077539887304269856),(374,1585386372356243488),(375,1771099123350495289370),(376,9298240005718076661856),(377,37782289463144991978422303),(378,1843255),(379,9334894775043940892811),(383,1884275),(384,70730241089731879131857010),(385,1040455770481967273),(388,7362824205291480153206371719323709),(389,237499880955974),(390,623994626214584615929455706284),(394,7785363769252576936051),(395,986402131270672523),(396,2072631),(397,76472638732920062094139546),(398,842273747377414258),(399,96722588789153246367678496),(400,2398342468350616248337),(401,216059672625224),(407,15053002578592818323462),(411,123698749366295),(414,8043748803868984664179),(418,4206258514807447158802),(419,1121499123834757255),(423,2398346971400487780369),(424,8523364149785433104498),(426,8338896712343852466290),(427,106390084321065885076414496),(428,124258908258418),(429,127008157278374),(430,1049459124130234482),(431,127007083249801),(432,8855446081008154804368),(433,117658348314654),(434,41210936224587150240700897138117329011),(435,8486470661086043594866),(441,7343049349592778218679346689310730),(442,136355885252797),(446,65289927201415417851674762),(448,1117016964952383602),(455,579422134970316159343226077299),(456,70730683825120790760251596),(459,1040432681274704047),(461,33853944816827836330737677),(462,129206643695786),(463,15200626076826045120544),(464,129207784546474),(465,1058448728715903022),(467,94905288935630121780789279),(470,1135012671697158205),(471,6936818045460558168178),(477,7674777888649368551563),(489,37782879758955350617096239),(492,1058469621383405766),(493,1085484072322023622),(494,12986944727088460570656),(495,8080619774019407945867),(496,1085485721589465289),(497,72544183090809514660061227),(498,5801383230797404846343258486087702),(499,1013430327111704715),(501,569518614397688619871133622315),(502,120410953375858),(503,932350685310615568),(504,12987016787981905813536),(505,1053944579802652841),(506,995413179554685074),(508,14497276039),(510,118211795902578),(511,123157516910679),(512,120410819158130),(513,117112149532786),(514,136905640812658),(516,118211661160562),(517,120410684416114),(519,134155586650226),(520,1843324),(521,8855486620552029077654),(522,109412398870107956041179215),(524,1058466323519627468),(525,5111761502069724842968951218888736),(526,896319142465953906),(528,309519165923789312967666040849),(529,102816619225202),(530,126458535764150),(531,8080516178031825715357),(532,571993284664942018605995933830),(533,70730278001252016575266930),(535,1771099123350495289366),(537,134150553231474),(540,34155991763780352531103776),(542,134155586912370),(543,1121499123834855559),(544,117658348609675),(553,945838393240854617),(555,4427619445341766123592),(557,9187514494833447780466),(558,134154512908402),(565,57491484122092335728539755907505143818),(566,3357676757270472687647),(570,66196436693305054948753439),(571,129208120270962),(582,13892640814),(585,37480131907821365445066780),(588,842271545871089778),(595,1360149214235320362),(596,7748497303803239137394),(597,15705333875),(598,15975173128199684227103),(599,134705409581170),(600,4746514684846311596207295231688735),(601,8523382168583599734931),(602,8486470661088258408595),(603,968361891486474385),(604,8486488680436113793171),(605,12987016787981636993041),(606,36574175444396339576037408),(608,240188176272918688670088126495),(610,130872972157190267312922656),(614,4685783854137226491796772124737650),(615,124808731189362),(616,1058448728715944075),(617,136905641074802),(619,117660630016064),(622,136352327688256),(624,15436898419),(625,986406529451376754),(628,3874280170226392105007),(630,8338770595064497520754),(640,1017928977057505394),(642,6973639411135840378912),(643,6936818041062914310258),(644,995415927058317345),(645,1139539912234213546),(647,1085494518957400233),(650,1053963273782313099),(651,4169401058206027399200),(655,1017933926604423282),(656,9298240006267967332527),(657,96718677764131256539545629),(658,123158188392481),(660,76473192009125538680750227),(661,71032730740470033236230191),(663,8670987641972487217325),(665,105563720646689),(670,8855491084563197567006),(671,3579082724898160984081),(672,71031291772857637833588850),(673,1080990919330308294),(674,9298276030116244635762),(675,37480722275694266527842348),(676,8892398125847945208020),(680,1058458625931337901),(681,8892375592454766067885),(682,8670956105778502721650),(684,8670811988389457387634),(686,842273746773524594),(687,1058472370967634059),(688,15348200029416728420384),(692,72844680538322124993282214),(694,1121511768218574962),(695,6863013050369096867955),(698,1058472920589369458),(700,4612203982417885093917),(701,8080642274973436698738),(702,9334998371030180708458),(703,34155733486820580630200337),(704,76171477279255118197964914),(706,1139534964968824946),(707,8892389116448459006066),(708,1044962120431624238),(709,1058473471284658290),(714,74962256293718162583183475),(715,1040455772629491847),(716,19647258389713345988214801),(717,12987485171139580911648),(718,828762947421626482),(719,124259646742642),(720,124259109585010),(721,1139534962686836850),(722,986391134678147211),(732,1121520566459342962),(734,15053083658781287170102),(736,1062978720179503218),(737,986376289995956359),(738,986407080079966322),(740,9150620974240502358075),(742,8670987648569691291822),(743,1020099166546597742856454406176),(744,1139531115805499549),(746,8523391176882903441610),(759,9150688574425945243852),(760,990912328102273183),(761,8523233532200489115763),(762,1035928531555958934),(763,76473229100774268458852466),(764,1445724207648178236),(765,8523413693780991590574),(770,6899911046515867697290),(775,1121511768352768114),(776,9003029041347177382002),(778,213856219643910),(779,100615985488010),(781,131945757810735),(782,222652312666118),(783,30830781564451929039388678),(784,16644751475),(785,972895729294139506),(786,3514655),(787,3547451),(788,1491065),(789,7464521003396424265348751452274735),(790,66196436950019579625201696),(791,15975173127648921772049),(793,117661637238967),(796,100616656707630),(797,3416349),(798,3514653),(799,18777536180887004683810397234389057567),(802,136354475982944),(803,238054401114143),(804,309519165923789306371334471709),(805,126458870521952),(806,14462787848422581518390),(807,1044962122311065775),(808,6936818041063652671602),(809,990912328437547147),(810,1418666320362463261),(813,3219755),(814,1499200),(816,623994324019996184319509495980),(817,1121496924475957398),(819,3481903),(821,4169432579003291918374),(822,8523224525001234464906),(823,3383611),(824,1121524412870746278),(825,69520134538887693346340978),(826,1059731987518848873676346228762),(827,343044507239979073989135416893476788502544),(828,9298086840439994327101),(829,1040455772025577647),(834,3547457),(835,3219811),(836,842273745968218226),(837,218258695880776),(838,222656742391880),(839,37782326473739374294351901),(840,224306009833544),(841,716158111719104545),(842,1058470171944280203),(844,8523229028602338467990),(845,343044507118220237439298888728319677956126),(846,3481935),(847,106692315775975040398090319),(849,1013431426891784399),(850,104576031409769848825667615),(851,13577312604388663763017),(852,8523364138790316728434),(853,4746638492148202789066821148729376),(854,792727003308638254),(855,3514715),(856,9187320822455069933703),(857,1085496717980950733),(858,8486150854381987700785),(863,126458199769116),(865,10552519497145680920607),(866,103915929870504),(872,1044962122311065646),(873,3984978645767281836079),(874,32342381650910976496230442),(875,986399381619105906),(877,1085494518957662409),(878,8597025012095827361942),(881,1017931725836279922),(882,76171477238698530349047922),(885,36272091640008665385730100),(886,74962256311735308865028210),(887,34155991687204313848209440),(888,8634062628076712738963),(889,8523238035801190350995),(890,34156139261156903793066016),(891,9335038899576925937778),(893,3416445),(894,990912325082046578),(895,1121519466343170129),(896,968374537145081902),(898,3383659),(902,11142698207316200529958),(906,8855301933380122583070),(907,569508639874179046496250413171),(912,9298212975317508284491),(925,1017933926738862194),(928,6936818041062712983666),(931,71032730763038616022532234),(935,7600923335263932358715),(944,279806791223248854758038175773),(945,827020117424760866123944673404),(948,710632896440371636154793197594),(949,103916131229846),(957,39881586512057762335782982190780121114),(958,13577312604388260847633),(959,981872135981613102),(960,1080959577744744497),(961,9150639005139001606187),(965,15436791990),(968,15436529779),(975,136353804664890),(984,6863013045421294633075),(990,102816619585650),(995,96718677547955176427749399),(999,126457662562382),(1002,136354073329754),(1004,16644882646),(1007,279805884528870633537433624608),(1008,8634098644228005576842),(1014,19647258394225192691089440),(1020,136355146186839),(1023,136355147202666),(1024,160950341171361675045633237014),(1025,16644882547),(1026,9298140911124588765262),(1029,76171182131349938308202610),(1032,874040981626041832441477595162),(1035,34155733468823773904101398),(1037,1753203),(1038,7464550728467797728579036809797680),(1039,1288079525166710815),(1040,16644882614),(1041,3383583),(1042,2629919),(1043,8080637785666051260531),(1044,2974017),(1045,37782916774043986778521632),(1046,128657223237738),(1047,1121520564580032626),(1048,10551947470165694996502),(1050,1884281),(1051,136354878718048),(1052,783720354011021446),(1053,69520097640890996886749299),(1054,1058470170803470504),(1055,1292568830941724704),(1056,75262532168530987465097330),(1057,2031846),(1058,8264979067335235330075),(1059,1117015867454554321),(1060,986388934446801041),(1061,75263971167721363864731762),(1062,95665095450673),(1063,8855473062466563088465),(1064,3383599),(1065,136355549855856),(1066,12986944725439260139551),(1068,8855365002463449587776),(1069,8670956121169920614514),(1070,968389382498607239),(1071,111234457600773039487164461),(1072,8855148803293056737310),(1073,16980426934),(1074,2031731),(1075,11585361481450796834863),(1076,5111761502372030161432095437013160),(1077,8523413677836462268531),(1079,11745353874),(1080,8523364136589078978674),(1081,8892299034010014236811),(1082,2031830),(1083,11806425149669892284448),(1084,3547423),(1085,309512515282083774287235506198),(1086,4169256925423617785888),(1087,12987016787981905428497),(1088,1837521980254511180),(1089,37783101309046414865981457),(1090,1734183115005916078102),(1091,136354878406714),(1092,136355549724784),(1093,19647258430245742634549270),(1094,126456320155706),(1095,10551974509357860085791),(1096,16644751542),(1097,120960977592459),(1098,1040440377856114857),(1099,1360145915297792047),(1100,1008911880251637793),(1101,986407080079573106),(1102,9298276030114432434290),(1103,1139547610090455154),(1104,1135043461982617785),(1105,1058466322915647623),(1106,118211527385238),(1107,990912328974811250),(1108,86871888756769),(1109,9298276030114096889970),(1110,2629947),(1111,8855274878243026100282),(1112,2398346971950310744086),(1113,842269349062525062),(1114,9187537015030876397771),(1115,71032952232058840738758770),(1116,3121439),(1117,3514721),(1118,279803768576604373966018437152),(1119,1445708812874547232),(1120,1017933924591100018),(1121,1292586425543950368),(1122,3121473),(1123,707150362641645626),(1124,8855419042361449373723),(1125,102814874558598),(1126,3383643),(1127,968376736571383955),(1128,2842939),(1129,3416379),(1130,2580767),(1131,127008090284167),(1132,29319845686888028321480733),(1134,15089945594790528114737),(1135,7416487435123968778406),(1136,1040449725382910154),(1137,136354878455872),(1138,986407080079450226),(1139,4169256925423617753120),(1140,113810124980358),(1141,8338910223695779127410),(1142,69823546725036849028481158),(1143,120407194820742),(1144,1099002568590942322),(1145,138555109851260),(1146,8670956116771471442054),(1147,136353267761230),(1148,117660630564928),(1149,117659959279646),(1150,3547439),(1151,138552827887740),(1152,1040432131183337622),(1153,139103053766856),(1154,1121530463204868153),(1155,136353804435486),(1156,842274297670066290),(1157,960756330244797690802749276192),(1158,968374537144442910),(1159,1099002566443196530),(1160,194067023912998),(1161,1589806406616612896),(1162,1058449279075737739),(1163,102815008776326),(1165,69520134538887693346193522),(1166,846779546565165170),(1167,136352328237120),(1168,136354475720800),(1169,13892837522),(1170,8634044614227690414194),(1171,842274297670320242),(1172,842273747645841542),(1173,1098993770350174322),(1174,2398346971951317434400),(1175,9187537021627946123378),(1176,3383631),(1177,3579064711052628934688),(1178,194069171658822),(1179,3416411),(1180,1058472920119394418),(1181,1121511768487010418),(1182,3579060207453001220127),(1183,8634004010904221769771),(1184,1044962120432017454),(1185,1044962120432017583),(1186,8670983143871089336518),(1187,64685132308770368613965938),(1188,2398328957551801262102),(1189,1771099121151472033814),(1190,8486340030308973068315),(1191,9298240006267967348906),(1192,3481969),(1193,1135030266030686301),(1194,129206173802669),(1195,8523287577596651708530),(1196,94905289007684416478355482),(1197,2398328957552807952416),(1198,8634062630277010899082),(1199,76170480961397262013268129),(1200,37783396411922745173442592),(1201,13577312604387052888081),(1202,986406530055766216),(1203,8523238035801391882410),(1204,8338874179505261527154),(1205,102816753819802),(1206,309520072249192106574746091552),(1207,8633918497494601515146),(1208,164380478373928),(1209,113809252556938),(1210,13892837422),(1211,1360145915297783846),(1212,2398346971951317467168),(1213,111225787599529898595065903),(1215,13577312604387119996975),(1216,19647258443765338347929626),(1217,111611907031174),(1218,972895727683526770),(1220,129207784136843),(1221,6899906535768945041547),(1222,15772434571),(1223,139100906021032),(1224,990912328974688403),(1225,8154429267762761384050),(1226,68312278770055771986509938),(1227,8892371076209278574706),(1228,14020088508102268911676),(1229,120410952753266),(1230,1035946125889749142),(1231,8486470663288824971398),(1232,8670816494190054449266),(1233,1013428127551529110),(1234,986406526230118514),(1236,1139534963089514610),(1237,1013431426891849943),(1239,118211594215559),(1240,995413729243398294),(1241,9298176929482153582706),(1242,123709622509772),(1243,129758144315531),(1244,100616455241779),(1245,136352328261805),(1246,7084387452663326171179),(1247,792357796324581029851909455904),(1248,123709890977992),(1249,968376736504135827),(1250,8486326530506415587462),(1251,1017933924859535474),(1252,1139534962821079154),(1253,1121520564311597170),(1254,842273747041992818),(1255,977398780709625990),(1256,29319845722916825407553568),(1257,29319698112917294823981078),(1258,842274846687944858),(1259,1121514516997365874),(1260,2951834876848168493082),(1261,8338910223695174844530),(1262,8855365002462174257199),(1263,129758144356491),(1264,1058466322915647686),(1265,118211594494102),(1266,118209782145162),(1267,91282754682830183748558895),(1268,1292586425544015904),(1269,4612122915974116999197),(1270,120410617782426),(1271,1032495794575179479632694444058),(1272,1058472919582457970),(1273,100615918420001),(1274,127007620407462),(1275,8634067138824709456076),(1276,11806479192865420607517),(1277,986391685037965471),(1278,9187537021625127215218),(1279,76171477238713925323776114),(1281,824250001945419890),(1282,12987052816778052313120),(1283,13577312604388730871887),(1284,3579064711049474465818),(1285,41210814413745933865844880046157168666),(1286,38386042735230309766337391595998986354),(1287,64987548258139110620332170),(1288,8486484144393913065499),(1289,1040449725517127830),(1290,12765709902292852490266),(1291,1040449725315407986),(1292,2039932),(1293,1974327),(1294,1139539913509396685),(1295,15436791923),(1296,136353267212366),(1297,1824026575072108616),(1298,86745039536134485736423450),(1299,8670987639222433071242),(1300,581901340000777810079152406642),(1301,623994324019964650324212531314),(1302,29319845736439718850330655),(1303,1058459725509836934),(1304,74962256293718160435437736),(1305,118761685926023),(1306,8892389113697330872488),(1307,6863017558368448749683),(1308,2914918868503589281818),(1309,569516195771272647961903939699),(1310,96768433111086),(1311,111225344855148633803726895),(1312,842273746303672434),(1313,8080637788417044865139),(1314,124255217016946),(1315,136901614297260),(1316,16644489331),(1317,136349106462736),(1318,116010826260627),(1319,8634067138824910782578),(1320,1121523315976364201),(1321,69823546729544850863652978),(1322,1058473471284396146),(1323,36271648864101102483046444),(1324,846779546565034098),(1325,1032495794575179479080858001434),(1326,981904029939548275),(1327,856720401243413320762238025787),(1328,74961665925842512922607814),(1329,1058466873409683661),(1330,1581171),(1331,1121520566325100658),(1332,71032915262005098922950770),(1333,3579064711052628901920),(1334,986403780672577675),(1335,76171182131349937167130738),(1336,8707921672962785788108),(1337,98416425255046),(1338,1040450275608510671),(1339,70730241089747271422132338),(1340,120960976511003),(1341,27808651491859996669722653),(1342,12323397936965059477583),(1343,9150566931048664883227),(1344,129206173646957),(1345,34156139369243294849949728),(1346,9298276029017134923869),(1347,10994750418568285085706),(1348,7932937721842857205875),(1349,2535581007247682051848164851703840),(1350,128654538801323),(1351,67707483715243749210636321),(1355,1040449725516931207),(1356,4612208486017445355549),(1357,309519165923766794971811274812),(1360,71031291808897980798419078),(1362,9298240006267967611082),(1363,76171182131347190535807180),(1366,10671505553),(1367,36271648864107700828045352),(1369,13577366650333239771216),(1373,2031671),(1374,2031798),(1377,136354476007629),(1378,129207784063110),(1379,118761684885575),(1382,1121523315976626377),(1385,1022604971449958754996294475818),(1387,1044962121573015718),(1396,1058466873409265803),(1397,1058466873409495179),(1398,134702188298408),(1399,127008761258150),(1402,1040450275608019079),(1403,29319845686869884500394006),(1405,1058449279075721355),(1406,828762947421692051),(1411,121510733349021),(1413,181974812164168),(1415,8560329705972183711912),(1418,1121523315238314134),(1419,1085496717980852429),(1420,136903762043084),(1421,1121523315976560841),(1422,1040450275608289415),(1423,11806479192865622130720),(1425,11806479192865622065184),(1426,986391133134340230),(1429,842273746773524627),(1430,10403070086),(1431,309514329630174497402702397472),(1432,842273747646120104),(1436,130306826453197),(1443,819742003734659211),(1444,1044962122311327951),(1445,1058466323519676623),(1446,1058462474557808840),(1449,113809252556934),(1450,13892731025),(1453,986399382491603098),(1455,129207784562827),(1457,1842034374364004401),(1459,34456489031063754745643026),(1461,121510599155912),(1465,1058460275534569670),(1468,34156139369260888915304480),(1469,1040455772629557383),(1470,1044962121035858055),(1471,1044962121035997319),(1474,1040449725315375251),(1475,9150666051479267909830),(1477,12987070831177367224352),(1479,37783396411922195417620512),(1481,56524071293056340049674378),(1487,57128644878783260614418486),(1488,136353335009462),(1489,4612122915974116933661),(1490,76170370064718250629636177),(1491,64987511112390551941013536),(1493,309514329630138468605683433504),(1495,14020088505352482938909),(1497,309519165923712737481087778833),(1499,851283145454321821),(1500,103916399558813),(1502,37781330205425513064038426),(1503,1824007878944710662),(1505,102816485294234),(1510,1058449279075868826),(1511,309514329630133965006056054801),(1513,13892968594),(1514,981904030141407378),(1515,120960977551507),(1518,71032730812578762820239498),(1519,71032730812578761746538634),(1522,3579082724901046714385),(1524,846779546028318867),(1526,1288079523354763293),(1527,76473081472792229632860314),(1528,1269911),(1530,1139531116342476954),(1531,166037463367727),(1532,8080651300866537078923),(1533,972895730300936330),(1534,8523382168583801094294),(1535,9298023808193931870364),(1536,9298023808193931911324),(1545,1040432681274695830),(1546,8523413684433464967302),(1547,3947873480190300905498),(1548,11806208973588706598929),(1550,1135039063399309484),(1553,1040455773166624934),(1556,1630414672719790122),(1558,128107534688406),(1559,8265136746105329164432),(1561,76171182131347188388020378),(1563,15503999111),(1564,1040450275608436886),(1571,100615380688935),(1572,126456722808896),(1573,126457663111246),(1574,13577312602188029493265),(1575,131956831862896),(1577,4169401058206027431968),(1578,1753143),(1579,1753270),(1581,9298023790046486437952),(1582,1753191),(1583,1884374),(1586,1884215),(1587,1884342),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,1085496717980573866),(1591,119861130215514),(1592,131956832125040),(1593,138553901629564),(1594,1504264404458922058),(1596,986391134678106271),(1598,846779546095444138),(1605,102816753819818),(1606,101716571013289),(1608,824250002012627091),(1609,1139539913509134509),(1611,986391685037809803),(1612,968389382431498375),(1614,85766269542459),(1617,12322906976431257542726),(1618,1504261105521393743),(1622,75264155684704447117074579),(1627,127008760971369),(1628,1058470170803527855),(1634,96217066512518),(1635,11745247377),(1637,1058466873409249419),(1640,131957033476281),(1641,227052372746282),(1642,32341164021669329658839087),(1643,37783101309038718284587040),(1647,1121523315976298665),(1648,65894353330339971014918343),(1649,986406530055757958),(1650,1121524412602171542),(1651,981901830581215370),(1652,9298086833846011830353),(1653,136354474958935),(1654,136354475982937),(1657,34155733486838172413583382),(1658,96768768655499),(1660,824257699600760999),(1662,842274297670262931),(1663,36271648864107700828045351),(1664,8855364996965891448886),(1666,12987016787981637378080),(1668,13577312604388730609711),(1670,777488611213829415970521333810),(1671,12349530247),(1672,309519165923789306371401580573),(1676,9150666051479267508390),(1679,8707921672960638042284),(1680,6789226074074862731402),(1682,129205167022126),(1686,8043492070650799120522),(1695,990912328102273181),(1697,6899906535768945041562),(1704,1044962121572728967),(1710,1040432681274720431),(1711,968375087236694151),(1712,8080516174183870578843),(1713,8523364137141049614495),(1717,828762948898177171),(1718,126458467868762),(1721,126456320385082),(1724,128658296430698),(1725,264946977058585753522872246294),(1728,117659959279639),(1729,309519165923708233881460408337),(1730,1491059),(1734,136354475171936),(1738,27505239328232134907527199),(1739,136351925035066),(1743,139103993290891),(1748,1135043461982658745),(1751,11806425149670160719904),(1754,1621361843598065703),(1762,6863017558368784269427),(1765,1837537373954220104),(1767,111234162421339913628229664),(1768,9150666051479267631279),(1773,106390084321065885076029457),(1774,4611951758295341195293),(1775,309514329630138465305336471574),(1776,12765583798204147130397),(1784,37782879758955350080094225),(1785,1062978718233125037),(1789,103916131229862),(1791,1360144818738954287),(1792,8855491110951476633678),(1794,136355548913776),(1795,76169411027718040785748122),(1800,1040455772226789511),(1801,2398346971401226027025),(1803,34156139369260889183739936),(1804,34155991763780352463994912),(1805,104576695564622343550132250),(1806,9298140877039728304144),(1807,9298239962829606625341),(1808,8855419025868774957083),(1809,279803768724178326555694850080),(1810,1585388571379499040),(1811,8043708243427744768027),(1814,85770296107069),(1816,981871590655615111),(1822,116562393989269),(1823,136354878177310),(1824,9298212975316300472413),(1825,1058470171273437386),(1826,128646820257835),(1827,1288061931168718877),(1828,131956831314032),(1829,9150639005135377129515),(1830,69291121041790809157195973726378098714),(1831,136354073067610),(1832,9298212957725321977899),(1834,1040450275608486038),(1835,8855491099955487432747),(1836,5111761502068101214180215605288976),(1837,138555109589116),(1838,136351925583930),(1840,126456320933946),(1841,136353804828750),(1845,136355549462640),(1851,12765561280206010277919),(1852,106394770266998495117058080),(1853,136354878570574),(1855,136353804320784),(1856,1753209),(1857,27808651527885493341773846),(1858,126458468417626),(1859,9298086840441269624910),(1861,131947905556559),(1863,123155906691105),(1865,138553901891708),(1866,136353804419100),(1868,940910601039015841510602686524),(1870,138553901154419),(1873,69521167673662056447795350),(1874,123158188507169),(1875,859185698018648258062359674903),(1878,8523368657783106977930),(1885,32341164021669329054728209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae53a80771ca9 0x2d2c1ed40439632 0xcac216815080f7 0x11dc2c386b311e2) (w 0xac19d807a80fb 0x117c015407b870a 0x54623b85fa821b 0x26a4649830302e1)) (q (w 0x59623b8a6f03a2 0x11ea0cbc477013a 0x37ca0dec38b1312 0x8bc0b842878a96) (w 0x283c23c4287850e 0x1754015430386fe 0x1a545928aa0885b 0x10fc358445f830a))) (q (q (w 0xc9c206858088df 0x18242a186ed17f6 0x1c06a84770c1a 0x2fea29dc6030012) (w 0x3543068543131a 0x82c296454388ee 0xc9419386110bde 0x6a430686090a36)) (q (w 0x11dc60a80d50b16 0x1602296c5430a76 0x153c30486ed064e 0x10f41ac8aed18da) (w 0x3542c581a908ee 0x31b4376443d80f2 0xff413e81710c12 0x162c0d48477064e)))) (q (q (q (w 0x9f6296843d01aa 0x144414785ef081d 0x103419585490892 0xe842ba843d04fa) (w 0x162c06a847700f2 0x202a13ec00b0a5a 0x16842a4851b064a 0x20f412389cb1392)) (q (w 0x11dc13e803f0b82 0x14b406a858b0352 0x5bc30188aa8353 0x23ac00681d704a2) (w 0x14ec23b8b8717f6 0x6a406a852d030e 0x320ebc6090c1a 0x184213ec5a104a2))) (q (q (w 0x15d42a482750bde 0x1e44f883a1071a 0x6a413e860903ae 0x11dc2c5853b0a5a) (w 0x180c30485808353 0xcd41c6800b081a 0xe844f8832b0666 0x22da0ebc1a908ee)) (q (w 0x146c010800d0712 0x11dc2ad816b1a32 0x100c1fe860d0043 0x6a41d089f100f2) (w 0x182423b81d7064e 0xa3c434896884eb 0x5ac2238d190a36 0x1e4306855b0042))))) (q (q (q (q (w 0x6a41d0857513e2 0x11dc0eb85a1064e 0xe320ebc2750c12 0x27c40eb800b077a) (w 0x180c23b81a90742 0x9d61998b4c83af 0xd0413ec4090019 0xc94304858119c2)) (q (w 0x6a423b827514e2 0x75c2e0803f0c06 0xca41de8a7084eb 0x6a423b85c104ea) (w 0xef6306880a84eb 0x9d429386030652 0x1024562440f83ae 0x16046708341087b))) (q (q (w 0x180c0d484770c12 0xc941de452d881e 0x75c13a85270c06 0x5b430485a6877b) (w 0x82c3a388eb031a 0xcac5af833f0c06 0x14b423b833b0c22 0x103c0eb81a9077a)) (q (w 0x5b428985a6831b 0x149c0e08d188a4f 0xcec0c6861109ee 0xef4195852d162e) (w 0x180c13a81f3081e 0x63623b81a903ae 0x194206fc0df0255 0x53c25b41a9976e)))) (q (q (q (w 0x75e11b8aac829f 0x4c1a6802f0c3d 0x205c28b8a09011a 0x232a017c3cb18a6) (w 0x20fc09541f38846 0xe1472188a284eb 0x7345c9434d954e 0x2ec5fe43bd83aa)) (q (w 0x138a207c4b5080e 0x25944d844b7870a 0x149e070873689ef 0x1d2296c9fd0e55) (w 0x14ee16a87fd0a0e 0x1caa2a1c8610d35 0x2ec259422d845a 0x2411b80728967))) (q (q (w 0x28742ba42378016 0x30e22a4c4771136 0x9f22a5c32b0aea 0x2b0c13ec44715ea) (w 0x160e23b8c368a9f 0x17041c185ff0a9d 0x15242a5818d0a9a 0x16021c1c4770b0a)) (q (w 0x11dc005840906aa 0xd5623b8583158a 0x24ba2a4c4771319 0x1524006827d0812) (w 0x9f61c1858306aa 0xb3a053c0a70e55 0x32426542fb85f6 0x230400643558d42)))))) (q (q (q (q (q (w 0x152e6b58dc48707 0xd822a6cc2d15ad 0xefc2228053136a 0x153e19d8b8686c3) (w 0x27c423b803d1865 0x754013403d83aa 0x4ac45c85ec804f 0x20543ba813d1c3e)) (q (w 0x444131839a827b 0x1bec31d8e1f027a 0x20544fc819b0c82 0x208c33e89bf0eb6) (w 0x79c18387750256 0x208c33e89bf027a 0x4463ba83070256 0x24a09ec9010e55))) (q (q (w 0x189c188830f0336 0x141c395419b8d0a 0xe6e0c38a02860f 0x2c7a283c0b904f9) (w 0x36a22c3c485117e 0x117428e89d70afa 0x26142ce8251124a 0x168c159457d8812)) (q (w 0x7cc4e6458f913e 0x1686061829a83e7 0x21c22d1c85d1931 0x49c4f945c18176) (w 0x17be0ea85f68bab 0x284a0a4c149038d 0x1ec20e3c02b14ba 0x143da45f78316)))) (q (q (q (w 0x1638987b90ece 0x39fc3cf80d30b31 0x17ee3958e95120e 0x1e6c3a681bb0275) (w 0x17ec38987b90ece 0xccc18b82b7075a 0x4744f88bef0c0e 0x138c03183b3009a)) (q (w 0x10041ed803700a6 0xe1c032872b08fa 0x16642db871c8277 0x1afc44680d305b6) (w 0xadc62487290e6a 0x1f621edc72b0e6a 0xe1c271813b0c0e 0x13240b989108277))) (q (q (w 0xccc1df83c113ea 0x106e1d9804d0836 0xbc43d1882b0ff9 0x1cac1d9804d0836) (w 0x28ac2fa441b8f02 0x14c032841b1016 0x11fc08384e3094a 0x11f432e85090276)) (q (w 0x474031838708f6 0x32744964107864a 0xefc4fa81730e5e 0x1cac1ed87810666) (w 0xecc026811d00ca 0x4ec271810700a6 0xe1c23d865d0a12 0x1fd2083c11d00c6))))) (q (q (q (q (w 0x9e40c9871f0286 0x19f472b8e5110a2 0x14c3c0825912f2 0x1cac1c3847b08fe) (w 0x1941d683ab13be 0x41c37b83170656 0x142409d83b3009a 0x11ec23e84010cba)) (q (w 0x41e08e8063070e 0xf6c09dc3330775 0x8ec4e0805300ca 0x138c20081070936) (w 0x4741c3847d08f6 0xd403183b3009a 0x21cc20f8bf8820f 0x41c40d833b0056))) (q (q (w 0x64e2d981068287 0xf7c03b80651475 0xe1c1f08107000e 0x1941a7872a84b3) (w 0x9640318771129a 0x1edc38e880705ba 0x64c39a85b10f4a 0x50c0298107023a)) (q (w 0x5ac28c85528327 0xb3c1698bff1802 0x1dc583803709ee 0x29b4303847b07c2) (w 0x50c0c98a430202 0x50e083811d070e 0x1ed438d85990edd 0x14c03180888327)))) (q (q (q (w 0x4343b84089823a 0x16c41b180d90eee 0x36638587650b52 0x16cc1f5810d0e69) (w 0x96632e810712f2 0x292c3d583210eb9 0x47412c84dd0b52 0x10b423d4259820e)) (q (w 0x25e42d983eb0e6a 0x9640ae8107070e 0x19439581fd01b2 0x50c083805300c6) (w 0x4741d680350112 0xc9419883608113 0xefa06cc38707be 0x1dc51d415d914a))) (q (q (w 0x966083800701b2 0x96403184411075 0x41a12cc1070016 0x9ac12b43179036) (w 0x33440af82950246 0x8ec03b84ab1692 0xc4031841f1996 0x10b447080d900a6)) (q (w 0x19412c83170056 0xe1c005808901e2 0x2260a18107023a 0x1c4c00283d70f69) (w 0x1413c8e9c800b 0xb546bc8e490e56 0x14c01b8a8f059e 0x474014800b07ce))))))) (q (q (q (q (q (q (w 0x157c0a1847f00c6 0x41c521842d000e 0x224080838708f6 0x2264d189c0800b) (w 0x572002c0650009 0xb0403b89030636 0x2c413847d08f6 0xd40028107070e)) (q (w 0x1e645d9870e800b 0x1e543c987870f0a 0x1e3c43f870e81b3 0x143c540f18f2a) (w 0x18c0298e8e820f 0x50c24d88928287 0x50e03180531152 0x1944e086a30275))) (q (q (w 0x41e0318653020e 0x41c23e80770111 0x1e42044c3870ca6 0xe1c271847b085a) (w 0xf5c0074107800a 0x11f40028424801f 0x3c3ca413b870e 0x1c3c3c98ba10c0e)) (q (w 0x4ec26685bb0f1e 0x50c02980650e56 0x209c00287350112 0xe1c23d81070016) (w 0x1092007c0630e52 0x11f4007803713e2 0x14083800b104e 0x32002c035070e)))) (q (q (q (w 0x4b2007c0050556 0xfb423c4089815a 0x4ee371809c820f 0x50e26f84cf152d) (w 0x159a0aec3f708d9 0xa520d8c1b109d2 0x95e3de8909075e 0x15940cf8539155d)) (q (w 0x15f41b342598ace 0xc941c6426b816e 0x1b7430481ed0a36 0x138427d860d0346) (w 0x2f7c0e88423041a 0x5c00d8185000e 0x17dc0c641d180d6 0x7442b741ed8012))) (q (q (w 0x4843934279802e 0x37741fe8e3d09aa 0x1d1422584490066 0x14cc3ec88871c7e) (w 0x1824301823f048e 0x4240f682790536 0x6c0c2811d03a2 0x1ac0338057002e)) (q (w 0x48630487d88213 0x6c0c2899b01aa 0x6143d841098212 0x4260848009002e) (w 0x1b6084806d0845 0xaea084c371037d 0x1ee20dfc2b9005a 0x11dc4b441d1937a))))) (q (q (q (q (w 0x8fe1e5847483db 0x207a13cc5371c2d 0x1062155c4851186 0x2aa15cc02b1586) (w 0xb0643780ab8172 0x3414130835314ad 0x19f435b83110626 0xc6e34c8c12862f)) (q (w 0x17b20aac0ad02a9 0x2cc0b488b103ce 0x1bec411867d04c6 0x1e6a0f3c12d0c82) (w 0x1172190c7b301c2 0x1172125c24b080a 0x1ce2134c27304d2 0x11dc5874273810e))) (q (q (w 0x94e20482528663 0xd3e2248a5d0895 0xd860d68087022d 0xdc664884f306b1) (w 0xcaa1c3c44d0055 0xff422243ab93c6 0xf6e269845c877f 0x11221efc05f0e55)) (q (w 0x111a1f0c44d065a 0x145205cc4070172 0x71439543e788fe 0xfae08082f6838b) (w 0xc4214fc29f0e55 0xfcc15943fd85b2 0x106e23f84c68833 0x6a60d482f90ca1)))) (q (q (q (w 0x1f7a0b2c1650e55 0xa7466a441f89fe 0x11b665c872a884b 0x28c223cc8450fc9) (w 0x3904516447d90d6 0xc941a144cd8fd2 0x1e4c324879489ab 0x13a63c487850e92)) (q (w 0x208c43c86b706a9 0x16ec38783cd025a 0x10dc21d8a6a89ef 0x16ec3c484f70877) (w 0x81c1f1820489ef 0x14260c1872a87c7 0x180428cc25d1031 0x1fbc3fd81130f56))) (q (q (w 0x44e09385a909ba 0x146e398825b0e89 0x1cbc28d82730c89 0x1e8c70d87a68a37) (w 0x44c300851a8a67 0xd8431041138e6e 0x154e05681828a37 0x162089c60d0225)) (q (w 0x234c43d83a7053a 0xb742a988310c82 0x15be3a2805981c2 0x2b405a827d0e69) (w 0x1fec28c87aa816b 0x284a28cc5a909ba 0x20144b0457d93ca 0x57453045998fa6)))))) (q (q (q (q (q (w 0x2384192832906d6 0xe420aec33b0722 0x2f4a2fbc02b1586 0x68422b45fb86a2) (w 0x88c29f84170906 0x16a439188131412 0x20c07086210862 0x2e9a22bcd8d0e66)) (q (w 0x61c02889e5062a 0x14fe39f83cb0c42 0x159c10181e3062d 0x86c31f89510cce) (w 0x381432188230796 0x14fc395881f0b52 0x115c6c6873309ca 0x115e0898d970e6e))) (q (q (w 0x292229fc1130e7d 0x209418f445788ae 0x2064308c2dd103e 0x16a440986198c06) (w 0x292422b81131b2e 0xf5c50444578e6e 0x11343fd87230c3f 0x131c16881188c63)) (q (w 0x12b41ea86c10dd2 0xc7a168c21b1412 0x6dc33e82d105ae 0x207c6ca82751046) (w 0x18c402f872b0436 0x113425585e30a3a 0xac2ca80e10a32 0x188470287ef0ff6)))) (q (q (q (w 0x115c08984e50b52 0x38413a41b78e5e 0x26d41ec84aa85a3 0x1884015833b0b2a) (w 0x44c22b81b707b3 0xcec4a241b79492 0x146c0db44578056 0xc5c2b341b78e62)) (q (w 0x22042de43178796 0xb6416b831716c6 0x120c4a8867d063e 0x2bdc4e986431046) (w 0x38413d84e51062 0xdbc4ec45198796 0x1cd231bc0e10c6b 0x203413e863b8876))) (q (q (w 0xf2c28c80ad0c6e 0x76a31fc7d10ff6 0x151c1068cf50a3a 0x87c5038187072e) (w 0x12042e3872b041e 0x281425e8ddf0b9e 0x25441e583f11a0a 0x20c441186b70c86)) (q (w 0x18fc2d6873504e6 0x7dc67a41db8e5e 0x5c40a1800d0bfa 0x6bc1f98251095e) (w 0xc6c480880f05aa 0x61c02c81831826 0xf2c25e86370e56 0x16b439a827d01c2))))) (q (q (q (q (w 0x9440a18cc48307 0x61c6098901035e 0x1fd43bd80030e56 0x76c056827d0306) (w 0x38413d84e5024e 0x18fc2d687350066 0x2652019c7330e5e 0x50e23b8583087a)) (q (w 0x20343528ac71945 0x113449b869d0286 0x20c44e986410c86 0x397407088911242) (w 0x2d431a880c8287 0x24841e587970286 0x50e72e80e111ee 0x173c44588dd0d21))) (q (q (w 0x120424185cb08aa 0x20c457b89d31046 0x2441a2418381c2 0x1adc3528d05140a) (w 0x207c3208823126e 0x1e4c1b7814d0906 0x16bc0c180ad04fa 0x224472e83cb0286)) (q (w 0xce019892111ee 0x1cda0a1c4771ba1 0x14fc0db81130066 0x304c18d84188067) (w 0x180c00a88f2829b 0x12c4397803300b2 0x6dc019818d09ca 0x9fa0c1c72f04f6)))) (q (q (q (w 0xb7429b8cf5041e 0x2ec06187f1001a 0x1e840c3814d0c06 0x5360c687e90fde) (w 0x25e416e86030fe1 0x534395821b0376 0x60c3d087e90faa 0x6dc019818d0a7e)) (q (w 0x5363018e5a8067 0x2af20c1c797144a 0xc39540338066 0x11dc001c8090bf6) (w 0x2224015833b170e 0x6be13d84e50f52 0xf5c1dd89730e21 0x17ec39584bd0782))) (q (q (w 0x1e8c3cf833b06a2 0x14d403c41db8f56 0xb5c1018119036a 0x19f418f887705b2) (w 0x190c41189510cce 0x21d20fbc21b09ca 0x7dc1f280ad04fa 0x76c3fd81430e56)) (q (w 0x44c0db8033035e 0x153c01541f7824e 0x11dc0fb85ad0e6a 0x7de01981b70226) (w 0x12ec168845104b1 0x2544272822307ae 0x120441186b70c86 0x17c391420d945a)))))))) (q (q (q (q (q (q (q (w 0x20342fd8735041a 0x1cac3c184a6841b 0x223c3218667041a 0xcc0d781db0ff6) (w 0x7dc0938113036e 0x86c25e86aa841b 0x17ec0ae872b0782 0x7dc10685ad0e6a)) (q (w 0x44c09381af03b6 0x22220aec033036e 0x9ec27287a90006 0x180c40c4003831a) (w 0x5439a41af85ba 0xc39786190b5a 0xcc0db811302ba 0xeec4b987188007))) (q (q (w 0x1cac25e83c107ae 0x238436c8c2882bb 0x1f9422c823b095a 0x1cac10d81bb02ba) (w 0x136423b87e90bf6 0xac19d8351170e 0x1e843f787eb0faa 0x6dc08981270006)) (q (w 0x187c38740038066 0x113473586310b5e 0x12f43a1415d9242 0x17c39585f70782) (w 0xac735892102ba 0x17e72780e11122 0x17c15182f30299 0x2e840158b8708ee)))) (q (q (q (w 0x44c72788911cba 0xe0018033036e 0xe001865d123d 0xc019c36110e9) (w 0x1cac10d88968007 0x44e1b0889080bf 0x5361e1848f0991 0x576665830316b5)) (q (w 0x9d40a486830625 0x1b7c18b41498446 0x76e0b7823c836f 0x12b41b586a118e9) (w 0x21d20fbc21b0a56 0x1f6432800300fa 0x7de40983cb03ed 0x15d4740858514a5))) (q (q (w 0x184c0018477143a 0x11dc0a1872b03ee 0x6da03ec07d10ca 0x22420dbc67d07fa) (w 0xc03e81f7813a 0x1f639c886508ee 0xd72106c0cd1301 0xa3c5398a551312)) (q (w 0x11dc13e85830296 0x1f603e87328477 0xc543d880a1028d 0x1882050c1871202) (w 0x8f603e80030572 0x3420582bd028d 0x8f423b85cd0b2e 0x1cc4001807d000a))))) (q (q (q (q (w 0x8f6310801500fb 0x160212cc60d00f9 0x11dc24a8aa507ea 0x840b58d1e84e7) (w 0x62c06a8aef1a32 0x8ec513800d06fe 0x860a184771182 0x9643018273037a)) (q (w 0xc03e823b1182 0x7b203ec23d08ee 0x11dc28f8401057a 0x11dc03e81f68287) (w 0x3a9403ec003047a 0x146c03e41bd824e 0x44c301802083ef 0xadc24d8ccb0c1a))) (q (q (w 0xc093807d037a 0x110c18a407d83ee 0x19f44118e46837b 0x7de3d582db063e) (w 0x2dec00684b30c41 0x1f400180050956 0x14259800c8477 0x1654310423d96f6)) (q (w 0x61c2a5800c84b3 0x220434681e684e7 0x79e21b844f0986 0xa3e00283ed0af9) (w 0x144608b7b0019 0xa744008726857b 0x170408142d7932e 0xc3c2e584c708fe)))) (q (q (q (w 0x4b4411867d0d6e 0xfb43a18601075a 0xb660018865024e 0xdac35b841b114d) (w 0x114c0958a391046 0xcb44d280cd0e86 0xfb416c80ad0896 0xb6639988650006)) (q (w 0x265c1f982690565 0x27a4096426987da 0x278c52980ad089a 0x11fc583849f0946) (w 0xb641f68a970856 0xb66432800300fa 0x256216bc55305ad 0x34c16b872b0caa))) (q (q (w 0x2212069c2dd0eaa 0x278c27d80ad02e6 0x2c1c0dd850d066a 0x34c134842b0e56) (w 0xb643fa86010ffa 0xc03e83ed152e 0x1d0c740872f10ca 0x12741ad8a5281a7)) (q (w 0x3428a84a11206 0x9a61f685c1152e 0x11d216bc1871d02 0x86c4c042d99d16) (w 0x1d3c3e681bb05e7 0x49c16c87cb18d2 0xfb4252842a8607 0x3a041f68a970606)))))) (q (q (q (q (q (w 0x1f400182d70e56 0x1cbc3a188650c26 0x9a432242d781a6 0x3344d24269830e) (w 0x10bc1778645015a 0x184a177c1bb0436 0x1fdc177872b04d2 0x1cbc06982d70fea)) (q (w 0x3a94432807d0006 0x2c409640d3824e 0x34e0698abc8163 0x2194069828f1d01) (w 0x1d0c31487430006 0x34c48f865d01a7 0x86c0d7897881a7 0x204c23e872b0f06))) (q (q (w 0x12ac2d487ab0c1a 0x6be32e807d01a6 0x34a134c60d01a5 0x26ac52942d78c06) (w 0xa5a177c495092e 0x94412983011142 0x1454215810313ca 0x2a5c1778a4f020e)) (q (w 0x331c02f410387da 0x21444a889631cfe 0x19f4340849b0dfa 0x7dc18f85370eba) (w 0x23cc2d682dd101a 0x1cd4731879f1112 0x1f413482d70206 0x49c00181af01a6)))) (q (q (q (w 0x40e28d805f8cba 0x86c3698a79182d 0xb7466385370e56 0x1e7c4448e7f101a) (w 0x126c37e85ad11e6 0x18341b087350282 0x17c08182b70c06 0x1f4093800301a6)) (q (w 0x40e11d805f8cba 0x16b444481f71d29 0x34c24d81af8e6a 0xc081805f051e) (w 0x1ac3c141f784d2 0x136433e800d15a6 0xaf416e831f0dfa 0x1e7c44481af101a))) (q (q (w 0x1cd400285ad11e6 0x40c13481f7051e 0xb5c001807d00be 0x25cc73f406b8cba) (w 0x1424d86fd051e 0x1ac2ea865d0282 0x34c001805f0206 0x4a2035ca4900bf)) (q (w 0x41c0668183066e 0x3974314872d05de 0x1ac02f80d31122 0x17c08987310006) (w 0x17e2438a7a8007 0x233437d80dd074d 0xb7433e867f0cde 0x1f62fc830e80d7))))) (q (q (q (q (w 0xe3a180031069 0x2d9a02bc0570e55 0x91c67c40d3811e 0x28a206ec2950532) (w 0xa081c3ed13c6 0x17fc00141138c0e 0x205412e87a88283 0x1ac18f41838796)) (q (w 0x1e743e9880505ba 0x6740c181af8f9a 0x1ff430887f68307 0xc4a0fbc7a30fca) (w 0xaac40a423b8442 0x208c0db42538fd6 0x15bc395821b103e 0x94c39b84e50b7e))) (q (q (w 0x6bc3e242538e5e 0x36140fb818304a6 0x60e08980030282 0x20520d7c8af0f39) (w 0x6e433f425384b6 0x1f4c16e831f04d3 0x6740d782530796 0x1cac27f864e851f)) (q (w 0x2d8c25384771c32 0x98c17481c30f4e 0x1bec18f80df082a 0x1a1447e88790e0a) (w 0x1b0435b86b909b6 0x16f426486870cb6 0x1ea424280010c9a 0x16fc09387ad0f3a)))) (q (q (q (w 0xa5e13d84e50006 0xaf60568ddf0e89 0x9f431b82ab101d 0x21345d542ab857a) (w 0x18ec28c405980b2 0x94c02c87d30556 0x16600185bf052e 0xa5e191834b0771)) (q (w 0x122c14b83550c99 0x22ec42a84c9029a 0x19f434186851262 0x1fc43f582dd063e) (w 0xa3c02c87a10f8a 0x13942df827b03ee 0xc08981830bfe 0x2054512888e80b3))) (q (q (w 0x2c7a0fbc0e10796 0x2d41408e99118a 0xb740708a251062 0x6bc0fb88050fa6) (w 0x8ea0cecd01033a 0x217c48541f78542 0x2efc30a86cd02d2 0x2bda06dc0db04c6)) (q (w 0x2c406d8533016a 0x254437d80df03ee 0x1ae43428879119a 0x132436086b70d76) (w 0x1e743d48785090a 0x377a058c4e50f5a 0x1cb43a285870502 0x17fc0ce85bf0162))))))) (q (q (q (q (q (q (w 0xc08981830e6e 0x289441840b180b2 0x2c7c45683a681b7 0x1e3c06d8281050a) (w 0x1e8c3f284790ffa 0xc2ff80590162 0x2c6154824480b3 0xd9a06dc0ad1021)) (q (w 0x17fc74e40df8176 0xfc406d8dde82d3 0x121472480db8796 0x35cc070816905ba) (w 0x44c00180590e66 0x1020b4c0591ada 0x1adc49886c110f2 0x60e3d483f10083))) (q (q (w 0xdac056855101b9 0x2c642ee83b7025a 0x1adc43c89310306 0x1eb424283f10d82) (w 0x3763d480030bfe 0x1ea43ce821b0361 0x1cac06e8c5e8307 0x1e943ce81af0306)) (q (w 0x60e1e5825281bb 0x12140dc86b90991 0x17fc0c18a1905ba 0x60c12d87d28307) (w 0x9a459141838bfe 0x60c06e419d85ba 0x5a408980590006 0x1324273869e81bb)))) (q (q (q (w 0x17fc3d6848504f2 0x1e743d481af0f4e 0x3a9c6bd41838f4a 0x384093880903be) (w 0x1d1416e848501b6 0x36e0c180e10bfe 0x2c7c41880d3074d 0x87c34288790c4e)) (q (w 0x266441587030442 0x1f4c40282dd1c02 0x36c2ff87cb0f9a 0x16406e818304f6) (w 0x1cdc0b481130006 0x1643c840d38e72 0x6e42b040db81a6 0x313c63982dd090a))) (q (q (w 0x3a1473085ff1896 0x16400180db0226 0x3542069c73901a6 0x12b437440db8316) (w 0x5a6552847a81bb 0x176c13981db1b89 0x159a0c1c5131512 0x60a06ec21b01ba)) (q (w 0xf2c06e872b030e 0x60e00184ff0e7e 0x61c4a181bd08e9 0xddc20b8b0a835f) (w 0x2154264834b072a 0x1b0401483b9076e 0x101c256800d0d42 0x6bc395821b047e))))) (q (q (q (q (w 0x60c06d8e8b0e7e 0x34c28e811308ca 0x1a8432384468307 0xf2c28b83b9089a) (w 0x19ec19681bd0e7e 0x13f20c3c4ab030e 0x44c39f41af837a 0x6f41e580dc837b)) (q (w 0x44c27f81870e56 0xcb427a40dd8306 0x86c25686a10772 0x193c395873f0796) (w 0x44c0c180dd0956 0x22d45eb40dd9036 0x15cc6864183844a 0x11fc58381878bd6))) (q (q (w 0x3340ae8c68837b 0x49c28881bd0256 0x1bec33e866f1046 0x1f4c16e831f0cfe) (w 0xa342f0415d8bfe 0xcd458a858d09f6 0x11fc0de85eb08c2 0x61a0dec5ff0fa6)) (q (w 0x60c0068ccb1d0e 0x1bec0ae80db037a 0xc7c33e867f0cde 0x49c2ff87d305ba) (w 0x164c124415d8f9a 0x17a4559881d0916 0x1bec4a884ff1d32 0x1cac33f86810c9e)))) (q (q (q (w 0xb7466b8537063e 0x12ac3e585ff0fa6 0x37440d87cd02ba 0x1cbc06980030226) (w 0xc9c2308a5281bb 0x181c16c4113864a 0x60e001815d87da 0x295406a801f19c9)) (q (w 0x20f41c5800d0316 0x11dc52888c11396 0x133c0418474803f 0x91c0b8803b044e) (w 0x144c2ed83971aba 0x250c00d83428077 0xd5201dc6070076 0xf2c10d84ad0d82))) (q (q (w 0xec395873f01ab 0x60c00186070e6a 0xfc201dc0d301ba 0x11fc39f83cb126a) (w 0x342208900830f 0x61c4fb840b099e 0x193c4a1832d0672 0x61e2888325024e)) (q (w 0xd540a681e7098d 0x854108819b0d82 0x205472b82dd12f2 0xf2c21d8cf2829b) (w 0x2354049414d829a 0x19f4084830f015e 0x136c0cd8ad30db2 0x25e436382150422)))))) (q (q (q (q (q (w 0x395c6e582dd1446 0x53423f8809102a 0xd240c3872b01aa 0x7c30381410076) (w 0x1cd4272827b0006 0x34c39780dd0306 0x136c0df83728077 0x1bac363869704be)) (q (w 0x123c2458a230d16 0x22ec74c85e91b9e 0x19bc38286fb12a2 0x19f433f86810d06) (w 0x1f4c16e8e01063e 0x1f2c30387cd0bfe 0x1cbc06e801f0076 0x119400185bf09ca))) (q (q (w 0xabc51b401f81a6 0x24e00f82fe8077 0xc049815d01a5 0x31c41e5893c815f) (w 0x181c00f80af0e6a 0x1bec74c40af8006 0x4b4006864110b6 0x41c05680c308fe)) (q (w 0x49c0668c69134a 0x83c2bd872a81ab 0x30c1888daf001a 0x4ac41187690cfa) (w 0x1f4c16e87cd01aa 0x37c30385ff0f3a 0x2bc3e48c5d0006 0x1ce4069801f0126)))) (q (q (q (w 0x32049cd85003f 0x33404d8af707ce 0x6ac2698a5313da 0x226c2e280ad09de) (w 0x2be472847707da 0x33434287c713a5 0x2c6468289ed0d82 0xf2c50c80af089a)) (q (w 0x1cbc39983ed0e7e 0x34c396809d0c0e 0x315c0018093003e 0x15cc3474093803e) (w 0x23b204eca990912 0x29cc1ac40af800a 0x149c504407780ee 0x1cb41b08c5481a7))) (q (q (w 0x37619684fa81ab 0x313411c817309fe 0x376c4034109840a 0x1eb46ed87a88283) (w 0x229a0a6c7a10e22 0x5760f88379074a 0x37fa0c1c2c10e55 0x2eba0c3c235043a)) (q (w 0x20620cdc5370922 0x1caa0d5c7ab03ba 0x61439541bd8392 0x6260c4872a830b) (w 0x1ca033c0670e55 0x7fc037407383fe 0x6fe0ff883880df 0x1caa0e4c1ff03b1))))) (q (q (q (q (w 0x18439541cf839e 0x16e02d872a80c3 0x1caa0ecc20b0e55 0x144395406580ca) (w 0x5f60be872a80a3 0x19ca0edc52f0e55 0x7fc51341dd83fe 0x79e0ff871683bf)) (q (w 0x30520f8c1ff1389 0x7fc41d41f783fe 0x84663e872a8417 0x1caa10acc8d0e55) (w 0xfcc395421d90de 0x8865e9872a843f 0x1caa113cd210e55 0x2fa439542359ac6))) (q (q (w 0x8ee6b0872a8473 0x2a32122c1ff1a3d 0x7fc104424783fe 0x9260ff82a68413) (w 0x1732129c1ff0511 0x8bc395425f83fe 0x98e0ff8428845f 0x1caa134c6510e55)) (q (w 0x7fc4b7427999be 0x6460c8872a8503 0x17d2097c12f0e55 0x7fc25a428583fe) (w 0xa36302872a8513 0x14a2147cbcd0e55 0x74c395429783fe 0xa860ff86f083a7)))) (q (q (q (w 0x1caa153c5a50e55 0x35743954085810a 0xaf62b4872a8557 0x4c2160c1ff0775) (w 0x7fc48d413183fe 0x5ee0bd872a85af 0x283216cc1ff1415 0x11c39542ef83fe)) (q (w 0xc062a0872a808f 0x1caa141c2830e55 0x7fc3a343038a42 0xc5e379872a8623) (w 0x1caa191c9670e55 0x7fc1be431d863a 0xd2e0ff870c866f 0x1caa1aac8b30e55))) (q (q (w 0x1d0439543598b2e 0x5460ff815086cf 0x1caa0cbc1970e55 0x117c3954287850e) (w 0x6a60d4872a86e7 0x1caa1bbc1ff081d 0x7fc11b43798a76 0xdf61cd872a846f)) (q (w 0xcc218dc31b0e55 0x1b439541ff83fe 0xee01d872a80db 0x1caa050c0a10e55) (w 0x17ec395427384e6 0xe56544872a8663 0xe321cbc3610e69 0x7de0ef81f709aa))))))))) (q (q (q (q (q (q (q (q (w 0x1ca204ec5790139 0x1df21cdc1ad0006 0x123400643a58a6a 0xd34552800e874f) (w 0x2e4006434d870a 0xeee0d68ea48173 0xf0e34188bb1cf1 0x160c13e850705dd)) (q (w 0x2f744f842ef88ee 0x6b42a1876e87cb 0xfce29a811887cf 0x299a06ec17301b9) (w 0x76c19543f58806 0x1dc13e83f50382 0x14b41ac81d3001a 0x1de23b8b1b069a))) (q (q (w 0x17fc03b815118a9 0x31942da827b1576 0x1e6c04987a282a3 0x65c47c41c1835a) (w 0x1f0442c8ddf0f66 0x65c62a41d38f6a 0x16413d8c650b6a 0x2aec2ff81ad03a6)) (q (w 0x5440e080b504f6 0x16663285b50e52 0x90404982310fed 0x6b4394815100b2) (w 0xbbc62a405998ca 0x164023872e816b 0x31942da8059016a 0x16655d860904f6)))) (q (q (q (w 0x2c1fa83110655 0x5462ad8244816b 0x954206816f0652 0x1dc05a81ed13b6) (w 0x11dc2ff834d1636 0x7061dd8058832f 0x7040e9c05b0a49 0x2aec3048059035a)) (q (w 0xe2c07d816883b7 0x7fc0b5815081f7 0x77c1bf832b0a22 0x11dc2ff814301f6) (w 0xca40b786608287 0x7b44ed840d04aa 0x2c0fb415188ee 0x54623b81510012))) (q (q (w 0x5440a186090381 0x1641b0819703b6 0x9ec6328abb0bfe 0x16655d86070b6a) (w 0x54629b82e90231 0x1eec38983d70c55 0x70618c8744832f 0x238438c836b0981)) (q (w 0x34c1e083d7174a 0xac0ae83df089a 0x16d40d680930086 0x1cd463282410632) (w 0x1ca43978abb0b76 0x1ce439f872f008e 0x7041e9873c808f 0x11c120872f0436))))) (q (q (q (q (w 0x11e0ad873f00b2 0x1de43e9872113b1 0x286c17a804680b3 0x24e0c48b7c808f) (w 0x38fa069cb070df9 0x1cb20aec1ad0006 0x25d41cd41c1808e 0x1dc412e87e683b7)) (q (w 0x16c43d287b7100e 0x13841a685ff035a 0x25d432581db0bfe 0x7b62ff81da83bf) (w 0xf7c38e884f1765 0x1e943db88070fe6 0x7b46bc8e490b62 0x317a0efc1df035a))) (q (q (w 0xe0a0fbc00d13ae 0x99c38c41ff800a 0x5fc0fb42458fd2 0x76c0ef81c100ca) (w 0x1ae0358b2283bf 0x7de2558c231035 0x1cda050c8f50141 0x6f451e820f05a2)) (q (w 0xf9c32e80eb02e2 0xa74154872f0142 0x5fc1ef806504e6 0x76c0ef81c10076) (w 0x70407581f703da 0x362050c97503be 0x1e540d6870f07ae 0x87c25440d9808e)))) (q (q (q (w 0x6b4128840b0556 0x7b60bf8005001a 0x6b43d680010f41 0x208c33e80e283ef) (w 0x4f414e80ad025a 0xf9c11082510556 0x1cd432e81f707be 0x17fc03b81ed0662)) (q (w 0x77c0e081db0142 0x74c752407792ea 0x226203bc077035a 0x4d403b40a187be) (w 0x4f6001890681c7 0x38c03b8457035a 0x38e4ba80770c12 0xb7413f83df0e29))) (q (q (w 0x1dd430187790a7a 0x6b400187770eca 0x38c0e0865d00ee 0xe4ba80770c12) (w 0x1dc0d686090279 0xe4ba800306c2 0xf6a03bc6071005 0x181c0ed40e38806)) (q (w 0x9440f840038006 0x4f6031800d016e 0x279a0e8c1ad03a1 0x249449141d380ba) (w 0x16b450b873483b7 0x77e1cd88430b52 0x1d0a0f6c5b3072d 0x16c43db41df83be)))))) (q (q (q (q (q (w 0x77a10fc1ad03ef 0x121403542218bfe 0x16c410d87e7100e 0xc270825f1c92) (w 0x9562d8877080d7 0x88412a806b0c95 0x2e8a035c72f043e 0x231c112874b089a)) (q (w 0x119400284b7001a 0x6b43cd81df02fe 0x12b4360814c843f 0x1e6c3d4821b00a6) (w 0x32112c003035a 0x1cd410f822513ae 0x86c11087ad0b6e 0x1ea43d287650f46))) (q (q (w 0x7040bf81ad0f36 0x87e035800303be 0x14c40da82f30e61 0x3b41d684bf1672) (w 0x102c0718147019a 0x3c39f800d04a2 0xc0d68005070a 0x1c62071c1df02fe)) (q (w 0xdc0298531074a 0x1fc4591868112a2 0x3b6001821b0712 0x38c076819d0e89) (w 0x5fc58c8623001a 0x3b6001821b03be 0x1ff416e80530325 0x340d680ed08f2)))) (q (q (q (w 0x90462f8b190c46 0x5fc10f80e30006 0x1ac11081df0382 0x205412d87ea81db) (w 0x90407681478fee 0x87c0e0806b01c6 0x2d542a140ed8442 0x2c6431180ed0ede)) (q (w 0x38c62f81df035a 0x88410f81c100d6 0x814275856281db 0x190c29886670a6a) (w 0x12b440f81b50dd2 0x1de440387f11b2a 0x2a0a0c9c21b06f6 0x6d427585310a6a))) (q (q (w 0x6e43f38979125a 0x2c8c33f82dd06f6 0x188c5aa419d8436 0x1db42a18b2f089a) (w 0x317c0e081ad033a 0x67600181930436 0x6743b7881f0fc9 0x64c591867d1046)) (q (w 0x38c00182410436 0x1ac10f82210382 0x51c3ba40ed81da 0x884071824101da) (w 0x1ae0e0806b043e 0xdec2858217037d 0x7040bf881b0086 0x38e035800303be))))) (q (q (q (q (w 0xe14007842d1035 0x1ac0ef81c102fe 0x89410b806e801f 0x16cc39a804306f6) (w 0x5fc00187650f46 0x38c03581df0382 0x48c1d640ed801e 0x71c05688b105aa)) (q (w 0x1bc0af800b006a 0x2dcc10b842d0752 0x1cd419d804306f6 0xc0d6821b0b66) (w 0x1ac0ef81c102fe 0x48e120800f01c6 0x1fdc40a825d0fd5 0x90400780e30246))) (q (q (w 0xe1c597412381da 0x1db43bc821b06c6 0x3b409187750ede 0xc071800f0482) (w 0x28bc41e400f80d6 0x294458d89cb016a 0x1ac00780b588ee 0x77c0e0817f0006)) (q (w 0x77a007c1df0c12 0x3a94007406b8c12 0x3e0ef8609035a 0x77c0e0817f03fd) (w 0x38e17f800f09be 0x25da076c8bb031d 0x234415f412382ea 0x1e6c048808f1cee)))) (q (q (q (w 0xafa047c1ad0f66 0x3a0c320809511a6 0xc843cd808f0252 0xd12047c1ad0f66) (w 0x285426386a706da 0x24dc45d86df08d2 0x48c332866910a2 0x59c17082df011e)) (q (w 0x8843e08537090a 0x1cd4492800d0052 0x1ed419087b30b6e 0x1eec3db87b903a2) (w 0x77c0bf81ad0f36 0x3c17f80e30006 0x994263408f8382 0xf4445d86fb0123))) (q (q (w 0x10e437386e107aa 0xe7c04840958ac6 0xf8a048c6b70df2 0x13ac281809110a2) (w 0x1eb429b8485012a 0x1e8c3d0821b0442 0x16fc3d387a90f4a 0x11aa048c00303be)) (q (w 0x25b41ea83d1119a 0x2eac01480e10cfa 0x39043f48b2305ba 0x2563fa880f001a) (w 0x2540018cd70e89 0x86c1108c5f124a 0x77c0bf80030766 0xbfc071808f0122))))))) (q (q (q (q (q (q (w 0x23e39f81c1001e 0x1dcc66b85ff0ef1 0x2463b287670eea 0x3c0ef81ad011e) (w 0x9840a8408f8006 0x11fc024812481c3 0x26426382d500de 0x11e418f80430016)) (q (w 0x71c50988c90d86 0x4b406680ad015e 0x189445d867d0256 0x5cc1f1866910a2) (w 0x1cd40158c23089a 0x77c0bf84ab0b66 0x3c04782410006 0x1bf43ac406f8382))) (q (q (w 0x1bec2f5847f0922 0x203c16e8b230cfe 0x8ac4bc40998fea 0x11742c680990376) (w 0x1400682510816 0xc10d81df02fe 0x38e66b81a68133 0x6ec0718bbd0e89)) (q (w 0x5fc1d9809501c7 0x264001821b03be 0x904037872f0442 0x1fd204ac1c1001e) (w 0xd4439a80e3099a 0x1cbc1108099012a 0xc00781c10436 0x1cfc0378241011e)))) (q (q (q (w 0x3c0ef81ad0122 0x18241dd806b0006 0x3e0ef860703be 0x213c22686c10995) (w 0x7c402e80a5098a 0x1edc10d80c103ce 0x16c47248a1f0fe6 0x5fc0078003035a)) (q (w 0x1d32035c1df0f22 0x1024125406f83ae 0x7040bf813c811f 0x77c035800f0006) (w 0x66c037819680d7 0x1e6c3dd87b90f82 0x1be0078003035a 0x2460bf88e9001d))) (q (q (w 0xd2c4ad80ed0cd1 0x293439f8173053a 0xd3c22681fd062a 0x304057805d1426) (w 0x16cc39a833b0056 0x3c0358003035a 0x2d40ef81c102fe 0x77c00181c102fe)) (q (w 0x304509405d80d6 0x77c04881c0812b 0x1b7c37c806e8123 0x1bc42881d280df) (w 0xc0d6879b0f72 0x32b4526406f801e 0x2660ed80950956 0x19f44288e450401))))) (q (q (q (q (w 0x280c14e817310ee 0x1bc39785b30b3a 0x1cd4110873f0006 0x1740e080910132) (w 0x1be0ef800f00d6 0x16cc16e84250b39 0x1ed43fa87fd0436 0x26439a806f0f46)) (q (w 0x704048873f0442 0xc0d6806b00ba 0x77c303800f03be 0x45a001c1df0c12) (w 0x77c0d680030c12 0xc00f87288007 0x3e12081ad0382 0x7e10280dd0771))) (q (q (w 0x1cca017c02f16f1 0x1cfc226832d0a2e 0x3ac18a84470896 0x17600188430182) (w 0x1882035c0030e65 0x17600781c100ba 0x1e6406c814f09d1 0x1be0078003008e)) (q (w 0x161c3f3898d0171 0x1384060826f053a 0x872048c5ff100e 0x1a1458f829d149a) (w 0x2442268d050d82 0x1f3c2d887a5100e 0x904001899f0826 0xe5402e85ff0076)))) (q (q (q (w 0x2460e0800f0182 0x1e743e98bab0efd 0xcb451e8517041e 0x111c22581bd089a) (w 0x1ec418a81710156 0xc04880eb0636 0x1742ff803b0482 0xee0e0800f0182)) (q (w 0xc01d805b0105 0x6da01dc81b001e 0x3dc49881d70d6a 0x24ca048c7611946) (w 0x1f9c1b7809107c2 0x12e410e40918182 0x35e404887a4814b 0x16c04187cf0b62))) (q (q (w 0x1742df8241014a 0x70400780030076 0x6bc2ef84468123 0x24407582350da2) (w 0x1740e0800f0182 0x1cfc40d803b0956 0x367c006403b8e72 0x13cc4c6405d8156)) (q (w 0x3043d8800d069e 0x2362048c5f300ba 0x24411b875d03ca 0x17cc3d5800300ba) (w 0x70401d81ad0c26 0x392c101405d801e 0x86c0db885100ba 0x200c2d883cb0f56)))))) (q (q (q (q (q (w 0x6b451085a909ba 0x11ea02ec0030076 0x15fa048cbf519c6 0x2ba40b9871308fe) (w 0x2ac00687b1155a 0x2962f980c1035a 0x23f43d881fd17ed 0x1d34360823703ae)) (q (w 0x1e6c242809d07e2 0x2760d680030f5e 0x27c44181d70e25 0x2743d980a50f72) (w 0x21643db85ff0f82 0xec0d6879b0f5e 0x70400780c10006 0x82a04ec5b100ba))) (q (q (w 0x27e06080030512 0x3892048c9030121 0x345568ae90106 0x179424940a58156) (w 0x68408584170732 0x24b426584c90aca 0x5cc0418e5902c2 0x11940d687b1155a)) (q (w 0x1ba436080a5026e 0x2c544778091098a 0x3c04f85f30182 0x704001809d0436) (w 0x23bc1bb805d0076 0xec001809f0be6 0x1e72048c1c1001e 0x260204fc003127e)))) (q (q (q (w 0x1e74713809f0e9e 0x29f2052c003035a 0x131418540af8b36 0xfdc52f879c816b) (w 0x233445d844707e2 0x274433e8683089a 0x6b44a983ad1b5e 0x201205cc21b0006)) (q (w 0x5cc196857f016a 0x1ec41a780830cee 0x17fc05c823703ae 0x17404e821b0122) (w 0xc01d81ad0182 0x1cfc40d800f0382 0x2ab40fe84c48077 0xec39c405d8182))) (q (q (w 0x2461be821c8077 0x87204ec0610019 0x3c01d81c104d6 0x3c01d81c10122) (w 0x3c0e0809118be 0x22f439940d98076 0xeb423f89d081bb 0x113407484df14c6)) (q (w 0x2694751884b0756 0x6b42ff83ed1136 0x38e001845b0182 0x1e743e28bab0fa5) (w 0x5043f340ed8006 0x3b426281b10d82 0x2e40eb80830cee 0x90410d80e30bfe))))) (q (q (q (q (w 0x6b40e080c11086 0xc06c803b001e 0x7aa076c7d901c7 0x32468240f78006) (w 0x2c8c49886831176 0x16dc74987a5036e 0x86c07b83cb0bfe 0x1cd407685bf0482)) (q (w 0x23ba064c0d901c6 0x38e1f689a5152e 0x2943a7820d1349 0x27c25e808303ae) (w 0xc0d6879d0fa2 0x704060827d0436 0xec00780d90482 0x334c0db409f8192))) (q (q (w 0xf2c25e87ab1c96 0x704060827d013e 0xec00782410436 0x27e06484e501b2) (w 0x1ba071c0c101c5 0x32404f82ef0bfe 0x1be007803b01b2 0x1f2c66b85ff0fa5)) (q (w 0x912076c0030f3a 0x1ba43b1814d1756 0x75c26286a10d82 0x3b41e585ff0172) (w 0x1bc06080e304fa 0x3c04f82410436 0xec064800301b2 0x27e0018e6280df)))) (q (q (q (w 0x6d40dd80790ff1 0x254451f85350406 0x1cbc36086bb11fa 0xec04f8ceb1a0a) (w 0x86c03787350192 0x1e3204fc0d90482 0x335c5d587930286 0x1e1468085ff0f32)) (q (w 0xec0078003008e 0x364120821b0192 0x24c40db400f813e 0x107c2c540478436) (w 0xdac1da832d086a 0x11dc52889cb107a 0x335c39e40b98796 0x11c05c85ff0e8a))) (q (q (w 0x1ac2df84e50e5e 0x1cd4120809f001e 0xec06c80c900de 0x5da007c7390e7e) (w 0xee10d8b231052 0x5cc33788670525 0x33543f6867d053a 0x11e0dd821b1b5e)) (q (w 0x1ae50f8087001d 0x1be00786090735 0x163a04fc26d0439 0x1b404e40b9834a) (w 0x360c383406d84d6 0x16c03687ff0822 0x1f644718853110e 0xc0d681c11cf6)))))))) (q (q (q (q (q (q (w 0x1824037806b001e 0x18240ae405b801e 0x55c424406b801e 0x137c301854480db) (w 0x30444d810308b2 0xe4039406f87da 0x126c07485c308f6 0x6d41d0407382a6)) (q (w 0x26d444b82030ffe 0x3433e83f910a2 0xa7407284cf0626 0xab409b8285133a) (w 0x221c001800f02a6 0x200c3ec826b0182 0x214c10d806b0382 0x2760d688e300b6))) (q (q (w 0x3262d581870e45 0x284415d8c471259 0x19f4428866f0192 0x2ab404e85c91b5e) (w 0x304135806f0436 0x39ec4718853110e 0x3c0d688030fb2 0x704035805b0006)) (q (w 0x8202dc00f0c12 0x11dc0c6860301f6 0xeda010c05b001e 0x1c441e784c50d42) (w 0x1ae10d80030f3a 0x30416d8a7f0a11 0x18843d5875d0306 0x27c02d865d0b52)))) (q (q (q (w 0x704048800f0736 0x1d72037c39b00b6 0x27603681d70356 0x254404e81091495) (w 0x19bc49888cd0df6 0x19f433f868110a2 0x86c0e088191646 0x16a43d580031442)) (q (w 0xdc4225409d8c06 0x27e55682510812 0x1e9c1b7806b02ae 0x38c06087a1031a) (w 0x704001879d0f3e 0x27401081c080d7 0x16c037839b0482 0x30404f4021801e))) (q (q (w 0x180c479409f82ae 0x16b4406803b0193 0x27c39a8e630faa 0x1ac0e0800300da) (w 0x1bc1cd8241013a 0xee010800f00b6 0x19bc0b989b90575 0x306406b867d125a)) (q (w 0x1d6438f87e905b6 0x1d4c1e782a480db 0x1b402382db0e12 0x13e2023c21b014a) (w 0x2a5c668829b099e 0xab41fc801b0032 0x11c11b815304c6 0x3c00180e30182))))) (q (q (q (q (w 0x2ecc064404780b6 0x39fc2d683cf101a 0xec02387351cc6 0x90404e806b0042) (w 0x16c00780030382 0x182439f839b00de 0x86019800f801e 0x3c010860902b5)) (q (w 0xe6c010c607001f 0x8641e680b48077 0x860108864808f 0x269202dc361143d) (w 0x3a43ec806b8182 0x1b601d80210382 0x267c4d780cd0289 0x3041f6806b1d46))) (q (q (w 0x238c44387d90b92 0x8400181ad00da 0xea035c03b0382 0x1804007406d83ae) (w 0x27610e803a80df 0x16ac4038b8f0fcd 0x20645e787ee813f 0x39ec037809f0e46)) (q (w 0x221c0d688e30006 0x1f64135809d029e 0x704010803b00d6 0x22c1e38344814b) (w 0x37841ee84c91716 0x18f435788bb021e 0x1d743f78a7f0cea 0x1bc4a9809f1032)))) (q (q (q (w 0x30441b80a50b92 0x39ec47188870fb2 0x8400181ad00d6 0x3c306803b0382) (w 0x1be10c82a480d7 0x842ce85490cd9 0x38c43a408b8076 0xec0e0806b0042)) (q (w 0x841be809c813f 0x70401d806b013b 0x30413e87b8814b 0x12145f2873506de) (w 0x1ecc3e087130b5a 0x6b43d787bf0f6a 0x1ac01086010006 0x27c036803b001e))) (q (q (w 0x30413e40b58382 0x19145e7879e8193 0x398c47987d51cfe 0xb742cc40d78006) (w 0xc3ce87d10fa6 0xdbc2428be481b3 0x1e843d387ad0e22 0x1c94674806e81c7)) (q (w 0x3872037c7f1101e 0x1c8a072ce411d76 0x3944b087ef179e 0x364071806f05ba) (w 0x37c43fa406f8006 0x1bc3d187fd0e36 0x29405a80d70192 0x1ac010860100da)))))) (q (q (q (w 0x27c01d81c1001e 0x1be04e803a80db 0x35c158805514d1 0x11dc04580c9113a) (w 0x843008003035a 0x1bc120803b001e 0x1eac4b087ac8043 0x1c84728805e8077)) (q (w 0xb6202fc75f0fe2 0x17c4b087ef14fe 0x840ac80d90076 0xeb44a9806f0482) (w 0x704300809f00da 0x3c0358003035a 0x181c019800f0c1a 0x3e15a8003801e))) (q (w 0x1941c286d7074d 0xe1423684e10006 0x17fc18140218006 0xee001884309c2) (w 0x1ce202fc0211895 0x15c26780830c5a 0x157c01083010746 0x218006))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,186),(2,14698537099),(7,59),(10,15101255872),(14,127008760848519),(15,827035228702344553836226936879),(16,326710122981993408154252198560103863271456),(17,1080987069898670224),(18,1121499123834839191),(19,9298240006267967332491),(21,127008090284239),(23,2292179711092311864932812724633631),(25,2031649),(29,1080993118621163566),(30,76171182131349937166835826),(32,106695673542748772845748255),(33,1121523315238363340),(34,37782879903088132489469969),(35,3712052368799407328170931516604433),(38,102816619053134),(40,9731924014),(43,9731891246),(44,5111746641952664443995934685397018),(45,15435980833),(46,71949333582535700106099808472150695968),(47,8671005662966522167342),(48,10671448110),(50,13892673582),(51,10671415342),(56,113260302065808),(57,68010157955056120810831919),(58,8265006121920630620221),(59,16175120499),(60,1062978720179241074),(61,8892389116448727556303),(62,37783211994006760236449824),(63,11806997106822568337440),(65,1080987069696835665),(66,8080525187430506258478),(67,1843415),(68,157240296472607),(71,1121514516863148146),(72,1040432129907769390),(73,1044962121035604014),(74,8523364151436311453855),(76,616564870247930982491917377683),(80,8265073695708464660513),(83,118210050646062),(84,61150978801173621121371667219259719712),(85,1040451924875534483),(87,7140235189416927959721585649770528),(88,1121514516997644435),(89,1842040971433844776),(92,76472896883739457244946546),(99,39881180549390833732995647108125417504),(101,1098981675721973874),(103,1841989291971141638),(104,309519165923789313519502458912),(105,986398280094212210),(106,1490977),(109,1044962121572868231),(110,510065451919045489337372631072),(111,8486470661088258187378),(112,61147023404446352143336132103339712560),(117,127005875298350),(119,9298167922280885215325),(120,871582331471045670604538036256),(131,990912328974418034),(134,1121523315909517519),(136,41875550036765931051064911798414344218),(137,9187519000632232583282),(138,15827815375333176762400),(139,15033958433),(140,7464223873909382567510261274902572),(141,846779546564911218),(142,1581239),(144,15436882134),(151,7932924208294592069678),(152,76473192153242926383783983),(153,968375087236636827),(154,1884385),(157,8338914727844826472562),(159,436899197002965021),(164,279803767727950545640329814033),(165,1017933926738837618),(170,6973549339143292846111),(178,8855495628299160141870),(180,76171182131347190535766170),(189,8670811988390463815726),(190,127004935774254),(191,136903090692231),(194,100616522227758),(196,127004801294382),(200,1044962121572474926),(209,100617193595030),(212,6899838974626769027118),(214,193),(226,102815948431406),(227,69823509831548701609443443),(228,1053936882281431087),(229,97318390079534),(231,102815813951534),(235,100615985537169),(236,11476983854),(238,69520134538887692943245359),(244,20605326087138375573040540156894117916),(246,942113),(249,842273747042017394),(251,126456723038272),(252,9150638968849547518027),(254,1080969473349263407),(260,69520134534365949092315183),(264,846779546095403054),(265,34155991763778151293124625),(266,101716235460654),(275,6789226065277897228334),(276,132503030833198),(278,97318121644078),(279,1085468126920122414),(280,4169256924873861890079),(281,14020088509750529499165),(284,846779545893888046),(285,8080516174183534911534),(286,8523413695980551921847),(287,66196436765371994835517471),(291,128654404575279),(292,8486470650642897723439),(295,1974454),(297,8486326520609804279855),(299,846779546632380530),(300,9150666051479267827827),(305,571993284664878967660584419375),(308,6936818037214422122542),(311,616564265231618840321659682931),(314,2398328957551801262106),(316,1121523315976249390),(318,1058472920454709362),(320,8633918497493259206703),(321,8523220006007638736942),(322,1035928531555762223),(323,72846451511323793389076526),(325,1121499123901980838),(326,6899911046514189877294),(327,1058449279075696686),(331,76473192009125537338515503),(335,1121523314097201198),(336,8634062628076712517679),(337,136352328237113),(339,986391134677852206),(347,105563720744993),(348,74962071826276326244540623),(350,72844680538322124657705006),(352,7674777888648294653999),(363,69520134538887691735285807),(369,74962256293718160435232903),(371,458071970269077539887304269856),(374,1585386372356243488),(376,9298240005718076661856),(379,9334894775043940892811),(381,1139513521673158810),(383,1884275),(384,71031291678273249297186862),(385,9298240006267967332398),(387,6936818031165765992494),(388,7362824205291480153206371719323709),(390,623994626214584615929455706284),(395,8523238035799512604718),(398,842273744961290286),(401,8523238035801391841326),(407,15053002578592818323462),(411,65289927201415415838359599),(414,8043748803868984664179),(419,1121499123834757255),(423,8043748798918967836787),(426,842267148361449518),(427,106390084321065885076414496),(429,127008157278374),(430,1049459124130234482),(431,127007083249801),(432,1761313),(434,41210936224587150240700897138117329011),(435,6936818029516498550830),(441,71032730817071915744944174),(442,136355885252797),(443,66196621651694781310591023),(444,5111721875293159824528658563309614),(448,1117016964952383602),(455,579422134970316159343226077299),(456,70730683825120790760251596),(462,129206643695786),(464,129207784546474),(465,1058448728715903022),(471,6936818045460558168178),(478,71031291813405979613388946),(479,972895731307823218),(481,97025595164985119013085216),(492,9150666051479200718963),(495,13892722734),(498,581901642269121693334019063922),(501,9335038892432046751883),(502,120410953375858),(503,932350685310615568),(504,12987016787981905813536),(505,7464513553994379998260925821222956),(508,14497276039),(511,123157516910679),(512,120410819158130),(514,136905640812658),(516,118211661160562),(517,120410684416114),(522,109412398870107956041179215),(526,896319142465953906),(528,309519165923789312967666040849),(529,102816619225202),(531,8080516178031825715357),(535,1771099123350495289366),(537,134150553231474),(543,1121499123834855559),(558,134154512908402),(567,1121499123834781831),(571,129208120270962),(582,13892640814),(588,842271545871089778),(597,15705333875),(598,15975173128199684227103),(599,134705409581170),(605,12987016787981636993041),(606,36574175444396339576037408),(610,130872972157190267312922656),(615,124808731189362),(616,1058448728715944075),(617,136905641074802),(619,117660630016064),(622,136352327688256),(624,15436898419),(625,986406529451376754),(630,8338770595064497520754),(635,510086307623468329112218894367),(640,1017928977057505394),(642,6973639411135840378912),(643,8671010164365583343730),(647,1085494518957400233),(650,1053963273782313099),(651,4169401058206027399200),(655,1017933926604423282),(657,96718677764131256539545629),(678,1040449724912812182),(682,8670956105778502721650),(684,8670811988389457387634),(686,842273746773524594),(687,1058472370967634059),(688,15348200029416728420384),(694,1121511768218574962),(705,129208119517298),(708,1044962120431624238),(714,74962256293718162583183475),(717,12987485171139580911648),(719,124259646742642),(720,968374537145335943),(721,118211594346631),(732,1121520566459342962),(736,1040449723704696946),(744,1139531115805499549),(759,9335110974215608688754),(760,990912328102273183),(775,1121511768352768114),(779,100615985488010),(781,131945757810735),(782,222652312666118),(784,16644751475),(791,15975173127648921772049),(793,117661637238967),(796,100616656707630),(802,136354475982944),(805,126458870521952),(814,1499200),(816,623994324019996184319509495980),(817,1121496924475957398),(819,3481903),(821,4169432579003291918374),(822,8523224525001234464906),(824,1121524412870746278),(828,9298086840439994327101),(836,842273745968218226),(841,716158111719104545),(852,8523364138790316728434),(854,792727003308638254),(866,103915929870504),(872,1044962122311065646),(874,32342381650910976496230442),(877,1085494518957662409),(881,1017931725836279922),(882,76171477238698530349047922),(887,34155991687204313848209440),(890,34156139261156903793066016),(893,3416445),(895,1121519466343170129),(896,968374537145081902),(906,8855301933380122583070),(925,1017933926738862194),(949,103916131229846),(957,39881586512057762335782982190780121114),(965,15436791990),(968,15436529779),(990,102816619585650),(999,126457662562382),(1002,136354073329754),(1004,16644882646),(1008,8634098644228005576842),(1014,19647258394225192691089440),(1025,16644882547),(1026,9298140911124588765262),(1035,34155733468823773904101398),(1037,1753203),(1038,7464550728467797728579036809797680),(1040,16644882614),(1041,3383583),(1046,128657223237738),(1047,1121520564580032626),(1054,1058470170803470504),(1056,75262532168530987465097330),(1057,2031846),(1059,1117015867454554321),(1064,3383599),(1068,8855365002463449587776),(1073,16980426934),(1074,2031731),(1083,11806425149669892284448),(1084,3547423),(1086,4169256925423617785888),(1092,136355549724784),(1096,16644751542),(1098,1040440377856114857),(1100,1008911880251637793),(1102,9298276030114432434290),(1103,1139547610090455154),(1104,1135043461982617785),(1109,9298276030114096889970),(1112,2398346971950310744086),(1115,71032952232058840738758770),(1117,3514721),(1118,279803768576604373966018437152),(1120,1017933924591100018),(1125,102814874558598),(1126,3383643),(1127,968376736571383955),(1131,127008090284167),(1135,7416487435123968778406),(1136,1040449725382910154),(1138,986407080079450226),(1139,4169256925423617753120),(1141,8338910223695779127410),(1144,1099002568590942322),(1148,117660630564928),(1149,117659959279646),(1151,138552827887740),(1154,1121530463204868153),(1158,968374537144442910),(1159,1099002566443196530),(1161,1589806406616612896),(1162,1058449279075737739),(1163,102815008776326),(1166,846779546565165170),(1171,842274297670320242),(1172,842273747645841542),(1173,1098993770350174322),(1174,2398346971951317434400),(1176,3383631),(1180,1058472920119394418),(1181,1121511768487010418),(1184,1044962120432017454),(1187,64685132308770368613965938),(1188,2398328957551801262102),(1189,1771099121151472033814),(1191,9298240006267967348906),(1192,3481969),(1193,1135030266030686301),(1194,129206173802669),(1195,8523287577596651708530),(1197,2398328957552807952416),(1198,8634062630277010899082),(1199,76170480961397262013268129),(1205,102816753819802),(1206,309520072249192106574746091552),(1208,164380478373928),(1213,111225787599529898595065903),(1215,13577312604387119996975),(1217,111611907031174),(1221,6899906535768945041547),(1222,15772434571),(1223,139100906021032),(1224,990912328974688403),(1225,8154429267762761384050),(1229,120410952753266),(1232,8670816494190054449266),(1234,986406526230118514),(1241,9298176929482153582706),(1243,129758144315531),(1245,136352328261805),(1249,968376736504135827),(1251,1017933924859535474),(1254,842273747041992818),(1255,977398780709625990),(1258,842274846687944858),(1262,8855365002462174257199),(1264,1058466322915647686),(1269,4612122915974116999197),(1270,120410617782426),(1271,1032495794575179479632694444058),(1276,11806479192865420607517),(1277,986391685037965471),(1279,76171477238713925323776114),(1284,3579064711049474465818),(1291,1040449725315407986),(1295,15436791923),(1296,136353267212366),(1305,118761685926023),(1306,8892389113697330872488),(1310,96768433111086),(1312,842273746303672434),(1314,124255217016946),(1315,136901614297260),(1316,16644489331),(1317,136349106462736),(1318,116010826260627),(1324,846779546565034098),(1325,1032495794575179479080858001434),(1326,981904029939548275),(1328,74961665925842512922607814),(1330,1581171),(1339,70730241089747271422132338),(1342,12323397936965059477583),(1344,129206173646957),(1346,9298276029017134923869),(1347,10994750418568285085706),(1349,2535581007247682051848164851703840),(1357,309519165923766794971811274812),(1366,10671505553),(1367,36271648864107700828045352),(1374,2031798),(1377,136354476007629),(1382,1121523315976626377),(1396,1058466873409265803),(1397,1058466873409495179),(1405,1058449279075721355),(1406,828762947421692051),(1420,136903762043084),(1422,1040450275608289415),(1429,842273746773524627),(1430,10403070086),(1432,842273747646120104),(1443,819742003734659211),(1444,1044962122311327951),(1449,113809252556934),(1461,121510599155912),(1471,1044962121035997319),(1474,1040449725315375251),(1477,12987070831177367224352),(1487,57128644878783260614418486),(1491,64987511112390551941013536),(1500,103916399558813),(1505,102816485294234),(1514,981904030141407378),(1526,1288079523354763293),(1528,1269911),(1533,972895730300936330),(1536,9298023808193931911324),(1550,1135039063399309484),(1553,1040455773166624934),(1558,128107534688406),(1559,8265136746105329164432),(1561,76171182131347188388020378),(1577,4169401058206027431968),(1578,1753143),(1579,1753270),(1581,9298023790046486437952),(1587,1884342),(1589,12987070831177165439005),(1591,119861130215514),(1596,986391134678106271),(1605,102816753819818),(1611,986391685037809803),(1618,1504261105521393743),(1627,127008760971369),(1640,131957033476281),(1651,981901830581215370),(1654,136354475982937),(1657,34155733486838172413583382),(1662,842274297670262931),(1663,36271648864107700828045351),(1664,8855364996965891448886),(1666,12987016787981637378080),(1668,13577312604388730609711),(1671,12349530247),(1672,309519165923789306371401580573),(1682,129205167022126),(1686,8043492070650799120522),(1695,990912328102273181),(1697,6899906535768945041562),(1711,968375087236694151),(1724,128658296430698),(1728,117659959279639),(1730,1491059),(1734,136354475171936),(1751,11806425149670160719904),(1754,1621361843598065703),(1767,111234162421339913628229664),(1789,103916131229862),(1794,136355548913776),(1795,76169411027718040785748122),(1800,1040455772226789511),(1801,2398346971401226027025),(1804,34155991763780352463994912),(1808,8855419025868774957083),(1809,279803768724178326555694850080),(1814,85770296107069),(1816,981871590655615111),(1828,131956831314032),(1830,69291121041790809157195973726378098714),(1855,136353804320784),(1874,123158188507169),(1878,8523368657783106977930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3fc006899b0f15 0xc0c2af805f0042 0xc01d88430bfe 0x3cc02b83008043) (w 0x157c01082b71132 0xc421803b0c16 0x7d4237800c8043 0x24744e68555010a)) (q (w 0x17fc2af830309c2 0xc69288430042 0xee12180028043 0xa02fc1cd0005) (w 0x3494001406b83aa 0x1be24c800280db 0xa042c1010005 0x3cc001408b81fe))) (q (q (w 0x27e07e8002813b 0xa052c0f90005 0xb0c00140b5858e 0x35e07380028193) (w 0xa06cc0f50005 0xb3c00140e38596 0x39e166800281cb 0xa074c2fd0005)) (q (w 0xb2400140ed85a6 0x3d600781c281e7 0xa07bc7bd0005 0x73c00140f9838a) (w 0x3f6126800281f7 0xa07fc2f90005 0x245c0014101858a 0x42628080028207)))) (q (q (q (w 0xa085c5590005 0x2bac001410f8aba 0x49657d80028247 0xa09ec1dd0005) (w 0x30cc0014141973e 0x51641780028287 0xa0a3c2110005 0x2cac00140cb8196)) (q (w 0x53e4b58002829b 0xa0a8cc8b0005 0x350c00141539662 0x566487800282af) (w 0xa0adc91d0005 0x24ac001415d924e 0x59e49d800282bf 0xa0bac55f0005))) (q (q (w 0x2684001417789da 0x61e11c80028307 0xa0c6c9b30005 0x8ec001418f938e) (w 0x65e4c780028327 0xa0cdc8cb0005 0x824001419d9772 0x69612480028343)) (q (w 0xa0d3c2f70005 0x1b9400141ab919e 0x6c667e8002835f 0xa0dbc6a90005) (w 0x46c00141b9860e 0x6ee13480028237 0xa0dece070005 0x34fc00141bf8502))))) (q (q (q (q (w 0x70e4e180028383 0xa0e2c9cd0005 0xa3c00141cd851a 0x7462688002839f) (w 0xa0e9c3a30005 0x17c400141d5884e 0x77614b800283b7 0xa0efc8410005)) (q (w 0xa8400141e594b2 0x6007800083cf 0xa0f5c98b0005 0x264400141f1922a) (w 0x136026800283ff 0xa100c2a70005 0xa2c0014203868e 0x9601280028413))) (q (q (w 0xa105c2bd0005 0x1a24001420d93aa 0x85e1d780028423 0xa077c0ef0005) (w 0x108c001421993f6 0x4c60988002843b 0xa10fc41d0005 0x1b8c001422192ae)) (q (w 0x8ae16b8002844b 0xa11ac9470005 0x17bc001417b82f6 0x8e61818002846f) (w 0xa11dc6710005 0x18cc001424191d6 0x91652080028487 0xa124c3170005)))) (q (q (q (w 0xc8c001424b8702 0x9465e18002849b 0xa12ac31d0005 0x325c001425b98f2) (w 0x97e19b800284bb 0x7a2132c3550005 0x3c54341e9801e 0x99e1b38002801f)) (q (w 0xa053c0a70005 0x5940014269887e 0x9ae1b9800282cb 0xa136c9290005) (w 0x6a4001427388de 0x7ce0f980028353 0xa13fc3bd0005 0xde400142818ba2))) (q (q (w 0xa2e17d80028513 0xa01ec03d0005 0x95c0014027804e 0xe1f5800284af) (w 0xfb409d89ff0019 0x52c246806e851b 0x8426f878b000a 0x167c28a428f8f22)) (q (w 0x23c41f6828d0b4e 0x2d1c4d2428d8e76 0x174c472429394ee 0xa34149808500de) (w 0x137c09d814b11e2 0x218c14787910042 0x22c076413b8f16 0x1f62146c26d001a)))))) (q (q (q (q (q (w 0x137c40180f70296 0x8220a5c0210276 0x287a147c2af0c72 0x99446081710162) (w 0x8426f80f904e6 0xa4e09d814b051e 0xa36002817f0519 0x22c50f87010019)) (q (w 0x4ec14980ed0402 0xb546888806852f 0x1c72145c0e50516 0x73402b829d0292) (w 0x1d5c145808504da 0x1f3c6bc87b70ee2 0xa5c01281530b62 0x75439f811d0042))) (q (q (w 0x52c149828d051e 0x32012c64b0276 0x23041008149843a 0x8426f802501ee) (w 0x4ec08e8ea50276 0x9641086070043 0x71410584e104d5 0xa4209dc06d03a6)) (q (w 0x5440068017030a 0x54c0718197060a 0x21404581930452 0x1b411781d50276) (w 0x8340d54017823a 0x5dc455413b8386 0x200c303860101ee 0x84303801709be)))) (q (q (q (w 0x1dc010414b804a 0x1dc30081ae80ef 0x52c042808b001a 0x94303801709be) (w 0x339c14340178042 0xa540af82711142 0xd40068d2d0146 0xecc71881970c26)) (q (w 0x7140bd815b03e6 0x1b4401804d01ee 0x86633811d002e 0x1c0406f82550019) (w 0x13407b82410766 0x5c01084df1006 0x181c11c402198ce 0x19400640258bfe))) (q (q (w 0x1c74111842080ef 0x1f9c40387b707be 0x9408e85b11af2 0x52e39f85ff09c2) (w 0x822050c11d0141 0x3e40ec81710552 0x181c0a54151851e 0x5c63380210142)) (q (w 0x9cc13240a18c96 0x15dc233414b81f2 0xc2435b8415119a 0xdbc24280d107e2) (w 0x35e43f388070f6e 0x1cfc2ff85b10f9e 0x940508017023a 0x181c633802109c2))))) (q (q (q (q (w 0x9602d864b0042 0x21e452d812b0ed9 0x254c1f886c10d72 0x1d1439380cd05aa) (w 0x17fc0e9815b03e6 0x1cfc07b804d00da 0x39342b0405b8c0e 0x7cc06682d512a6)) (q (w 0xfdc0a581c502b6 0x227c120810901be 0x3dc00b805b09be 0x181c39f804d0766) (w 0x16e6338021004a 0xb5452d864117d9 0x7cc3a28727019a 0x1b42ff81d302b6))) (q (q (w 0x3bc54d406d81ee 0x3e40068289038a 0x1d1406f870107ee 0x227c120810902e2) (w 0x1b426f87f5028a 0x5c02d876f0fca 0xecc07b828f023a 0x94303873f009a)) (q (w 0x4747528c670042 0x29c3ec401798ce 0x1841364021802e 0x16e0e98067004b) (w 0x18600b80a70f15 0x19c0a8802504b5 0x19e0d88226804b 0x16c26f8a1f0481)))) (q (q (q (w 0x840308025014e 0x29c50f4025802e 0x5c40fa86ac80b7 0x52c154805b02b6) (w 0x9405280d900ce 0x5c0108061051e 0x102c4ae4017826a 0x1ebc02287b48043)) (q (w 0x1ee43e087130f66 0x26c051844a804b 0xc9c1ba8432808b 0x88410e8235001a) (w 0x43c0f2814f02e2 0x3e402683b302ba 0x3ec07580f7025e 0x16c141814880b7))) (q (q (w 0x219407b824d01f6 0x1e3a02dc017157a 0x1e4c3cc878901a2 0x108438540618f2a) (w 0x1c543b787730eda 0x31ba033c7750ef2 0x34c000c8ff0002 0x17fc199833b0e6a)) (q (w 0x361402d829f0c16 0x20408f406d802e 0x1c411680490366 0x134c223832b012e) (w 0xcd422e860f0ba6 0x5f414f89930812 0x12600b805b0a26 0x16ec637814100c1))))))) (q (q (q (q (q (q (w 0x182439a83ff05aa 0x1b401083930092 0x994133806f060a 0x36140b2860b0bfe) (w 0x16c07c817101f6 0x13dc3c74021802e 0x20c036c5bb0093 0x1c639a88fb0c12)) (q (w 0x206041806d00cd 0xcfc02b834100e1 0x3e40b8829f0042 0xec2010c01700b6) (w 0x17844e78b191326 0xa7c2898215095e 0x3fc0ce855704f2 0xc401c80e50bfe))) (q (q (w 0x19430480510046 0x1c600b80ed00de 0x111419584cf1599 0x25e58c8017077e) (w 0x13cc19a85b90655 0x5c4c983b1012e 0x1862dd8060812f 0x28639a847b08fe)) (q (w 0x1cd4050895300c1 0x30040fd8a3d012e 0xc40118071060a 0x1bc03280510072) (w 0x16c30586090bfe 0x39416a80ed02ca 0xc66c280170042 0x6c51e829f0d89)))) (q (q (q (w 0x8407280310312 0x3c2010c01700b6 0x4a441186b70b76 0x22c03389531b02) (w 0xf7c13281b90e6a 0x18242ff80930676 0x144c08080cd0c16 0x16c14f8d8502ca)) (q (w 0x8b446f4031802e 0x111c39a83430102 0x32c045860f0ba6 0x17fc132809b0146) (w 0x4040b2860b0c12 0x5f402d829f016a 0x1466c28031002e 0x1cd42dd804911f5))) (q (q (w 0x14402b83410106 0x3e40b8829f0062 0x8400b805b0c12 0x38c0cd83048063) (w 0x182c2ff803500de 0x6e2024c48d00b6 0x2e14596405181fe 0x23fc11988f880cb)) (q (w 0x163409586410df6 0x22c22e895300ce 0x17fc06480770146 0x3340b2860b0c12) (w 0x1946c280510e4e 0x2cb2028c01700b6 0xf7c0248051030e 0xc40108d85091a))))) (q (q (q (q (w 0x38c01a806e8093 0x13cc0224051860a 0x5c51e86ad148a 0x13241758912808b) (w 0x19c3bd8059004a 0x61c006808501de 0x83c0e581f50106 0x96066805b0bfe)) (q (w 0x254c16a80610e69 0x940c98147008a 0x17fc0cd872700a2 0x59402d860b0c12) (w 0x1240188021002e 0x13dc3bd40259b0a 0x2a2022c08300ce 0x190c41189510cfa))) (q (q (w 0x14409588fa80a3 0xfe439a8045013a 0x162404184ff0bb2 0x1ab4107801b00ae) (w 0xc402480250012 0x18242ff8021019a 0x36140b2805b0c16 0x1cd2010c0d5002e)) (q (w 0x23c20580018002 0x59c30585ff001a 0x16c010825101f6 0x386439940259b0a) (w 0x29dc27f89530e72 0xc60b2873f0322 0x1e3c68085370de9 0x20b447f88f90f2a)))) (q (q (q (w 0x59401887350b76 0x1cd2018c1bb05aa 0x16242ec83f900da 0x15c37f801b0e2a) (w 0x3ec012848d0062 0x18242ff82510352 0x8400b816d0c16 0x77a012cd8500b6)) (q (w 0x176446b4031806a 0x17fc04e80010322 0x182c01080250062 0x66c2801700b6) (w 0xce41af835b06d1 0x12c1d8832b0a22 0x11cc23880570046 0x123400081050802))) (q (q (w 0x28c01880070312 0x155c0b38609004a 0x16c2ff802102de 0x3a9400b8d8502ca) (w 0x181c02d86090c16 0x55c600400180b6 0x8608e81d3039e 0x84255823b0da1)) (q (w 0x7142ff828f147a 0x5c02d80eb02a2 0x8ec4a040218002 0x2fc4124800d0036) (w 0x3ac02d8021006a 0x206a000c0170002 0x315a010c001014e 0x242011c001014e)))))) (q (q (q (q (q (w 0x5c00080230042 0x78c4b8800e8003 0x2144498801e801f 0x21dc377867d09fe) (w 0xe2c4db40178436 0x3e0078118803f 0x197c0bc816301e9 0x9d4016861d0cae)) (q (w 0x8610d887d11ce 0x2fb2011c36b1501 0x48a012c67d1046 0x10400683f108fe) (w 0x8fc20383cb163a 0x33c1a4832e805b 0xdac140872708c6 0x145c6298a090026))) (q (q (w 0xfec016844d102e 0x17fc27283cb047e 0xd9406d40138e6a 0x9b40c580c3163a) (w 0x4c3fd402d81fa 0x16a42d98e051442 0x3ab2009cd850bfe 0x6ac074844d024a)) (q (w 0x4fc14e875d03d2 0x16a426e87ef002e 0x17fc2f1811d0796 0x17fc6c680010e66) (w 0x17fc70280131b0a 0x3072009c5ff0c42 0x1ac00f80e503f6 0x36a00fc123010a)))) (q (q (q (w 0xdda018c18b0476 0x4018800d0116 0x4c309801f1036 0x2e9a00fcd85023a) (w 0x177405681ab14ba 0xd5c242804119e6 0xf2c08e87c10f66 0x19a44a98114808b)) (q (w 0x60413f820503d6 0x6ac104800d02e6 0x11410d8017053a 0x184c01880010796) (w 0x28c0a14045823a 0x1124223805f09e6 0x2c433185dd02e2 0x9b405d814d0356))) (q (q (w 0x19e2018c031001a 0x17b2024c2d5024a 0x233437d84670046 0x25b433e867f0ae2) (w 0x1f1440280491b5e 0x1143e987af13ba 0x184c018806b0002 0x6041044023823a)) (q (w 0x942914045855e 0x8c3fe87e50f6a 0x7ac393801f0002 0x184c018806b008a) (w 0x8e6c28013023a 0x8c3dd8e210221 0xc403581eb12a6 0x184c022801f0a3a))))) (q (q (q (q (w 0x206c6c2811d0026 0x340c585a08027 0x8e32e8d84803f 0x53c0c0805f02e1) (w 0x9614a829b01da 0x6ac0b9829d12b5 0x239a024c0bb029a 0x1cfc0d58173053a)) (q (w 0x7a025c0bb029a 0x3a00fc609005a 0x252417282e9032a 0x1ba4458894b085e) (w 0x82007c21b095a 0x9d44ad808d0022 0x7ac71640118436 0xa640b98181125a))) (q (q (w 0x3c0568011053a 0x9ec10d85a91032 0x1ac01484e50a3a 0x8c025801f1c0a) (w 0x4c30486030002 0x4c30486211b0a 0x11cc519400f8e52 0x50c1d08b19071a)) (q (w 0x9a4139883d00be 0x17fc013800d0406 0x400781a509c2 0x287c00788031b0a) (w 0xc756400f801e 0x34143d9844d0262 0x1ee435086c1194a 0x334427d4003823a)))) (q (q (q (w 0x62c1a08b1d1abe 0x3340ee81a7001a 0xe00188790256 0x7dc001804509b9) (w 0x1ebc3da885909ae 0xd4c5574003823a 0x159c20b8539033e 0x5c26584c912fe)) (q (w 0x12b41e586c10dd2 0x86c2d4880d0ff6 0x200c008c73309ca 0x46c280030bfe) (w 0x752001c73f001e 0x1ecc0ff81c11306 0xfc41ab847f18b6 0xbc2268b1d0082))) (q (q (w 0x1ee43da88590a6e 0x10c4272811d0f82 0x22ec2cd826e8027 0x19ac33480ad09fe) (w 0x8240b982051296 0x86c1e58017053a 0x24b407088e6802f 0x2cc03e401f8436)) (q (w 0x8242c886cf053a 0x5cc67f8db50332 0x34241e483c5003e 0x1ff425686e912fe) (w 0x86c00b82f10fea 0x11427285bf0026 0x122c2f340139036 0x7c1e88cff0b22)))))))) (q (q (q (q (q (q (q (w 0x1c0c40e897f1b9e 0x5e25686c10dd2 0x46c280130e65 0x5a009c003001e) (w 0x16c440387f30a6e 0x4c0fb821b1af2 0x46c2811d0b7e 0x1372001c003001e)) (q (w 0xc401811d0022 0x1cfc00780011b0a 0x21e404484c48007 0x164405985e88023) (w 0x36d40cc8cff0d9e 0x7c68483c9078a 0xa009c53712f6 0x4c40c40178c12))) (q (q (w 0x1ba4381880d0c06 0x1ccc10d80110b52 0x46c284e50046 0x200c00b8003001e) (w 0x181c394873f002e 0xdc1ce400390ca 0xcec02180310582 0x181c00185ff0002)) (q (w 0x9c006400f9b0a 0x3c27081a50027 0x17fc30385b30e6a 0x3614001817f0002) (w 0x84c1f7800c801f 0x113466884ff0356 0xac5a487b50f76 0x135c3db810d0c0e)))) (q (q (q (w 0x16c40bf811d0002 0x71c056894a802f 0x8f4611804902e6 0x32dc68440218002) (w 0x1f6c00f853702e6 0x4437480210fc6 0x16cc2df80010436 0x17fc25580170b62)) (q (w 0x7f40d58b52803f 0xac5a4802119a2 0x474000801f0fba 0x12ac00b85b302fe) (w 0x181c6c28003001e 0x14c525400f85fe 0xcf400686c10976 0xae40248011089a))) (q (q (w 0x13743fd821b0056 0x16a470283d90c42 0x3c001811d0002 0x9b40df40119b0a) (w 0x442558258802f 0x3c401800f0006 0x1fbc5c588188023 0x53c159401f8ff6)) (q (w 0x3444a81ab170a 0x18bc525805304da 0x1ec226801f0d82 0x188426e833b0056) (w 0x180408e80010b52 0x15ac4f040218c1a 0xcfc5bf8243067a 0xfdc53040218042))))) (q (q (q (q (w 0xe441b5832908ce 0x233452583e911c2 0x2a1436086b70c5e 0x47426e8601003e) (w 0x113425586db0676 0x16a43f786210056 0x12ac310823d0c1a 0x3c6c280010042)) (q (w 0x3c40180030022 0xd3a001c1ed0e52 0x2bf4336400f8682 0x7e14e807e8023) (w 0x8612d850501cd 0x8e060861b0989 0x13c01b815702c1 0x1cd40228263001a))) (q (q (w 0x239c32e40278b66 0x53414a8173053a 0x9c07e873f016e 0x6c11d84fa804f) (w 0xc00080270316 0xbb453e40279b0a 0x30402e86a10d82 0x1edc3f983cb034a)) (q (w 0x9c3e78a1f1c92 0x361400180010b62 0x1f5c06387c2804f 0x19b414e800f09ae) (w 0xc30b800d0002 0xb9c09940298b66 0x287c72487b70fe6 0x254c2d880290f9e)))) (q (q (q (w 0x29404f80d701b2 0x42ff8d85004e 0x9404c40278006 0x18c006826d034a) (w 0x206c0bf80010182 0x40c6c280270006 0xc0138d8502fe 0xa65248027822e)) (q (w 0xf2c057402d8cba 0x288435086c10ff6 0x188406080230b52 0x9c00180010047) (w 0xbe39f8029005a 0x1cfc136821b0041 0x92002c001000a 0x3042558a5d01fa))) (q (q (w 0x188404a85950056 0xb401780051006 0x1601480270006 0x1cfc39880690045) (w 0x9c0018001000a 0x3c40140058052 0x188405e809f01b2 0xa405280d9001a)) (q (w 0x45c0138003000a 0x2924010c607000b 0x2ba44aa895e8047 0x3401d825d0716) (w 0x30409b80ab004a 0x6940ba800c804f 0x200a013c001004e 0xfec561832b0a9a)))))) (q (q (q (q (q (w 0x9c00c85a307f2 0xc30380c10c02 0x181c3108023000a 0xf0c1874019800a) (w 0x13cc16a8299053a 0xd3c556898d03e2 0x197401280fd04da 0x181c42186010182)) (q (w 0x1430386210006 0x1882012c0190046 0x2405e801b069e 0xc3038019004a) (w 0x2639c8023000a 0x76a00cc6010009 0x13c01c825d185e 0x79c060800d026e))) (q (q (w 0x68c186401b9036 0x118c15989bb185a 0x343c3038ac3108e 0x6fc12f83fb0076) (w 0x2f402a895d071e 0x79c00c801b000e 0x8c00280030002 0x11c52540078012)) (q (w 0x2ab41968d8d1442 0x6632e80c1069e 0x7240b8876b01e5 0x6940d589bb0a1e) (w 0x8400c800b01fa 0x12ac00180010182 0x140118009000e 0x1c0108620800f)))) (q (q (q (w 0x17c09d8620800f 0x18c006826d01da 0x2600280030c0e 0x40048063002d) (w 0x1a400380230006 0x3a003c003000e 0x188405f80d9013e 0x14303800d1006)) (q (w 0xc00380d9014a 0x206c0438a65022e 0x9f411280c48007 0x17fc410800588ee) (w 0x160c41040078006 0x224400185ff000e 0x160c00240078bfe 0x2610d8948800b))) (q (q (w 0x92c006801d05c5 0xc3008477046e 0x6d406681c48017 0xc394887d04ea) (w 0x95a007c0010436 0xa74394822b02aa 0xc000821b001e 0x3e75287310e7e)) (q (w 0x4ac05680cd0421 0x3a00bc003025a 0x1c300800b0c06 0x360400440078bfe) (w 0xfcc03c40098e7e 0x6d40f0826112a2 0x4b421788b10c86 0x410d84e50006))))) (q (q (q (q (w 0x439880090e7e 0xc0028d810e52 0x22442df86071d4a 0x2242004c003000a) (w 0xc00280090c12 0x28d44a7400598ce 0x95c13f818104ee 0x5640c68a4d02ba)) (q (w 0xc07b84771272 0x81c0da81f28013 0x5b40b58173060a 0xc09e815d04ae) (w 0x9cc3ec400f8002 0x5cc08782170186 0x56c0c181b5040e 0x3c14e830f05aa))) (q (q (w 0x190c41186670cfa 0x240008003002e 0x1475287310e52 0x7c0074019800e) (w 0x190c41186670cfa 0x1cc43948001002e 0x6430680070012 0xd84090401b800a)) (q (w 0x1400480190036 0x8c43964005800e 0x3a9412780010e7e 0x315c00a87290e62) (w 0xa740b9815c800f 0x410d8877040a 0x180439f40198006 0x199c33e87310032)))) (q (q (q (w 0x1c00b86431046 0x71200dc7291d4a 0x5cc10381b5006a 0xb54187829d02ba) (w 0x6dc2e0800d0236 0x190c33388230cfa 0x3a940018001002e 0x137c44e800e803b)) (q (w 0x6439f8607003a 0x6c07b80050e62 0x19f432186670006 0x1c75280171046) (w 0x1cc400c873e801f 0x190c33388230cfa 0x181c0038ea5002e 0x70401f81be803b))) (q (q (w 0x1f5423f81f3013a 0x31ac5c584c70e4e 0x3c00e8ced0c8a 0x1400b88230d6e) (w 0x1d1475280f70002 0x1ca400180070036 0x3e32e8006800b 0x208c333867d0031)) (q (w 0x1ca400bc0170c86 0x3c1b0860d0e7e 0x12007c005000e 0x183444440198c12) (w 0x1400c8033002e 0x1ca43988007001e 0x17fc2c18012800b 0xc30384770a0e))))))) (q (q (q (q (q (w 0x160c11b800c800f 0x185c108400f8a0e 0x319a009c003013e 0x5c2003c005000e) (w 0x17c006832b1c22 0x5140c7851f06fe 0x11dc01e81690286 0x17fc04f878b0006)) (q (w 0x22da00bc005000e 0x19840b883250a26 0xf9423b814500be 0x5c3c58477007a) (w 0x1e00180070bfe 0x184c4108003001d 0x1cfa007c007000a 0x33b439c811701ba))) (q (q (w 0x1c151800f002f 0x388a003c0010e62 0x11fc5b584d3120a 0x41c1ae89ed0656) (w 0x27c1f684e30226 0x3e1b080030002 0x1d1439e8a8b0e6d 0x1cfc1b08001001e)) (q (w 0x1cc400387390bfe 0x315c6338733000a 0x1cdc25e81f8801f 0x11fc1db836b03b6) (w 0x19f449883cb1c46 0x1ce4399836110ee 0x1c0008731000a 0x5c39f800f0546)))) (q (q (q (w 0x1cc4000800f0546 0x315400a8abd0c0e 0x7bc12340078e5a 0x96c10c810b001f) (w 0x14000809f0026 0x56001800701ee 0x1c2ff800b1085 0x3643f080b88017)) (q (w 0x3040df810f052a 0x3dc0028001048a 0x191200bc003000e 0x666768889117a) (w 0x57412b8181032d 0x90426f8019053a 0x400585ff002e 0xc003804d0e62))) (q (q (w 0x1d452d400b802a 0x19fc71187550fca 0x35c14e831312a6 0x84414a821b019a) (w 0x406080178e7e 0xc3a2804d01ee 0x3dc00b80008033 0x2c0018745009a)) (q (w 0x143988007002a 0x15b45ea85e0802f 0x5740b884f1080a 0x184c1208a47008a) (w 0x7440e284df03de 0x2dc10b8617014a 0x641208017017a 0x3dc39880050016))))) (q (q (q (q (w 0x45c00a8003000e 0x27ac4f787e48017 0x27e4175844d0cfe 0x87c4a9872717f6) (w 0x8440d080cd01ae 0x4060890d021e 0xc3a280f7024e 0x2430387d90026)) (q (w 0x5600180f703a2 0x56444e85d717f5 0x36400687e1043e 0x3040df810f052a) (w 0xc07b8001048a 0x96c0078218801b 0x54000800301ee 0x1cc4003800b0c02))) (q (q (w 0x27ac3224017800a 0x16b436a880c8033 0x9dc0af83f70faa 0x7140f281bd036a) (w 0x90426c804d01ee 0xa7405280108037 0x254c39380190036 0xc12084df0e8a)) (q (w 0x1c1a008c00d0e6a 0x7940da82d51c26 0x4406b81f303ae 0x3400b860719da) (w 0x43988005002a 0xc003800b0c02 0x46301800b822e 0x74400486170509)))) (q (q (q (w 0x56001800101ee 0xc143f681731bf5 0x7bc16a807303fa 0x96c10c804f036a) (w 0x400180f70026 0x13c7098e7e8027 0x7940df81b505aa 0x400180f7038a)) (q (w 0x185c3f0810e802f 0x182400b80a501b2 0x5400680130482 0x1cc400280030022) (w 0x2a006c00b000e 0x94c0a4400b8c1a 0x3dc00081d10012 0x3c0f240098006))) (q (q (w 0x60018001038a 0x406b86930205 0x3409c80110012 0x1439880070016) (w 0x1cb450b8c548003 0x41d9804d000a 0xecc0268c670006 0xd680030002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h59 h61 h71 h76 h95 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s2541667 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4154,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u71 Z384 71),(R u59 Z1351 59),Z2330,Z3617⟩,⟨Z664,Z1540,Z2652,Z3878⟩,⟨Z952,Z1887,Z2958,Z4030⟩⟩,⟨⟨(R u65 Z130 65),Z1200,(R u98 Z2148 98),Z3328⟩,⟨(R u65 Z449 65),Z1399,Z2363,Z3688⟩,⟨Z720,(R Z1653 u95 95),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),Z2997,Z4055⟩⟩,⟨⟨Z262,(R Z1259 u17 17),Z2205,Z3462⟩,⟨Z557,Z1478,Z2435,Z3764⟩,⟨Z785,Z1792,Z2767,(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z1044 u17 17),Z2011,(R u59 Z3073 59),Z4078⟩⟩,⟨⟨(R u71 Z340 71),(R u18 Z1299 18),Z2257,Z3525⟩,⟨Z634,Z1509,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3827⟩,⟨(R Z829 u76 76),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),Z3963⟩,⟨(R u18 Z1081 18),Z2043,(R Z3121 u123 123),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2106,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z406,Z1369,Z2339,Z3632⟩,⟨Z670,Z1620,(R Z2671 u50 50),Z3896⟩,⟨Z962,Z1894,(R Z2962 u123 123),Z4038⟩⟩,⟨⟨Z194,Z1212,(R u98 Z2157 98),Z3341⟩,⟨(R (R Z509 u66 66) u76 76),Z1424,Z2368,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),Z2745,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R u63 (R u59 Z3019 59) 63),Z4061⟩⟩,⟨⟨Z288,Z1268,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨(R Z561 u76 76),(R Z1494 u95 95),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z792,Z1799,Z2782,Z3944⟩,⟨Z1053,Z2017,(R u59 Z3080 59),Z4108⟩⟩,⟨⟨(R u71 Z344 71),(R u82 Z1316 82),(R (R Z2299 u47 47) u61 61),Z3542⟩,⟨Z648,Z1515,(R u59 Z2602 59),Z3832⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,Z2897,Z3969⟩,⟨(R u18 Z1094 18),Z2047,(R (R Z3199 u61 61) u64 64),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1184,(R Z2115 u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),Z2345,Z3641⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),Z2681,Z3902⟩,⟨Z970,(R Z1903 u97 97),Z2971,Z4044⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1216,Z2170,Z3380⟩,⟨Z529,Z1442,Z2374,Z3741⟩,⟨Z751,Z1777,(R (R Z2750 u119 119) u125 125),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u82 Z1012 82),Z1955,(R u63 (R u59 Z3029 59) 63),Z4068⟩⟩,⟨⟨(R u71 Z329 71),Z1277,Z2228,Z3495⟩,⟨Z620,(R Z1498 u125 125),(R u128 Z2477 128),Z3801⟩,⟨Z806,(R u34 Z1811 34),Z2789,Z3950⟩,⟨Z1064,Z2025,(R u128 Z3108 128),Z4112⟩⟩,⟨⟨(R u71 Z348 71),(R u82 Z1325 82),Z2309,Z3591⟩,⟨Z653,Z1528,Z2624,Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,(R u59 Z2915 59),Z3975⟩,⟨(R u82 Z1108 82),Z2061,(R u128 Z3215 128),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1190,(R u34 Z2131 34),Z3319⟩,⟨(R u65 Z441 65),(R (R Z1392 u95 95) u123 123),Z2358,Z3680⟩,⟨Z709,(R u128 Z1648 128),(R Z2697 u114 114),Z3908⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2989 u50 50),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1232,(R u59 Z2186 59),Z3451⟩,⟨Z551,(R (R Z1469 u31 31) u61 61),Z2378,Z3759⟩,⟨Z777,Z1782,Z2756,(R (R Z3931 u12 12) u76 76)⟩,⟨Z1032,(R (R (R Z1983 u7 7) u47 47) u55 55),(R u63 (R u59 Z3036 59) 63),Z4074⟩⟩,⟨⟨(R u71 Z333 71),Z1288,Z2250,Z3517⟩,⟨Z630,Z1502,Z2488,Z3809⟩,⟨Z817,(R u98 Z1826 98),(R Z2804 u114 114),Z3956⟩,⟨(R Z1072 u81 81),Z2039,(R u128 Z3114 128),Z4118⟩⟩,⟨⟨Z353,Z1337,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z658,Z1534,(R Z2644 u123 123),Z3873⟩,⟨(R Z941 u17 17),Z1880,(R u59 Z2928 59),Z3980⟩,⟨(R u82 Z1119 82),(R Z2088 u33 33),(R u128 Z3219 128),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4155,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2100,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u71 Z387 71),(R u59 Z1356 59),Z2331,Z3618⟩,⟨Z665,Z1548,Z2653,Z3879⟩,⟨Z953,Z1888,(R (R Z2959 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1202,(R u98 Z2151 98),Z3335⟩,⟨(R u65 Z450 65),Z1401,Z2364,Z3697⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z2998,Z4056⟩⟩,⟨⟨(R Z272 u2 2),Z1262,Z2211,Z3464⟩,⟨Z558,Z1479,Z2446,Z3765⟩,⟨Z786,(R Z1794 u97 97),Z2768,(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1048 u17 17),Z2013,(R u59 Z3074 59),Z4103⟩⟩,⟨⟨(R u71 Z341 71),(R u18 Z1303 18),(R Z2275 u76 76),Z3536⟩,⟨Z645,Z1510,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3829⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),Z3964⟩,⟨(R u18 Z1083 18),Z2044,Z3177,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1167 71),Z2109,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u1 Z415 1),Z1370,Z2341,Z3633⟩,⟨Z671,Z1623,Z2678,Z3897⟩,⟨Z963,Z1898,(R (R Z2964 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u1 Z199 1),Z1213,(R u98 Z2158 98),Z3351⟩,⟨(R (R Z511 u66 66) u76 76),Z1425,Z2369,Z3735⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R u63 (R u59 Z3023 59) 63),Z4063⟩⟩,⟨⟨(R Z294 u66 66),Z1271,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R Z563 u76 76),(R (R Z1495 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨Z793,(R u34 Z1801 34),Z2783,Z3945⟩,⟨Z1057,Z2019,(R u59 Z3081 59),Z4109⟩⟩,⟨⟨(R u71 Z345 71),(R u82 Z1319 82),(R (R Z2300 u47 47) u61 61),Z3543⟩,⟨Z650,Z1516,(R u59 Z2603 59),Z3848⟩,⟨(R u82 Z906 82),Z1852,(R u128 Z2902 128),Z3970⟩,⟨(R u18 Z1095 18),Z2052,(R (R Z3200 u61 61) u64 64),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1186,(R u34 Z2119 34),(R u128 Z3316 128)⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2354,Z3651⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),Z2682,Z3903⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),Z2972,Z4045⟩⟩,⟨⟨(R u65 Z226 65),Z1218,(R u59 Z2173 59),Z3395⟩,⟨Z530,(R Z1446 u76 76),Z2375,Z3745⟩,⟨(R u71 Z752 71),Z1778,(R (R Z2752 u119 119) u125 125),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1021,Z1958,(R u63 (R u59 Z3030 59) 63),Z4069⟩⟩,⟨⟨(R u71 Z330 71),Z1280,Z2229,Z3496⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R u128 Z2478 128),Z3803⟩,⟨Z807,(R u34 Z1813 34),Z2795,Z3951⟩,⟨Z1065,Z2026,(R u128 Z3109 128),Z4113⟩⟩,⟨⟨(R u71 Z349 71),(R u82 Z1329 82),Z2320,Z3594⟩,⟨Z654,Z1529,Z2636,Z3857⟩,⟨Z917,(R Z1874 u33 33),(R u59 Z2916 59),Z3976⟩,⟨(R u82 Z1109 82),Z2062,(R u128 Z3216 128),Z4135⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1191,(R u34 Z2132 34),Z3324⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2359,Z3682⟩,⟨Z713,(R u128 Z1650 128),(R Z2699 u114 114),Z3909⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),Z2992,Z4050⟩⟩,⟨⟨(R u65 Z237 65),Z1233,(R u59 Z2190 59),Z3452⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),Z2379,Z3761⟩,⟨Z779,Z1789,Z2757,(R (R Z3934 u12 12) u76 76)⟩,⟨Z1038,(R (R (R Z1984 u7 7) u47 47) u55 55),(R u63 (R u59 Z3037 59) 63),Z4075⟩⟩,⟨⟨(R u71 Z334 71),(R u18 Z1290 18),Z2252,Z3519⟩,⟨Z631,Z1503,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813⟩,⟨Z818,(R u98 Z1827 98),(R Z2805 u114 114),Z3957⟩,⟨(R Z1074 u81 81),Z2040,(R u128 Z3115 128),Z4119⟩⟩,⟨⟨(R Z377 u7 7),Z1341,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z659,Z1535,(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z948,Z1881,Z2946,Z4019⟩,⟨(R u82 Z1120 82),Z2091,Z3222,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2102,(R u128 (R u127 Z3294 127) 128)⟩,⟨(R u71 Z388 71),(R u59 Z1357 59),Z2332,Z3619⟩,⟨Z666,Z1552,Z2664,Z3881⟩,⟨Z960,Z1892,(R (R Z2960 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1210,(R u98 Z2152 98),Z3337⟩,⟨(R u65 Z452 65),Z1412,Z2365,Z3703⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R Z3016 u114 114),Z4059⟩⟩,⟨⟨Z275,Z1264,(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨(R Z559 u76 76),Z1481,(R (R Z2456 u47 47) u64 64),Z3767⟩,⟨Z787,(R Z1795 u97 97),(R Z2776 u50 50),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1051,Z2014,(R u59 Z3075 59),Z4104⟩⟩,⟨⟨(R u71 Z342 71),(R u18 Z1306 18),Z2276,Z3538⟩,⟨Z646,Z1513,Z2594,Z3830⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨(R u18 Z1087 18),Z2045,Z3197,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4160,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z417 1),Z1375,Z2342,Z3635⟩,⟨Z680,(R (R Z1628 u31 31) u64 64),Z2679,Z3900⟩,⟨(R Z964 u81 81),(R Z1900 u97 97),Z2965,Z4040⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R u98 Z2160 98),Z3352⟩,⟨Z512,Z1427,Z2370,Z3738⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1746,(R (R Z2748 u119 119) u125 125),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R u63 (R u59 Z3024 59) 63),Z4064⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2223,Z3491⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2461 u64 64),Z3799⟩,⟨Z797,(R u34 Z1802 34),Z2787,Z3946⟩,⟨Z1058,Z2020,Z3085,Z4110⟩⟩,⟨⟨(R u71 Z346 71),(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z651,Z1525,(R u59 Z2614 59),Z3849⟩,⟨(R u82 Z907 82),Z1860,(R Z2908 u119 119),Z3971⟩,⟨(R u82 Z1103 82),Z2055,(R (R Z3201 u61 61) u64 64),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4164,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1187,(R u34 Z2125 34),Z3317⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2356,Z3661⟩,⟨Z704,(R u128 Z1645 128),Z2693,Z3906⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2977,Z4046⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1222,(R u59 Z2178 59),Z3397⟩,⟨Z531,Z1447,Z2376,Z3756⟩,⟨(R u71 Z755 71),Z1780,Z2753,(R (R Z3929 u12 12) u76 76)⟩,⟨Z1023,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3031 59) 63),Z4070⟩⟩,⟨⟨(R u71 Z331 71),(R Z1282 u81 81),Z2240,Z3500⟩,⟨Z622,Z1500,(R u128 Z2480 128),Z3806⟩,⟨Z811,(R u34 Z1814 34),(R Z2800 u114 114),Z3952⟩,⟨Z1069,Z2028,(R u128 Z3110 128),Z4114⟩⟩,⟨⟨(R u71 Z350 71),(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z656,Z1532,(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z924,(R Z1875 u33 33),Z2922,Z3977⟩,⟨(R u82 Z1113 82),Z2063,(R u128 Z3217 128),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1192,(R u34 Z2137 34),Z3325⟩,⟨(R u65 Z446 65),Z1394,Z2361,Z3684⟩,⟨Z718,(R u128 Z1651 128),Z2700,Z3912⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2994,Z4053⟩⟩,⟨⟨(R u65 Z238 65),Z1234,Z2198,Z3456⟩,⟨Z555,(R (R Z1471 u31 31) u61 61),Z2380,Z3762⟩,⟨Z780,Z1790,Z2761,(R (R Z3935 u12 12) u76 76)⟩,⟨Z1039,(R u71 Z1997 71),(R u59 Z3042 59),Z4076⟩⟩,⟨⟨(R u71 Z335 71),(R u18 Z1293 18),Z2254,Z3521⟩,⟨Z632,Z1504,Z2525,Z3816⟩,⟨(R Z826 u76 76),(R u98 Z1828 98),Z2859,Z3959⟩,⟨(R Z1075 u81 81),Z2041,(R u128 Z3116 128),Z4120⟩⟩,⟨⟨(R Z378 u7 7),(R u59 Z1345 59),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z660,Z1536,(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z950,Z1882,Z2947,Z4022⟩,⟨(R u82 Z1121 82),Z2093,(R Z3228 u125 125),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2103,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z405,(R u59 Z1361 59),Z2333,Z3620⟩,⟨Z669,Z1606,Z2665,(R (R Z3895 u12 12) u76 76)⟩,⟨Z961,Z1893,(R (R Z2961 u123 123) u125 125),Z4035⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1211,(R u98 Z2154 98),Z3339⟩,⟨Z455,Z1421,Z2367,Z3726⟩,⟨Z724,(R u98 Z1736 98),Z2736,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R Z3017 u114 114),Z4060⟩⟩,⟨⟨Z282,Z1265,(R (R Z2219 u111 111) u123 123),Z3467⟩,⟨(R Z560 u76 76),Z1490,(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨Z791,(R Z1796 u97 97),(R Z2778 u50 50),Z3940⟩,⟨Z1052,Z2016,(R u59 Z3079 59),Z4105⟩⟩,⟨⟨(R u71 Z343 71),(R u18 Z1308 18),(R (R Z2297 u47 47) u61 61),Z3540⟩,⟨Z647,Z1514,(R u59 Z2596 59),Z3831⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64),Z3966⟩,⟨(R u18 Z1089 18),Z2046,(R (R Z3198 u61 61) u64 64),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R Z2114 u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u1 Z420 1),Z1381,Z2343,Z3639⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2680,Z3901⟩,⟨(R Z966 u81 81),(R Z1901 u97 97),Z2966,Z4041⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R u98 Z2161 98),Z3372⟩,⟨Z525,Z1429,Z2371,Z3739⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R Z1770 u33 33),(R Z2749 u119 119),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R u63 (R u59 Z3025 59) 63),Z4067⟩⟩,⟨⟨(R u71 Z328 71),Z1274,Z2224,Z3493⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),(R u128 Z2473 128),Z3800⟩,⟨Z805,(R u34 Z1810 34),Z2788,Z3949⟩,⟨Z1063,Z2021,Z3091,Z4111⟩⟩,⟨⟨(R u71 Z347 71),(R u82 Z1323 82),Z2307,Z3589⟩,⟨Z652,Z1527,Z2623,Z3852⟩,⟨(R u82 Z910 82),Z1866,Z2912,Z3972⟩,⟨(R u82 Z1107 82),Z2058,(R u128 Z3214 128),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4165,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1189,(R u34 Z2128 34),Z3318⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),Z2357,Z3665⟩,⟨Z707,(R u128 Z1647 128),(R Z2696 u114 114),Z3907⟩,⟨(R u18 Z973 18),(R u34 Z1917 34),Z2978,Z4048⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1225,(R u59 Z2180 59),Z3399⟩,⟨Z550,Z1455,Z2377,Z3758⟩,⟨(R (R Z773 u95 95) u111 111),Z1781,Z2755,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1025,(R (R (R Z1982 u7 7) u47 47) u55 55),(R u63 (R u59 Z3035 59) 63),Z4073⟩⟩,⟨⟨(R u71 Z332 71),(R Z1286 u81 81),(R Z2247 u12 12),Z3505⟩,⟨Z628,Z1501,(R Z2483 u111 111),Z3808⟩,⟨Z812,(R u34 Z1815 34),(R Z2801 u114 114),Z3955⟩,⟨(R Z1070 u81 81),Z2031,Z3113,Z4115⟩⟩,⟨⟨(R u71 Z351 71),(R u82 Z1332 82),(R Z2324 u111 111),Z3596⟩,⟨Z657,Z1533,(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z936,(R Z1877 u33 33),(R u59 Z2926 59),Z3979⟩,⟨(R u82 Z1115 82),Z2064,(R u128 Z3218 128),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1197,(R u98 Z2145 98),Z3327⟩,⟨(R u65 Z447 65),Z1395,Z2362,Z3686⟩,⟨Z719,(R u128 Z1652 128),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z2995,Z4054⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2200,Z3460⟩,⟨Z556,(R (R Z1473 u31 31) u61 61),Z2381,Z3763⟩,⟨Z781,Z1791,Z2762,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1043,(R (R Z2005 u111 111) u119 119),Z3071,Z4077⟩⟩,⟨⟨(R u71 Z336 71),(R u18 Z1297 18),Z2255,Z3524⟩,⟨Z633,Z1507,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨(R Z828 u76 76),(R u98 Z1829 98),Z2878,Z3960⟩,⟨(R u18 Z1077 18),Z2042,Z3117,Z4121⟩⟩,⟨⟨(R u71 Z383 71),(R u59 Z1350 59),Z2329,Z3615⟩,⟨Z663,Z1538,Z2647,Z3877⟩,⟨Z951,Z1886,Z2948,Z4024⟩,⟨Z1129,Z2094,(R u128 (R u127 Z3291 127) 128),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
