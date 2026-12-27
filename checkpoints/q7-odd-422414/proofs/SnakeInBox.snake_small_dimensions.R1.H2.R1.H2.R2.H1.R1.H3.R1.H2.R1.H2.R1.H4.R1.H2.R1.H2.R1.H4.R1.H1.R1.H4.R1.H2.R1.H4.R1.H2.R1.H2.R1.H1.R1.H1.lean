import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2333052 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094107697) (lf 8265136760400524181660) (lf 3506497)) (node (lf 14161207443) (lf 129207314800843) (lf 136904835915977) (lf 3244397)) (node (lf 15503515783) (lf 123709085524113) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 1080961228892078224) (lf 66526963769431) (lf 1139544861982818492) (lf 1080961228892078224))) (node (node (lf 13355835527) (lf 56630151028807) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 6107144219) (lf 15906480331) (lf 129758144512202) (lf 3342709)) (node (lf 15637881001) (lf 120410953392339) (lf 68727329415221) (lf 126458467762266)) (node (lf 12685058227) (lf 1794139) (lf 3227907) (lf 12685058227))) (node (node (lf 13624369291) (lf 127008023044231) (lf 194621209395299) (lf 3391835)) (node (lf 8117414157133615939732) (lf 114912858267791) (lf 132507057873069) (lf 3506559)) (node (lf 7315365933) (lf 7852433491) (lf 1135041812513849524) (lf 131957099724906)) (node (lf 466997) (lf 120410617757850) (lf 3408159) (lf 466997))) (node (node (lf 13892722831) (lf 15638143177) (lf 127558852591782) (lf 3309923)) (node (lf 794657) (lf 62128917192721) (lf 13577380161132188991536) (lf 1835104)) (node (lf 11476983951) (lf 48934106587159) (lf 136905573990584) (lf 11476983951)) (node (lf 1548349) (lf 123709890977997) (lf 3211569) (lf 1548349)))) (node (node (node (lf 1204363) (lf 1441222253529727024) (lf 6510338135) (lf 3195205)) (node (lf 1237015) (lf 981897982156300426) (lf 1080992019110232232) (lf 3375473)) (node (lf 3825541159) (lf 8265082710607389065360) (lf 134706483716307) (lf 131955220676686)) (node (lf 417811) (lf 12691900403601495457864) (lf 8658067569) (lf 417811))) (node (node (lf 109962438189190) (lf 47834057990151) (lf 123709890961617) (lf 3244369)) (node (lf 6107127819) (lf 15906480269) (lf 129207784521898) (lf 3449251)) (node (lf 7181000715) (lf 133604958691475) (lf 13724936101522781667380) (lf 138553095848026)) (node (lf 16443187381) (lf 12765570287955625001034) (lf 3326211) (lf 16443187381))) (node (node (lf 112710479126669) (lf 1646665) (lf 16242262243) (lf 3539291)) (node (lf 2214780943) (lf 113813011087502) (lf 139104396091597) (lf 113259361976336)) (node (lf 12685025453) (lf 7852433429) (lf 66528306077753) (lf 136355548954736)) (node (lf 8120639541) (lf 68725987057755) (lf 3522847) (lf 8120639541))) (node (node (lf 82209907429036952849072140) (lf 58829174317131) (lf 62129454243913) (lf 3457383)) (node (lf 10805805200) (lf 132505178595533) (lf 132507057856689) (lf 1982578)) (node (lf 1450033) (lf 12617996332616565440534) (lf 68727329366109) (lf 1450033)) (node (lf 1024061) (lf 121510733455517) (lf 3473719) (lf 1024061)))) (node (node (node (lf 2617368583) (lf 630857) (lf 6376087631) (lf 3162439)) (node (lf 5838659591) (lf 5436448843) (lf 58830516477995) (lf 3391859)) (node (lf 7046897705) (lf 63228026200147) (lf 134156727894194) (lf 119861129461846)) (node (lf 12081062034) (lf 136904298930391) (lf 8658034785) (lf 12081062034))) (node (node (lf 5033287691) (lf 12027736550504451858438) (lf 1013430876934635680) (lf 3359063)) (node (lf 120407060603027) (lf 43435743043599) (lf 68727060930637) (lf 3391869)) (node (lf 128654404575370) (lf 133605361344659) (lf 136905641320629) (lf 133055940280416)) (node (lf 3825623079) (lf 121510733439179) (lf 3514795) (lf 3825623079))) (node (node (lf 1140973579) (lf 7047094345) (lf 1612345848116297766) (lf 3375457)) (node (lf 1288081172622131214) (lf 53331750412361) (lf 1080994218401956012) (lf 128652524994576)) (node (lf 15906218125) (lf 14832836821) (lf 13872528070710125199416) (lf 138555109113976)) (node (lf 4094058523) (lf 68725718605853) (lf 3260709) (lf 4094058523))) (node (node (lf 7674638247921714299016) (lf 58829979607051) (lf 66528037642313) (lf 3309929)) (node (lf 1482921) (lf 114912858284177) (lf 132506990739632) (lf 119857237147676)) (node (lf 7583703081) (lf 118761685926038) (lf 14020102025498824769596) (lf 7583703081)) (node (lf 4094074909) (lf 139103322218709) (lf 3440955) (lf 4094074909)))) (node (node (node (lf 11208302727) (lf 1745101) (lf 778319) (lf 3342667)) (node (lf 14362534022) (lf 7315529805) (lf 1630361895557480490) (lf 3178869)) (node (lf 12416589993) (lf 63228026183699) (lf 2007157) (lf 131955757547606)) (node (lf 4094107701) (lf 9150593986187843240136) (lf 1056865) (lf 4094107701))) (node (node (lf 10403045515) (lf 127008023060679) (lf 1859683) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 12322848423588720590862) (lf 13429788191944845393964) (lf 3383707)) (node (lf 3020251149) (lf 1089990970819895442) (lf 139104933028021) (lf 131956831289446)) (node (lf 170428060811286) (lf 990912328639266970) (lf 3244303) (lf 170428060811286))) (node (node (lf 5301723143) (lf 15638012103) (lf 128108608413863) (lf 3539297)) (node (lf 270365) (lf 53331750412305) (lf 62129722695729) (lf 1277980)) (node (lf 1450151) (lf 16443416725) (lf 136905641238745) (lf 1450151)) (node (lf 172627352502314) (lf 105180088500219139439820828) (lf 3211559) (lf 172627352502314))) (node (node (lf 5570224147) (lf 120410416455883) (lf 13282196226605859799080) (lf 3457387)) (node (lf 6912548903) (lf 132506252353741) (lf 1990771) (lf 131951865233436)) (node (lf 16174686377) (lf 1777753) (lf 139104597410012) (lf 16174686377)) (node (lf 139100905971869) (lf 139103322218653) (lf 3375425) (lf 139100905971869))))) (node (node (node (node (lf 141838208024582) (lf 4094107681) (lf 9298154428528259072156) (lf 3522881)) (node (lf 12013756563) (lf 120410416439435) (lf 136904835915945) (lf 3309933)) (node (lf 126455112851590) (lf 132505178546321) (lf 1666395641519816754) (lf 123159127523406)) (node (lf 1466419) (lf 66526426882121) (lf 1139544861982818492) (lf 1466419))) (node (node (lf 11208417415) (lf 43435608825863) (lf 106390194929471084095537184) (lf 3490127)) (node (lf 221203) (lf 14832771277) (lf 129758144512170) (lf 3252619)) (node (lf 15637749897) (lf 133605092925651) (lf 68727597867093) (lf 128657491050586)) (node (lf 16443154611) (lf 51133398278219) (lf 3260675) (lf 16443154611))) (node (node (lf 13624500363) (lf 963883583378350214) (lf 133606435250403) (lf 3440987)) (node (lf 8117414155484147122316) (lf 114363102478534) (lf 139104127639757) (lf 3539327)) (node (lf 11879686315) (lf 6241853525) (lf 1135043461982617780) (lf 136355146301546)) (node (lf 466985) (lf 1810525) (lf 3440927) (lf 466985))) (node (node (lf 13892706443) (lf 14564270217) (lf 127008761233574) (lf 3342691)) (node (lf 2214830097) (lf 101553310987325458780586000) (lf 13577380161132188794928) (lf 1884262)) (node (lf 1400975) (lf 12617996333166656897094) (lf 1121530463204868280) (lf 1400975)) (node (lf 499765) (lf 139103322218715) (lf 3359031) (lf 499765)))) (node (node (node (lf 9799024774) (lf 1441222253529727008) (lf 6510338127) (lf 3227973)) (node (lf 188435) (lf 1053955576194228362) (lf 1117020816129196200) (lf 3457393)) (node (lf 7046766631) (lf 8855378520966094717072) (lf 134706483585203) (lf 133054732320846)) (node (lf 942131) (lf 123709622509781) (lf 8658067553) (lf 942131))) (node (node (lf 1138699) (lf 56630151012359) (lf 123709890896033) (lf 3162451)) (node (lf 745499) (lf 1695823) (lf 1941613) (lf 3187075)) (node (lf 1342130966025822218) (lf 133605361377491) (lf 13724936103172250435636) (lf 126458870415456)) (node (lf 12685058197) (lf 12765570287955625000986) (lf 3350935) (lf 12685058197))) (node (node (lf 918828891648401546) (lf 5436416071) (lf 1892455) (lf 3244381)) (node (lf 1812127759) (lf 1712209) (lf 139104396091565) (lf 119856431841296)) (node (lf 15906250925) (lf 14564368595) (lf 66528305946681) (lf 138554572243056)) (node (lf 8120639529) (lf 53332555816989) (lf 3178789) (lf 8120639529))) (node (node (lf 97317584773263) (lf 58829979639883) (lf 62129454243881) (lf 3506535)) (node (lf 15033704592) (lf 114912858316945) (lf 132507057660081) (lf 2031736)) (node (lf 3288702993) (lf 119311441748167) (lf 68727329235005) (lf 3288702993)) (node (lf 8389107765) (lf 139103053766861) (lf 3522871) (lf 8389107765)))) (node (node (node (lf 4764852231) (lf 178126521466952) (lf 778331) (lf 3342663)) (node (lf 712727) (lf 6241755211) (lf 1630362445917470794) (lf 3424627)) (node (lf 11879653543) (lf 63228026216531) (lf 134156727763122) (lf 123159664394326)) (node (lf 1482805) (lf 136903762043081) (lf 1056889) (lf 1482805))) (node (node (lf 2885902347) (lf 118211393167559) (lf 123709823844512) (lf 3408215)) (node (lf 120407060603019) (lf 12322848423588720623686) (lf 68727060930605) (lf 3416479)) (node (lf 1417261) (lf 1089990970954121427) (lf 139104664576213) (lf 136354475212896)) (node (lf 3825623063) (lf 121510733373595) (lf 3547567) (lf 3825623063))) (node (node (lf 1140973575) (lf 7047159881) (lf 1612345848116068390) (lf 3440993)) (node (lf 1288081172219478030) (lf 62127843434569) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 11879669927) (lf 16443449557) (lf 13872528070710125068344) (lf 11879669927)) (node (lf 4093992987) (lf 68725987057749) (lf 3309861) (lf 4093992987))) (node (node (lf 7674638256168252850316) (lf 12175256455500821782538) (lf 66528037642281) (lf 3342697)) (node (lf 1482925) (lf 132506252353743) (lf 132506990543024) (lf 123155772080156)) (node (lf 7583703057) (lf 972895731106496662) (lf 14020102025498287898684) (lf 7583703057)) (node (lf 8389107765) (lf 123709890928797) (lf 3506491) (lf 8389107765)))) (node (node (node (lf 13355786375) (lf 14228750536) (lf 1843297) (lf 3359055)) (node (lf 1269787) (lf 7315628109) (lf 130307900334283) (lf 3228021)) (node (lf 11879653513) (lf 12470404365078758055954) (lf 68727597867123) (lf 136353804124246)) (node (lf 7852204085) (lf 1008925627905638600) (lf 3162371) (lf 7852204085))) (node (node (lf 11476787339) (lf 127008023109831) (lf 63229100089443) (lf 3539287)) (node (lf 103914654638235) (lf 12322848423038629232654) (lf 13429788193594314162220) (lf 3408255)) (node (lf 7315234859) (lf 1744981) (lf 139104664330421) (lf 133056342933606)) (node (lf 170428060712982) (lf 120960977617050) (lf 3457297) (lf 170428060712982))) (node (node (lf 9961593089371192508422) (lf 13490512009) (lf 127008828350631) (lf 3162467)) (node (lf 6509830173) (lf 62127843434513) (lf 62129722499121) (lf 1687630)) (node (lf 11879637135) (lf 9003002018649834406036) (lf 136905641238713) (lf 11879637135)) (node (lf 172627352502298) (lf 105181121517887267174711324) (lf 3309863) (lf 172627352502298))) (node (node (lf 5570256915) (lf 129206509478091) (lf 136905372803303) (lf 3506539)) (node (lf 6912532487) (lf 123709085556881) (lf 64329148555347) (lf 136349911810076)) (node (lf 16174686353) (lf 53332287348821) (lf 139104597409980) (lf 16174686353)) (node (lf 139100905906333) (lf 139103053717661) (lf 3408193) (lf 139100905906333))))) (node (node (node (node (lf 1138823) (lf 4094042145) (lf 9298167940976408625308) (lf 3547567)) (node (lf 14161240211) (lf 129206509461643) (lf 136905372803273) (lf 3342701)) (node (lf 1384489) (lf 132506252353681) (lf 1666395641519685682) (lf 126457662455886)) (node (lf 434227) (lf 66526963769429) (lf 25636634718) (lf 434227))) (node (node (lf 13355901063) (lf 56630687899719) (lf 106390194929471084095471648) (lf 3539279)) (node (lf 6107127827) (lf 15906513101) (lf 1062978719843958954) (lf 3375481)) (node (lf 1400875) (lf 133605361361107) (lf 68727597867061) (lf 131956025983066)) (node (lf 12685090997) (lf 51133398278171) (lf 3285391) (lf 12685090997))) (node (node (lf 9887797121271134789642) (lf 1035941177416278150) (lf 15705358563) (lf 3473755)) (node (lf 8117414157133615890572) (lf 114363102478478) (lf 139104127639725) (lf 1179664)) (node (lf 12684992683) (lf 7852466261) (lf 2039929) (lf 138554169589866)) (node (lf 991289) (lf 53332555817045) (lf 3473695) (lf 991289))) (node (node (lf 13892706439) (lf 1663051) (lf 1908841) (lf 3408231)) (node (lf 6509830173) (lf 101553901283135817486237712) (lf 13577380161131920359472) (lf 1917034)) (node (lf 1368207) (lf 12617996333166656897046) (lf 136904768684216) (lf 1368207)) (node (lf 499757) (lf 123709890977949) (lf 3408183) (lf 499757)))) (node (node (node (lf 1105927) (lf 1441222253529661472) (lf 794719) (lf 3293509)) (node (lf 5838659603) (lf 1053962173263995018) (lf 1117024664621220008) (lf 3482023)) (node (lf 3825606697) (lf 1728595) (lf 133605898215603) (lf 136353267253326)) (node (lf 7717937171) (lf 136903762043093) (lf 1056893) (lf 7717937171))) (node (node (lf 1812062219) (lf 12027664488512367419398) (lf 123709622460577) (lf 3277139)) (node (lf 6107127827) (lf 44535523139599) (lf 68727060930667) (lf 3219847)) (node (lf 15772000427) (lf 120410953375891) (lf 139104933028083) (lf 128657893703776)) (node (lf 16443220149) (lf 12765570287955624935450) (lf 3449251) (lf 16443220149))) (node (node (lf 918828892453707914) (lf 5973286983) (lf 57731273482279) (lf 3342685)) (node (lf 1288081172622163990) (lf 53331750412365) (lf 132507057627309) (lf 123154966773776)) (node (lf 12684992653) (lf 14832804051) (lf 66527500640313) (lf 136355683172466)) (node (lf 12416614568) (lf 68725718605909) (lf 3195173) (lf 12416614568))) (node (node (lf 114909770817677) (lf 50033081278475) (lf 66527500755017) (lf 3178857)) (node (lf 160532187676712) (lf 123709085573321) (lf 132506789224625) (lf 2064508)) (node (lf 7583703085) (lf 118211661586583) (lf 14020102025498824900700) (lf 7583703085)) (node (lf 8389107757) (lf 121510733389981) (lf 3359035) (lf 8389107757)))) (node (node (node (lf 2617434119) (lf 1679561) (lf 6376054863) (lf 3162443)) (node (lf 10134634630) (lf 7315497035) (lf 1630362445917470762) (lf 3473779)) (node (lf 12416524455) (lf 50033618214931) (lf 1099011914909499570) (lf 126458199326806)) (node (lf 3825639475) (lf 136904298930389) (lf 8657969249) (lf 3825639475))) (node (node (lf 10403029131) (lf 127007486189767) (lf 123709823778976) (lf 3424599)) (node (lf 85772310036618) (lf 100948774286038799349235726) (lf 62129722466349) (lf 3539325)) (node (lf 3288703019) (lf 981902380739747986) (lf 139104664576181) (lf 138553498501216)) (node (lf 3422871575) (lf 120410684874907) (lf 3383707) (lf 3422871575))) (node (node (lf 5301739535) (lf 14027399367) (lf 1612345298024710182) (lf 3490145)) (node (lf 1318945) (lf 44535523123217) (lf 1135039063399170220) (lf 136349106503696)) (node (lf 1450155) (lf 14564368533) (lf 13872528070709319761976) (lf 1450155)) (node (lf 3422904347) (lf 68725987057741) (lf 3326245) (lf 3422904347))) (node (node (lf 1204243) (lf 12175328513094859710474) (lf 13282160193960348811304) (lf 3391851)) (node (lf 12081004712) (lf 123709085573265) (lf 132506722107568) (lf 126454307012636)) (node (lf 11216124826914660876304) (lf 118761685827734) (lf 139104664527069) (lf 11216124826914660876304)) (node (lf 8389107757) (lf 139103322218701) (lf 3522875) (lf 8389107757)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 53332555800657) (lf 3408207)) (node (lf 237595) (lf 14027432139) (lf 130307900137643) (lf 3277173)) (node (lf 15637815465) (lf 12470512451469814947858) (lf 66528306159701) (lf 138552827412566)) (node (lf 7852236853) (lf 1117012018962530504) (lf 3187075) (lf 7852236853))) (node (node (lf 13624270987) (lf 118211393151111) (lf 194620672491619) (lf 3211609)) (node (lf 103914386186389) (lf 114912858300615) (lf 139104396091627) (lf 3441023)) (node (lf 4094042157) (lf 5973385299) (lf 1135043461982863540) (lf 136354877866086)) (node (lf 170427658059798) (lf 120960977551514) (lf 3375389) (lf 170427658059798))) (node (node (lf 113809185431691) (lf 14564335817) (lf 127558852821190) (lf 3228003)) (node (lf 270353) (lf 62128917192781) (lf 62129454063665) (lf 1753174)) (node (lf 1450127) (lf 1761367) (lf 136905574121688) (lf 1450127)) (node (lf 172627352436762) (lf 105181121531399715324264476) (lf 3244331) (lf 172627352436762))) (node (node (lf 10403111059) (lf 129207314784459) (lf 132506789404873) (lf 3539307)) (node (lf 1324114368224616454) (lf 132505178579089) (lf 64329148555315) (lf 138548935098396)) (node (lf 132503030833297) (lf 66526426882133) (lf 139104597278908) (lf 132503030833297)) (node (lf 103915929829532) (lf 139103053652125) (lf 3440961) (lf 103915929829532))))) (node (node (node (node (lf 1204359) (lf 3825606689) (lf 6510338139) (lf 3178821)) (node (lf 14161436819) (lf 129207314768011) (lf 136905372803241) (lf 3285391)) (node (lf 3288670247) (lf 8855446076609906966728) (lf 1666395090623021106) (lf 128656685744206)) (node (lf 7717953587) (lf 66526963769417) (lf 8658067577) (lf 7717953587))) (node (node (lf 13356032135) (lf 56630687948871) (lf 106390194929471083827036192) (lf 3178833)) (node (lf 221195) (lf 15906611405) (lf 129758144315562) (lf 3424633)) (node (lf 7181017131) (lf 120410819158163) (lf 13724918087124272185396) (lf 136354072559706)) (node (lf 12416622741) (lf 51133398212635) (lf 3293443) (lf 12416622741))) (node (node (lf 86321394720907) (lf 1035945575462789254) (lf 16242229475) (lf 3490139)) (node (lf 2214813719) (lf 114363102445710) (lf 130307900154029) (lf 85771570872336)) (node (lf 15906218155) (lf 7852499029) (lf 66528306077785) (lf 133057014022256)) (node (lf 8120639529) (lf 53332555817037) (lf 3490079) (lf 8120639529))) (node (node (lf 1187857) (lf 50033081294923) (lf 66528037642343) (lf 3424615)) (node (lf 123705863938193) (lf 123709085573325) (lf 132507057856721) (lf 1966192)) (node (lf 96768433111182) (lf 12617996333166656798742) (lf 2072701) (lf 96768433111182)) (node (lf 499741) (lf 139103053766869) (lf 3424567) (lf 499741)))) (node (node (node (lf 1543626759) (lf 1441222253261226016) (lf 6376087639) (lf 3342661)) (node (lf 188423) (lf 1679437) (lf 1925227) (lf 3359091)) (node (lf 7046832169) (lf 50033618231379) (lf 134156727894226) (lf 138552290541646)) (node (lf 133602810945683) (lf 123709622509769) (lf 8658034801) (lf 133602810945683))) (node (node (lf 2885804043) (lf 12027736546106405347334) (lf 123709823844560) (lf 3342675)) (node (lf 6107127819) (lf 44535523106831) (lf 68726792478765) (lf 3375485)) (node (lf 15771984011) (lf 133605092909203) (lf 136905641320661) (lf 131956428636256)) (node (lf 16443154581) (lf 12765570287405265141786) (lf 3482023) (lf 16443154581))) (node (node (lf 1171471) (lf 7047028807) (lf 1612345848116297798) (lf 3318163)) (node (lf 1288081172622163982) (lf 62127843434573) (lf 139104127393965) (lf 126453501706256)) (node (lf 15906349229) (lf 16443416787) (lf 13872528070710125199448) (lf 138554706460786)) (node (lf 4094058539) (lf 68725718605901) (lf 3227941) (lf 4094058539))) (node (node (lf 7674566190327676371080) (lf 58829174300683) (lf 66527500754985) (lf 3211625)) (node (lf 1417385) (lf 132505178595529) (lf 132506990739664) (lf 113260167282716)) (node (lf 3288670225) (lf 118761685926086) (lf 14020102025498824900668) (lf 3288670225)) (node (lf 8389107741) (lf 139103053766813) (lf 3391803) (lf 8389107741)))) (node (node (node (lf 4765048839) (lf 1745097) (lf 778327) (lf 3244363)) (node (lf 14362534034) (lf 6241787981) (lf 1630362445917274154) (lf 3506547)) (node (lf 15637749927) (lf 63227757748243) (lf 133605831098546) (lf 128657222615126)) (node (lf 7852171315) (lf 136904298930377) (lf 1056881) (lf 7852171315))) (node (node (lf 13624254603) (lf 113812943986823) (lf 123709555343520) (lf 3473751)) (node (lf 1286173) (lf 12322848423588720623630) (lf 13429734148749316948012) (lf 3359103)) (node (lf 4094009387) (lf 1089988771796639890) (lf 139104933028053) (lf 128658296356966)) (node (lf 170428060811302) (lf 120960977617098) (lf 3178765) (lf 170428060811302))) (node (node (lf 5301723147) (lf 14564270279) (lf 128108608643271) (lf 3514795)) (node (lf 2214830097) (lf 62128917192783) (lf 1974385) (lf 138548129792016)) (node (lf 11879669903) (lf 16443482325) (lf 113643749955257345633878072) (lf 11879669903)) (node (lf 1414163271698956314) (lf 68725987057693) (lf 3162407) (lf 1414163271698956314))) (node (node (lf 3422740499) (lf 12175328519691929477130) (lf 13282196222757367775272) (lf 3441003)) (node (lf 1368103) (lf 132505178595473) (lf 1085497268139327664) (lf 128653330300956)) (node (lf 16174686381) (lf 118211594469526) (lf 139104127525053) (lf 16174686381)) (node (lf 8389107741) (lf 123709890863261) (lf 3350935) (lf 8389107741)))) (node (node (node (lf 11208351879) (lf 47834058006599) (lf 70925010313297) (lf 3440975)) (node (lf 6107144219) (lf 14832738507) (lf 129207851638955) (lf 3309941)) (node (lf 12416524425) (lf 12470512453668838203410) (lf 66528306159669) (lf 123159932829786)) (node (lf 12416622771) (lf 1117015867454554312) (lf 3195139) (lf 12416622771))) (node (node (lf 11476885643) (lf 127007486173319) (lf 194621209362531) (lf 3359067)) (node (lf 8117288054694580748428) (lf 114912858300559) (lf 132507057873101) (lf 3473791)) (node (lf 7315267629) (lf 6241820755) (lf 1117027414004367540) (lf 138553901154406)) (node (lf 1515577) (lf 990912328639266970) (lf 3359007) (lf 1515577))) (node (node (lf 113809185431687) (lf 15638077641) (lf 127558852821158) (lf 3260771)) (node (lf 6509830161) (lf 62128917192777) (lf 13577380161132188991568) (lf 1785946)) (node (lf 1400999) (lf 48934106587207) (lf 136905574121656) (lf 1400999)) (node (lf 172626681348122) (lf 123709890978005) (lf 3309867) (lf 172626681348122))) (node (node (lf 12013723795) (lf 120410282221707) (lf 132506789404841) (lf 3178861)) (node (lf 15503532199) (lf 132506252353737) (lf 64329148424243) (lf 117661569302606)) (node (lf 132503030800529) (lf 53332287348809) (lf 139104060407996) (lf 132503030800529)) (node (lf 138551150149804) (lf 9298167940976811344076) (lf 3473729) (lf 138551150149804))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4e16b840b0565 0xb123aac25d0435 0x16fa3abc2c904aa 0x1d662fc85bf8d72) (w 0x1d6e39584670e65 0x8323aec6b90bf1 0x2ac066475f8eb2 0x1c9c20380e10ec3)) (q (w 0x18417582c48ec7 0x180e2d986028ecb 0x17f43b3c6a90d4d 0x1da6221845c8bfb) (w 0x194e35386a90ca5 0x384353c40d084d 0x1db6233854e8ed7 0x19423b7c0ab0e41))) (q (q (w 0x1adc2c247718b7e 0x1ae435245b58b6a 0x1dd635c86b68ee7 0x1de62c287778ca2) (w 0x1ae42f6477b884e 0x1df62d786688bdb 0x1dd4352477f88aa 0x1e063b685850eeb)) (q (w 0xeda3b9c7730bc5 0x97c24647838502 0x1e1e08b848c8f0b 0x2a3c4c01d058d) (w 0xa743aa478b807a 0x1a223c7c2c70f1b 0x86a3c8c6b70d72 0x1722178c2eb05e2)))) (q (q (q (w 0x1a8c34047938b66 0x12e610984b90c16 0x1b0a3cac6c10b09 0x17262e485850b66) (w 0x102407080930ec1 0x1e5e0f386f88813 0x1e6610581e70de1 0x3843cdc0ab019d)) (q (w 0x1e3e3c782c88f3b 0x1e7e07080dd0d99 0x109c3d0c54d09c9 0x17e43288689041e) (w 0x1e960e281b68f47 0xdd23d3c1e90411 0x6423d4c25504ba 0x51c2bd47ab833e))) (q (q (w 0x17b42fc47ad828a 0x7a410581d90f5f 0x3b23d8c58b01c2 0x13ba2d2c5a50ba2) (w 0xd2c3c645d1897a 0x1ed6351860a8f67 0x1ede1ec82130c96 0x12823dcc52d0a25)) (q (w 0xbcc21b47bb897a 0x1efe242855c8f7b 0x18043e0c6570ca9 0x188634686208f87) (w 0x1b823e2c2ff086d 0x195c31147c78b32 0x1f262cc86f28c47 0x10922d6c5ad0bcd))))) (q (q (q (q (w 0x1acc2fd45e78ee2 0x1f3610687cb8d62 0x17ca31fc6b90c7d 0x1acc2f747cf8b62) (w 0x191a3e8c5c10bdf 0x163439a47cf8f9e 0x1f562cc871e8fa7 0x1cd23ebc63f0d5d)) (q (w 0x16ac30747d987de 0x86a3edc5d50426 0xfd41f887dd85da 0xb0a3efc433086e) (w 0xf843ee47e18476 0x1f8e196800a8fbb 0x86a35ec6bd0b09 0xdba3f2c3f507e2))) (q (q (w 0xb9c10d47e78656 0x106420b86fe8fd3 0x178e35c85e28fd7 0x17e23f6c5fd0aa5) (w 0x60c0ed47ef8bc6 0x10d43c683b68fe3 0x1aa431a478d87c6 0xd9c3f9c5c30c6b)) (q (w 0x18c635c86308feb 0x86a3fbc5ad0b85 0x1acc35847f987d6 0x171e2d885c68ff7) (w 0x10923fec1c50e65 0x84a2d8c5b10caa 0x16ac2ea46558c0e 0x2041dd45ab81da)))) (q (q (q (w 0x1ffe29685608bab 0x8322e6c5cd01d9 0x14b428847c38f86 0x200e22184a29003) (w 0x194430dc6b90c35 0x201e17f87e4900b 0x18cc404c6b30c81 0x86c17c842e9017)) (q (w 0x159429b84850fca 0x164c38d480d8ac2 0x203e296855c8e37 0xae4408c6210b89) (w 0x163c2ca87329027 0x205e26484f2902b 0x20662cc85930e65 0x206e07f847f08c1))) (q (q (w 0x10d4161829f0435 0x207e14183b6903b 0x1cee39d83130e41 0x20860f481e70df9) (w 0x1614106875d0d6d 0x1d7623384528d6f 0x1292411c43b0e59 0x129613d812d098e)) (q (w 0x13cc278825f0915 0x209e04e86f4904b 0x342360c6570d81 0x16443a445c98b92) (w 0x13d240ac8150e5e 0x1a2a414c25d04c2 0xf4438f482b8b5e 0x129a416c6f30e6a)))))) (q (q (q (q (q (w 0xb1a417c145029e 0x1aa43494831847e 0xa322f8c5f11067 0x1ae43474835853a) (w 0x1ae615284d28d1f 0x82a41bc4f509e2 0xc8410d48398f96 0x1a4435985e49077)) (q (w 0x20fe20686e0907b 0xb1a420c6a50aa9 0x50c07a48438596 0x211e08c80f4908b) (w 0x172c424c6ab0b35 0x1a42425c0ed0006 0x7143a146918d66 0x16742cd8002909b))) (q (q (w 0xb1412a82468b37 0x714375459d8592 0x21463d781dc909f 0x2a429c2ef0435) (w 0x16cc2fa485580fa 0x17a62d785e88b67 0x17d601f80410951 0xc2242bc2810591)) (q (w 0x216627884f304be 0x216e01d803d0951 0x17fa42ec4bd0945 0x15f22d7c68b0b5e) (w 0x15e2345c51903c2 0xf9c3fc485f897a 0x14fa430c3b70ff3 0x14642be486386a6)))) (q (q (q (w 0x219e346867890cb 0x21a62bf81ad0af1 0x14fa2f4c5e90cd1 0x19a62bf8579035a) (w 0x19d2435c18b03b5 0x6840c846758d66 0x21be1a7833690db 0x1262438c4eb09a1)) (q (w 0x1aa433b48738876 0x1a4e28084930d26 0x13ba43ac5b303b1 0xd5c2bf487788fa) (w 0x181c355862a90f3 0x21ee26580f48c57 0x1f7230ac6ab0c29 0xbcc21747dd87be))) (q (q (w 0x21fe14083c090fb 0x15ca440c5370af9 0x8d41634883895a 0xdc412b8244910b) (w 0xcac1e0488786ee 0x222e25684e29113 0xb22333c6a90ccd 0x8cc10d46a98476)) (q (w 0x223e1f0821a911b 0x86a448c0e90865 0x1ea41b8889386a2 0x8cc16147a98546) (w 0x6060798180912b 0x122a3d9c7b306e9 0x122e27784f3023a 0x86a44bc3530435))))) (q (q (q (q (w 0xdda44cc38b071e 0x95410d489b847a 0x227e1cb821a913b 0x86a450c2570435) (w 0x6a42a048a3869a 0x223a452c55d0aca 0xaf41b7488f87be 0x22a608c81cc914f)) (q (w 0x1222455c19f0399 0x22b62ae85610242 0x22be2be814f09a1 0xbb43f448b18af2) (w 0xc42486069167 0x62442546078426 0xbfc10d4849830a 0x10dc1518432916b))) (q (q (w 0x22de10a8219073a 0x3b245cc3010435 0x97421947db8fb6 0x7842bf48bb886a) (w 0x22fe1a98578917b 0x108a460c2570485 0xb8421347c38f86 0x231619583709187)) (q (w 0xeec463c3570a1d 0xa0416148c9864a 0x157409085609197 0xddc12b83708243) (w 0xf0414f83ba919b 0x234622d8446919f 0x33a469c6b30b81 0x7a406e81db0fa2)))) (q (q (q (w 0x16143ba855291ab 0x108a46bc51b0eeb 0x202435d47798ef2 0x236e2c283a911b3) (w 0x2376133826d0c0d 0xa2a46fc39106e1 0x23861dd83b70082 0x238e0dc87f701a1)) (q (w 0x23962c681f70415 0x1fb62c987ed0415 0x10bc21980e70615 0x134a473c219042e) (w 0x75428348e9854e 0x12b424948eb8932 0x6c12d802891db 0x13d208fc11f0037))) (q (q (w 0x14c4423425b88f6 0x19064698640908f 0xb8c10987b50c51 0xc54187860685c7) (w 0x227e1ca889e8f6b 0xeb245ac2f91169 0x23a2469c26b013e 0x23a627a84ef0296)) (q (w 0xea433c868d0c89 0x23be13586798932 0x33c3b8c771084d 0x332478c05505b2) (w 0xc8414448f3813a 0x35c36c48f58436 0x8ec1bb40d78d8a 0x23e61e483ac91ef))))))) (q (q (q (q (q (q (w 0xe602080390589 0x191c28086570d2d 0x16a42fb861891f7 0x128213ac00304ea) (w 0x23fe13d88fd8986 0x1824356863d0711 0xb7c26f43898426 0x1fdc0dc460988d2)) (q (w 0x1dc63b880cc8c7b 0x332480c2d709bd 0x109a3fac0930fea 0x1b0431c490385a2) (w 0x24161b386c18b0a 0x1de2483c6bb0b09 0x1acc35d49098792 0x15b4358c5850d62))) (q (q (w 0x183e30782128d67 0x15ca35dc6af0add 0x139c2ae47cb8f96 0x13540a384a89217) (w 0x18e632b8638921b 0x1b0a482c0931209 0x16140ef890f8b66 0x244e142800a9223)) (q (w 0x1b0c2f5c6050bd5 0xdc2302c5850372 0xb0a012c36f004a 0xbcc48ac2c50042) (w 0x94122836e922f 0xb0c48a82469233 0x24761c888ac9237 0x14a248fc391085d)))) (q (q (q (w 0x24c06645298336 0x1e463c885849243 0x1592491c467089d 0x2496241845f022a) (w 0x249e14480050485 0x90a305c60b0425 0x1174494c45f004e 0x24b611f84629257)) (q (w 0x1e1e22e878708c5 0x15e2497c47b0ab9 0x8741b949318a5a 0x24d613d891a9267) (w 0x24de13e83e1076d 0x113a49cc5190ae1 0x2ac1d6493b8872 0x9de0188276927b))) (q (q (w 0x1612306c60d0425 0x68c2a1493f8826 0x12e24a0c50f0a2e 0x194c2a74943827e) (w 0x251634f85268ca7 0x113c22a810b08f1 0x251e24380f48217 0x252618a830f11b9)) (q (w 0x191a109c62b0425 0x243c2c2462b8cae 0x195e04981b88c8f 0xa22487c3e70af1) (w 0x252e25184a10086 0x15e2323c64703b5 0x253e299894d87e2 0x10924a8c1a101e9))))) (q (q (q (q (w 0x1dde1e4893f0eee 0x23662c288d90755 0xaca49fc7e50af1 0x89c3a94953844e) (w 0x255e03f800a92ab 0xdc24acc23b06dd 0x11ec277495b92ae 0x257e02a80ce92bb)) (q (w 0x204e02a8813019d 0x1daa3b6c58f0ed9 0x104c3b0476b8b32 0x23e620388f88ec3) (w 0x1e72461c5951185 0xfcc473479d881a 0x1f0e2cc87c291cf 0x2422478c41911e1))) (q (q (w 0x10343b84909880e 0x204e20c88128ee3 0x1e8a3bbc40d0eed 0x169c00147a38b26) (w 0x16a62d480028b4f 0xa2cfc59f0005 0x168c00145a18b42 0x168e2e580ec8007)) (q (w 0x3b22e5c5cf01d9 0x1b0c2c240ed8ba6 0x161635f85848b9f 0x196a2ddc68d0b75) (w 0x1aac30845d38d56 0x175e35585d68c23 0x17322cfc6ad0b3d 0x1a8c32e45cd8d5a)))) (q (q (q (w 0x1976351869a8cb7 0x172a2d0c6a30b41 0x1a8c30545cb8d46 0x197e343865e8c17) (w 0x169a001c6870005 0x193c30645a78c9e 0x16a62fb85a88c1b 0x1e9a2fbc2a510e1)) (q (w 0x105c490464f8b1a 0x1a3606f88f08d0f 0x241234dc58b1211 0x162c3bb46a3882e) (w 0xe0c1be860c8d57 0x1afe10e82c28d5b 0xcd2361c53101e9 0x1dde043800b0482))) (q (q (w 0x18723d3c26b12a5 0x8042a848719012 0x24160f3820a91e3 0x1f6a484c2a709e5) (w 0x17e2237c46d08de 0x1e4427149218b6a 0x258604f868692a7 0x231a4b1c4c90915)) (q (w 0xd3c28b48c7869a 0xf414649658a22 0x25a616382c312cf 0x13bc27a814b09a5) (w 0x22be457894c89a7 0xeb20fac1f50b55 0xf4405085730fae 0x14bc49747d783de)))))) (q (q (q (q (q (w 0x7a42d7820c929b 0x25b6404890692d7 0xcd23e5c7cb0419 0x16a4331496f810e) (w 0x25ce073843492e3 0x83a4bac3f705f6 0x16a431749779242 0x25ee186851292f3)) (q (w 0x49c3ed497d8306 0x260623d88e892ff 0xeea4a9c4ad12a5 0xeda4c1c09b061a) (w 0xf8448f832b053a 0x261e1ca894c930b 0x26263ca85c70199 0x15c24c5c31911b9))) (q (q (w 0x18ac335498d8d5e 0x89c22783a9131f 0x2484105499184d6 0x1412382c69243) (w 0x26561468993807a 0x1d6410549979236 0x266e27f85709333 0xf440fb87cd0ae1)) (q (w 0x51c26a43d18a36 0x267648684a08f9b 0x23724cfc08906e9 0x19ca10fc229043e) (w 0x12f44a549a18b52 0x12dc30686829347 0x173433784748d07 0x124c43386368cdf)))) (q (q (q (w 0x9ac113843b06c6 0x9442a49a58626 0x245400549a786e2 0x3a21dac3b50072) (w 0x12c43ed40bb8176 0x1e4426f49a98966 0x26ae0d280f48f23 0x8be2d48613045d)) (q (w 0x15e2309c5371161 0xa044ce49ad8a6e 0x26be23d892a933b 0x15fa4d8c30d06e1) (w 0x20cc32149b3835a 0x23ee47d83a8936b 0x12824dbc46509dd 0x84c18e49b9853e))) (q (q (w 0x236e13588da9377 0x26f61fd83fd0435 0x22fa4dfc219073d 0x270633488bf86a2) (w 0xce22b6c4ad0ad9 0x270e1ba836f0102 0x11724e2c681096d 0x272611c89c788fa)) (q (w 0x27224e5c23908b9 0x95427749cd8886 0x97c27849cf84b2 0x110c4a049d189e6) (w 0x275622184a093a7 0x143a294c5290aa9 0x153a4ebc5330646 0x14d428845298a52))))) (q (q (q (q (w 0xa5c14982b293b3 0x2776040800a93b7 0x192e305864b07b5 0x277e25f827d0941) (w 0x9de15c82770565 0x137c272829b1285 0xa4c249494388ce 0x16ac33949e18536)) (q (w 0x15b628d856c93c7 0x3f24f2c1a301e9 0x96422f49e78bb6 0x169c4f349e988c6) (w 0x26de4db844e93cf 0x110c4ea829f1295 0x27b6120837493d7 0x3324dfc215137d))) (q (q (w 0x9842e849ef8bce 0x17e410749f184ba 0xef4042833693e7 0xf8413e893713eb) (w 0x22d421a49f78432 0x144c04d87f093f3 0x72c32747f18776 0x7a435b49fb82e2)) (q (w 0x27fe113836293fb 0x822500c54b0ae1 0x148c4d481cb02e2 0x280e2b985710a4a) (w 0x12c616784b109bd 0x28164fc838b0865 0x281e10b82551385 0x282610b82391385)))) (q (q (q (w 0x282e10a847d09a5 0x14124d8c0891361 0x10f42804a0d861a 0x28464f887c4941f) (w 0x24042828b0779 0x111a145c8e1066e 0x12f42e8894b08fa 0x1dd4345820a9427)) (q (w 0x285600e89dc8d17 0xfa61f683e90435 0x128425482a70f99 0x17762ee812a87db) (w 0x285e09a87cd8b96 0x9de13b86150ca9 0x1e5230ac18d0a09 0x286616b85b18b62))) (q (q (w 0xdd250dc4c90af1 0x128250ec2390726 0x121410d4a1f897e 0xe4c1c6821a9443) (w 0x2896240845c9447 0x24aa4e5c4811395 0x2292513c45d04ae 0x11ec4978a2986ae)) (q (w 0xd4415187549457 0x85c24288a48eab 0x28be25f84ee945b 0x15fa4fac9f5076d) (w 0x82a518c4c5105e 0x2c41dd4a3383d2 0x28de0f4820c946b 0x3f247ec27d11f9)))))))) (q (q (q (q (q (q (q (w 0x97c4524a398bb2 0x20cc2804a3b842e 0x119422e4a3d8d7a 0x130449280f4947f) (w 0x290e0fd857e9483 0x4642b24a45898a 0x291e25e848709e2 0x247a524c53901e9)) (q (w 0x1392525c29d053e 0x22d42e8496b92d6 0x7e40fd80f4949b 0x262e188898a949f) (w 0x13d2528c1e50b45 0xc4c4ff4a538596 0x28be45a8a2e93ff 0x15c2360c6c113fd))) (q (q (w 0x1fe449848399072 0x295e12e8a0a94ab 0x64252cc14f0af9 0x157c289819f0106) (w 0xa9c15083b694b7 0x297e1f5893094bb 0x29861958a5d1445 0x297a531c2a30435)) (q (w 0x3d252fca2314c2 0x132c2bd4a61899e 0x86c264893094cb 0x29a619287f914cf) (w 0x25be287896f0a21 0x252535c4431395 0x8644fa4a6d800a 0x86a537c99d07da)))) (q (q (q (w 0x8ec22e4a71897e 0xb0c12b891a94e7 0x29de1a5878294eb 0x86a53cc27913e9) (w 0x17342f04a7b84f6 0x1e241ba417582ea 0x14dc45645cd847a 0xd3c10d45e1842e)) (q (w 0x141c0cb852a8f13 0x14dc10d48ad8a02 0xd5c1a7878294fb 0x184e309821a94ff) (w 0x86a53cc21914f1 0x158a540c7f9135a 0x2a0e28c8563837e 0xef2537c28114dd))) (q (q (w 0x130c3344a8587d2 0x8cc4e14a878436 0xec1624a89842e 0x29de1a88a768077) (w 0x287a545c2350585 0x2141da4a1f84f6 0xed61408783077a 0x1002546c51b0ae1)) (q (w 0x5c42d54a8f842e 0x24c0684a9182da 0x251630689449527 0x143a54ac29f1125) (w 0xa842774a978a5e 0x2a66174847b0fc2 0x214a54dc27b0585 0xbbc44a485385d2))))) (q (q (q (q (w 0x24d610a8934912b 0x12f44f888bf0435 0x2a7e08c84f4953b 0x8ec3f08967058d) (w 0x85410c839892cf 0x2a8604987608733 0x25a251cc1071471 0xb0a551c2150466)) (q (w 0x1e2e2e682c70f16 0x1772451c29f1145 0x2a9609b85dd8b42 0xb22553c60d0d3d) (w 0x4a424c4aa9847e 0x28d61988a349557 0x8ec1ba808112b1 0x11741308786955b))) (q (q (w 0x194e3298426955f 0x2ac610c84c90cd1 0x86a512c2351449 0xa841614ab3854a) (w 0x155426e820e956b 0x1f043b385f9084e 0x109e3ca86bd0b6a 0xd9211bc237058d)) (q (w 0xc4c1b14ab78626 0x2aee28d87ec9573 0x2af6119832f06dd 0x2afe1d4880b06d1) (w 0xdba560c7cf03b9 0x2a1a561c32b0466 0x95c4b44a878fca 0x95c4f88968958b)))) (q (q (q (w 0x14e42b04ac7842a 0x15e43aa855c9593 0x10d41cb87e49597 0x16cc0ee4acd886e) (w 0x86c15384ee959f 0x17a62f4844e95a3 0x2b4e10d834b11c1 0x13ba56ac3e310f9)) (q (w 0x2b5e26485790ab2 0xeaa56cc3530a81 0x110c3c34adb8142 0x2b7e3fe855095bb) (w 0x12a2011c02313b9 0x7bc2b949dd8886 0xdd41a5878e95c3 0x26a244dc89b047a))) (q (q (w 0x222a239c47108e6 0x29c2d445af8b5e 0x7cc105488b8146 0x66c2b84ae38392) (w 0x28da572c1f30416 0x86a428c1e910a2 0x205a573c3f707e6 0x48c2b2481785fa)) (q (w 0x143a08fc01b023e 0x110c091c3530696 0x112452d83ba95d3 0xb2252dc47b08ba) (w 0x6842be4aeb80c6 0x234627c88d095db 0x2bbe1de8085076d 0x2bc61ca8a2f113d)))))) (q (q (q (q (q (w 0xd8a579c0ff08bd 0x14a2405c3af1016 0xbd421a4aa7954e 0x2bde2cc879495eb) (w 0x1bc039811b0035 0x2bee08b810295f3 0x24364ea84431219 0x289c57ec2610435)) (q (w 0x13ca57fc44315d2 0x5340254b018292 0x26da581c0bf0182 0x1fe41dd49b78efa) (w 0x2c1e07b8462960b 0xb0a514ca290ab9 0x20f40dd4b0985de 0x159428c81bf0a02))) (q (q (w 0x40c0b34b0b8aba 0x2c360fe80ef0292 0x2c3e07781771049 0xc22588c8ed0e69) (w 0xd441dd4b13853a 0xd345314b158436 0x642531c3c1077a 0x145c2878b178346)) (q (w 0x20d641a82c69633 0xb1a58dc14701e9 0x12bc2b747b38f66 0x2c7e1958516963b) (w 0xcac28781a30a2d 0x2c840c885169643 0x233c58a4b218656 0x5cc2d78a36919f)))) (q (q (q (w 0x25c64b884408b5f 0x2c560f380e30419 0x233a591c26108c1 0x118a467c371119a) (w 0x9545314b258476 0x86a531c2c9058a 0xa9c2004b278472 0x1412594c57d0af6)) (q (w 0x1a442824b2b8316 0x2cbe0c581b6965b 0x8ec35487b311ed 0xd2c1b5878e8f67) (w 0x98412c83749663 0x2cd60d281cc9667 0x118a59bc5610242 0xdd200fc01f0042))) (q (q (w 0xd2c10d4b398472 0x2cf623d845e9677 0x7ae0c281eb03b1 0x29c259fc2350fc9) (w 0x10ec3914a719052 0x2d0e12c82469683 0x13ba5a2c43b0a05 0x1eac2b04b47890a)) (q (w 0x1eac57e855e9693 0x143c0438b4915fb 0x15ea5a5c52d0a22 0x2d2a5a6c4c310da) (w 0x21c5a68b490246 0x2d2e29685110a1e 0x1444287808715f9 0xa842544afd8246))))) (q (q (q (q (w 0x15446a4b4d8946 0x2d3e38486d30e96 0x204e36282db1025 0x1b24387817310a1) (w 0x3545a785971026 0xef403884350136 0x1ddc00d839b0fd6 0x404231821d0482)) (q (w 0x60c0058915003e 0x21c0c880f1024a 0x12fc244812f02aa 0xa9c15282a10552) (w 0x2d340c880f1042a 0x118c244401b810e 0xdac0aa815f09e6 0x128413e829d12de))) (q (q (w 0x1eac078855f0036 0x2bf410a8b4d0322 0x144428780871696 0xe44370401b8246) (w 0x1dde0498364803f 0x128a3f5c09d0ddd 0x6c5a448138982 0x6e288850f010e)) (q (w 0x137a428c09311c5 0x16544804afd8b12 0x7a443a85ce9203 0x2d264f4824290eb) (w 0x117a5a7c44308c5 0x21e429f4b518886 0x21e652c85788a7f 0x128a52cc4cb161d)))) (q (q (q (w 0x14f2587c12d098a 0xf2c37e453d8a7e 0x22d427a453f8792 0x2d5625e84f096a7) (w 0x2d5e2d58663087d 0x221a5acc26b0565 0xa8444c4887865e 0x1bc41eb872896b7)) (q (w 0x14b42bd43d78a7e 0x134615384d08a7f 0x20b24bdc51912f5 0x13442be43d787ae) (w 0x9404a44d18af6 0xbec45c482d86e2 0x2d760bb80f485f7 0x1fe42004b5f82f2))) (q (q (w 0xd5c4de82a30fca 0x2d8e26084a696c3 0xef2409c12d1025 0xc225b2c2870166) (w 0xb5c2124b678432 0x48c463842e96d3 0x2db623384e096d7 0x282e10b88b51415)) (q (w 0x217a5b7c6110b45 0x15fa4d9c4bd1366 0x13c25b0c57b16c2 0x115c1b74b7188f6) (w 0x1e5431182b696e7 0x2d25bac41104d6 0x22d421740418082 0x2de625e857a96ef))))))) (q (q (q (q (q (q (w 0xeb25bdc5390af1 0xc0c10d4b7d84d6 0x270c003824496ff 0x12b43c842458672) (w 0x7e42be47918b12 0x2e0e221801a9703 0x2e1613082570ed1 0xcd25c3c48308bd)) (q (w 0x86a5c4c243000e 0x86a5c5c4bf08fa 0xa041624b8d8902 0x2e46577800a971f) (w 0x2e4e17a80610589 0x16123e9c5990fa5 0x2afa3bfc43b0efe 0xe043704abf8626))) (q (q (w 0x96448c4b958dd6 0xb2c2174b9786de 0x143c03f8b169733 0x2594091832306e2) (w 0x157c1a98a70962f 0x10da538c565106e 0x14ec10d4b9b9132 0x15f415288968a77)) (q (w 0x225e12e875516c2 0x243a2fbc14b0bed 0x163451b490f8a66 0x24f6209893c946f) (w 0x2a325cec2ef168d 0x16244414a8d8b0e 0x1dde20b87769107 0x2d8a55bc40f156d)))) (q (q (q (w 0x10444694b63825a 0x1e9e20887a691a7 0x281a4afc41912bd 0x104c3cd4a0784ba) (w 0x27fe20889fe8f37 0x2b8a563c25d158d 0x105c5494ae38b0e 0x2bde2068af69527)) (q (w 0x1b025b4c59516d1 0x165c2d746c18822 0x1e062c787808b5f 0x23ba46bc58711ad) (w 0x161c1e848ef8822 0x20e62c6883887a3 0x202a4b5c58912d5 0x1634572480b881e))) (q (q (w 0x194e2c8865295cb 0x2624c8c4151321 0x182204bc097000e 0x162425840998b2a) (w 0x18262078ab88963 0x2da255cc3931511 0x163c2b64b698816 0x236e20888da8adb)) (q (w 0x27f2509c2151425 0x163443a49fd8b1a 0x2afe2078abe90eb 0x250a4d2c4151349) (w 0x16e402d49438b1e 0x1c05a405b8b42 0x5ec5a945b9800a 0x2e861e183ba973f))))) (q (q (q (q (w 0x24a63b484431251 0x298a5d1c43b08a1 0x116457d4ba58502 0xb643774459804e) (w 0x198c2204afb8d8e 0x1c3c113873e8cc7 0x2ea6021859c974f 0x2eae22f89e90919)) (q (w 0x22dc21a8893086d 0x2ebe01885a6975b 0x157a23bc9e308ed 0x2d3426a49e3835a) (w 0x7f42be4bb18946 0x2d265a484629767 0x1cc438f8ab70e25 0x2ede1358498976b))) (q (q (w 0x2ee627782a909a5 0x1c2026c2a90099 0x14f453242a980c2 0xec41b7453d8996) (w 0x2eee1a785408763 0x15425dec42d14e9 0x1945544bbf88ce 0x2f06195850e9553)) (q (w 0x15825e1c32b0049 0x2a4430749399272 0xddc12b8892978b 0x9742b2489386e2) (w 0x1a442814bc784be 0x264618989909793 0x2a325d0c30d1741 0x15c2358c5870d62)))) (q (q (q (w 0x18ac35783ab12f6 0x26324bdc7950b6a 0x2b642b2498d8b6a 0x2f360c581b89797) (w 0x2f3e3ca86230575 0x2a5e8c4170db9 0xec41614aad955a 0x86c5e882331132)) (q (w 0xec641f83e107be 0xec45e9c4130dbd 0xec43ee8bd28763 0x106436d43b1907e) (w 0x13ca1d8c3b10833 0x1bc25eac4c916c2 0x10ec4c84bd7813a 0x2f66296855e9323))) (q (q (w 0x2f6e381826b0e3d 0x10ca5ebc0ab17ad 0x24c36e4bdd8fca 0x2f860d480f497bf) (w 0x12a5f1c5910b61 0xd606280c1006a 0x13d2025c5910ef5 0xcac4674be585ee)) (q (w 0x95412e87e6919f 0x2fa62c4858497cf 0x3b25f5c0930375 0x29b25f6c1090336) (w 0x14e440c4bef8012 0x18e45da47d38fa6 0x2cae1898b2a976b 0xadc113826b0e6d)))))) (q (q (q (q (q (w 0x164c3a447378572 0x7144bb4bf18b2e 0x2fce11382b892ef 0x18325facac10759) (w 0x7cc0fa4bf787a6 0x7d654886a083e7 0x2fe61ea83d30c1d 0x7d60cd81f50a4d)) (q (w 0x2fda481c3871205 0x14945ab4bf787aa 0x4044964b578a36 0x2fee0888476925b) (w 0x15ba5fec01501f9 0x20c22a4c4e10a92 0x175c07e405f80be 0xa6c25c48318b46))) (q (q (w 0x2ffe43384948973 0x26a2600c5a917f1 0x8a601c385070e 0xa0448a4c058506) (w 0x17414182c4980f 0x3026053859a80bb 0x2e1a605c47b0abd 0x30362218b8781fe)) (q (w 0x20da2e5c5cb1389 0x173a4e2cb71028e 0x3844904acf959e 0x9f42534c0f881a) (w 0x259419a4c11897e 0x261c45a4c138a2e 0x3056047859a930f 0x2d5260bc12502cd)))) (q (q (q (w 0xb745e24c1988fe 0x30764e887f89837 0x10d260fc8b3085d 0x14aa610c433112e) (w 0x175c2d14c238682 0x283628c8a0c984b 0x10ca613c48516a5 0x217a614c9f9072a)) (q (w 0x14b42be4c2b8a32 0x17e42f6886a985b 0x30c62ba855c985f 0x114422a824f08f1) (w 0x20a4153821a88f3 0x23c4254c3389e6 0x28c6044c358116 0x305261bc5a31813))) (q (q (w 0x227c3e24c158116 0x30ee44f84369873 0x10d421b83f7113d 0x30f6264821a87ef) (w 0x141a61fc53710a5 0x10f4611c5031846 0x168c2d585d30d42 0x310e2218b4a9883)) (q (w 0x3b421e851f0a05 0x21c0c84c458cc2 0x3126299857c988f 0x10d2625c4bd09e5) (w 0xc144b94c4d860a 0x30ce1a88c3292e7 0x227a627c2f309e9 0x1644454c518986))))) (q (q (q (q (w 0x2d262218b4898a7 0x12a442d803f14c5 0x50c0a584a690b7 0x13d42668a208287) (w 0xbf45bf44cd89e6 0x19c2266c4cd1443 0x6942bd467197ee 0x10ec2834b7f8352)) (q (w 0x13cc4e88b6098ab 0xf0c0f0858298af 0x30b413089bc98b3 0x21da62dc7ff17b2) (w 0xa5425d4c5d8606 0x11f418184f4852b 0x3186339847898bf 0xa6c2e5c13f0b95))) (q (q (w 0x119c4788b6c98c7 0x2b1c4ca48f18b26 0x319e2f08c1e98cb 0x13c2432c3f910c9) (w 0xf243934a7194e2 0x5bc1074c698ea2 0x1a1a636c1c318d7 0x15c231ec0930c7a)) (q (w 0x131c2534c6f8792 0x31c60e085a2898f 0x142e285850d0035 0x14360a7814916e1) (w 0xe6a639c48308c1 0x15842af835104c2 0x26361e4898c8737 0xbdc243817f09e9)))) (q (q (q (w 0x31d6296896e82ff 0x262431583610755 0x1b5263bc7790f2a 0x11945294c79838a) (w 0x31ee14384a694a7 0x31f636b83c90d95 0x16aa33fc59b0cfd 0xe1432a41f183e2)) (q (w 0x1c4e2cc871298ff 0x262263bc0ab18ed 0x60c3234c818156 0x321623d85649907) (w 0xeb2643c0930e21 0x241c2d888090522 0x14dc2b04c89878e 0x32361e189b29917))) (q (q (w 0x251223fc47f09e9 0x62c3234c8f84a2 0xeb44c583aa9923 0x324e0e286fa9317) (w 0x1bba64ac1c50e19 0x53405f4c9781ca 0x21c3d540bf83fe 0x326605785a6829b)) (q (w 0x3262589cb1312b9 0x28fc4804c99815a 0xc341df4a3f843a 0x326e264895c877f) (w 0xc4c55b80c70755 0x2a413883ae993b 0x47608e8844993f 0x1b1a06dc0db11e5))))))))) (q (q (q (q (q (q (q (q (w 0xb5c3734ca1813a 0x1094652c6db1947 0x2a9e1a38aa6994f 0x32a655b87f30ec1) (w 0x1ca2655c2d70ef5 0x2ac3944cad8f36 0x8ec5578374995f 0x282460287e09963)) (q (w 0x2abc3c3878512b2 0x30165d5823b14e6 0x2102659c23b06e9 0x32d623388418b6a) (w 0x25a265bc23b0f1d 0x8ec3f084f30542 0xb7416f8aa69973 0x12c3bc87810d4a))) (q (q (w 0x1bc2025c4670b6a 0x1b92553c8f30ec2 0xfb44fa4cbb8876 0x1be265ec21904fa) (w 0x13265fc6c705c2 0x10545f9404d82a2 0x10562088b5882a3 0x327a06dc40d01b5)) (q (w 0x102c48144138826 0x240e2c78b6c8817 0x14f2457c3f1115d 0x105c428453d81e6) (w 0x2d6610b8c2690a3 0x27ba20bc4170fe9 0x103c39b440d881a 0x1fd62cc8c0e8e6f)))) (q (q (q (w 0x2f3a4c6c58b1319 0x103c64e49ef8822 0x280e2cb8a02881f 0x102a5b6c4430a1d) (w 0x162c637440b8b22 0x2df62088b7c8b17 0x28ea457c533115d 0x164c4bb4a3b84ba)) (q (w 0x254e2c4895292ef 0x2632266c17d0999 0x277c65e4407880e 0x1046208898a931b) (w 0x1cb24c5c21716cd 0x146c3764b67895a 0x2fce04e86d8979f 0x2eb2607c3df1169))) (q (q (w 0x22de45b8437158a 0x2b1637a80a10e41 0x183a613c3e30869 0x8744cf45238a46) (w 0x129c0ab82c4933f 0x76c4be8ada82af 0x2462637c5ed0c7e 0x226448c4c9d8646)) (q (w 0x301264fc32b126e 0x29cc5928cb1022e 0x32c619583b6980b 0x7bc65ec09d03b5) (w 0x330e1e587269983 0x2bba662c3570a25 0xfb45774cc78502 0xc8c2894cc98502))))) (q (q (q (q (w 0x33361f783ba9997 0x1bb2667c3ef0df5 0x10c01d4cd18d36 0x31561898c548077) (w 0x86a635c1cb18d5 0x214c5518cd392c6 0x8641748cd29547 0x16d42fc868a99ab)) (q (w 0x15de2bb8c1c8d17 0xb0a0d1c1a315d9 0x17d40054aed90a6 0xd60758034983b) (w 0x145a66bc1a503f9 0xeda66cc083010a 0xbdc02e4cdb8786 0x2ece43c8bb280bb))) (q (q (w 0x20fa66ec279113d 0x130c49f4cdf9132 0x14cc6654ce1842a 0x338e01e82c69997) (w 0x10ba672c52f1239 0x229c1db4ce78fca 0x33a613f83b6914f 0x334a675c38f1511)) (q (w 0xbcc1c8838b071e 0xa0c01c83bc99db 0x33a447040399722 0x238414383b69723) (w 0x33be19088b299d3 0x21aa678c32312b1 0x9e444c45f18be2 0x33d603e882c99e7)))) (q (q (q (w 0x33cc1db836b0585 0xdc2679c419107e 0x10ba67ac3bb19ea 0x33ce5e8883f19e6) (w 0x33cc1738cdf114d 0x33cc6778419107e 0x2f4c5e88419107e 0x20fe13d88988833)) (q (w 0x1f8424584bf1131 0x20fe43e838f107e 0x13d4453c15908c1 0xec420c4bd188fa) (w 0x1f8414f89668763 0x2f4e11987e48833 0x2a1c44c832b126d 0x223c2174cdf8716))) (q (q (w 0x86419288e099df 0x2c9e59387e699e7 0x15740df85191071 0x22ac2884cf78aca) (w 0x289a455c5610242 0x256448e4cf988f6 0x33ee1c8834d06ae 0x33ca67ec25506dd)) (q (w 0xa942504cff911e 0x1c3c5be87289a03 0x16243a44d038e8a 0x244164d058b0e) (w 0xec405583aa905b 0x342602a86d69a0f 0x342e3b086411a0d 0x1e52686c089061a)))))) (q (q (q (q (q (w 0x3843814d0f8762 0x344e070872c9a23 0x1bc268ac0e10dc1 0xec43bc4d1781b2) (w 0xec4641897a9a33 0xf0c2c681e90156 0x346e0aa84f292f7 0x27f24bdc97b0dbd)) (q (w 0x85c1ff49fd8762 0x14c449743ff842a 0x19063208b7c9a3b 0x1de43fa87fb1401) (w 0x1c7a500c3b1120e 0x179c4af4d1f81c2 0x24e22f3c3b105b2 0xa8c4844939837e))) (q (q (w 0x2ac5608d069213 0xa8c153848a9a43 0xa7c0a189089a47 0x349e06e86c49a4b) (w 0x1812180c301086d 0xb444a24d2983a2 0x1fc3d54945868a 0x157422b850e9a57)) (q (w 0x1bb2697c36f1a5b 0x36436c497b92f6 0x2d9e5b3872e9a63 0x1c923bcc0e10ef1) (w 0x23b2699c70105ae 0x2b6c37b4d3584d6 0x241c40483b111b6 0x8e45e84d378762)))) (q (q (q (w 0xdc40448aa69a73 0x1e542e38d37061a 0x1b6c36f8d378762 0x35418080d69a77) (w 0x37436443019a76 0x1f941e183008d93 0x1c32180c97b07f2 0x164c3934d3b8b26)) (q (w 0x2ccc6868b969a7b 0x34345cf80e89a1b 0x22d43e28d3901aa 0x1f941808d3d17e2) (w 0x25ec1e183f107f2 0x16d61d885b48603 0x202439688d30de5 0xec469b890701c2))) (q (q (w 0xf0c469c6db1032 0x10046418cca9a6f 0x179c365817b102e 0x1c7c07281e717ae) (w 0xf0c69b87010de2 0xc044bd83b11032 0x38406c86f281cb 0x1c7c50c87248bcf)) (q (w 0x3942f388d30e02 0xec418088190786 0x1cb45ed893c81cb 0x286669c89bc91a7) (w 0xdc458c807f0a2d 0x1114683830d1907 0x234c2d882cb1432 0x20641e189071012))))) (q (q (q (q (w 0xec44bd80e50602 0xf0c07088d281cb 0x2064072896d0602 0x39636f83b10602) (w 0x20243e08ca711a5 0xf0c1d889070f2a 0x39418088191a2a 0x38416b8be291a7)) (q (w 0x1c04393871f0e4a 0xf0c18080e511a6 0x5ec62f40e58762 0xdc40448c808603) (w 0x241c40483ab061a 0x234e1e183b10156 0x29343f2847d1a19 0x234c40c8bf107e2))) (q (q (w 0x234e072897b0786 0x1b8250cc4bd13a1 0x275c2004a4d87f2 0x2f8e4f58443054e) (w 0x2a3a469c8d30dbd 0x7242d14a8f842a 0x348c1a6840098bf 0x2a3a653c7e51232)) (q (w 0x12f44f58ca71422 0x97c12a87689423 0x2f8e5f184370fca 0xec4379896d15b5) (w 0xf0c48c830d0fca 0x18ac56d86d892db 0x9541b7830d0f2a 0x2a3c1d880d5086e)))) (q (q (q (w 0x25ec1e18be312da 0x293446980d501ca 0xfe4508479592f6 0x1b2a4b6c81917e2) (w 0x10dc37882fb01c6 0x1e5438f83f107f2 0x39446980d512da 0x38e46980e112f6)) (q (w 0x1f9424084451155 0x2ca2072c52d0aba 0x484697834d166a 0x38c072852d0ffe) (w 0xcbc3d5479592f6 0x111448c88d38a22 0x2a3c29687ff0f2a 0x3964bd80e301ca))) (q (q (w 0x120422288d3172d 0x15743ff80e5137a 0x3964bd80e30a5a 0x79c2cb899911e5) (w 0x35468586f10e4a 0x97c5998acd0112 0x15741e187e5090a 0xec43ff81bf0a5a)) (q (w 0x69441781fc8f2b 0x1e545478b291146 0xd3418687ff0a5a 0x228e685871e8f2b) (w 0x82a469c0891a15 0x103432c86031a52 0x1c0439282d716d2 0x6fc451859911a6))))))) (q (q (q (q (q (q (w 0x2ccc68a83b10112 0x1e541fc89bd090a 0x3946218b97061a 0x14b42ae87ff0786) (w 0x76a071c97b01c6 0xe3c3f240e58156 0xd44547839e881b 0xe7e4bd80e3081a)) (q (w 0x1de23cac97b149a 0xfe440c83790786 0x38c4bd87950762 0x524619439f873e) (w 0x111440081a103fa 0x25ec2968b2912ba 0xd4420082a70546 0x1de6071839f0722))) (q (q (w 0x108c2108ca3192d 0xeaa3cac3b10b32 0x16cc05580e512fa 0xec4328863f0cb2) (w 0xde43bc80e58f2a 0xd4459481e1003e 0x38c1cf83910a5a 0x31ba1d5c3c312f6)) (q (w 0xeac36f463f8142 0xe7c1c9897b137a 0xc3469043ab81c6 0x3d409281a10a26) (w 0x174424384a7105e 0x18fa3bcc1e10a5a 0x1de4072463f8762 0x7842968379003e)))) (q (q (q (w 0xa8c153829f0dbe 0xd441e184011652 0xe7c4bd852d0722 0xe4c4de83ab01c6) (w 0x7e4bd80e3073e 0x34d2071c3b10d6d 0xec449040e58872 0xeae06c86fc873f)) (q (w 0x33a35bc34d1989 0x24ca320c3b10c82 0x3fc6394779861a 0x90408084628f2b) (w 0x228e5b3873488c7 0x234e1a683511231 0x1a02490c08b0b51 0x384399465b8cb6))) (q (q (w 0x23661d888d89267 0x7c48c88d30489 0x25ee07b816692db 0x3440dd8169009e) (w 0x180c3c985eb041e 0xec4066497d8762 0x3461d880d0819b 0x108a1b1c3b106c5)) (q (w 0xec406744238762 0x34e1d880d2819f 0xea21d6c3b10759 0xec421243a98762) (w 0x10861d88420884b 0xda21b3c3b106cd 0xec41b243698762 0xebe1d883ae86cb))))) (q (q (q (q (w 0xada3d1c3b10f45 0xec415c42b78762 0xad61d882b48573 0xaea159c3b10565) (w 0xec42e442bb8762 0x238e1d888e28b93 0x23523e1c3b10f85 0xec446148d58762)) (q (w 0x235e1d888d69187 0x1812479c3b111e5 0xec43ba46058762 0x173e1d885ce8eeb) (w 0x241a35ec3b10d79 0xec42c249078762 0x23ee1d888fa8b0b 0x2622488c3b11221))) (q (q (w 0xec43eb49898762 0x26661d889da8faf 0x19e213bc3b104ed 0xec43bd46798762) (w 0x21d61d888748ef7 0x1e424edc3b115b5 0xec43bf47918762 0x28461d88a3c8eff)) (q (w 0x16c2329c3b10ca5 0xec43c045b18762 0x1ace1d886b28f03 0x191a358c3b10d61) (w 0xec45fa46478762 0x25de1d88976947b 0x254a526c3b117d1 0xec463b49538762)))) (q (q (q (w 0x2cd61d88c8895b7 0x3242567c3b1159d 0xec40254b678762 0x2f8e1d88cb48097) (w 0x2102553c3b1154d 0xec465548418762 0x109e1d8842697d3 0x1a2a5fac3b11901)) (q (w 0x132c5e543b18762 0x1a2e5b88c0b08f6 0x227a5e5c62b1a1d 0x223c4b64c6f95ae) (w 0x31de2e3895e98e7 0x299c640c58d0dd9 0x18e41b34c89872e 0xbcc66e8a749923))) (q (q (w 0x1b0c4b74c978722 0x328e68e80f48d87 0x299e29687bf14cd 0x52c2ae88470ac9) (w 0x211e5ac8b47090a 0x10ba644cc8916ed 0x3202653cc89072a 0x14bc653890b1262)) (q (w 0x32263748c89072a 0x28f2454c8a909ed 0x199c49d4a3d8142 0x994159861f118e) (w 0x1fce3f983689277 0x22d43f2889f108d 0x1c52423c3f107ea 0x211c640471590a2)))))) (q (q (q (q (q (w 0x252a644c6e91912 0x1c5a653c2f909ce 0xa3238bc26b0e6e 0xb1c1628247105a) (w 0x2ddc4848402848f 0x1cde02a80d08807 0x2eea416c99f0571 0x32ae4978c850352)) (q (w 0xae265ac1a90399 0xbe464d4cc5843a 0x1e6c3ac8a3299bb 0x2c543ac80ce9a17) (w 0xa6c2714b15813a 0xb743288689084a 0x1584242878885bb 0xf1c21247898aca))) (q (q (w 0x2ccc2444d0d859a 0x347604e80ce8913 0x348619f807b0c0d 0x2c02694c32d11ed) (w 0x14dc4974b018996 0x201640284249a5f 0x52e4ae814b04b5 0x1082260c4c116e1)) (q (w 0x16441c08d0f0f82 0x34de3c985ce8843 0xfe46104d3f81a6 0x180c3578a029843) (w 0x16340f485cf0b6a 0x350e3fd89069a83 0xf62131c2630051 0x95c4654d458c9a)))) (q (q (q (w 0x20d41644d4784ba 0x141c4da83ae906b 0x352618988d8936b 0x2a0249dc93b088d) (w 0x18f26a5c30305fa 0x62c31e4d4d813a 0x353e16582b28c7b 0x3d26a8c313075d)) (q (w 0x15f26a9c8691602 0x14e42b08d55834a 0x35665bf85609aaf 0x1b9a2f8c5f11655) (w 0x164c3754d5b8b2e 0x357e43480f49abb 0x33a33fc67f0975 0x132312c6250f26))) (q (q (w 0xde1628071006e 0x1f1a038c17b0551 0x25a2154cc81101a 0x2af444a82331226) (w 0xf8c1fa87e519d6 0x2064179887d0b9a 0x33ac3f249139902 0x33ae43e83e3108e)) (q (w 0x132c2ae87d301e9 0x32045ce84851ac3 0x13245bf80f49ac7 0x33ac08c8d630436) (w 0x359648982a91902 0x156c6b28b010af5 0x358c10d84c909de 0x214c6408ceb0232))))) (q (q (q (q (w 0x30f2154c9130552 0xaa427a84f3090a 0xaa6640891310a6 0xdbc1ba80810f15) (w 0x16642cb872e8f17 0x3594459878a9acb 0x3594459842f17a6 0x15f2154cc810552)) (q (w 0x14dc67d878b966e 0x85c6408bf11aca 0x2c0415e882e97a7 0xd342bd80f506de) (w 0x48425e885f16fe 0x244c64085370ac2 0x14dc59b4cfb97a6 0xaa46408bd31226))) (q (q (w 0x14dc1a6857c966f 0x359e6408bd31226 0x1cc421d85e91799 0x11942cc872b0e5a) (w 0x2242b081bf0aba 0x359c1b8836f043a 0x33ec22289d7166e 0x244c67585371a5e)) (q (w 0xaa664082a917a6 0x17a615483910f8d 0x244e264815d09e5 0xe3c669821b196e) (w 0x20645f882f30716 0xaa664082a90bd2 0x184a2f4c5930e99 0xbb4173821b07e2)))) (q (q (q (w 0x276a173cc811aca 0xc4c0f380a11582 0x14fc2cc87310de6 0x320409284cb028a) (w 0x18c5d442ed8786 0xbb43a6c131000a 0xaa438982ef137a 0xbcc4298d2f0faa)) (q (w 0xbb66ae82e71902 0x160a4edc5990e55 0xbb43a684cb028a 0xb9c42985371a5e) (w 0xb9e6ae82a91902 0x1324242828d1235 0x96c27984f50076 0x2b062cb874685db))) (q (q (w 0x1c9259bc55d1ab9 0x2ea62cb87190626 0x42c1b480151341 0x9c43be863908aa) (w 0x140433c86950d2e 0x1c943a087390876 0x14645d485970e32 0x1d44078ac1166e)) (q (w 0x246c5a1800b0492 0x25a4146821d122a 0xf0c09285450076 0xbb46b2842f07ea) (w 0xaa46ae815505ce 0x26ac2b044559902 0x1a5659f89688cf3 0x359421783f508aa)))))))) (q (q (q (q (q (q (q (w 0x32040aa82e705da 0x19e2173cd5d0552 0x257449a42ed8242 0x11565ce88530436) (w 0x1eb4176c2ed0af5 0xaa46ae84550a6e 0xb9c6408d5b097a 0x19e62cc872c85cf)) (q (w 0x18f62cc863d0e61 0x2a7a34bc2f30f8d 0x12144cb47ad890e 0x13cc12d84f50992) (w 0x2c044d549159896 0x156c2bd49359902 0x13ba4cbc91509d2 0xaa449a89971ac2))) (q (q (w 0x357434b87ad1902 0x2e742428c309343 0x268443e87e5166f 0x15924d0cc811aba) (w 0x354c2bf4b3f89d2 0xa3414f8ba99902 0x111c243899310ba 0x2e744ae84ef1236)) (q (w 0x24544d087ff167e 0x35741548c810d2e 0x1e2a173cd5b05ce 0x1a5e640853707ce) (w 0x15923c5cb370ff1 0x12146b189a18f5a 0x299c4fa82790436 0x320456a88530f16)))) (q (q (q (w 0xf8c60f4a678d2e 0x320434b8a671aca 0x1cc62cc87308d2f 0xaa46ae869705cd) (w 0x2fc41cb8d6485cf 0x299e2c987428d2f 0x1a5c3c7815d1051 0x1a5e1738257042e)) (q (w 0x2b5640c87ad1269 0x13ac15f811502cd 0x69456a874d01ea 0x22fc26582a90abe) (w 0x1fe41a58a5b0afa 0xb9c1ca83531902 0xa0434b82790436 0x13c3cf80ce857f))) (q (q (w 0x22fc15f84e7058e 0x32041a58b050136 0x9e410d82e7072a 0x48c39842bf8d2e) (w 0x170433a84930876 0x19e422289db057e 0xa04132839514b6 0x12ac1a583530ff2)) (q (w 0x1a5c13c821b117e 0x10d215fcc8105ce 0x206417985c18176 0x1fe41a9857d057e) (w 0x9e410d834b160a 0xafe640869705ce 0xd4c2be85c11031 0xe543e345c19902))))) (q (q (q (q (w 0x2c1415f82bd0b82 0xb9c3fc821b0696 0xafe13c8c810d2e 0xafc5f8889f1ac9) (w 0x30b215fc2e704f2 0x22cc4fa84350176 0x35941f18395077a 0x320417382a917e2)) (q (w 0x29a419b45c1857e 0x1fe44308aef0696 0x320434b82e70552 0xe219bc5c1057e) (w 0x206417983e3122e 0x320415f85c1066e 0x246c66e821a8073 0x254215fc2f3072a))) (q (q (w 0x45461685130a1a 0x11ec22e84610892 0x4c40b343379816 0x13ac22d87ab0012) (w 0x24c4289850f0a1a 0x116e6058c81185a 0x18ec2f581bf165d 0x1cc422f860901ee)) (q (w 0x874160845b0892 0xde423d8c0b066e 0xe43ea82a90e26 0x32041748a9d0eaa) (w 0xb9c429834b06a6 0x357415f87c68b83 0x320415482e70d2e 0xe546b242bf9ab6)))) (q (q (q (w 0x9ec54e821b17e2 0xafc34b82e71902 0x18ec66a89948c77 0x320440c8bf105e6) (w 0xafc01c86970552 0x1a5c54a8ad6922f 0x245c173889f1902 0x1fa42cb86e7057e)) (q (w 0x245c34b82e7072a 0x2b542be47e98f8e 0x132410d83531816 0x35942e0895d152a) (w 0x1a5c1738c811032 0x202a2e0c7e9057e 0x202e36e83130156 0x144c48bc1a30321))) (q (q (w 0x87440585e90696 0x2fc4179803d058e 0x34f410c828d0012 0xafc132863b0072) (w 0x17041ca82a906f2 0xb9c1a983511902 0xb9c154839c9237 0x1c9248dc91b0d2e)) (q (w 0x87440545978b2e 0x1124560855908ba 0xa842cb89310af2 0x2a5431d889f19ba) (w 0x9943f485c11236 0xde434b8039057e 0xe664082a905ce 0x320444f8cdd1ab5)))))) (q (q (q (q (q (w 0x1ac3c742a9885e 0x1740268070857f 0x1761548d5c809b 0x16e402680f104c5) (w 0x132c01c80e703fa 0x2c141a9857d117e 0x33b45de8993051a 0x86454e805d086a)) (q (w 0x3204217834b042e 0xafc414407197e2 0x33b4038839d04ae 0x10d42178c8117e2) (w 0x356a02ec05d0072 0x3204217805d18de 0x1840bd816680bb 0x319402682630032))) (q (q (w 0x13245118a750e9a 0x2b5460584bd03f2 0x132c07a87d30afa 0x35940bf8c811752) (w 0x158402e88190072 0x3d43e9857d15aa 0x35940bf8ba90996 0x320401c805d1032)) (q (w 0xbdc17a8d648033 0x1f4c6ac404d8072 0x3204279817d01ea 0xe46b2817f009a) (w 0x18401b405d9032 0x25a42ae811f09d2 0x17426484bd0aea 0x32046b1878b137a)))) (q (q (q (w 0x35940bf804d0032 0x30ca01bc8190072 0xe46b2803702f6 0xb1a01bc04d0032) (w 0x17627989cf00d6 0x32245ef8abf0dbd 0x8741e186dd1aba 0x1ac16282650466)) (q (w 0x12f44b48259189e 0x2b1c3e2805d07ea 0x6401b87e507c6 0x356c6408039009a) (w 0x642cc87028033 0x12ac4db8636806f 0x10ec11389a513fe 0x182c16a86cc8073))) (q (q (w 0x2df41d7833f083e 0x3d40c98c2303aa 0x1a040bd81770cba 0x10545db81270976) (w 0x188c31586750d22 0x159c227866b0cca 0x135c40c85451902 0x10ec01b826b1aca)) (q (w 0xc640c689b4809b 0x4a4093867e80bb 0x77462c8b7c80e3 0x19ec2d9862b023f) (w 0x1740388bb70cfa 0x14020bfc26b0ace 0x19dc4778833068e 0x1c432a8bb70622))))) (q (q (q (q (w 0x5fc05780ad0b36 0x159c02682210456 0xdc6b284d71902 0xd1c349404d8876) (w 0x19dc41983a5115a 0x4a408f417f8926 0x2b402e40af815e 0xebc0bf83a880bb)) (q (w 0x16a4350860f0622 0x5c11080af00ba 0x199c3158451089e 0x19f433b867b0b66) (w 0x1564243804d0926 0x132427984ef08ca 0xe43898a23051e 0xde464085670876))) (q (q (w 0x9ac40c85451aca 0x7c50d4039806e 0x14b4091896f1446 0x32043ea80390e62) (w 0xe66b288190032 0x21c3d582610abd 0x14b4400850f14d2 0x18f404e87c8809b)) (q (w 0x15f41f7817b0f3e 0x46451189350e26 0x13d42af84c9037e 0x19e401c804d09de) (w 0x20646b2844513b6 0x2b5c569405d9902 0x15d402e40878ff2 0x9845a383930516)))) (q (q (q (w 0x1340438215042e 0x320433c84450072 0x276c6b288190032 0xa7c0aa84a68073) (w 0x2a7425e8c4b15ae 0x359440c8c810072 0x86c12b88a68073 0x46449a857d06a2)) (q (w 0x289c224852d17b2 0x25742e884c91446 0x320401c847b04b6 0xe66b288190032) (w 0x3204400814d0a1d 0x33e44ed404d9032 0xdc1bc84ab134a 0x1f5433c838d0e26))) (q (q (w 0x1d5417e8a9d11c2 0xd4c28787310032 0x359401c8a210696 0x288445f8c811032) (w 0xde6b28c810072 0xcdc121802108b5 0xd2c54e8449088a 0xbf401b8353071a)) (q (w 0x206400c8c811442 0x359401c825d0eaa 0x5e45bd80f48043 0x359440c8c8102ee) (w 0x13c42ac8a1a806f 0x8418482a5006e 0x359401c875504ba 0x8600c8c811032))))))) (q (q (q (q (q (q (w 0xde010889f14cd 0x8400c889f1a75 0x164c44f873c8073 0x22fc4fc405d8042) (w 0x8421684291902 0x8417c889e810f 0x13e42248a26815b 0x2458140af8032)) (q (w 0x68c0c8808303fa 0x2bc2f485130afa 0x226427384cb060a 0x27e41a5835506a6) (w 0x12f40568429085a 0x8417c80871902 0x10b409189f8815f 0x2bc22280210852))) (q (q (w 0x47e6408087097a 0x47c37489a50e35 0x238469e80af00ba 0x2b44fc88990696) (w 0x12ac25e8039006e 0xde400c8c81010e 0x8421682f90852 0x50409d81dc806f)) (q (w 0x1761fa8ab08073 0x21e010889f1ab9 0x18ca056ccbb0dc5 0xdc56b40af9792) (w 0x35740438c8107ea 0x6436d40218042 0x21e17d8434806f 0x10ca010c0211ab5)))) (q (q (q (w 0xea208fc3f901ce 0x89c18982b310e2 0x5fe2ba88a8829b 0x2f720eacb970ab9) (w 0x156c0bf42438f8a 0x8440688b516ee 0x5fe64085370a72 0x15e2131c0090511)) (q (w 0xafe29b82a99216 0x238216acb77085e 0xcca173c4c9097a 0x1343ff4245848a) (w 0x13640c80211902 0x113c1d7822b1931 0x14ac333862b0d3e 0x124c34986770cf6))) (q (q (w 0x64c02687310876 0x276c222833b0a6e 0x121c23d821b01ea 0x32042b38465090a) (w 0x9ac40c85451ab6 0x22d4277422b8cf2 0x113c4c783ae85fb 0x1f942158a128667)) (q (w 0x20444af435587c6 0x189415b439d856e 0x2c14132809b074b 0x2584363441f876e) (w 0xfc43f28485173e 0x19243c98c8107f2 0x357464483130752 0x3541e1826b1ab6))))) (q (q (q (q (w 0x1f942428b9e8853 0x356c02a84290d96 0x10a664083f11aba 0x18d41d780cb06d1) (w 0x1e9c30e861f1012 0x1b3a216c26b044e 0x1b2c189842d135e 0xb2c17f830500aa)) (q (w 0x123c2248429085e 0x13e41ae80210032 0x10a66ad8d5d1912 0x1543688a7d10bd) (w 0x10bc17c82ff060a 0xd561aa86d088b7 0xd540bd8b590fc9 0x3204214845b00aa))) (q (q (w 0x322427c80210032 0x32041218d5b1aba 0x1b321aacd5b0042 0x2d8c17644298b32) (w 0x119449d42ed897a 0x14dc5aa82ed1346 0x53439842ed9a5e 0x19e4222826b0a1e)) (q (w 0xd344ed822705da 0xa8c51085371a5e 0x8400c8c810596 0x356c0bd87d51aba) (w 0x2644398414d8786 0x111410d834d0a1e 0x119424285750cf2 0x24242798c4b13b6)))) (q (q (q (w 0xf0c0a6825b09ea 0x5ec3ea8d5d1902 0x10ec199414d9ab6 0x13405587310626) (w 0x89c10d826b0a6e 0x12142648679088a 0x13cc62589db08ca 0x356c640825b09ea)) (q (w 0x143c398404d9aba 0x1114216830d0626 0x34bc42f89db0cf2 0x1341658a210a6e) (w 0x154214817b029a 0x8464083550faa 0x2882026cd5d1ab6 0x35740108c81057e))) (q (q (w 0xc34115414d9ab6 0x2e5c25584cb0992 0x96c27a84f31896 0x356c01080191902) (w 0x34bc469422b9aba 0x8ac1818a21029a 0x1c4c02a842902f6 0x8400c8c810faa)) (q (w 0x1360268d5d1ab6 0x12142ae857505f9 0x13416a83f10fca 0x35746ad80211902) (w 0x53629b890a809b 0xbe417f88b51502 0xafe1f1822b885e 0x3d41a78d550f11)))))) (q (q (q (q (q (w 0x121c26582e70436 0x6427a84f3090a 0x154214817b102e 0x846ae804d057e) (w 0x288216acc811ab6 0x10a416a8d4b029a 0x357402682bf00aa 0x53664080211ab6)) (q (w 0x288416ac48509e9 0x5ec0a683e70ff2 0x13415f80550852 0x35746ad80211902) (w 0x32041f187c6809b 0xafe2658a42829b 0x32040a6822b0f8d 0x5366ae8d5b0042))) (q (q (w 0x203c4928a470891 0x2ddc3e3422b890e 0x846ad81210a6e 0x2a7a176cc811aba) (w 0x203c4b68565140e 0x1f52181c22b090e 0x188415b871702fe 0x2f7c16580d10b8a)) (q (w 0x15942ba811909ee 0x121c0268a470242 0x53417683030456 0x640108d5b1aba) (w 0x90c3e340199902 0x84640801901aa 0x5f407440199ab6 0x1f145bb84f507f2)))) (q (q (q (w 0x8410b848505fe 0x356c6408d5d0f8e 0x53629b8b76809b 0x10cc64081fb01d1) (w 0x1f1c2178d5b060a 0x5342c1417f8042 0x1f1c6ae802102fe 0x1f946408d5b0996)) (q (w 0x1363e38c81009a 0x15720a6c9ad16ed 0x53427380f50a72 0x2d1c10d414d885e) (w 0x5341fa83f1116a 0x15d43df821a82ff 0x5341f883f502fe 0x357400c87c7009a))) (q (q (w 0x6664080211ab6 0x188421782cb056d 0x33c32085c50786 0x6401b402184d6) (w 0xde0bb8b708033 0x14e411580f50996 0x16d44f9404d925e 0x132c3d68a48829b)) (q (w 0x5fe27785650aba 0xbb60bf848710f5 0x13ca181c94702fd 0xbb6176830302ee) (w 0x34c4123804f0b91 0x245444980890032 0x15f43c589bd069a 0x13a429c8561034a))))) (q (q (q (q (w 0x12f424284c90436 0x15f2123c17f05da 0x91c5bf43038ff2 0x69418189970b9a) (w 0x121417685390ac2 0x1f440ee417f82fe 0xbb61898368848f 0x6ac005832706b5)) (q (w 0x136026817e8357 0x1e7c0bfc019073d 0x13417b82f303c2 0x6fc6458852864f) (w 0x1bca193c04d064e 0x2d82199c019120a 0xd5607a82ef0996 0xbbc42989bd1101))) (q (q (w 0x13419383548853 0x214c29b8120864f 0x1582193c04d064e 0x2a9a1aac539034a) (w 0xb2c21286590f26 0x2243d48bde885b 0x116c21686e088b7 0x10a4181857d069a)) (q (w 0xc9c29c885306aa 0xbcc3cf82ef0032 0xaa2193c04d05ee 0x13419383c3187e) (w 0xaa625e8b60809b 0xc9e250829d1295 0x217469281450afd 0x13436d43558996)))) (q (q (q (w 0x10b61e184248853 0x116e495825508b9 0x1e8225dc17309c5 0x139e2c2814d1056) (w 0x241a274c63906d1 0xac41b4452b965a 0x13ca2adc3af01a6 0x1d64066458385ee)) (q (w 0x6960d289e28b2f 0x15922e0c4570ab9 0x16122e2c55d196a 0x16d435d45e990ce) (w 0x26222c4c4ad0b12 0xb5c353461d813e 0x15f429b88b28c3f 0x14e42684625885e))) (q (q (w 0x12ac47844d181e6 0x11f45a946338a32 0x19ba31bc7e507e2 0x6c423c463b821e) (w 0x19063118d0e8c7b 0xeba32ec15b058d 0x152c595466584d6 0x17ac0498777179a)) (q (w 0x190c41986350c92 0x350c2b946498626 0x19be00c87988cd7 0xbc00781271095) (w 0x171c4c480cf03ba 0x19de48385ef1a1e 0x19e61bd837f0c1d 0xe7233dc40d1381)))))))))) (q (q (q (q (q (q (w 0xb3c307439d80aa 0x324468742cf85a6 0x19aa33fc2270cfb 0x146c359466b83d2) (w 0x5ac0b78c5e8d03 0x337a349c20d0416 0x1041dd4697871e 0x267c15d4041876e)) (q (w 0x1a7e2df861b0e6e 0x241a359c0d91209 0x17a424c46bb8032 0x1b1e06c86f68bd3) (w 0x1c4e3048c8706cd 0x1c92337cd170cdd 0x132c41247178156 0x62c488471b81de))) (q (q (w 0x1d3654e84288e63 0x1e2e5e687ef1465 0x4c23ccc1e31521 0x59c01d8147093a) (w 0xda419e831e8077 0x12fc22a413186ce 0x15bc1a3852688ab 0x16d435781e90cd6)) (q (w 0x15fc0a284a28f43 0xb1c22c803a8947 0x1845f28583058a 0x33a01dc2f702f6) (w 0x7040e181e5186e 0x5340718793011e 0x160e00c85cf0b92 0x30540ed81e30b45)))) (q (q (q (w 0x302463847a98196 0x1ea44c486050f57 0x642e785b31092 0xa1409784a88f53) (w 0x15c02c87a88f5b 0x160c0f281c30f8f 0x16d42fc820d041e 0x73c10545838032)) (q (w 0x64083810d036e 0x1f4e02b8c148f93 0x17523eac28110b5 0x33141ba45d580fa) (w 0x202e47383068fd3 0x1592408c2810ead 0x20662af85371142 0x2a4a178c2f11109))) (q (q (w 0x257a412c0930fe6 0x1bfa3afc1730ebe 0x1c2c383870518aa 0x208c39546ff8e02) (w 0x34645d083648e17 0xbb2411c6bd0c6a 0x2d1439142ed844e 0x21265a286f69053)) (q (w 0x1cee33f873b06c9 0xfda42dcd370f35 0x21c61f980e705f6 0x10cc21a83951171) (w 0x39c438c97510e2 0x22061e48ada90f7 0x14bc0e6c1cd1815 0x133607780f3099a))))) (q (q (q (q (w 0xb1a442c9870295 0x1f92449c2c9053a 0x1f7c6138435158e 0xfac53c47df85e6) (w 0x8f413c82c89143 0x14dc18148a780ca 0xe042114303842e 0x85c1908b049153)) (q (w 0x23c624384f49173 0x28ba484c4810ff1 0x14b428749158432 0x22be10c88ae9237) (w 0x28ca495c3eb1561 0x165430f49358b1a 0x24ee40f8b908c3f 0xb7240fc81f19d1))) (q (q (w 0x164c63542dd8b2a 0x254647e898c928f 0x20fa4b0c21719c9 0x85c469483f85e6) (w 0x25b610a8d2291a7 0x2c524c6c58d1a15 0x16343c5498f81b2 0xbc610b82f08f17)) (q (w 0x6aa4c8c4c90afd 0xd7438941ab835a 0x1c4e10b880a835b 0x2802213c599084d) (w 0x15434f45998b32 0xec62c983b08d3f 0x83220fc7f9083d 0x16fc2fc85938032)))) (q (q (q (w 0x163c5f1480b81a2 0x1a2e079868a9327 0x19aa340c5870d01 0x16545f4458d8b1a) (w 0x19ae1c886968b2b 0x1c4a34bc2f3194d 0x217c19b47138432 0x265634386dc866f)) (q (w 0x2dc412d84cd0d71 0x15f4153853e899b 0x265e3aa87e08d73 0x24ec005499f952a) (w 0x7c3ab89bc934b 0x1d5c55982c4935b 0x26de284836e936b 0xef20f6c1ed1639))) (q (q (w 0x19ee1f1867b16b6 0x23824edc2651a9d 0x27e417c834b153a 0x22406849e3984e) (w 0x2f6c055839c93e7 0xe7636682ab0e3e 0x144a4fcc5d50015 0x14bc69649ff9a56)) (q (w 0x13cc08e84ee9403 0x4765a684bf064e 0x302277ccaf1a05 0x2ac38040bf817e) (w 0x199605586648183 0xe76381839d0e59 0x37e06f82d90b61 0x1cbc399875b15bd)))))) (q (q (q (q (q (w 0x7143a44815902a 0x28be08e89a2940f 0x132451082550611 0x1d22519c4f109ea) (w 0x1aac3764a438b2a 0x30b40a78930948f 0x296e0e08a909493 0x38a533c1c51269)) (q (w 0xf243874a7982e6 0x2ac629a8b80953f 0xd8a54fca9f0e01 0x7a43e54ab3844e) (w 0x128458d84a88f97 0x122c1c7842e957f 0xebc3e781de9583 0x1d3a3e7c3130316))) (q (q (w 0x7740ef81e90316 0xd443aa8ad08e9f 0x1314417853e95a3 0x23c60bc88f0905f) (w 0x288a569c5310035 0x21541dd4ad584fa 0xcac012828706e2 0xa4c13b42879962)) (q (w 0x21565698abe84ef 0x14d40d18b3b0a25 0x24c479453581ea 0x1a9c1688bf8957f) (w 0x7a467b4adf8846 0x7640198a169607 0x338c44a4a1783b6 0x86a58ac23310a6)))) (q (q (q (w 0x1eda4c8c9bd1322 0xc1438947b78536 0x2e6c44c82f505f6 0x325c677471392ea) (w 0x22cc67187e09637 0x2c7611d8959069a 0x2cae23d8ad11455 0x3bc12f8a7d0f09)) (q (w 0x2cb600c814c94fb 0x2cde1fa83f11719 0x1b6229fc53f0dd1 0x2f2c5be4b3b87f2) (w 0x89c21d8922967f 0x2bf62568afc968b 0x26225acc52d0241 0x3743af4b5b8126))) (q (q (w 0x2d860bc8c188ebf 0x12ea098c2290261 0x315439c422985b6 0x1c643a387250e82) (w 0x8a611486c48977 0x1c8c3888b450e41 0x245444c47118e4e 0xb1c01e8aac8e33)) (q (w 0x1cca01ec5cd0fc2 0x221a3a3c70d1486 0x13e45164887800e 0xa4414c84929487) (w 0x44408484508523 0x114626284a28533 0x128e5b882a504b5 0xb5222ac21908a9))))) (q (q (q (q (w 0x1bca5a2c21b10a6 0x2d644d54b63931e 0x33624d5cc2d0ffe 0x48c4ad4b7f8886) (w 0x31224adc32312ca 0x277c08e4b9187f6 0x2e6e1c0877a823b 0x86a5cec92b1539)) (q (w 0xaea5d0ca771a8e 0x29244d542bb8c46 0x12f44dc89a29357 0x1ffc44f839a9373) (w 0x374369439b8a5a 0xc4c3248d068da7 0x2ea61428aea8c93 0x2ba65748b850435))) (q (q (w 0x10825dbc2a90ba1 0x1c2c58844218792 0x532588c72f0e5a 0x1dec5da4bbd82d2) (w 0x14b435c4bb59a1e 0x2f2631c83648d73 0x2f2e49a87590ec1 0x27f42d884db0b19)) (q (w 0x606078818097a7 0xe7c68c854b080d 0x8740278824880f 0x82426c856e8a97) (w 0x6560ca8c44904b 0x27225eec3790eed 0x134c10d8255136e 0x24bc407821b14d6)))) (q (q (q (w 0x11ec2518a23129a 0x2c94276865c89a7 0x86a276c23b14e6 0x2e1454a465d9126) (w 0x8ec161803d0832 0x1d546784419803e 0x26de00f841910a6 0x14524ffc9ff0ac1)) (q (w 0xdc228ac5611a56 0x27fe191852f13fe 0xc8c297851506e1 0x12fc0ab84f28a2b) (w 0x26820abc2e904f6 0xe3464e4487890e 0x33f448c49a1842e 0x1444197886c94d7))) (q (q (w 0x1b12436c52d1236 0x21b461645af8b5e 0x197611d865c90db 0xdba54ac1730d89) (w 0x2dcc28a45c18b82 0x28041b745158646 0x320a5b9ca230436 0xdda5c2c36f08ae)) (w 0x143c289845700fe 0x2f8c2ac8b8497c7 0x24c3d986dc970b 0x5f1c04f0112)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(12,129),(13,1121530463943221474),(15,1094496220117393614),(16,557138303620693416452831789070),(17,116009685147786),(18,118761685926023),(26,554663636047047521131396497552),(27,1121528814205984941),(28,172630640795674),(29,16174932113),(30,8523368657784785199302),(32,990912328638890130),(37,2596455474971368998528150712025120),(38,1139547611097399503),(45,2877773149089082458118),(46,9335169527061703041229),(47,1040445877024596103),(56,307042983687595652805013159942),(67,1013430876665806993),(75,1753239),(76,13577312604388663763017),(86,128658296430691),(87,1544798451580813362),(93,103914654621840),(95,76170444013849974603464852),(96,119860592492571),(102,157232310468630),(103,157232310468622),(104,157232310435854),(105,157231907782670),(107,10470162465),(109,157236672569366),(111,576514084792033297),(113,70372771102752),(114,109416162059945487457017935),(118,222104838832168),(133,891425031574052344718489616454),(142,8892389113699075989684),(143,1139534415279661201),(144,136905573990569),(145,133605831155925),(152,6937420966373134866862590713282567),(161,129206173704365),(165,1121528813870252205),(166,70372502667296),(168,12322888959833724805134),(171,132506923425997),(186,4132304886632550826000),(191,4026990624),(192,131953543487632),(202,67133518578307852735244206269549346856),(209,139102986346675),(210,136904768463029),(213,544759813944144032382082695302),(214,12618554794363924963398),(230,9187577559523089875112),(234,75264635318065312367788238),(245,172631714603050),(246,14020102025498824892461),(248,1842005785652297757),(249,224858516987944),(250,36272091640024608841080881),(265,186372858675272),(271,27506272508047443628711954),(276,13577452226972899704911),(277,9335174030110903435433),(279,30830486416546749686562822),(283,936862535436583047),(289,1139543211977146528),(290,599232500292505204447992463560),(291,157783945461786),(301,1121528813870252208),(305,981897982156300435),(314,32039412254177976394006534),(315,55497418989722276008234279252146061382),(323,8966176086696251818199),(325,599233709292125307270466224332),(328,1630361895557537869),(330,13429788193594314154028),(332,1612345298024603689),(340,9335137998013873062076),(345,1504246261309063238),(346,12322785372643846045710),(347,1504246261309063182),(348,1504246261309030414),(349,1932087675817869326),(351,1139543211641249949),(359,1837530776011939919),(362,1121528812326690992),(366,15200626076826045120544),(369,29017319088589939268976656),(371,76473450488742895968469198),(374,103367400792108542871592982),(376,1040445326866129038),(381,123709286916241),(382,1085497268139466964),(384,132506654941329),(385,1139547609620979900),(403,8707921672962785812686),(409,11806925099258993901600),(411,626472924513770032253898473670),(426,9335137998015013953709),(433,1540279456911474758),(434,1540279456911474710),(435,1540279456911376406),(436,1540278906820018198),(452,4427619445341766123592),(460,1117015867454570701),(461,76473745663670222505738424),(462,579423646275164624718456815648),(463,70372771168288),(466,2951834876848168452110),(468,1558296054712647754),(469,138548935098401),(470,1558296054712582170),(471,1558295504352788506),(472,9335043359741414146080),(474,1058466873409667279),(479,990912328102002771),(488,37783396492986987569217565),(491,1135030266030686301),(500,121510733349021),(502,9298240006267967611082),(507,1121520016233332893),(511,1135030266232520905),(513,623994625882480176606483972252),(515,316950433453469273121094074400),(516,157236673077335),(517,12987052816778052313120),(518,1139534415615697111),(519,856757874586225719177231654945),(520,856689267197407851383156326406),(521,1558304301049856011),(522,12322906976431257542726),(523,396364600662294554),(524,8966158072847431033040),(527,626463856315559594915524771854),(528,4612231007314721300560),(529,12987084341976316444704),(530,12987084341976316379168),(531,4464621025927824343072),(532,1139547611097399374),(534,12987503193784427610144),(552,1139539913509404845),(554,9187564045424532250829),(556,15637995687),(557,8560329705974331482318),(561,127008761372807),(567,36573880323514957748928556),(569,37783396483989687744757812),(571,36271648864101102147436584),(572,891425031574052344718489354278),(575,1085494517749383337),(579,1121528812863619241),(580,8855486620552029077654),(581,9150670557827942711496),(593,1121528813870227632),(594,1058470171139219629),(600,13577366650333038239821),(604,37480722275694266527842348),(605,7505090788874315469965556129333298),(608,9187564045425672847533),(611,1058458625931321514),(614,623997044398305785206686482577),(616,9335174029561348718773),(617,9187573055923462791344),(627,38690090848689662831493152),(628,1932092074401251350),(630,8892371099301170503857),(631,104581381609640746623664220),(645,1121529913650340019),(646,1121528813870096557),(650,75264598438096210235154645),(657,15053106180628721270856),(660,7627107077052457967525339046019156),(661,576524531696025650),(666,626471110239488793536271581352),(669,1139545409590984885),(670,9335169527061702738093),(671,1139547610761625714),(676,63145794043468081231188187460934246448),(677,896294946767257632),(685,7018560560291902968519433935601686),(689,1121530463204868153),(694,114852565094406983399596124),(699,9335137990317962666160),(705,5301993504),(706,3473536),(708,563013732679901244),(709,14020088509750865256508),(710,8389492828),(713,175925887369248),(714,508960090113040416),(715,176473763954710),(716,4612231007314788188192),(717,213856219643910),(718,8486466158039661658246),(719,216055242899462),(720,218254266155014),(721,213308745809960),(722,220455571390504),(723,222652312666118),(724,224851335921670),(725,224853617901608),(726,3449143),(727,5313225305311360450592),(728,576514084792041504),(729,3547451),(730,3383424),(732,10470252679),(733,3481873),(735,3383583),(736,75264635322574959376261330),(738,136904768684200),(739,3514655),(740,70370891841550),(741,33853944816841031007215656),(742,972895730972352647),(743,3539072),(744,1139543212648366288),(745,3187043),(746,120960977133715),(747,3186983),(750,3910907925650737283078),(752,9335174029561080512725),(753,3383607),(755,15033663521),(756,576519582752784426),(757,3547447),(758,3383611),(759,3416379),(760,4280162589091381608474),(762,129207784136843),(763,130307833077937),(766,3088705),(769,3547457),(770,70372502683670),(771,3099395317538511470598),(772,12618090910408166268998),(773,218258695880776),(774,222656742391880),(775,224306009833544),(776,3187015),(777,76473745650166570851860680),(778,1666395641519685651),(781,3383631),(782,576510782230208534),(783,12987016787981637378080),(784,3481935),(785,3514703),(786,76473745582604879591497916),(789,3514715),(792,3383639),(793,931042139757982528365619109949),(794,3449175),(795,9335137995815923720368),(796,3514711),(797,33853797224871843798065196),(798,7302553858654636807933865931202600),(799,124830593980743725642907677),(800,2744448),(803,70372771119130),(804,544998783005188183),(805,37480131907821365445066780),(807,175930249510960),(809,36574286156395326617550880),(810,213310893555784),(811,170430141235250),(813,2990435),(814,8523364152535823220878),(815,3285347),(817,224308023345251),(818,1558304301049856079),(819,3449191),(820,9335169527061367455956),(821,9335110970919221928151),(823,1441271737995706424),(824,1625868191467806792),(826,3416427),(827,316944991036575539722748903442),(828,1837521980254511180),(829,626472622208456088110457610394),(830,576509136654090262),(831,4722830402015615115286),(832,563016481593196636),(833,33853944816845430664527916),(835,157236001505306),(837,75264561580636857687212205),(838,4722803380417313587217),(839,3383667),(840,3416435),(841,117277610995353480843231249),(842,5132029055486026288220689879654604),(843,72846451650959024357851345),(845,563003285842886688),(847,124829560836967660374982673),(849,70374650470470),(851,12987084341976047943712),(852,1040449725315760270),(853,563003285842821152),(854,1824024375511933004),(856,563016481593065532),(857,175930450837533),(859,133605495578802),(860,1139547611231527100),(861,416),(862,3440768),(863,114363102478407),(864,38689869442725882091987023),(865,616567590146571189319584022696),(867,128653330300961),(868,113259361976353),(873,131951059927073),(895,7505090787060779112545627602010162),(901,8634112177563386011744),(904,59487983428382150590640564383324520527),(905,1013428124397052049),(906,69521130293702676906770446),(907,131956025983003),(908,8892389116998886039767),(909,9335169526511208628397),(920,70376462041114),(923,1288072926284922897),(925,6937183316949163393809462680215574),(931,74962256262181963698995232),(934,9335174030111171772494),(935,1414268837700124698),(937,12322934001327489499206),(938,14832836817),(939,113813011112078),(940,2629919),(941,9150621011627119288416),(942,13208413754460270542886),(943,4722875433062274121745),(944,157236269940758),(945,10552654622724272693270),(946,113813212446865),(947,3449209),(948,1094503917638443206),(949,193520556769360),(950,13872496542763753201752),(951,126458467762203),(952,38689205292379183065022486),(953,3088695),(954,576527280542253112),(955,188022394642514),(956,972895727079022663),(957,576514084523606048),(958,3481959),(959,4722884455657577693222),(960,544999334170386520),(961,1058466873409683663),(962,1117024664621293736),(963,9150666051479267770566),(964,9187564034978970435768),(965,563013179098267670),(966,76472860111866094232944800),(967,977397681265098894),(968,563012083009781840),(969,3547423),(970,136904701427881),(971,131951865233469),(972,224857711681585),(973,157236269940750),(974,157236673077262),(975,15033565217),(976,112434824153659314663161908),(977,124523824041332732282142752),(978,170432422887462),(979,100949254004974105169363023),(980,1623493640064728121350),(981,256729370700505094),(982,129207784562827),(983,2629947),(984,563003283493765162),(985,1040449725315334286),(986,27506272503542194532073478),(987,32946770778245046251094044),(988,1139547611231568050),(989,1139543212648317130),(990,1085491219751624864),(991,1121530463808848073),(992,3514721),(993,3579082729847909646368),(994,1085491219751575712),(995,355808562502696975),(996,11807312349999518785568),(997,4722929492202868834336),(998,3910943954999190028298),(999,4243161012353009795098),(1000,2580767),(1001,213860313391119),(1002,1058470171944542347),(1003,4722929492202801938461),(1004,8265136760946588352608),(1005,3099395317540793450536),(1006,1013431426891784399),(1007,1139543211977072800),(1008,1040449725382910154),(1009,986406530055225478),(1010,139103322218696),(1011,1094495120471548102),(1012,100953275899617767240359950),(1013,113260167282715),(1014,4464634531777025081376),(1015,2629943),(1016,94909679945352030904270908),(1017,1292580927314640918),(1018,6510051384),(1019,2547999),(1020,139103053766856),(1021,3416445),(1022,136354475016249),(1023,1139547611231617208),(1024,1139547611231699122),(1025,1094504467595583658),(1026,12359895043470191624224),(1027,1139543211977187537),(1028,3416411),(1029,270242368068960270),(1030,9335174030110500782264),(1031,1139547611231748312),(1032,1058466322848489614),(1033,132506923581613),(1034,113648177709826071799431264),(1035,1139543210634641553),(1036,9335174025161289031864),(1037,132506654916777),(1038,68009899709672679297040544),(1039,990912328639283339),(1040,16912711741),(1041,542264285573855104046893105174),(1042,7708107969703015840642138135560248),(1043,126454307012635),(1044,916146359274931756155043266610),(1045,3481969),(1046,100953275899579284265820174),(1047,9335174031210683383981),(1048,3763370002409312280582),(1049,3449203),(1050,8634058125027579117706),(1051,9298244509318241452204),(1052,4612208486565724749856),(1053,986406530055766216),(1054,3039543),(1055,74962293205220159091564751),(1056,576527279736946744),(1057,113812742193233),(1058,98967926169768),(1059,9335174031211086225629),(1060,916146356987535491015058538524),(1061,1918659564040838266886),(1062,136355146186809),(1063,2031673),(1064,391843957262516238),(1065,132505379938511),(1066,9187573052624592257192),(1067,1058466322848465038),(1068,72846488503903778604712080),(1069,70374851346446),(1070,1139543212648317098),(1071,1139544862318485724),(1072,1139531116342493384),(1073,1117027414004408500),(1074,1139534413400612981),(1075,3481963),(1076,139104060407989),(1077,172631043571738),(1078,9335174031210079551703),(1079,1103514963975757970),(1080,1121520013012082833),(1081,13355960682153647882282),(1082,8389017642),(1083,1085497268072218825),(1084,139104597278893),(1085,136904298438801),(1086,1085491220020134095),(1087,1058466323049865370),(1088,4722929486155488092192),(1089,14020088508102268911676),(1090,9187573055923462873261),(1091,8966153565948462940307),(1092,1094495120404332698),(1093,27447746566),(1094,968390482010407111),(1095,123709890977992),(1096,1013430876934209680),(1097,113813212414094),(1098,1085485721589465289),(1099,139102785249468),(1100,123709622509772),(1101,968387729405624455),(1102,116562259968199),(1103,136904298930380),(1104,9335142492817743012045),(1105,9298240005718076661856),(1106,9298280542513307254996),(1107,986406529787338887),(1108,106390195037559124419862560),(1109,1121530463943147736),(1110,921139219441970303187357958226),(1111,9335147007963584798933),(1112,9335151511563212128460),(1113,123709286916303),(1114,132506252378321),(1115,614088989948012807706455433376),(1116,1139531116678127770),(1117,123709823721632),(1118,139104060407869),(1119,139104060383445),(1120,977398780709625990),(1121,12987016787981636993041),(1122,1094495120471548054),(1123,133605831188693),(1124,1094498968963555482),(1125,1058466322915647686),(1126,118211594494102),(1127,1094495120403939478),(1128,124807925784691),(1129,1035949424760234190),(1130,562977442956976142),(1131,563016481593032760),(1132,576511335945879578),(1133,4722848418613416312911),(1134,27506161805062804009533446),(1135,1121520016703504534),(1136,8634067138824709456076),(1137,252229069071106062),(1138,1441220603993653277),(1139,8855450584058294812829),(1140,9298244509318241820880),(1141,916185041101089603360561643547),(1142,13356005721448725102666),(1143,32342381650910976496230442),(1144,136905372598441),(1145,157232310493206),(1146,64987548258139110620332170),(1147,1040449725517127830),(1148,12765709902292852490266),(1149,35063091961364546388115530),(1150,1139539913509396685),(1151,1139539913509298381),(1152,13577312604388730871887),(1153,13577348635934797389872),(1154,1441222253261094941),(1155,3408000),(1156,9335174025712856965339),(1157,9187577559523492823249),(1158,76171292834334579537576138),(1159,1139544312226996437),(1160,70372099964954),(1161,1139543210836205711),(1162,1085496718383653069),(1163,139102986330258),(1164,8486475169637500305608),(1165,1139547611231699154),(1166,75264635363109005894017224),(1167,1121520017039089872),(1168,224851671465990),(1169,13208413754460270772294),(1170,1121523315976634537),(1171,65894353303314524758671559),(1172,73450914556265487358607560),(1173,9335169527061702992077),(1174,127008761307271),(1175,1121530463808970968),(1176,1139547611231781084),(1177,136354475212833),(1178,175930249510944),(1179,1058469622188753101),(1180,940909693458729988909940834361),(1181,1053963273782313099),(1182,190221686366282),(1183,1139544861982859464),(1184,9298276039463033012434),(1185,61147003124512628533347499552801423432),(1186,2434178864865358158090130040651828),(1187,1441218403963764753),(1188,27506272503543844001349638),(1189,8707921672962785788108),(1190,9187573055923462799573),(1191,1139544312227045589),(1192,8929282601847367581901),(1193,563012083009585200),(1194,100949475365906288218857546),(1195,98416425255046),(1196,1040450275608510671),(1197,8966135551550423122054),(1198,1121528814205984976),(1199,1288072926284955665),(1200,75264598469620858474914005),(1201,76473708761179823231574216),(1202,133605831123122),(1203,70730683825120790760251596),(1204,8634058125577939419334),(1205,4612194982365254516768),(1206,1117025214175879373),(1207,9003105606939157643476),(1208,4206335084793312657414),(1209,1085491220019650705),(1210,123708816728209),(1211,8120565792),(1212,186368428949510),(1213,96768432914471),(1214,15975646050141627219990),(1215,32341865070008871216832552),(1216,76171514199766513923891408),(1217,120960976576539),(1218,9187573047126564462797),(1219,9187573055923462873297),(1220,70370891874326),(1221,1008923428546789520),(1222,562999984958734350),(1223,576487142528786446),(1224,9335137985368885264541),(1225,544997684231733304),(1226,157244524331034),(1227,8523391176882903441610),(1228,1504253408134668358),(1229,940873120095320660024565923891),(1230,76171182131347190535807180),(1231,8523391176882903441608),(1232,9187573049875075080398),(1233,76473450479738995181469900),(1234,8634067138824708964486),(1235,972895731106144394),(1236,37783101318056363772248104),(1237,1139547611231650008),(1238,626471110276386791330766102670),(1239,75264524642109967228846280),(1240,118761684885527),(1241,1139543212648267957),(1242,1067469673812541582),(1243,8966203114341464228055),(1244,76473450479738995382894798),(1245,34457559077345613054541842),(1246,139103053611165),(1247,136354476007629),(1248,9335169527061367455961),(1249,8929206035155875692742),(1250,623997044324487282614945054891),(1251,1085494518957547718),(1252,1085494518957662409),(1253,1121523315976626377),(1254,8966203116541158547657),(1255,132506990485703),(1256,132506990485680),(1257,76171477315286115515269330),(1258,1094504467595583690),(1259,1139544311555875029),(1260,1139544311555596466),(1261,1504317188130594886),(1262,1094503917571096746),(1263,1085496717980950733),(1264,1630361895557636173),(1265,626470505961059946005140193440),(1266,134702188298408),(1267,3763315956463528132614),(1268,127008761258150),(1269,73450951463264434129682638),(1270,1040450275608019079),(1271,4722776353871411855374),(1272,1139543212648243401),(1273,157240296472590),(1274,8929215044004330766538),(1275,8929282601297611768013),(1276,990912324679319686),(1277,1441220608356393001),(1278,8389001248),(1279,1121529912375304405),(1280,75264598429080764441837767),(1281,940931148534689195368192213052),(1282,1085491220020125856),(1283,136355548889145),(1284,8929264583050610270409),(1285,9298244509318174744777),(1286,1666466566462398514),(1287,111838699131638170830815314),(1288,576524531696156754),(1289,626470808782878213465190285513),(1290,116008611340426),(1291,94904587819736584939773992),(1292,1139543212648112304),(1293,1139544862318362829),(1294,1121523315238314134),(1295,1085496717980852429),(1296,132505379938449),(1297,136903762043084),(1298,1121523315976560841),(1299,8560329705974532849870),(1300,9298280542513307295960),(1301,76171514204273961841959128),(1302,9298280542513911234761),(1303,76473450479738995181469876),(1304,1139539913106604205),(1305,626470506219332373586554446000),(1306,1094495670428213395),(1307,175930249445408),(1308,1765467132310904838),(1309,1135044011537080521),(1310,3394610777814605316125),(1311,911193692718559914615343013959),(1312,616566986089566322167060824244),(1313,9298280541962477576307),(1314,1139539913106366621),(1315,1134960438518874144),(1316,1139547611231649965),(1317,1121520016703463627),(1318,28455182449),(1319,139100905865373),(1320,213309349855272),(1321,132502963167313),(1322,9335174031210750632136),(1323,9298244509318174679241),(1324,1139547061341700269),(1325,224857711648817),(1326,130306826453197),(1327,9335174031209609765079),(1328,1139541011611418792),(1329,986402131404865678),(1330,1139544862318100653),(1331,175930250043424),(1332,76473745663681217957617864),(1333,8486475169637500330190),(1334,10134634635),(1335,623994928667413969166757707983),(1336,76171514199765411257778348),(1337,1044962122311327951),(1338,8486479672687237652682),(1339,1058466323519676623),(1340,576522878737186833),(1341,1058462474557808840),(1342,76473598076213430681436333),(1343,1103511116020621519),(1344,9335174027361318961352),(1345,1121523865060548665),(1346,986399382491603098),(1347,76473708765686172778922184),(1348,8929206035155875651785),(1349,1040445877025063113),(1350,14020088512500852293692),(1351,1008927827197239452),(1352,224857711607857),(1353,157236001505294),(1354,9664602161),(1355,1121529913046376658),(1356,9187564043225576104141),(1357,1058460275534569670),(1358,1139543212648243404),(1359,9298140911124588765262),(1360,157236270391328),(1361,5132063720829772909830683879964879),(1362,3910984486844402581510),(1363,1288149350664634390),(1364,127007486197895),(1365,1630361895557480459),(1366,8523368657784717525126),(1367,9150666051479267909830),(1368,1139544311152943261),(1369,12618036865563303231567),(1370,1067467474789310662),(1371,12618090910408166268950),(1372,9187568539678377894089),(1373,37783396492985339107278880),(1374,8966090515553747280019),(1375,157236001505309),(1376,614091105974079552172769075408),(1377,8966104026902922125513),(1378,1035947771532460059),(1379,9335137988668561154249),(1380,1139547609419415733),(1381,9335174031760506552529),(1382,1139547610023592096),(1383,70372771053594),(1384,1085495068377948360),(1385,1121529913650462901),(1386,9187537015030876397771),(1387,76473745654662473696542925),(1388,1135041812513890484),(1389,4722803382617142648864),(1390,74962367014719950362837190),(1391,1010265462251925877840346210336),(1392,14020102025498287898653),(1393,1441220608355901472),(1394,14020966716625668972576),(1395,123709890822301),(1396,1094503917571219660),(1397,113813011087499),(1398,1085484072322023622),(1399,120960977551507),(1400,9187564045425740357849),(1401,127558852821161),(1402,1013430876330262673),(1403,3506273),(1404,7674741838959682371724),(1405,7600761199081552486428),(1406,13577366650333239771216),(1407,73450914551754191149842636),(1408,1139543210836074669),(1409,9187523502576551821344),(1410,1139531116342476954),(1411,127008761233447),(1412,1085481323207401670),(1413,616564265231168433073143726102),(1414,69520208307842441641312390),(1415,139103993348269),(1416,7342856270845887814182767992504394),(1417,5050916749743348250800121921994896),(1418,8892299034010014261387),(1419,133605831139541),(1420,133605831098514),(1421,616566985831266862540575596744),(1422,69823768112992283472289931),(1423,1094498968963571890),(1424,1094498968963571858),(1425,1040450824424702118),(1426,1040455773166624934),(1427,73450766923757856256327884),(1428,76473561110659443088392348),(1429,76171514204273961841959112),(1430,3758489632),(1431,170432020283430),(1432,977399330801049742),(1433,128107534688406),(1434,4722803382066446860314),(1435,9335174025712856998109),(1436,1040450275608436886),(1437,139103322218524),(1438,1121528813870399654),(1439,4722848418613416288282),(1440,8634058074443668545626),(1441,1049465171377447046),(1442,9187564032779678744752),(1443,1121528814205796553),(1444,73450914551752541345202310),(1445,1139547611231772898),(1446,129207784546474),(1447,1094503917571063974),(1448,1094503917638443174),(1449,1085495068646342832),(1450,1139543212648366256),(1451,37783396502000237560561704),(1452,1139547611231617193),(1453,70374582911002),(1454,132503232192680),(1455,16174710961),(1456,1139543212648358057),(1457,67705601859083763246571534),(1458,1058466873409249419),(1459,70376462188570),(1460,12987016787981905813536),(1461,1094498969366208720),(1462,1099011915513651410),(1463,179773641162792),(1464,1121528814205984944),(1465,75264598429080214484648136),(1466,4722848418062922276878),(1467,1085491220020134100),(1468,1139544862318485692),(1469,1139547610761887925),(1470,12765628834750780792858),(1471,1094503917570711699),(1472,1139544860908757149),(1473,1121530463943221479),(1474,75264598438096210168004755),(1475,136904701657257),(1476,65894353330339971014918343),(1477,8892398125847945208020),(1478,1121524415823773900),(1479,1058466322915647630),(1480,1139544310683238557),(1481,123708951314577),(1482,136354474958935),(1483,8597218685024632193230),(1484,123709823844433),(1485,4722911471756710117408),(1486,76473708765689471984951513),(1487,1085495068646342801),(1488,1058466323519627468),(1489,13208386729564038815782),(1490,1058466322848104590),(1491,9298194954321929101383),(1492,129206509420683),(1493,9150666051479267508390),(1494,9150598488137800417440),(1495,1823999081979174918),(1496,9298240006267967209642),(1497,1139544860908748956),(1498,4908897787115657044928363512463382),(1499,9335137998015416565948),(1500,9298244509318241714317),(1501,1135041812513841332),(1502,97315369451552),(1503,113643749955257346237980728),(1504,1099011914909573335),(1505,1094495120471548039),(1506,4169342504813331906609),(1507,136903225057464),(1508,1932092624492707862),(1509,562999984958734358),(1510,170432020283414),(1511,138546586230899),(1512,1085494517749588166),(1513,4722929494951983808544),(1514,9335137981520594567344),(1515,14631010331),(1516,1139547611231748280),(1517,8265123242997524987979),(1518,188031051685970),(1519,1753111),(1520,134702590951592),(1521,127007484731407),(1522,1085495067438088337),(1523,1094495120404390089),(1525,170430141235238),(1526,1819518574713471015),(1527,1237131),(1529,1277979),(1530,70374851346454),(1531,1824026575072108616),(1532,1837537373954220104),(1533,36271648864101102483046444),(1534,1324114368224616471),(1535,1914089222441812010),(1536,37782510950181810334679046),(1537,309521583996843517607345029160),(1538,74962330121229603585056975),(1539,1058466322915647623),(1540,26105569286),(1541,1121530463808970936),(1542,1121529913650503849),(1543,1085491220087267537),(1544,1085496717511073962),(1545,8966135553199758000274),(1546,26105536522),(1547,96768164479019),(1549,34155733450810477590773809),(1550,1058470167649075334),(1551,1013430876934668495),(1552,1139534413400637597),(1553,921139219441970303187357696050),(1554,162181455118376),(1556,1121528813467697312),(1557,1139543212648267893),(1559,176479334268954),(1562,234211372563619850),(1563,234211372563652614),(1564,9187564039926302974112),(1565,1121520016233693344),(1566,1139543212782420168),(1568,61479310120983581885907971940762877992),(1569,1139547611231772903),(1570,8195009592078595304595239553302568),(1571,14161445043),(1573,1139543212648169648),(1574,1085491220019675281),(1576,9335174027912148689113),(1577,224855429701647),(1578,111829881547431942942285874),(1579,1139543212715114672),(1581,9335174031207529119901),(1582,1085497268072161425),(1584,1010267275345448851108805279782),(1585,33853944816850376856051752),(1587,626472924366146536769786151119),(1588,9298276025712023183453),(1590,1441222252254461969),(1593,69521536658088626178605256),(1594,76473745663672971553325268),(1595,1932087672998936593),(1596,136349105987600),(1597,1062978719373934731),(1598,9298140877039728304144),(1599,14315218390085811142728),(1602,1121528813870317752),(1603,119861129461783),(1606,1139543212647948381),(1607,297140974715045566830726447156),(1609,136349911293980),(1610,136353266909241),(1611,75264524637605818181296335),(1613,9335174030110903369933),(1615,601709891971112877298493800648),(1616,85771570864144),(1617,75264598474125007253766312),(1618,131955220553809),(1620,4243161012903637942294),(1621,76171514204273961841918163),(1622,10552672637123050078222),(1623,138553095847963),(1624,1094495670428688586),(1625,1040450275608486038),(1627,8523373161384681005198),(1628,596757829619378413292138127536),(1630,172627352502301),(1631,8855139796093801996316),(1632,172631714578461),(1633,9150566911255912357917),(1635,1058466873409659027),(1636,76171182131347190535807123),(1637,1139544310817661106),(1638,1139531116342124698),(1639,9335169515515353694236),(1640,1134960438518939680),(1642,76473708761179823164465352),(1643,103916265373852),(1644,133605830647955),(1645,120410617757789),(1646,9335174030110903509197),(1648,1139544861915750605),(1651,1139534415280079048),(1654,76473450457220447221768399),(1657,8966171583096624423118),(1658,990912329042026706),(1660,75264524642109967430238414),(1663,73450877631245545411035336),(1664,1058470171273437386),(1666,136355549028477),(1668,1134986279256711183),(1670,106390194929469433955590176),(1671,3506304),(1672,123159127375905),(1673,128657893703713),(1674,1835041),(1675,119857237147681),(1676,576514084792107040),(1677,132506990543019),(1678,157232310493198),(1679,123159932780577),(1680,28110587807869520008265734),(1683,1179681),(1684,8523382168583599734931),(1687,9335174030110903435477),(1688,1277985),(1689,8855419053355559501905),(1690,109412398870107956041179215),(1692,1085494518219407561),(1695,70370489188366),(1696,563016481458847816),(1698,123313975794438577060413468),(1699,1058466323519627465),(1700,4722884447410435317786),(1702,391843957262516253),(1704,12765664862997775466522),(1707,1139547609688113333),(1711,1139540462862172328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2333052,get4 s2333052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2333052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cfe3968b3f0e05 0x13f43d0c6a10f41 0x7ac24a88751522 0x16cc5268867095a) (w 0x2fa60f485890b9e 0x6e23d0ca910f41 0x61449a8647018e 0x173c2f586030382)) (q (w 0x2ac1ec4bf183d2 0x62c43582df1982 0x2a443d0864d0c1e 0xa5c0f485cf0b66) (w 0x13821eccbf10b1a 0x21d45f484fd191e 0x219c41581eb092a 0xd1c2e785b3149a))) (q (q (w 0x163414b81e90b12 0x9444bf41eb895a 0x13840e1829703d6 0x2934415864f12a6) (w 0x16241a385cf0c06 0x7ae256858d03d2 0xd8c3868c050db9 0x188c24884fb0566)) (q (w 0xd9a248c4f90c72 0xc6c2d382b9001e 0x23b41d1807b04e6 0x11a439e84910a0e) (w 0x188c307824f04a6 0x29344338d0f0c72 0x135c68289070d22 0x16340f48589068e)))) (q (q (q (w 0x18bc30c8129095a 0x278421d8476849f 0x219c26e824f0422 0x1e84548858d149a) (w 0x3b426b8d05095a 0x1e42127c17102da 0x21ac224824f07b2 0x2fa43d084f90316)) (q (w 0x34142e785b303d6 0x7a42c4834709ae 0x2fc43a184ad0b1a 0x30220f5c4d71a0a) (w 0x14e06880cd00a6 0x194a127c0e70e25 0xf6626c84db1806 0x223a23bc12716ad))) (q (q (w 0xf8661483e11872 0xeba248c2bf01e9 0x18ac052898900f2 0x11c14644db9a1e) (w 0xf0c40282b6808f 0xa361e083bb04ca 0x994328842d076d 0x26c06783a50b7e)) (q (w 0x1f4468e428d851a 0x15dc42f43a59982 0xaa650c82a8885b 0x137618a808d0ab5) (w 0x7cc2c4819b073d 0x11ec4e2419b9522 0x13f6694800a89f7 0xb22154c2a91895))))) (q (q (q (q (w 0x156e140823d00ca 0x263230cc2351611 0x744302465380aa 0x1c4e00c8989073e) (w 0x7fa402c21512c5 0x99447541ff8a1a 0x33341f7830d077a 0x2a1c5e787809057)) (q (w 0x113a475c6eb09f2 0x25042c284390efa 0x58c25349538ace 0x1ba44a986ed0986) (w 0xdac371846711d6 0x2a6c3f082c5043a 0x22641c7837904f6 0xe44375858f0716))) (q (q (w 0xdac55a48eb8db6 0x1e0428c850f127e 0xe2c459889906f2 0x33b4373838f088a) (w 0x1b8c1c886eb0db6 0xde4427899292a7 0x25fe1c886eb12c7 0xa844bf848b0dcd)) (q (w 0x22cc44c838f0722 0x2636371838b0db6 0xe441c5836b1281 0x22cc4a9898d0586) (w 0xb0e222838b0db6 0x16143be86bf1245 0xe2c36d88b30b1e 0x11ba35fc3910dd6)))) (q (q (q (w 0x15bc24a8199026e 0x1a9435788670a9e 0x28442da8585067e 0x146c2c388d70d02) (w 0x335424586ed0956 0x1b8c21d86eb051e 0xa844e086ec9283 0x1e0435f851b053e)) (q (w 0x1ba421d89410dce 0xe3c1bc86e30586 0x22cc44c83910dd6 0xa7e372838b0db6) (w 0x3014592815b1971 0x32dc1c884f90892 0x22cc14f87e104f2 0x56e44c86db0716))) (q (q (w 0x32dc0aec15d1971 0x22cc14f87e104f2 0xb0e44c86db0716 0x142406a89f311ed) (w 0x23b4376893f103a 0xb0c3738aaf0872 0x173c2c2879310ce 0x8ec372838f0722)) (q (w 0x32dc02782a104ca 0xe2c459829f0fc2 0x56c37488990db6 0x25b441f415b8032) (w 0xa7c47586e6853f 0x22cc0ad827b0fc2 0xe2c44c83910db6 0xa7e4bf86e282b7)))))) (q (q (q (q (q (w 0x22d44b684bf1581 0x22641c8829f0dce 0x554401429f8716 0x16d43524155897e) (w 0x1bb428d85870a9e 0xde40aa86e9150e 0x11941c886eb071e 0x226425f84f3122a)) (q (w 0x55614f838b116a 0x1ba40fbc1f70d61 0x1bb436c89eb0587 0x1f94573888f054e) (w 0x174c50745098786 0x50423985a30622 0x7cc30741418a36 0x6640a08681079a))) (q (q (w 0x4442c786bd1066 0x18340ca414188e2 0x15bc1e684b308e6 0x1abc28d81410ae2) (w 0x163c35e88330b6a 0x2aba088c4710222 0xc341b585010872 0x153c08886df126e)) (q (w 0x16d435e86a51066 0xde4374851b11ae 0x112c2478899051e 0xe44375858f053e) (w 0x274a088c1550dce 0x159c0888add06d6 0xa7c1c5838f0722 0x213c3f6411182aa)))) (q (q (q (w 0x784193843501aa 0x15fc33584430a32 0x1bb45438ce10986 0x14241c583790222) (w 0x1bac0ad82ab053e 0x4461c788990722 0x14640a0c32b0fe1 0x12ac17e41558dd2)) (q (w 0x16242b784650dce 0x50437441958a9e 0xde40ca85190a36 0x223c1c886eb0716) (w 0x1a942e785b3071e 0x44437285b50d5e 0xcac582414183d2 0x6561c783910cf6))) (q (q (w 0x213c0c581550ee9 0x173c2d986eb0c8e 0x93c11486e682ab 0x15fc36c84ab0992) (w 0x1a240aa81e103ce 0x22641c883790b6a 0x26c1c7888f02b6 0x640a086ed032a)) (q (w 0x87431084148283 0x163c16d87870b0a 0x213c1d8415589ae 0x15436241958dd6) (w 0x10d416582fb056e 0x1614310819501aa 0x9ac1c5839106f2 0x1b940ad81410dbe))))) (q (q (q (q (w 0x641c787e50222 0x7ce12786c4832b 0x7a4114c84f073d 0x1bac0ca86ed0b0e) (w 0xa7e50280d50722 0x2b9c20c82c30db1 0xe3c45a829f0786 0x5041c886eb0716)) (q (w 0x39214fc1950dda 0x161c2c2815510ce 0x1f5c36c824f0d8a 0x161c14f86e7095a) (w 0x1b7c13581950dda 0xe44375838f0282 0x3960ad81110dca 0x1b9a0a0c51b0b11))) (q (q (w 0x1b8c1c886eb12c6 0x62c281415581ca 0x146c35e81959066 0x10ec40286ed0b0e) (w 0xa7e37586e30dd2 0x15c425583c31581 0x22d42c381e90ade 0x16d435781550716)) (q (w 0xe4437580e50b0e 0x35442789348587 0x14645e0801f140a 0x161c2e786030586) (w 0x1bac22282ab0dda 0x5541c588b5053e 0x444372815b01ca 0x226440283911132)))) (q (q (q (w 0x55445a839101ca 0xf0c50240e58716 0x7a449a857101aa 0x1abc3758587109e) (w 0x161c2e785b50c06 0x29aa088c6eb0dda 0x21f42178b770646 0x144c03f809482ab)) (q (w 0x39419588c51786 0x2b8431f86ae82b7 0x2b9c25586d903de 0x1b7c1e185870916) (w 0x14640ad801f05e6 0x44428d86e902aa 0x7be07286eb0dda 0xa7e55e8b150015))) (q (q (w 0xbcc2e681ef042e 0x1ba40aa815b003e 0x39408885190a36 0xada088c6eb0dda) (w 0x35402a895f074e 0x99425086e482b7 0x20240ad83a911b6 0x161448387930c42)) (q (w 0xc3436f890b0b9e 0xc841a784470d8a 0xb2c1828a6b0032 0x247c2198b7702aa) (w 0x56e36d811101ca 0x7c1f2806701d1 0x7bc5cf86c483df 0x234c2428a2d0f8a))))))) (q (q (q (q (q (q (w 0x444072815b18e6 0x85c14f8a2c82b7 0x239404f859683df 0x15840df808901aa) (w 0x21f41a6835711be 0x3a204fc0e50f7a 0x100c52582c500d6 0x1b7c36c809f0436)) (q (w 0x17340f78b1b15ce 0x56c43e87bd05e6 0x1ae37680e50222 0xf6179823b0079) (w 0x223a04fc7e7136d 0xd3404f89c317a2 0x1a0204fc42f06de 0x5a41e841118956))) (q (q (w 0x444279415b81aa 0x1ba451586eb02b6 0x223c36c86df0832 0xf0c04f823915ce) (w 0x1ac376842f086e 0x213c329409f81ca 0x1ac01e86db01aa 0x27c18286c501ca)) (q (w 0x190420a41118dda 0xfcc0fb86d882b7 0x1bac0888a050786 0x1bb4374809f116a) (w 0xf432986da8223 0x27c18286c500d6 0x39421980d50dda 0x4446428a2b037e)))) (q (q (q (w 0x27e2088c0e500d6 0xdc401281ef903e 0x44436f888f0642 0xbe417f88b501ca) (w 0x56c36f4111813e 0x161c36d86e519fe 0x7dc2218b1683ef 0xc8c375836f043a)) (q (w 0x22d417f8111129a 0x1ac01e809f0596 0x26da035c0e50dda 0x1fc0c8409f87c6) (w 0x332c19181a306e2 0xa7a04fc09f16ee 0xfc4215801f0b9a 0x27c0aa87e507c6))) (q (q (w 0x27e072806b0486 0x22406a80190c39 0xfe436c86df0486 0x1ac0728b7707c6) (w 0x65c28e846e8223 0x141c37582910276 0x157420a844f0926 0x18843be88671066)) (q (w 0x23bc32286430a32 0xdc418683a911f6 0x1b9421d826b0222 0x87412c86db1426) (w 0x1b8c37489c31512 0x1b7c3f283c3116a 0x1ac0728b7707c6 0x2ac0104111813e))))) (q (q (q (q (w 0x35436f89a30dca 0x86404f84470486 0x10bc18286c500aa 0x4441f8887d0db6) (w 0x107a010c0e500d6 0x35402a80210642 0x1b6c16582170486 0x10bc18286c510fa)) (q (w 0x394035811107e2 0x4465b080f48043 0x2dd437289b3148a 0x28243f280e900aa) (w 0x27c03582430742 0x394010803d0db6 0x269a01ec0670032 0xbe419088b9103e))) (q (q (w 0x3941f1842f16ee 0xf436f419780d6 0x10bc18286c50596 0x3940358a090fca) (w 0x8604f81970042 0x203a01ec8030dd1 0x2c9a035c9ab166e 0x27e58e801f07be)) (q (w 0x21920cbc1e90dd9 0xe7c5df86d903c2 0x6401086e70d66 0xa461278bf283ef) (w 0x1b6427283f91731 0x7da14fc1e70402 0xa7a0fbc6eb109e 0x6401086e701ca)))) (q (q (q (w 0x1b141488b66853f 0xa7c10681730523 0x3940df856508ca 0x1a242fc80210dce) (w 0x7ca106c0190b6a 0x1acc0a686d902e6 0x53600c80210dce 0x17e40a6820d109d)) (q (w 0x10ca0a6c0190b6a 0x354698820d87f2 0x1ba4072814d053f 0x5cc06e89fc829b) (w 0x1bb40f482910587 0x6401086e7029a 0x81c272414d8dd2 0x3740f942918aa2))) (q (q (w 0x2245fa41f39a62 0xb6e5e189ed0dbe 0x86c44782a30831 0xf0c58185150902) (w 0x26c44486de85f3 0x1a7c3af865304ca 0x82c36d86c50bf2 0x14bc0df8c1f05f6)) (q (w 0x7cc00c855d0aca 0x7a401086e7029a 0x2a5217ec0e5085e 0x119428a896b05f6) (w 0xbe421782cb05fa 0x5340f9806b0dda 0xbe607280210dce 0x7a4114c0190451)))))) (q (q (q (q (q (w 0x22bc22189d685fb 0x1b140b9897685ff 0x7cc21782ff05f6 0x39401086e7029a) (w 0x1bb217fc2f90dd6 0x7cc17f834d85fa 0x7cc17e42ff85f2 0x2ab400f42f985f2)) (q (w 0x1bb41fa83e3013e 0x7cc16d82ff05f2 0x27e0728019029a 0x7da16dc0190b69) (w 0x1b8c35285f903e6 0x7cc1a681f7813e 0x7a449c893485f3 0x122455e809485ff))) (q (q (w 0x1bb44078b590fca 0x22cc1e185cd05fe 0x1abc17c8961183e 0x6401080e50bf2) (w 0x25604f81f3029a 0x1bb416582fb0b5d 0x3944b089ab123e 0x7cc0a680210dce)) (q (w 0x2a4429142f9813e 0x7a457182d30b12 0x1bb44fe8afd0962 0xbe437581f708ce) (w 0x1b8c01086e703e6 0x1b6c34485f9013e 0x772169c2db012a 0x17bc0b680570f9a)))) (q (q (q (w 0x216c0f48ae313f6 0x7dc37686bb13fa 0x1b9c0f980190dd6 0x25436d85f90042) (w 0xa1c36f80ab05b6 0x3940a682d30dca 0x7a43af86c483bb 0x26ac48f86ed05f6)) (q (w 0x1b7c05581dd12c2 0x39416986e5050e 0x53400c80210dce 0xb6c04a86db013e) (w 0x280c1a481f483bb 0x24d42b8809d0172 0x1bb436c8821146e 0x7c12483e307ca))) (q (q (w 0x2540ee83c318e6 0xb6c2fc85bd0d5e 0x53427c81f3013e 0x6401086e701ca) (w 0x15441687368043 0x110c4ef8afe812b 0x2e60bd8be4813f 0x874072cb4f0dd1)) (q (w 0xf141e38654829b 0x7ce35c86e883bb 0x7de51189ff0435 0xbac449804915f1) (w 0xb4e5a586e88093 0x14aa175cb1f0dd1 0xbe60c587311306 0x1c321a4cae9050d))))) (q (q (q (q (w 0x1b821a6c6d500aa 0x1644353438f9a32 0xe9e1f18694873f 0xf1e1f988b507ed) (w 0xf46121840d1409 0xf8c3ef89e30485 0xfce336847887e3 0x2f521fbc0210db9)) (q (w 0xf8c1dd4403842a 0x105628b86e8881b 0x1ba21fbc09307ed 0x95c230441993d6) (w 0x10ae3dc86e8883f 0x107a237c01f1261 0x288c564441f8902 0x11ce44386e888e3))) (q (q (w 0x266a1d3c3f5074d 0x16d432388d90d5e 0x52c65144798032 0x72c4d485488967) (w 0x2a4400c82090392 0x409845098c1e 0x110c34b89288003 0x343c06e8c768263)) (q (w 0x6438786d7195e 0xc4c28d8a108a2b 0x7a40ed45178032 0x29426e45238156) (w 0x87e10f82b689bb 0x4340c581c1142d 0x161e2218ad28a93 0x1ba2195c32b0dd1)))) (q (q (q (w 0x14c4374418f831e 0x144628886e88a63 0x1ba2287c50f0dd1 0x110c37445138a26) (w 0x150627c85408887 0x83a224c4f90891 0x64104420f8032 0xce627c83388413)) (q (w 0x108a2c7c0190d4d 0x14b437444238032 0x14ce29986e88a5b 0x15522a9c0190aa5) (w 0x642a745558032 0x154600c85508a9f 0x1ba22abc0190aad 0xc9437443238646))) (q (q (w 0xca619486e8864b 0x1ba2198c3310dd1 0x64271432f865e 0x137e00c84de89c7) (w 0x13822b9c0190ae5 0x642b744e18032 0x109600c84248adf 0x1ba22b8c0190ae1)) (q (w 0x64105452f8a5e 0x139600c84e48417 0x21ba2c8c0190b91 0x13e4223459789f2) (w 0x16be27c8862888f 0x34622dac4f91149 0x232437445bd8032 0x173600c868c8b93)))))))) (q (q (q (q (q (q (q (w 0x1ba22e9c0190c09 0x643b846059262 0x18764a786e88c1b 0x1ba2320c0190d45) (w 0x26143744643915e 0x194e4e986e88c8b 0x270a334c4f90cd1 0x2534374466b89f2)) (q (w 0x1a064eb86e88cf7 0x1ba2346c9cd0dd1 0x643ba46958ed2 0x173e00c85ce8d3f) (w 0x343a351c0190d79 0x642c246a78032 0x14a600c85288b0b 0x1ba235cc0191221))) (q (q (w 0x259437446bd918e 0x1d7e48786e88d7f 0x28aa3b4c0191311 0x2754374477189f2) (w 0x1e0627c8a088eeb 0x1ba2145c4f90515 0x13e44fa478794be 0x1ef627c8a3a8f73)) (q (w 0x1ba23e2ca690dd1 0x13e44fb47d792de 0x1b0600c86c08fc3 0x1ba23f3c4f91381) (w 0x48c37447f195ba 0x200e55e86e88247 0x2ae2402cac30dd1 0x13e4537481d89f2)))) (q (q (q (w 0x20b651a86e8903f 0x1ba241fcb210dd1 0x643bd401b8036 0x218e48686e88ef7) (w 0x1ba2432c4f91451 0x643bf486795fe 0x21be5c186e88eff 0x1ba2443c0191421)) (q (w 0x2004374488996d6 0x224e49486e89003 0x16c2452cbc10dd1 0x13e429e45b18032) (w 0x22be58b86e88a7b 0x1ba2463c9d90dd1 0x2c6437448c997b2 0x235e52a86e891a7))) (q (q (w 0x1ba2323c0190c8d 0x233c37448db97ce 0x239600c89ee919f 0x38a475c4f915b1) (w 0x1ffc37440e38032 0x23b662d86e88fff 0x1ba2477cc130dd1 0x277437448fb9886)) (q (w 0x242e60686e8920f 0x2cd2486c01915b5 0x64567490f8032 0x245600c8c6c9223) (w 0x12a494c01916cd 0x2db4374404b8032 0x24de64f86e89263 0x2542420c0191081))))) (q (q (q (q (w 0x645fa493989f2 0x24ae27c892a927f 0x1ba24a0ccd90dd1 0x33cc374401f803e) (w 0x253e65886e8929b 0x25f231fc63f0dd1 0x2c9c37449518032 0x236600c88d892a7)) (q (w 0x32aa285c50b0dd1 0x13e4345496189f2 0x17627c805c8d17 0x35224b1c0191a19) (w 0x13e412249658032 0x25ae63a86e8848b 0x1ba2361c6c30dd1 0x203c374491b9236))) (q (q (w 0x211e42386e8901f 0x1aca4b6c4f91775 0x644c746b38032 0x1cc600c873092df) (w 0x241233bc0190ced 0x2d4437449058032 0x139e00c84e692fb 0x19fa349c0190d25)) (q (w 0x642f4467f8032 0x22a600c88a88bd3 0x1cea411c0191045 0x34fa39dc01909f2) (w 0x6433e497f8032 0x220600c88808cfb 0x1bfa266c4cd0dd1 0x221437446ff89f2)))) (q (q (q (w 0x228627c88a0910b 0x7b2295c0190a55 0x26b437441ed8032 0x261650086e89307) (w 0x12ea4c4ca970dd1 0x292437444bb89f2 0x263e00c8b5a931b 0x1ba2417c82f0dd1)) (q (w 0x2ac43744287850e 0x269e00c8a789337 0x1d3a3e5c0190f95 0x6442d474f89f2) (w 0x26a65ac86e890b7 0x2d8a4d6c01915bd 0x14d437449c18032 0x215642a86e88a6b))) (q (q (w 0x2ef24dbc9b70dd1 0x21b437449c38032 0x27165c886e890db 0x2caa1cdc39b0dd1) (w 0x2dfc37449cd89f2 0x275657486e893a7 0x2f4a4ebc019167d 0x6406f49d98032)) (q (w 0x27765b986e881bf 0x2092203c019080d 0x261c37448258032 0x26ae4d586e8930f) (w 0x1ba24f1c9ff0dd1 0x2314374495b92b6 0x134e26986e8918b 0x1e82455c8ab0dd1)))))) (q (q (q (q (q (w 0x268437447a18032 0x6427c8bb49343 0x13e627c8b9c93d7 0xa324f7cb850dd1) (w 0x6426d428d8032 0x66e00c819a89b7 0x1ba24f9c0191735 0x55437449f59692)) (q (w 0x1ade35b86e882ab 0xa420adc01902b5 0x1ac37442918032 0xbfe00c82fe80d7) (w 0x1ba204fc09f0dd1 0x6417c41f783ee 0xd261a486e885f3 0x1ba200cc019071d))) (q (q (w 0x12cc374438f88de 0x4c609886e888df 0x164a259c5870dd1 0x168c0f281d7026a) (w 0x180c0e181c10366 0x330c39941d78b66 0x15f4264853a8b0f 0x288c497453b8afe)) (q (w 0x161421d8bfe8dd3 0x1c7c1c0872693ef 0x27fe0f4856e93f3 0x2e8a500c7fb0ae5) (w 0x13c4214a0388ce 0xb7e16f8c1a9087 0x174a461c8c30d89 0x146434f4a058316)))) (q (q (q (w 0x1640694a098a26 0xe661fa8398941f 0x1ee61db834b0f71 0x146c54687b70add) (w 0x2adc31a86a28f6f 0xe2c54e83069423 0xa74470821b050e 0xc1e4a788db0656)) (q (w 0xb5246dc1830a25 0x20b44d242d582f6 0x284e0078bae934b 0x7c2167c2cf09bd) (w 0x1b5433c8593122a 0x16f42fc83810df6 0x7c620d879f05b6 0x263429f81490aed))) (q (q (w 0x15de2d887328837 0x2742514c3810b79 0x28ae3fc84cb02ee 0x1e7c516c1e10451) (w 0x1d7c58088b51442 0x106c2658a2b0afe 0x132c5a3441b8996 0xde421186e0946b)) (q (w 0x291604d89289477 0x24a4282809b077d 0x1464580829d0316 0x121454086a31066) (w 0x106c265857f03c2 0x5242788a2b10f2 0xefe2658a2b0afe 0x24a40bf80c71799))))) (q (q (q (q (w 0x17ac1df853d03c2 0xefc427841b0b9e 0x3541218d14877f 0x106e0fd853c8487) (w 0x98427b81490a79 0x1d541a883990436 0x90c2d788790996 0x132c62b424381e6)) (q (w 0x1a7a130c79f02fa 0x1bac45a843706f2 0x15ec28c853304c2 0x98612180d50996) (w 0x18741ccc8b509e5 0x7ec0a485e70996 0x3452121c24304c2 0x213c12180d507a2))) (q (q (w 0x30a44038acc8487 0x90e1218d1501aa 0x7ec26583f90afd 0xafc51a89bc84c3) (w 0x87433586dc87a3 0x1cb4395815b0f4e 0x16142d886210e3e 0x132c29f84471372)) (q (w 0xaac1fd83c303f6 0xf4416580370852 0x9842658243077e 0xde400c43d1857e) (w 0x98415f83c307a2 0x273c4e340198486 0xf4600c841a84c3 0x15da20dc01914b1)))) (q (q (q (w 0x27144c888770596 0x132c2bf83f90786 0x5a44bb44f783f6 0x106c27b899113a2) (w 0xf444e280190486 0x161200cc4cb03f6 0x18f461143d18efa 0x16942d5869d0ce6)) (q (w 0x1d3220dc1c10386 0xd561aa89a30556 0x2b1437a81e71251 0x21745a0841a89ef) (w 0x7640e280a1024a 0x135c0f3890510d6 0x111c12181330ace 0x173c2d986030316))) (q (q (w 0x13dc35188330cce 0x1bda050c3bf0032 0xd5442445778876 0x132c2bd853d0a32) (w 0x7142bb841a86ab 0x7840a2817f10ba 0x20cc27b80a106aa 0x111c0c586a30cce)) (q (w 0x90c099856709ae 0x2dc2050c3bf0032 0x5fc0718c9302d2 0x132c01b853c828b) (w 0xd563fe8332806f 0x173c30187e50665 0x13dc3f287fc89ef 0x154227bc3c30b62))))))) (q (q (q (q (q (q (w 0x13dc43c8519038a 0x274416584650dd6 0x14340a48b0109e2 0x6412184cb006e) (w 0xde35187670142 0x7142a885fd0415 0x13cc16585b08143 0x1436265898d0786)) (q (w 0x16c405085870289 0x119400c8243077e 0x1c6c27982cb09e2 0x28439941458996) (w 0x132c2788465028a 0x2c0429f41458486 0x98c0c8453d8996 0xaac22286b7105e))) (q (q (w 0xa8c21488ab0802 0x2634296853d0eaa 0x132c079814516e2 0x5dc01b8019077e) (w 0x7c60f886dc828b 0x1f042124263936e 0xb2c27b45778c02 0xefc547814909e6)) (q (w 0x299426585790032 0x13de12181450a32 0x1d5419981bf0ffd 0x1bcc31f853d0bf2) (w 0x132c2bc83c30e3e 0x14f632884248667 0x52427b850d0665 0xefc0a2851914ca)))) (q (q (q (w 0x51601b80190486 0x1c6a199c8471319 0xdc0a283330c6e 0x5241cc433382ee) (w 0x132c30e83330afe 0x29620a2c037028a 0xd5c45a87e510ee 0x78429f857f0af6)) (q (w 0x52601b84cb028a 0x4cc66a801f03e1 0x1ff40b4828f0786 0x100415184f302fa) (w 0x524547857b06ae 0x14fc00c857f077e 0xdc265814503c2 0xf0c09987fd04c6))) (q (q (w 0x13cc0be8169051e 0x15ec1ab84010546 0x642bf83bf0292 0x132c0a281e10a7e) (w 0x13cc0b48b2d006e 0xd5c0a484010546 0x5140f0857f0af6 0x132c1df82430032)) (q (w 0x6e45fe81b68033 0x4ce12b8b22806f 0xbac4a0807f119d 0x146446d407f907e) (w 0x1d7c130821a828b 0x52622189df097a 0x235c29689f10f7d 0x17441ff41f1897a))))) (q (q (q (q (w 0x90e3aa8ad115e2 0x9461288225089d 0x24ba12bc17b0945 0x5e40bb8c8517c2) (w 0x8ae11585c484c3 0x82a131cc690e65 0x180c1044333838a 0x196c25b42098b9e)) (q (w 0x33e45214399887a 0x15ac29543ff935e 0x62c189892912ca 0x220c3fd86ba8803) (w 0x132e25689f6896f 0x13de0e28381084d 0x138a286c2df0b61 0x1a9a271c2e102e6))) (q (q (w 0x14c32a44e989d2 0x31f42e38caf07aa 0x1a9c3b4877b0686 0x22449f456b8b62) (w 0x2a2bdcd150dbe 0x15ec42b801d1752 0x15ee04b836d0102 0x25c1b68a150591)) (q (w 0x161e04b836d15d6 0x1a8c419818b0a0d 0x112459280ad0b5f 0x161c1418023061a) (w 0x8e04b832b0af6 0x20d22c3c08114d9 0xdb4040800b003a 0x25c2c3857b0046)))) (q (q (q (w 0x740108096803b 0x8e097800a803b 0x287c08e4081920e 0x47615188e8812f) (w 0xcf403d8979063d 0x164113867f09d2 0x1ee2c88769005a 0x5fc071834703e9)) (q (w 0xae20fac589096e 0x74659421f843e 0xcf6511831f92b2 0xccc0b481e10551) (w 0x2821a3c1c5041e 0x11940f089bd1856 0x12f427882a91432 0x110c50f89d486db))) (q (q (w 0x13c653b8aec896f 0x229410d83570691 0xd26221868d13be 0xa0418f823b09e1) (w 0x2a7454c87e689e3 0x20122bdc31f097a 0xcac14088611a8e 0xf9e1f386128b0f)) (q (w 0x10ba04fc4b7013d 0x286c51143a7874e 0x32f22fec52d1356 0x23d41dd462183ce) (w 0x265c18f463784fa 0xc7c1c5878e8c7b 0x1a5c3f8463f8476 0x85c35f88890a16)))))) (q (q (q (q (q (w 0x392285c6950886 0x97c21741018202 0x18fc4ea821b003e 0x57c0b288af169a) (w 0x196e221869501ca 0x1e14335c3291311 0xa2416388b30d2e 0xcd208bc1170016)) (q (w 0x45c00488d30a16 0x57c0b28907169a 0x404221869501ca 0x15d421740e58cb6) (w 0x2419a88d28203 0x86c11a82390512 0x3942218b4d120e 0x45c297886e822f))) (q (q (w 0x2c142889282cb 0x3bc5d5848d004e 0x249a142c44309aa 0xca4191828510fa) (w 0x2d344ea8907007a 0x45c35e821701ca 0x234a0b2c1650886 0x5960b282858886)) (q (w 0x2414482bd1111 0x3945a6890702ca 0x7f20b2c443022e 0x68c21782bd11ce) (w 0x217426285330afa 0x45c35f86bd02ca 0xf44838b4d13aa 0x2eca01ec0e50886)))) (q (q (q (w 0xc2c10d811f0a66 0x45e21781a304aa 0x1af42ba801f0fad 0xca40404117822e) (w 0x8d410d85331262 0x12742218117047e 0x130c4ea84bd007a 0x2274080408181ca)) (q (w 0x275404085110d7e 0x20607284430986 0x2e22080c8b3064d 0x854217811786d6) (w 0x1874080894b0832 0x47e22180e50102 0xd320b2c23514f5 0x1baa11fc0d10fda))) (q (q (w 0x8fc2e187670aae 0x39c427846507ee 0xde406a81fd15e6 0x105428c89e503c2) (w 0x10bc2288869086a 0x47c670857f0c0a 0x4040b2894b0832 0x110c040861d0eea)) (q (w 0x1564449408181ca 0x45c2878653123e 0x10bc04080e50886 0x47e197800a822f) (w 0x252c20c8215022d 0x394221810102ca 0xaf421741018eea 0x86409186bd1296))))) (q (q (q (q (w 0x39422187750202 0x59622188888203 0x21f40b288af0261 0x86409186bd10c6) (w 0x12740408443042e 0x45a098c03d0202 0x40410d82a7054a 0x54c5a941178262)) (q (w 0x8544f4825910c6 0x127404080e50886 0x54e098803d0202 0x59607884830a85) (w 0x117c0b286c31755 0x8ec4da81610fae 0x54c10d8117143e 0x40424e81470262))) (q (q (w 0x110c072803d0102 0x20624085c4807b 0x2a406740e58436 0x7c2fe40a980ae) (w 0x45e51084f28203 0x4c61a983fb0b01 0x51e0b980dd1659 0x54e22787790a0d)) (q (w 0x5860678759041d 0x15542a9851f0c75 0x8661f2843082cb 0x26741408d01180d) (w 0xef457780b4847f 0x86c1908860816b 0xa2605586de84b3 0x15aa123c2470199)))) (q (q (q (w 0xd92153c77b06fe 0x2ac12343279a42 0x48e091896a848f 0x1b72102c2050a19) (w 0xca610e823b0c82 0x110c46288fd13a9 0x86c4ea8b38866b 0xdc44f6811e86a7)) (q (w 0xe3c5a68043137e 0xf4261877504f6 0x110c3408353066a 0x47e22184628087) (w 0x24197895b0ca5 0x299c3a4427b8886 0xc8c1b843358e96 0xd4e4ea835306d7))) (q (q (w 0x2d3408f827b0045 0x2d32011c44306a6 0x9ee2218353025e 0xcbc4f7815f12f9) (w 0x47c011827b0016 0x10c2218353169a 0x10e04487b28047 0xb40528013045d)) (q (w 0x16443b484e906fe 0x153a052c3131422 0x47e236844f049a 0x181a0afc9b91365) (w 0xea41d7802d1332 0xe0c1be88dd11ca 0xe041cf422f8626 0xcbe60a81dc84f7))))))))) (q (q (q (q (q (q (q (q (w 0x16f42e382d10152 0x56a1a9c6a70ef6 0xe3e20e81dd049a 0x3320afc15f145d) (w 0x5fa1cfc1b90fee 0xa8c5c743a98f2e 0x11cc2228ba10f06 0x20c03e82eb118a)) (q (w 0x6cc323407d810a 0x20e3cb87690752 0x21633e82af0ef5 0x6f45f680fb0b4d) (w 0x232a175c0930cae 0x1d021d4cba50a96 0x26642d844198876 0x19e407e82cd044e))) (q (q (w 0x2142d385a90bb6 0x1da42c880a700b2 0x1882042c6a70c46 0x87a20ec0db0fa2) (w 0x87e16586a70c46 0x114638b818b073d 0x18a4054805105c9 0xf140ee860b182a)) (q (w 0x1a7c0a285d288db 0x123605b8bd6828b 0x24421e3c3c71851 0x2c342bf449d813a) (w 0x1fe419089b510d2 0xfc059875710c2 0x18c00282830d52 0x59c0b480e28a17)))) (q (q (q (w 0x142c4108a448a1b 0x13ac0b3450f8166 0x3c4079810309aa 0x101425386b70322) (w 0x1fc44782a3088a 0x2cc285850f129e 0x1d5c0048005007e 0x18c14186a9058a)) (q (w 0x3c6031828314c6 0x22cc1db834b1121 0xb143ab8b93111e 0x40e059828300c6) (w 0x15740c8c4590a19 0x2192202c5970696 0x101449d87550322 0x2cc410803f0012))) (q (q (w 0x24ec3aa89848013 0x1a1a004c009064a 0xedc18680930fe6 0x1d5c004821b0546) (w 0x1b741628aeb043a 0x1403180f10b3a 0x2cc698809b0506 0x1f143dc804c8013)) (q (w 0xa9445088d6809b 0x21843fc804d0c26 0x18c16287570012 0x105a004c0f10506) (w 0x2bac10e804d972a 0x40c698809b0506 0x2cc07886dd0012 0x6045c9804c8013))))) (q (q (q (q (w 0x157426a87f91766 0x2e8453f84eb0286 0x234415289b502ce 0x1f54253890708ae) (w 0x8743ab8d310012 0x167436e82c515d6 0xfc04d828300c6 0x298c07880050166)) (q (w 0x1d0a002c28300c6 0x14f2004c74514ce 0xea454982cb0b7e 0x14663800a809b) (w 0x3c6157836680c7 0xb440ce813d0c75 0x1a7c42087f5165a 0x71438e80e113e6))) (q (q (w 0x50e19583ba8207 0x2e8a0c0c0651135 0xa5c690419187a2 0x13fc0dc42838496) (w 0x1bb2152c1c50aa6 0x9bc55543a993fa 0x76401981da84df 0x191c0d987688067)) (q (w 0x1016617859287a3 0x7943be88330835 0x16143518b2d0876 0x1d044bb89fd01c6) (w 0x116601787cc882f 0x191c398885b03ca 0x13ae0e081c30316 0x17ac09487c90f51)))) (q (q (q (w 0x173c398885b0bf2 0x1d0439c841705b6 0x203c4d4848889ff 0x142e11a8bd08913) (w 0xa32286c3c312c9 0xaec353428d85ae 0x4bc63d42bb844e 0x6641298bfa825f)) (q (w 0x19442c9820f0c3e 0x128c37441998bf2 0x11ec3458a708a1f 0x128c5118c848a23) (w 0x14f40d4850e8a7b 0x150e017805a8a7b 0x152e43587af0665 0x1f04054840b065d))) (q (q (w 0xc6413a432f8b8e 0x2a7c47c88d90062 0x9d6353862b0e1e 0x7e60fc89bd0a75) (w 0x16c218cc3c30761 0x188c16682b70526 0x16420842938d4e 0x1da4067846d019e)) (q (w 0x305463f8352856f 0x104635385c70152 0xb3416882d7056d 0xade353862b0b8e) (w 0x78c0f2810702e9 0x11b619989770f4a 0x14ee19680b110fd 0x144a2a7c38d13c5)))))) (q (q (q (q (q (w 0x1b82289c1a9033e 0x9fc54245538042 0x155e0108d1484ff 0xee619680b10771) (w 0xc7a2acc0e10e69 0x46c014456b86f2 0x86a014c06f00e6 0x7a4358406f919a)) (q (w 0x46e5eb892880e7 0x28120f5c1eb0ea1 0x2812101c9290406 0x5c42d145758112) (w 0x165e28d89fe8b0b 0x31e22a8c8250aa1 0x2b944a245c381ba 0x1a6c2c58479080e))) (q (q (w 0x243c0f483c90d56 0xb6c2fc86bb0ff6 0x11e62618604880f 0x162e1ba8b3106ed) (w 0x17f63b489b111b1 0x194449f89630821 0x92c2c7460785b6 0xf545fc867906ce)) (q (w 0x182e04488c48b1f 0x18763bd8a531081 0x288c4ee821712a5 0x44009877e8c53) (w 0x84610882728cb7 0x212139c18b0379 0x2f340de80a30212 0x242440740858d0e)))) (q (q (q (w 0x1ec39046739356 0xc6618c85bc8d17 0x1bca346c1e50b25 0x110c0af469787de) (w 0x164431c80f08d3f 0x532078c77b0d4e 0x198c128414d81ee 0xd92128c9490b52)) (q (w 0x1d9c2d68635054a 0x18d6094859a854b 0x4c0168297064d 0x16442de86390496) (w 0x1c7c353867d0ed2 0x1dea125ca1113d6 0xb400985bd0506 0x18e41b287690b22))) (q (q (w 0xc9e33e82838d4e 0x18e4381828306cd 0x1caa141c6a70cfe 0xa0e141870501e2) (w 0x1bb21b2c4130b35 0x2ac38f46638e9a 0x152610085488cfb 0x29c4bf46a9979a)) (q (w 0x3f42ec859f00ae 0x62c5e681bd038e 0x28da0e3c5cf0bd6 0x180c2f585b30d52) (w 0x15543b98b2e8bb3 0x11ec05c455588ca 0x9ce04982728173 0xb5c1bd837f04ed))))) (q (q (q (q (w 0x9de4aa822716d2 0x1aae04986a90b05 0x17ac35d85ef0e06 0x24c65446b78b9e) (w 0x23404883648d7b 0x1d0c189890d03ba 0xdfc1c089f90ec6 0x24c14141dd8dba)) (q (w 0x1a440c584ba86cb 0xb0c365437f8d76 0x152449a44bb8e52 0x17bc16d85f913fa) (w 0x2a8439446bf8d76 0x31c28684308dd3 0x35430484e906f2 0x10c618986a70c72))) (q (q (w 0x19f2286c51b0be1 0x171c0498687014a 0x1b72052c6dd0d4e 0x7d22f8cbd7131e) (w 0xe0419341f583d2 0x171c0498a93069a 0x1b52193c6dd0d4e 0x309401b460991aa)) (q (w 0x1c762428ae68e37 0x1d5e2d882ad0759 0xf2c0c5846d0df5 0x173c2f586030eae) (w 0x1bc40f3854a8eb3 0x257c1aa87590e4e 0x20242e38603019e 0x135c35d86a70b9e)))) (q (q (q (w 0x1bda3accbd70bce 0xf141e5831d0cca 0xd5400187570c5a 0x171c30180cf0152) (w 0x24c047808b1012 0x1da435d86a70b9e 0x8a001cbd70bce 0x2f5c3b485f10112)) (q (w 0x180c0f38332863b 0xc2e787270de2 0xe3ac85e7063a 0x1b7218ec2bf1abd) (w 0x26f44b28a9d0f02 0x2d8418e83c307fa 0x30541c7431d897a 0x2a43a183fd86a6))) (q (q (w 0x1042316c6a70b8e 0x258c3ab862d0816 0x1a9c2e380cf0f82 0x62c23644118ed2) (w 0xc7420887330eb3 0x202426b80ab12be 0x180c35385c70d76 0x1d7e00185cf0bd6)) (q (w 0x1da43ab832f04c5 0x98e35385c7019e 0x1ccc197ca670e69 0x1d7c3b3c0ab04c6) (w 0x173c30186bb1012 0x2561bc80948ebf 0x11b40b28c8705b2 0x62c199813d140a))))))) (q (q (q (q (q (q (w 0x1c9c2c181c50816 0x135c225875f0e3e 0x1a9c3e086230b8e 0x1a942e785eb0c06) (w 0xe41cc416585b6 0xc742ac85970a2e 0x19941d78d1304ce 0x347c49983130156)) (q (w 0x112c0b285570dba 0x20242f7800309ae 0x264201cc6bb0ff6 0xccc18081e1138a) (w 0x257c20887330d9a 0x171c40480030156 0x1aec2e786030d4e 0xe15580390d3e))) (q (q (w 0x1d9a01cc1f901e9 0x173c30186bb1012 0xab421040038006 0x28e40dd416591f2) (w 0x1ff42cf81e90412 0x25fc507805702ca 0x173c2f580ab0126 0x171c35d880909ba)) (q (w 0x1b7449986a70c72 0x345400141658aae 0xfdc49f40038dbe 0x21aa156c0030377) (w 0x103a18ec75103d2 0x202431c83c306f2 0x1aec3538435086e 0x155c36e8d27060a)))) (q (q (q (w 0xe6600182ad01aa 0x10dc1fc8a5715cd 0x349c6988305086a 0xe6401e82ad01aa) (w 0x1c6a001c6df0006 0x7a42a542ad820e 0x103e1fb839e8733 0x22404980230db9)) (q (w 0x10e02780428843 0xbcc54e887719cd 0xd1c386451780ba 0x15ec4f8899e8b2f) (w 0x145c052457b863e 0x112c25e85970af6 0x145e2e786030006 0x79408381290f51))) (q (q (w 0x25dc3988b2f011e 0x325449f885b0a96 0x17ac060870d0e0e 0x1dec370457b8b9e) (w 0xde465c82cb0b2f 0x112c052831f09da 0x1744b444ed8892 0xbcc1d383790652)) (q (w 0xc28b857b09da 0xca62b586dc80bb 0xe9e3868a670e1d 0x10e49f804310b5) (w 0xe9c0218aa10db9 0x1a9c2e785c70c06 0x1b6a02ec00300ba 0x266c07a44ed8006))))) (q (q (q (q (w 0x214c2854517857e 0x22fa1fdc3fb137a 0x214c44b8535029e 0x574163414f85d2) (w 0x2b1c25b881b029e 0x53e18f823b136e 0x3d4005818f118d 0x2d8440987ad125a)) (q (w 0xfec2f8415d8886 0x63e02e84ed029e 0x8ee4b48913058d 0x17c2174c17908fd) (w 0x11fe02e84ed029e 0xba423f81f90921 0x5740c7823b046a 0x91a0c7c05d09da))) (q (q (w 0xb040b381250126 0x7842fb80ff1036 0xafc4e2857901ea 0x14cc2f883fb03f2) (w 0x1b740c782ef10a6 0x174276815d029e 0xc7c4df8966829f 0x18345e5873482bb)) (q (w 0xc8c42788f70112 0xde40ae82cb10a6 0x576055831f096e 0x13c427816902c1) (w 0x574179863f1972 0x174055831f096e 0x2f2a02ec4ed029e 0x53c3768093109e)))) (q (q (q (w 0x17636f805d0dba 0x29cc1bc80f70aa9 0x80a0a7c31f164a 0x1b6c06a87df0cfa) (w 0x155c36e80930006 0x14320aec05d01c2 0x24cc2ac867d03d2 0x58607085570dba)) (q (w 0x10d437583c30c91 0x1b7406a815d02c2 0x349c17b86df0aae 0x57602e80030db6) (w 0x345417b803d116d 0x155c69386db02ba 0xe001805d01aa 0x78c01781711869))) (q (q (w 0x160c42d893f03ca 0x1d240c586470d72 0xe1c1a9405d8156 0xc373415d8c0e) (w 0x151c30a88dc82c3 0x56c3a984b91202 0xdd41b8821d061a 0x16404486dd02da)) (q (w 0x139c31186890d22 0x27cc1bc8387070a 0x1aec42d893f0b62 0xb5c2ca86a705b6) (w 0xc02e856702c2 0x1a9c315826282b7 0x56e36d80ab02b6 0x25dc02b81710f51)))))) (q (q (q (q (q (w 0xe7c0f2808f10b6 0x1ccc397818b0a96 0x2ac0ad87030ffa 0x30820adc6df0006) (w 0x6ec0ad418f81ce 0xb843d1415b8dbe 0x10c05241f982e6 0x10e0ad82ab0896)) (q (w 0x13dc0e28329084d 0x10c39387250e3e 0x103a021c15b0006 0x10c055818b109e) (w 0x24c10140438dbe 0x24c055820282b7 0x281211dc5570dba 0x24c11d8727038a))) (q (q (w 0x10e02185570dba 0x139211dc15d127d 0x183a0ccc2d70332 0x108431642478f32) (w 0xc3433286e484c7 0x27cc36e802306e2 0x16545b4837904c6 0x194449f808905ae)) (q (w 0x98e353862b05b6 0x30540f281e30b09 0x98c3fe817f165a 0x58442d893f00ae) (w 0x104c02d42638086 0x22c4dd862b0e0e 0x1a9c0a3800f0842 0xe1442d893f121e)))) (q (q (q (w 0x325427b8427070e 0x98c060870d0e06 0x2662131c04302c2 0x79c1ba864b043a) (w 0xe1436e808903d2 0x5fc3118379070e 0x165427b85b10e26 0x34cc15fc1c50d4e)) (q (w 0x98c38087270e3e 0x1b2a131c1610006 0x19bc39481e1031e 0x7145338333028e) (w 0x5842e786030e4e 0x58613181bb04c6 0x63e42d8be3127d 0x6ee36e8093127d))) (q (q (w 0x1eca0c7c18f02c1 0x22464386cb00c2 0x1c940e28713028e 0xc0b0818f0e4e) (w 0x244423b858882c3 0x14540f48d3513f6 0x173c30180ab0d92 0x27d20c7c6bb0cea)) (q (w 0x2fac47780f7000e 0x173c2e985eb0306 0x10c01e84430ffa 0x5842ab86dd0126) (w 0xf7421f89e084c7 0x16a419f86610c9a 0x19940b280570b4e 0x275c26e897f141e))))) (q (q (q (q (w 0x2dc688867d1a26 0x1e4c36e80931a62 0x1a9c31586390b9e 0x5962ab86bb0cea) (w 0xc340c183791411 0x63c33285d3041a 0x35436485c3069a 0x594353862b1a62)) (q (w 0x24c055897f01c2 0x21a0c7c5570dba 0x305a160c64307f2 0x193c48882e182d2) (w 0x173c30186ed03d2 0x2fac07b804f0156 0x63c16081eb038a 0x2ac4bf86e70dca))) (q (q (w 0x34c406a844b02ca 0x17ac36e80930086 0x38413185570b9e 0xe36f800302c2) (w 0x584021803d1a29 0x17a421c841482cb 0x104c0948271061a 0x44353862b00b6)) (q (w 0x17ac0c1818917d6 0x344c4bf85cf0ba6 0x38468f867d0ffa 0x155c36e809301ba) (w 0x8d402380288307 0x18402f82c70092 0x35469382f51726 0xaac0b281831a62)))) (q (q (q (w 0xe02181610006 0xa616683d50849 0x2c12021c8b90cd1 0x286410d842d069e) (w 0x11d2023c92b0552 0x323406f40498ce2 0x32543fe8c7901ea 0x333c4d9405f965a)) (q (w 0x1b541a680f512de 0x2bec2bb834682c3 0x79c2bf83c307de 0xe20b2c4bd03c2) (w 0xe61658afb10ee 0x9ec1e180430db9 0x347404d8039084a 0x32c0dc4039819e))) (q (q (w 0xe40c581c50a96 0x18042df85e30f82 0x12f40b285930bf2 0xfbc4d9403982c2) (w 0x1b3407a80551382 0x2d840bb80390e06 0x24ac25e885902d2 0x4e402240398006)) (q (w 0x76403480290b6e 0x17b42dd87c1182a 0x17e42ff8601014e 0x7a451b86091016) (w 0x1d440c582d912de 0x10e4bb86d5069a 0x10e02189770e19 0x171c022cc1500a5)))))))) (q (q (q (q (q (q (w 0x15240e085f30b46 0x1772029c16f02d6 0x14c3c587b1011e 0x5ac30480a70146) (w 0x1b541a687510316 0x1e4c311809480a7 0x1a62e786a70ef6 0x176c622883d006d)) (q (w 0x27b43f18370806f 0xac05385cd06f2 0x22c04780370b4e 0x214447186dd0112) (w 0x62c0e2816b02de 0xc9a04ac44b0dae 0xda09cc2d900d2 0x43c129813517ee))) (q (q (w 0x2843d88abb1072 0x7a428d818b038a 0x14c001844b012a 0xde24780390086) (w 0x7141cc80cb0f15 0x10c02980371a12 0x1c3a01bc48f0072 0x123c01b80438d7e)) (q (w 0x1fec3db40378072 0x14e2fd834304a6 0xe9455d88390142 0x7a428d818b14ce) (w 0x1b3439a87fd00aa 0xe401b87330e06 0x12201bc0030742 0x20e40508387021e)))) (q (q (q (w 0x44201cc51b1576 0x31743fc89b3077e 0x88c15a4049897a 0x169c5fb805905a2) (w 0x994283843d0cc2 0xf0c1dd83bd061a 0xb443414095891e 0x1f2c21283450276)) (q (w 0xa404a87c30ae2 0x1a3c3fd87c103b2 0x29c05185ed0c36 0x17e42fd86010136) (w 0x62c2478a37080a 0x123c35f409583d2 0x18dc54241118ea2 0xe1c600413b96ca))) (q (q (w 0x20e405380a3011e 0x146c1cc878b1576 0x4440e286ed03d2 0x58600180370092) (w 0x28441c809d00a5 0x146c1cc8a671576 0x1ccc39a87fd03d2 0xe8401b804902c2)) (q (w 0x1a240cc40378006 0x31040f1817e8093 0x5c42d986910a92 0x160c2e786bb02da) (w 0x8c2029c7490316 0xa4c4cc805916de 0x5fc35981e30c96 0x5c425c89010a9a))))) (q (q (q (q (w 0x17e4344862302da 0x27cc1c3838509ce 0x16542d882db0d4e 0x112c02986e705ae) (w 0xdc001848f0742 0x1d42050c6db0ace 0x7a401c41618d7e 0x584503874b012a)) (q (w 0x78c38d4039891e 0x5c40e2817f0316 0x173c4bb85eb02da 0x123c22581610072) (w 0x1b6c05080370006 0x78c0b8871a8073 0xccc2c1809583ca 0x17e42f587fd0316))) (q (q (w 0x1ccc38182db0b9e 0x112c01b80390e5e 0x222c0148678806f 0xb6c3b480590ca2) (w 0x1d4401cc59101e2 0x5961c080f08143 0xd2436e80930142 0x28601b80030292)) (q (w 0x16440b681710f8d 0x1a3402441498b06 0x5243a440498bf2 0x1b74049816502df) (w 0x110c00180a100fe 0xde36d86e1006e 0xf04027830d0099 0x1bec1f480b11022)))) (q (q (q (w 0x18f436e8093083a 0x2aa400580630786 0x1414087330316 0x59604982a48143) (w 0xf0c31e8a290db9 0x2aa403141778502 0x5de14081770307 0x35343c587d90de5)) (q (w 0x18c31e86dd0126 0x5dc3fe818b1552 0xc01b82810142 0xcc44e9887e8143) (w 0x284221892d0016 0xde0018037000a 0xda050c4bd0cd1 0x34e444741778042))) (q (q (w 0x346c608418f981e 0x22d438c88991716 0xc8467a419996ee 0x63e0c781990716) (w 0x2a3437e809d0a95 0x5a42c985fb0ff6 0xf8c23e882116a6 0xf0c44783df07ca)) (q (w 0xc1405d83ba8333 0x217c2bf842f069e 0xfc425e84f90142 0x2f7c3c586ec8177) (w 0x1bac0cc80bb109e 0x2ee0018037031e 0x1c34029856702c1 0x63e0e2871280a7)))))) (q (q (q (q (q (w 0x88e36e81998126 0x2ec225805302ee 0x5645a94053891e 0x223c1ef847d13d2) (w 0xc944e982848177 0x2dda0bbc4430b92 0x110c03f809f0176 0x97c22d409f82ee)) (q (w 0x23f44ea821b085e 0x5ba05dc44307c6 0x1b74049809f031e 0xc029844300fe) (w 0x5341b4409f806e 0x17e42f1863117d6 0xc3404f8c95074e 0x24c0bb80bb0ca6))) (q (q (w 0x14c221807f0dba 0x2a2a029c003006e 0xa040c1888f0fba 0xde001803700a6) (w 0x14e0518059038d 0x349a04fcd15006d 0x281205dc0d5189a 0x155c36e8093109e)) (q (w 0x2c1c5f5414d806e 0x1a8c27485ad043a 0x1b7404984430b86 0x20b4142830d0aae) (w 0xdc04f8d3107ca 0x5dc043814d0006 0x27c69883e501aa 0xde0a68003006e)))) (q (q (q (w 0xd544548abf0df5 0x1a9c2fc86510b8e 0x21aa04fc6dd05b6 0x5fc2d98c93013a) (w 0x1fe40a6c8210b9e 0x1bec02986ee82df 0x22406d87690b22 0x14e35385c706ea)) (q (w 0xde4029823902dd 0x17e432883550846 0xc22582db013e 0x24c01c409f8786) (w 0xcba06dc7330ea2 0x19441d380db1152 0x1b7406dc2db0bf2 0x5be01b84491392))) (q (q (w 0x2da4399856d0e69 0x1abc1d383350012 0x5bc16d85f90ca2 0xc04f83ef07d2) (w 0x1cd204fc3c3006e 0x179c07083ef00e6 0xc1e1809f1266 0xeec13f883a80e7)) (q (w 0x19e44d6409f8166 0x1bec0c586208167 0x24ac41d88e082df 0x4e20c1c4491392) (w 0x704093817500ce 0x160c49a8875021a 0x135c39987510316 0xb6c2fc8009074e))))) (q (q (q (q (w 0xb640344067806e 0xb6c2fc875900d3 0x19c19786a30b5a 0x1cc0018183074e) (w 0xdc16d85f909ae 0xd3c516857c8273 0x60e49588e10516 0x17e44f982d90eb1)) (q (w 0xcbc35185ad05b6 0x1b740c183a700ce 0x135c16d85f90272 0x19e03980370006) (w 0xcb411c809f0015 0x1b74231837106ea 0x5241bc80890126 0x1c343a4874702de))) (q (q (w 0x27e2e785b30892 0x2cbc0f281e30559 0x62c4bb83330273 0x16b416d85f9140e) (w 0x64c5e241838d46 0x19a407f84cf01ea 0xfc19081670436 0x13c05a83bd076e)) (q (w 0x1d4c15c899904ca 0x112c029821d0472 0xd0c16b86a70c46 0x5a416d865116d2) (w 0x266201fc59506f2 0x192a029c29b147e 0xe842b3803f016e 0x16543288b690686)))) (q (q (q (w 0x24d4325403f85b6 0xfc0a681c5016e 0xe043d186dd00a6 0x2da42ca82d70686) (w 0x112400183a10816 0xb6c34486510bf2 0xdc0c186a70c46 0x62c04a403f8896)) (q (w 0xfc64a87f5041e 0x1a8c2d682db0bf2 0xcca01fc44b0306 0x25dc0c58053812a) (w 0x27c0c1803f0ffa 0xb6c35185f90b5a 0xdc001844b00ce 0x24c502403f80e6))) (q (q (w 0xfa039c7fd00cf 0x1f4c479403f9a2a 0x25632586551a3a 0x6f4496808909f9) (w 0x27e0028b2501ee 0x79405bc12703b1 0x29c00881c30f52 0x9cc3438a930cae)) (w 0x16b42d9809f0dba 0x1a8c2e7818b0b8e 0x112400187430d4e 0x9f806e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,16644890842),(2,14698537099),(4,11807051250635356586016),(12,16980517037),(13,1121530463406276722),(14,14161666199),(15,995415378846400626),(16,1843415),(17,1058472920454709362),(18,118761685926023),(20,12987070831176561827872),(25,172627352502283),(26,554663636047047521131396497552),(27,16644923623),(28,4612122915425300512790),(29,16174932113),(30,1058472921126355058),(31,1117019716214964339),(32,990912328638890130),(33,9298086817901885112352),(34,1752057487357517834),(35,626472622171607635956560248947),(36,1020098864315165366544085942304),(37,307045703955184262902547415072),(38,39050514736438826969657503174860472334),(41,6491138632567066938334700435284000),(45,2877773149089082458118),(46,74962255793757572727169056),(47,344406966280501671422958553329414936330272),(49,1058466873409659014),(51,7718232120),(52,968327251500466193),(53,9335174024612942643314),(55,968390482211733654),(56,307042983687595652805013159942),(57,1117015860608499799),(61,34458186293667916167774230),(62,69521315270104604231188594),(63,124259512541298),(64,1121523315305423016),(65,1080949679992340506),(66,6288255113594685443068380269772822),(67,1013430876665806993),(74,5801076183884966613876289391099936),(75,1085496717980836020),(76,13577312604388663763017),(79,9150625505881367666720),(80,76473708761182572816007283),(82,554663031952743794030865399840),(84,1288079526508888075),(86,128658296430691),(87,1544798451580813362),(89,1010265462141119307110360383520),(90,990912328102019210),(91,1414189110893363245),(92,1121528813870243985),(93,132506252443681),(95,76170444013849974603464852),(96,119860592492571),(102,157232310468630),(103,157232310468622),(104,157232310435854),(105,157231907782670),(107,10470162465),(109,76171477229701770347470880),(111,53332488609809),(113,4026925088),(114,9187518998982763839656),(118,222104838832168),(120,3579064714900919287830),(128,76473745654661374050680946),(129,5111697095938200114170946145419343),(133,891425031574052344718489616454),(136,9298276035057872166944),(139,1085497266796888209),(141,119857237352508),(142,9298244509318241820877),(143,113652235457531251960594505),(144,136905573990569),(145,76473745587107379774406770),(151,129758144454795),(152,9335115470120399896733),(153,127008157278374),(156,93695994230671415091544113),(157,581898317464849825274986209434),(160,4612231017211802509372),(161,990912328974418034),(162,7748177509190992330774),(163,7583760401),(164,62127708831766),(165,1121528813870252205),(167,69823804979453879015858232),(168,12322888959833724805134),(169,61484056442545548688442607980019204146),(170,72846267147486191104483442),(171,132506923425997),(173,63227757338650),(174,4464548965034647355415),(175,9335137998015014060238),(176,9298275971835617951776),(178,1896081971294699607),(183,1414266632906145907),(186,4132304886632550826000),(187,1058472920723660914),(191,4026990624),(192,118211392749703),(200,517972787999858726),(202,231454983217250),(203,2064445),(204,8120885280),(205,123617277250579845555224608),(209,139102986346675),(210,136904768463029),(213,544759813944144032382082695302),(214,12618554794363924963398),(221,14362042400),(230,9187577559523089875112),(234,75264635318065312367788238),(235,15976627795826120540183),(238,470998320750045149527656233564463170265120),(245,1135043461243666545),(246,1711436585663029293),(247,8117553796213009211526),(248,9335174030111171895410),(249,1139547608681250930),(250,4612226513062419324960),(251,1121514518407086194),(252,15200662114420499152913),(255,9298280541963484111028),(257,63224133402646),(258,34155733486840923138981937),(260,4026990640),(261,175925887434784),(262,1139534415279685789),(263,175925618933792),(264,12175256455500754657290),(265,186372858675272),(268,8302021240248908120221),(271,63169731774145141888139278),(273,14362288160),(276,16643489824),(277,9335174030110970667224),(279,471006293541859169428238257925715126272006),(283,936862535436583047),(285,544988887333330976),(287,76171182131347190535807111),(289,75264524660127664743071961),(290,569518312498392242719450267763),(291,4169342504813331980337),(293,554663031952743786334015193110),(295,123709487816849),(296,32702370422052108271164855555639993704510256136198),(299,1121528813870227601),(300,9335038907826619105480),(301,1121528813870252208),(304,1121528813870317745),(311,1630361895557521419),(313,170432020537382),(314,2810190655468767205212252371668176793111748614),(315,479173070185680136428511368532915827367968),(321,69521499696976107013406742),(323,8670960626972531286130),(324,1785883),(326,66196436765371994835517454),(328,931042135182645058132087799841),(329,436892599731879950),(330,13429788193594314154028),(332,1612345298024603689),(335,139103322177569),(339,623987671570099846065510678550),(340,1139543212648005808),(345,1504246261309063238),(347,34760196392142990039318554),(349,463918595677175822),(351,36574175444401838141071392),(353,8389533713),(359,123324010913296564550795343),(361,1139547610694828146),(362,1121528812326690961),(365,413),(366,15200626076826045120544),(367,4169401056007138213937),(368,91268994965547),(369,29017319088589939268976656),(371,76473450488742895968469198),(373,767558189237580618183309672458),(374,103367400792108542871592982),(376,1040445326866129038),(380,990912322330320938),(381,123709286916241),(382,16644022304),(383,114859759901112008570535968),(384,132506654941329),(385,1139547609620979900),(387,76472675644424257424441458),(396,9334597490184164933664),(398,11585690321743191629850),(399,127008090284239),(402,120410819158130),(405,120410953375858),(409,175929981108256),(411,626472924513770032253898473670),(412,981901281160478835),(414,1121523315238363340),(419,11807055750386760491040),(425,3579078226249557213207),(426,11807033223037472997408),(433,1540279456911474758),(434,8486511193478528688160),(435,1540279456911376406),(436,1540278906820018198),(437,972895731307430002),(438,76473450479711503296438304),(447,72544183289052021977407600),(452,4427619445341766123592),(455,117269752542751101043810383),(461,76473745564587181741637746),(462,579423646275164624718456815648),(467,11807051250633477308448),(468,16911826976),(469,138548935098401),(470,1558296054712582170),(471,1558295504352788506),(472,9335043359741414146080),(474,1058466873409667279),(476,8117553798961654112403),(483,1121528813467205789),(488,32989174300698),(491,1135030266030686301),(492,20771641892937597656682705808196436000),(496,1121528813467689120),(499,626472924366164547869290889416),(500,121510733349021),(502,9298240006267967611082),(504,1139543211977171104),(505,960749673774033640112840310822),(507,1843223),(510,264948488289701302294823493642),(511,623997044324473768516387455091),(512,563013181447528474),(513,1139543210634739888),(515,4612122917624323768346),(516,157236673077335),(517,12987052816778052313120),(518,1139534415481421978),(520,856729469219812382932031766554),(521,1558304301049856011),(522,124258908258418),(523,72544182771079783263895584),(524,8855491060922825105507),(525,61484056214735868180431193447038656556),(526,53329669627926),(527,1121523315372531878),(528,129208119345175),(529,1585320401323098144),(531,4464621025927824343072),(532,1139547611097399374),(533,1139547609016713330),(536,68009751716821545016410145),(545,129208120270962),(547,15436898419),(548,15705333875),(552,72543592475269421403996182),(554,9187564045424532250829),(556,3910943954999190028303),(557,8560329705974331482318),(561,127008761372807),(566,96725503095493164817186832),(567,75264524642104469267742834),(568,9335174015815440072885),(569,8486470661086043594866),(572,9335174026811630264434),(579,1121528812863619241),(580,626472924366146531821647741042),(581,9150670557827942711496),(582,14629969947),(590,4026875933),(593,1121528813870227632),(594,1058470171139219629),(600,13577366650333038239821),(601,1121525515335147634),(605,1135026962529394778),(608,9187564045425672847533),(611,1058458625931321514),(613,4612203994514123972650),(614,623997044324487282061497999474),(616,9335174029561348718773),(617,9187564043225575850098),(621,50032745381907),(622,104584702257691367991533587),(623,1657386792527921232),(624,1657386792527921200),(625,1657386792527863825),(626,1657386792259289136),(628,47834259308566),(629,4243228568545302675482),(631,104581381609640746623664220),(632,8892389116448727556303),(635,544997683829071904),(636,76473708761182572748939379),(637,76171514199766513923522731),(639,39881586526881909499062786776014995462),(644,517290348698313165347014245000251636678708),(647,9187577559523090161840),(648,76171514199764861501964403),(649,115461137539186),(651,9335137989764784038002),(657,172631714914354),(660,931043344219167655751412547668),(661,63779392602162),(662,139104933027954),(663,136905641074802),(664,136905640812658),(666,626464158805286995980201558130),(669,8670956121173276205203),(670,9187564043225575891120),(671,1139547610761625714),(672,1135041810500321395),(673,2877885740179345498118),(676,1414193512026939441),(679,136903627808882),(680,7708246677015855167254775164534840),(681,1761376),(683,1761313),(684,138553498501153),(685,1058466323385409671),(689,1121530463204868153),(695,1711436585663037500),(696,1711436585662906428),(697,1711436585126035516),(698,10134380600),(701,614088989689704293045314895904),(705,5301993504),(707,9335110967620418527346),(708,563013732679901244),(709,968387732626915470),(710,8389492828),(711,8276094731445308140653526317793302),(712,2147663886),(714,508960090113040416),(715,123151208546336),(716,4612231007314788188192),(717,213856219643910),(718,8486466158039661658246),(720,218254266155014),(721,213308745809960),(722,220455571390504),(723,222652312666118),(724,224851335921670),(725,224853617901608),(726,3449143),(727,7718322258),(728,53332488618016),(729,3547451),(730,9298280537014675341427),(732,10470252679),(734,53332488683552),(736,75264635322574959376261330),(738,136904768684200),(739,3514655),(740,1017933926604423282),(741,33853944816841031007215656),(742,436897547668373521),(743,432),(744,1139543212648366288),(745,3758506006),(746,120960977133715),(747,3186983),(748,15975443381014925410326),(752,9335174029561080512725),(753,3383607),(756,58830449360938),(757,3547447),(758,3383611),(762,129207784136843),(766,7969961764346053001242),(769,3547457),(770,1139547610761887858),(773,986407080079278103),(776,3187015),(777,76473745650166570851860680),(780,1085494517682487497),(782,72844274430684240670031904),(783,12987016787981637378080),(785,3514703),(786,76473745582604879591497916),(788,75264155653179249926963314),(789,3514715),(793,931042139757982528365619109949),(794,1751959081805037574),(796,3514711),(797,33853797224871843798065196),(800,5906292806),(801,9335133493865563725938),(802,9187491979034468393074),(803,4026941466),(805,37480131907821365445066780),(807,175930249510960),(810,213310893555784),(811,170430141235250),(813,517972787932028935),(814,8523364152535823220878),(815,3285347),(817,9187564045423860482126),(818,1558304301049856079),(819,3449191),(821,1121520566324584562),(823,1441271737995706424),(825,9335174024612539990130),(826,3416427),(827,32340979518189348573102098),(828,1837521980254511180),(829,9187564043225643262066),(830,123159932829723),(831,463919145969901590),(832,1139534964968824946),(835,157236001505306),(837,569518308734706944349917413398),(840,3416435),(841,14316114619603850887185),(842,1058473471284658290),(843,9335061429124296605724),(845,563003285842886688),(849,420),(851,428),(852,11585951457403115806742),(853,94912114339046327239434272),(854,1824024375511933004),(856,563016481593065532),(857,21475295261),(859,67707446474949839825854496),(860,3355787290),(861,416),(862,517963990832963616),(863,68727195123744),(864,4243215057748501389391),(865,616562451916671906465533198450),(867,128653330300961),(868,113259361976353),(873,131951059927073),(884,10552672637123050528800),(895,7505070978810781986970028349177906),(901,8634112177563386011744),(904,59487983428382150590640564383324520527),(905,3758358550),(906,69521130293702676906770446),(907,131956025983003),(910,9187564044325758935197),(920,7717863450),(923,1288072926284922897),(925,846820508149126327687409426454),(931,74962256262181963698995232),(934,9335174030111171772494),(935,1414268829177298970),(938,14832836817),(939,856683827031219585549185794063),(940,96725503095494818245378064),(941,9150621011627119288416),(942,13208413754460270542886),(944,157236269940758),(945,10552654622724272693270),(946,113813212446865),(948,2147696662),(949,193520556769360),(950,13872496542763753201752),(951,126458467762203),(952,76171514199764863985320051),(955,188022394642514),(957,53332220182560),(961,1058466873409683663),(963,9335174018015335997554),(964,9187564034978970435768),(966,76472860111866094232944800),(968,563012083009781840),(969,3547423),(970,136904701427881),(973,157236269940750),(974,157236673077262),(975,15033565217),(976,37783359595007339177345073),(978,170432422887462),(980,1623493640064728121350),(981,256729370700505094),(982,129207784562827),(985,1040449725315334286),(986,27506272503542194532073478),(987,63140865400600210088290008187105935388),(988,8117553800061971415155),(989,1139543212648317130),(990,1135044009322422387),(992,3514721),(994,76473745654661923538010226),(996,11807312349999518785568),(999,4243161012353009795098),(1005,3099395317540793450536),(1008,8670983144970533838963),(1009,986406530055225478),(1010,139103322218696),(1012,100953275899617767240359950),(1013,113260167282715),(1015,2629943),(1018,6510051384),(1020,139103053766856),(1022,136354475016249),(1023,1139547609419415666),(1024,1139547610090455154),(1025,7969961827575354515570),(1026,8080646800015688802418),(1030,9335174030110500782264),(1031,1139547610493419634),(1032,1058466322848489614),(1033,132506923581613),(1034,113648177709826071799431264),(1035,1139543210634641553),(1036,9335174025161289031864),(1037,132506654916777),(1038,9187460451637516640371),(1039,623994324019996184869802205299),(1040,16912711741),(1041,66194370657973198062354454),(1043,126454307012635),(1044,916146359274931756155043266610),(1045,61484137663792735386492122205717807131),(1046,990912325082046578),(1047,9335174026810422042738),(1048,3763370002409312280582),(1049,3449203),(1050,8634058125027579117706),(1051,9298244509318241452204),(1056,66527433523256),(1057,113812741693455),(1058,98967926169768),(1059,9335174030110500823154),(1061,1918659564040838266886),(1062,136355146186809),(1063,2031673),(1065,132505379938511),(1066,9187537018878160076914),(1068,72846488503903778604712080),(1069,6107168782),(1070,1139543212648317098),(1071,1139544862318485724),(1072,1139531116342493384),(1074,9298280537015010918515),(1075,71032915275520298536501362),(1076,139104060407989),(1077,172631043571738),(1078,9335174021863828021362),(1080,1121520013012082833),(1081,13355960682153647882282),(1082,8389017642),(1084,139104597278893),(1085,136904298438801),(1086,1085491220020134095),(1087,1058466323049865370),(1088,563003285842878496),(1089,14020088508102268911676),(1090,9187564043226246914162),(1091,63779392733266),(1093,27447746566),(1094,968390482010407111),(1097,71032952232058840738758770),(1098,1085485721589465289),(1103,136904298930380),(1104,9335038907277064642675),(1105,9298240005718076661856),(1107,986406529787338887),(1108,12987052816778924843040),(1110,921139219441970303187357958226),(1112,9335151511563212128460),(1116,1139531116678127770),(1117,123709823721632),(1118,139104060407869),(1120,977398780709625990),(1121,12987156408366782939168),(1122,986407080079573106),(1124,1139547610493157490),(1126,118211594494102),(1127,986406526230118514),(1129,124258907996274),(1132,50583642456090),(1134,27506161805062804009533446),(1135,1121520016703504534),(1136,8634067138824709456076),(1140,9298244509318241820880),(1141,1135041810835865715),(1142,9335174000970690699378),(1144,136905372598441),(1147,1040449725517127830),(1149,1139547610694869106),(1150,1139539913509396685),(1151,1139539913509298381),(1153,13577348635934797389872),(1157,1121525515335049330),(1158,436899747497435168),(1159,436899196801646618),(1162,175924612169745),(1163,139102986330258),(1164,8486475169637500305608),(1165,1139547610090717298),(1166,75264635363109005894017224),(1168,224851671465990),(1169,13208413754460270772294),(1170,1121523315976634537),(1172,7718010906),(1173,9335169526510470668403),(1174,127008761307271),(1175,1121530463808970968),(1178,175930249510944),(1179,581901340000777810079152406642),(1180,8670987648570161209459),(1182,190221686366282),(1183,6107168790),(1185,61147003124512628533347499552801423432),(1187,1441218403963764753),(1189,8707921672962785788108),(1190,8634067138824910782578),(1191,990912328974811250),(1192,1950152100898144278),(1193,69823546729544850863652978),(1194,100949475365906288218857546),(1195,98416425255046),(1198,1121528814205984976),(1199,1288072926284955665),(1200,76171514199764863649734771),(1202,517964540790104090),(1206,1135041810433212531),(1208,4206335084793312657414),(1209,1085491220019650705),(1210,123708816728209),(1211,8120565792),(1213,96768432914471),(1216,76171514199766513923891408),(1217,626464461073684928479320195186),(1219,9187564043226247209074),(1221,1008923428546789520),(1222,1139547609687761010),(1225,544997684231733304),(1226,157244524331034),(1228,1504253408134668358),(1229,1139531664151781490),(1232,9187514494833447780466),(1234,70730278001252016575266930),(1235,62126433763345),(1236,1139547609419292786),(1237,1139547609688113266),(1246,139103053611165),(1249,11878727712),(1253,1121523315976626377),(1254,76171514199764863985188979),(1258,1058472920589369458),(1259,70730425516595134570651674),(1260,563012082338594848),(1261,1504317188130594886),(1262,75264155635162102235725938),(1263,1085496717980950733),(1264,1630361895557636173),(1267,3763315956463528132614),(1273,544988887064903712),(1275,517973337956999210),(1278,8389001248),(1280,1878069771338743868),(1281,108203325485551235583762470),(1282,7717978134),(1283,136355548889145),(1285,9298244509318174744777),(1286,1666466566462398514),(1289,1823999082314743823),(1291,94904587819736584939773992),(1292,1139543212648112304),(1294,1121523315238314134),(1295,1085496717980852429),(1296,132505379938449),(1297,136903762043084),(1298,1121523315976560841),(1299,8560329705974532849870),(1304,1139539913106604205),(1305,626470506219332373586554446000),(1307,175930249445408),(1309,1585390228700102688),(1310,3394610777814605316125),(1312,616566986089566322167060824244),(1313,9298280541962477576307),(1314,10402816060),(1315,1134960438518874144),(1319,139100905865373),(1320,213309349855272),(1323,9298244509318174679241),(1325,224857711648817),(1326,130306826453197),(1328,1139541011611418792),(1338,8486479672687237652682),(1342,76473598076213430681436333),(1344,9335174027361318961352),(1345,1121523865060548665),(1352,224857711607857),(1353,157236001505294),(1358,1139543212648243404),(1359,9298140911124588765262),(1360,157236270391328),(1361,5132063720829772909830683879964879),(1362,3910984486844402581510),(1363,1288149350664634390),(1364,127007486197895),(1369,12618036865563303231567),(1380,1139547609419415733),(1381,9335174031760506552529),(1384,1085495068377948360),(1386,9187537015030876397771),(1387,76473745654662473696542925),(1393,1441220608355901472),(1399,120960977551507),(1400,9187564045425740357849),(1402,1013430876330262673),(1403,3506273),(1410,1139531116342476954),(1413,616564265231168433073143726102),(1415,139103993348269),(1416,7342856270845887814182767992504394),(1417,5050916749743348250800121921994896),(1421,616566985831266862540575596744),(1428,76473561110659443088392348),(1430,3758489632),(1431,170432020283430),(1433,128107534688406),(1435,9335174025712856998109),(1437,139103322218524),(1438,1121528813870399654),(1441,1049465171377447046),(1442,9187564032779678744752),(1450,1139543212648366256),(1454,132503232192680),(1455,16174710961),(1456,1139543212648358057),(1460,12987016787981905813536),(1464,1121528814205984944),(1467,1085491220020134100),(1468,1139544862318485692),(1469,1139547610761887925),(1470,12765628834750780792858),(1472,1139544860908757149),(1475,136904701657257),(1478,1121524415823773900),(1479,1058466322915647630),(1483,8597218685024632193230),(1488,1058466323519627468),(1490,1058466322848104590),(1491,9298194954321929101383),(1494,9150598488137800417440),(1496,9298240006267967209642),(1497,1139544860908748956),(1499,9335137998015416565948),(1500,9298244509318241714317),(1507,136903225057464),(1508,1932092624492707862),(1510,170432020283414),(1515,14631010331),(1517,8265123242997524987979),(1518,188031051685970),(1519,1753111),(1525,170430141235238),(1527,1237131),(1532,1837537373954220104),(1540,26105569286),(1541,1121530463808970936),(1546,26105536522),(1547,96768164479019),(1550,1058470167649075334),(1553,921139219441970303187357696050),(1556,1121528813467697312),(1562,234211372563619850),(1563,234211372563652614),(1565,1121520016233693344),(1566,1139543212782420168),(1568,61479310120983581885907971940762877992),(1571,14161445043),(1573,1139543212648169648),(1576,9335174027912148689113),(1577,224855429701647),(1578,111829881547431942942285874),(1579,1139543212715114672),(1584,1010267275345448851108805279782),(1585,33853944816850376856051752),(1587,626472924366146536769786151119),(1602,1121528813870317752),(1603,119861129461783),(1609,136349911293980),(1610,136353266909241),(1611,75264524637605818181296335),(1613,9335174030110903369933),(1616,85771570864144),(1618,131955220553809),(1622,10552672637123050078222),(1623,138553095847963),(1631,8855139796093801996316),(1636,76171182131347190535807123),(1638,1139531116342124698),(1639,9335169515515353694236),(1640,1134960438518939680),(1643,103916265373852),(1645,120410617757789),(1646,9335174030110903509197),(1648,1139544861915750605),(1660,75264524642109967430238414),(1674,1835041),(1675,119857237147681),(1679,123159932780577),(1683,1179681),(1687,9335174030110903435477),(1688,1277985),(1689,8855419053355559501905),(1696,563016481458847816),(1698,123313975794438577060413468),(1704,12765664862997775466522),(1707,1139547609688113333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2333052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59207fc1c5029d 0x112407f86dd0702 0x3fc36e80730d46 0xfc01b8449013e) (w 0xf44359403f9a2a 0xb6c2fc809d03ce 0xb9c18384f280e7 0x145a04fc32b07de)) (q (w 0x269207fc3ef1036 0x23820a6c32b07de 0x27c36c414f8ff2 0x27e4bb807302d2) (w 0x3fe0a6824101fd 0x102c1bc863b1081 0x78c3e088c50e1e 0x2bdc09e808903d2))) (q (q (w 0x7144bb87130fea 0x34604780d082cb 0x135c225809f02c9 0xf0c0e283b0813f) (w 0x27c36e83810b7a 0x59e001803f0dd6 0x2fe40e5888b0ced 0x2440f4893515c6)) (q (w 0x3c408182d1011a 0xb6c2fc83a70012 0xe0422580db13e6 0x2601b86eb0dba) (w 0xfc001809f02ce 0x1b7204fc4d70dd6 0x3fc39a40db919e 0x24c37981e90dba)))) (q (q (q (w 0x1ff4389807302fe 0xfc01b8003013e 0x109c0a68082813f 0xddc1bc809b0482) (w 0x1c4c04488c5119e 0xc11181c50656 0xdc04f86eb007e 0x1c4c1bc860a8107)) (q (w 0x3c60b281c5084e 0x3c436e84f70011 0xfc001844b0106 0x10e413740098dd6) (w 0x78c076807f0b4e 0x23c04586dd0cea 0x1aec0bf816d02e2 0x1cbc2c181490332))) (q (q (w 0x2439687030ffa 0xfc01b8003013e 0x407e40098dd6 0x2a442d1862f0bae) (w 0x18e4104816d02e2 0x345400440018d4e 0x1da404d88228013 0x23dc04481448107)) (q (w 0xc7c1958379038a 0xfc37580090446 0x53a004cd150006 0xfe0bd8301102e) (w 0x27e2c88c530ed1 0x3c604f808f1241 0x213c07ec3f71409 0xfdc38940ff8012))))) (q (q (q (q (w 0x7aa081c009109e 0x1dda0a2ca07038a 0x1e34353830d0c72 0x536106864306f2) (w 0x1b4c36b81e90001 0x21c2ab86dd0d92 0x174c2d68beb030a 0xe84225894d0d46)) (q (w 0x5340a280dd0126 0x3fc69883e50176 0x40c06a85570dba 0x601b80030012) (w 0x21e06a8af51a4d 0x40c69883e50002 0x1c7a000c0030012 0x2f6c6a8400393ae))) (q (q (w 0x79c24e40098e3e 0x16e40d581fc81ff 0xaa442c8a210766 0x13e425e8c4b008e) (w 0x5e40bd805e808f 0x6447e804702d2 0x12f4250815f025e 0xbe2023c001088e)) (q (w 0x11c1f7885f0a32 0x111c42e815f024a 0x2ac20840478002 0x25202fc6a70c56) (w 0x147402a80df0526 0x1c84414846d0816 0x19442fc805f0e4e 0x16b435385c705b6)))) (q (q (q (w 0x1560c586a31066 0x11b202fc57b0e01 0x15433e873312be 0xb6c2fc818b00be) (w 0x1a8c2d686a70b8e 0x22c42540558002 0x79407c80fb04de 0x1e9421d871303c6)) (q (w 0x1bd437b8c930666 0x16b416d85f902de 0x62c2e785b30d46 0x10ec39e405f80e6) (w 0x7840bf8333109a 0x141c28285190afa 0xb6c2fc88e1061a 0x1bba04ac6a31066))) (q (q (w 0x1cc04a83ef00be 0x19d402a892b0316 0x159c00080470d76 0x79c51e404789ae) (w 0xd5439386fb0796 0x77c2f685f9068e 0xaf4245405597ae 0xc340508373042e)) (q (w 0x24f41d780890786 0x17cc2e3862b019a 0x2ac3e781df0dba 0x2a74132885d024a) (w 0x111c3dd8a1f097a 0x3024528405f8316 0x7640c980f901f6 0x17b407a87a503be)))))) (q (q (q (q (q (w 0xdb42fc81790bc6 0x17c3938721068e 0x994140818b00aa 0x217440987bb024a) (w 0x1560238001088e 0x1c202fc89504b1 0x3c2f4849309b6 0xe22038c93f10b6)) (q (w 0x113c0ee825306ba 0x214c10e877b0676 0x99416282c90596 0x18ac333867500e2) (w 0x1aec487804f0b8e 0x216c353843b0d46 0x1c9c39e87430156 0x305a038c4d70002))) (q (q (w 0x216c04ac731009e 0x151c0a940a18156 0x28439088290876 0x1b7407b83790dca) (w 0x22404987a50c3a 0x16b4333883302d2 0x62c35189770e26 0x159c0008071038a)) (q (w 0x16a038c055008e 0x4a42fc87a9128e 0xb6c32d808b024e 0x1cac42d893f0e62) (w 0x1c7c33e872d0e66 0x11c155800100e2 0x333c1de407180aa 0x42a050c09b013a)))) (q (q (q (w 0x19b430b821d0422 0xc42cd85a10592 0x33c048808d009e 0x17c36e80a10ed2) (w 0xe8415584d704ca 0x1a8c33386a70b8e 0xfbc45e817e8063 0x49c255816f0836)) (q (w 0x19d401885e90926 0x1aec33388330b66 0x1d0c21d86a30b9e 0x135c2b380010e7a) (w 0x18d424b40319256 0x12ac02f82650b46 0x315c372808b0dba 0x1c4c32b8015020e))) (q (q (w 0x5a40f081e303ca 0x25dc19981c50f4a 0x17e42d686750316 0x24ac16d86a30d76) (w 0x11c02a80710062 0x27441586f28063 0x17438640478136 0x25406740558e4e)) (q (w 0x3dc00a8107186e 0x5a438981e303ca 0x25dc0e283330f4a 0xc40c58055002b) (w 0x1a9c2e382db0bf2 0x2a9202ac6a30b5a 0x1cc4494808b005e 0x2ac42d805d801e))))) (q (q (q (q (w 0x1a9c2e387270ec6 0x17c0c5801480bf 0x1a9c2e382db0bf2 0x116200ac6a30b5a) (w 0x1cc428f816d02e2 0x1cbc42d881512ee 0x5438f867d0e66 0xc400082db0d4a)) (q (w 0x15c0674015891e 0x78c2d18c151812 0x5b40b8808f02fe 0x1c342c181490a92) (w 0x16cc35385c70e92 0x494398405f8b9e 0x17c14084a90142 0x20c202fc48f088e))) (q (q (w 0x5b40b8808f03c6 0x25dc0a483330f4a 0xb6c2fc87050316 0x250a038c6a30b5a) (w 0x16545b4840b070a 0xb7c4a1408d85ae 0x78c1c28387040a 0x32544bb8333084e)) (q (w 0x159c3738071011a 0xc400a805f091e 0xb6c34486510bf2 0x26c5d240958002) (w 0x336367873100c2 0xed403083ef197d 0x119c26f82cb171e 0x3fc37381f9019a)))) (q (q (q (w 0x128425484ab024a 0xb6c34480950502 0xc400a805f088e 0x12ac16740958002) (w 0x14740f085811522 0xccc1f785190a3e 0x1c0c1aa881512ee 0x5402f872b08ce)) (q (w 0x1a242fc80310e5e 0x404a82db0d4a 0x1bcc1f783b4819b 0x49426f80ff0596) (w 0xa0425084a90956 0xb6c2338689019a 0x17c04a872b0e5e 0x540188001088e))) (q (q (w 0x16c48a87a8802b 0x22c39881270252 0x1d8c055885b011e 0xb6c2fc87270e86) (w 0x16a02fc6a70b8e 0xb24015826509b6 0xae02782ab106a 0x1cc4067812900b5)) (q (w 0x23c04586e5186e 0x6e40b6817103c6 0x62c4bb81c50666 0xaac02f86e703f2) (w 0x171c16d85f900aa 0x5435185ad0d4e 0xc4432a40558062 0x8844f084db0b36))))))) (q (q (q (q (q (q (w 0xc5ed826f0cca 0x1c7c353862b0e06 0x1ff40a340038e5a 0x87400b80030056) (w 0x1cbc491885b1406 0x19f439687330e56 0x199c02a870b0e3e 0x5435d86750d46)) (q (w 0x1932001c0010062 0x9bc4f083db01e2 0x10ec5b4834300e6 0x1d0c3a4870d0e8e) (w 0x5e16d86510e7a 0xde4372843b02a5 0xae21386dd0112 0x62c0e284f70372))) (q (q (w 0x5c373807108ce 0x20cc33385ad0ace 0x5435d86750d46 0xc1d080010062) (w 0xedc13c88b0802f 0x140c2838519061a 0x5bc21d818b07de 0x1a8c419873d0e86)) (q (w 0x14a02ac5cf0b66 0x1ce40c58977038a 0x1a8c2d682db0bf2 0x13dc015871280a7) (w 0x1b9c233818b038a 0x199c00b805500a6 0xc400a86a31066 0x126200bc0030002)))) (q (q (q (w 0xabc15884e505c2 0x13c16d86890e06 0xac2c589948057 0x87407b8089009e) (w 0x280c3ad8769019e 0x1cac39780471246 0x5c385872d0e66 0x199c41986750006)) (q (w 0x1a9c35186bb0b8e 0xe0008031002a 0x15bc0e583d50b95 0x168c604895e802b) (w 0x79407d810702ea 0x62c19987a503c6 0x72c2e540178e7e 0x7a449a8ae30ade))) (q (q (w 0x25dc00b851b0052 0x17e426b83a702c2 0x171c16d86af0ca2 0xc35185ad0d4e) (w 0x318a00bc001091e 0x2b8c2b8856f0396 0x146c0f4893513fa 0x5c015c7330e6a)) (q (w 0xc16d85f90d5e 0x30d200bc4d7091e 0x78c0f2802f0f92 0x24fc4bb83330e9e) (w 0x17e43948caf195a 0x16b435385c705b6 0xc62e785b30d46 0x24d457180150b31))))) (q (q (q (q (w 0xc428d81e913fa 0x5616d86af0bf2 0x5ac0f1808f186d 0xccc354874f128e) (w 0x12a44bb81250eb2 0x111c08880150502 0x16b416d85f9091e 0x42e785b30d46)) (q (w 0xb6c2fc86af0056 0x5c26b848f0006 0x5e2ad800a802b 0x1bb2015c0050a76) (w 0x1400b40478006 0x1c3c0188cc9103e 0xb6c3288689011a 0x111c39f87510e96))) (q (q (w 0x140054017891e 0x5a018ccc9047e 0x123c00180010d7e 0x125200ac6e1002a) (w 0x5d200bc127095e 0x29c022c5a3008a 0x43400b831d0382 0x5fc2e385b30cea)) (q (w 0x10ec2e786bb13fa 0x135c39e87430d4e 0xc00a804703d2 0x28c42540558002) (w 0x7a40e2817e80bf 0x2fe2023c04700aa 0x66c25680558132 0x1d0c3a4888300e3)))) (q (q (q (w 0xb6c35786890e7a 0x3361ec8740812b 0x1ce43ed843b023d 0xf4c09f80cd0282) (w 0x2b8c2cc856f07aa 0x24d408680950a36 0x199c37681e913fa 0x1a8c2fc86a50d5e)) (q (w 0xc000804705b6 0xcfc3ed4047802a 0x47c0f6810d13c2 0x19d40bf86b115c6) (w 0x17e435286af0cce 0x1aec0f489fd110e 0x1cd428d82db0d46 0x1c2c39687330e56))) (q (q (w 0x40018015008e 0x125414a85e88007 0x1a143508c23039e 0x20cc0f181e50b56) (w 0x4fc24a40158d46 0x41c0c84047824e 0x5fc5968015021e 0x284c2f440958876)) (q (w 0x7440e78769019e 0x3b43508c23031a 0x171c0f181e50b56 0x33635188330d4e) (w 0x1bac00181c501f9 0x1dc0c386768007 0x15f203bc7690c8e 0x2eb206fc57f0c66)))))) (q (q (q (q (q (w 0x93c07382fb1176 0x214c16340e787f2 0x13a4027821d0e1a 0xe840498a9300f6) (w 0x3b635385c70e7a 0x19e402d817305b9 0x3444587771526 0x255438680050016)) (q (w 0xb6c13280a3014e 0x1a9c31c86230b8e 0x1b54427814681fb 0x1d2407e873301ce) (w 0xc3419286dd01da 0xfbc6668143105a 0x1cf43a880a10df6 0x1c52050c09d0136))) (q (q (w 0x1c4c0e881430196 0x209c0e2833307de 0x39e16d85f90136 0x3b603f83470889) (w 0x794112869305c9 0x189c2d18ab306c6 0x72c1dd8c09061a 0xf0c14b80910392)) (q (w 0x27cc45488230632 0x39c07686dd0702 0xb6c32885f90136 0x39e26b86a70c72) (w 0x3b62068ccd0de5 0x1c4a07ec3e30d2d 0x40e3fe80ff8126 0x3f40818bdd16ed)))) (q (q (q (w 0xc3419583250dba 0xc00080e701da 0x1a9c31c809d0136 0xc14480a10dda) (w 0x201437740e78002 0x1be42de8b6906f2 0x50c6668b050786 0x40e16d86510656)) (q (w 0x1b741c080931045 0x26c050809d0206 0x39c00080030512 0x3b4195822281cf) (w 0x26c050809d01ce 0x1bb400080030512 0x22404980da813b 0x36e0f080de8143))) (q (q (w 0x37e22286811545 0x15c0b8816d0f51 0x30540eb40e78b06 0x1da42e7814700a2) (w 0x86c5998a3280a3 0xde4201837516ee 0xccc0b483b103c2 0xb6c2fc8977038a)) (q (w 0x7c1a384450d02 0x1da404482db0bf2 0x4001876917be 0x2a741b5821a81db) (w 0x37c2c581570466 0x33c02780ed17be 0x1a9c3b485c70112 0x1c9206fc0030002))))) (q (q (q (q (w 0x8ec39040ed82ba 0x1a2432880ed011a 0xe1c123408d85b6 0x243c0bf8b2d070a) (w 0x1c143808c950096 0x12e3b4808d0e12 0x3c07383f70e5d 0x1da435385c7019e)) (q (w 0x1c2406d8704811b 0x17e400f8333011a 0x265416d86a50d12 0xafa046c6a70b8e) (w 0x18ac076866505ae 0x104c3d440db8d4e 0x36c384870102e2 0xc344bb8333027a))) (q (q (w 0xb6c2fc847311a6 0x33c00780890c56 0x11143b486a70b8e 0x2340258995091e) (w 0xc00086a70b8e 0x12e04e86eb01be 0x6d402d802f0d71 0x8743ae808b00a2)) (q (w 0x13c04482ab0b16 0x171c06786e7001e 0x1a8c33387690d4e 0x12c3b48bdf0dc6) (w 0x1bac04e800101be 0x4c4037404b8dda 0x784020827d0936 0xccc22287f910c2)))) (q (q (q (w 0x233c46288cd00fa 0x1bac5ef832b00fe 0xb6c2fc80030096 0x171c067804f0112) (w 0x27400087690d4e 0x9f443040038dda 0xde41e182868083 0x17f2025c61f16d2)) (q (w 0x1be1e4869b06f2 0xa03ec07b0dc5 0x13c5d2400385fa 0x1a1c549808d8136) (w 0xcac4668936813b 0xbb4048822e81b7 0x171c360822709ba 0x1a9c31586390c46))) (q (q (w 0x3b668a800281bf 0x40e39e82ed0e4d 0x1dbc17681e90f6d 0x32bc081838306fa) (w 0x30439d8379041a 0x1b7406a80c717ae 0xb6c35780e101b2 0x3062ab86a70c72)) (q (w 0x10c41a180c9043d 0x259417684dd0d82 0x1cf4393870d044e 0x18ac31c85c70dba) (w 0x1b8a063c5570d4e 0x37c36f40d98002 0x31c2ab86dd01b2 0x400180ed0182)))))))) (q (q (q (q (q (q (q (w 0xf0c04340c18db6 0x1b7c2ab86dd12ca 0x3b400180c10512 0x19fc1c187b4810f) (w 0xaec064805900ae 0x15e2ab86dd075e 0xc3c13386ad0a51 0xb6c35288d9075a)) (q (w 0x1a7433086a70c56 0xe8c55940c18cbe 0x3044cc80570d5a 0x18ac31c86230cc2) (w 0x155c36e82270d4e 0x9ac4cc80568183 0x155c36e822716fa 0x1ed4008875c80af))) (q (q (w 0xd841c1835f01a6 0x15a41038902818f 0x1542069c76d1326 0x54206fc1c90a4a) (w 0x9b4064809104a2 0x18ac31180570cfe 0xc5435186670d4e 0x1b6a081c5570dba)) (q (w 0xeb4132810314ea 0x10dc1e1837911b2 0x354693830512e6 0x155c353862b1a62) (w 0x264c10384e4820f 0x83421a83790596 0x42e23380d507f2 0x188c02b80c10881)))) (q (q (q (w 0x2e9c49186a70c56 0x1b9c233810b0e1e 0x1a2469885570dba 0x15e351866705b6) (w 0x1bac05581070dcd 0xc04380ed01b2 0x31c08140c18002 0x155c36e84b104da)) (q (w 0x119c2e382db0d12 0xeb446c86a30cce 0x15c36d86a70c56 0x36437580ab020e) (w 0x4001808701da 0x37c28440c78182 0xf34069838303d2 0x17e436e80c7079e))) (q (q (w 0xb6c35786a50d12 0x3b4055810700ae 0x36437580c1010e 0x15e00080030aae) (w 0x34c4373810b0dd9 0x2ac08382db0d12 0x21c07680d90dd6 0x1902060c0010006)) (q (w 0x31e6a082250706 0xb8c26f85690521 0xf3c1e680d30706 0x38406e86dd018e) (w 0x155c16d86a50d12 0x30437384670556 0x1bac055810700ae 0xc06c80ed010e))))) (q (q (q (q (w 0x1b9a02bc6df0002 0x1b8c1f88d310216 0xb6c34486eb01aa 0x8644ed83b6810f) (w 0xd9c1b48379061a 0xc3455940c187ca 0x99410c83b706f2 0x3240a882bb0596)) (q (w 0x1b7406a82270182 0x1a9c31c86230aae 0x34c406c86db07ca 0x30602b800301da) (w 0x1bb40f480d31105 0xed41bc86e50dce 0x1bac69382f50432 0x2ec06086e3010e))) (q (q (w 0x1abc0768d3107ca 0x35416d86890d4a 0x15e02b80030002 0x1c3c36b8caf0b99) (w 0x2f1c5db40878e6a 0x2cb407181bf03c2 0x2ee2e88b5502d2 0xde40b489fd010d)) (q (w 0x262c10d85b50946 0xd2060c47b0f7a 0x302c12188eb035e 0x6fc0f088210aca) (w 0x5a425f8b2d01c6 0x3040a5825b12ba 0xd602b847b0176 0x174456585371441)))) (q (q (q (w 0x5ec12d40c7897a 0x2fc03680c28193 0x1da455381ff0136 0x24bc04481a906b2) (w 0xe344b08371190a 0x273451086a70b8e 0x1ca2036c0570f7a 0x5fc280831303d2)) (q (w 0x321449781bf0a32 0x165a05fc6a31066 0x116c21c80bf06f2 0x324165806d0dba) (w 0x15c23d8035018e 0x288c697821a806b 0x44c5bd8b5c817f 0x128c64d84c90546))) (q (q (w 0x2fe59e89cb017e 0x98412d40c380ae 0x31e23d845b19f2 0x304069c15904b5) (w 0x112459e80c70186 0x34ba060c057006a 0x324510845b071a 0x32406040c388f6)) (q (w 0x30c1ff806d00ae 0x15c01a84490182 0x2754520894a806b 0x1b62598443012e) (w 0x4640998ad10a69 0x52c12d8c9b01a6 0x30623d88c9101e 0x262c565825d1879)))))) (q (q (q (q (q (w 0x11ec296880f0182 0x30e243846e8183 0x17ec1eb88211401 0x6fc0d3864f018a) (w 0x31629881a50abe 0x3ac06288f101e9 0x5a45dc89810296 0x1b44ae84ab04b6)) (q (w 0xde4043847b0182 0x31602b80c10186 0xa9a06cc26109a5 0x30406c86dd0126) (w 0x1b406282cb073a 0x28da06cc057006a 0x1964251860302d2 0x295c043876b0436))) (q (q (w 0x262c1ce80d906f2 0x1b406080c50596 0x15a043c057006a 0x2302062c0870192) (w 0x10ac19b8917000e 0x13340df89c2800f 0xd441a5855f000e 0x2884297867b071a)) (q (w 0xd40368087018a 0x1c22003c05708f6 0xd66998717056e 0x39a036c0071949) (w 0x524043c85b001e 0x1b60368552818b 0x34cc05282d70069 0x2435b40358896)))) (q (q (q (w 0x1a9c31580350cfa 0x26003806d0dba 0xf6a01ac05901cd 0x32c036c64d0526) (w 0x16c40a480f10686 0x123405380ab0ef6 0x171c01a80ce814b 0x1b9c2b380a50d4e)) (q (w 0x2636d80070012 0x2438180c50e3d 0x83a004c0070dce 0x7a449440c582e2) (w 0x1da2064c7170e96 0x21e3948caf010e 0x1eaa06cc0ab1251 0x5fc0b8816d011e))) (q (q (w 0x7a449485830292 0x7a406c4087810e 0x32404387010e1e 0x1dea004c0070012) (w 0x7c043c9ab06f2 0x24341e1808681b3 0x329436f80d90dba 0x101c3a540878dc2)) (q (w 0x276206cc0ab05ae 0x364384870f153e 0x70c06240d99a66 0x34602c80d0818b) (w 0x291a06fc0930291 0x2436f808701b2 0x1cb206cc057000e 0x1cbc49f842103ea))))) (q (q (q (q (w 0x21c06c871f0e6a 0x15c2a280070012 0xa6400a8076800f 0x10ec3338675012a) (w 0x1c1438386a30d76 0x7da043c0570a8a 0x13cc27a84bf090a 0x38621d80cc81b3)) (q (w 0x162449a84651505 0x26aa075c1e90f22 0x26aa076c4791446 0x288406c40f18246) (w 0x5a4092897a81b3 0x160c3a781b70207 0x1bc387818b09d6 0x16b442d80ab009e))) (q (q (w 0x41e2e785b30d46 0x1b72085c6bf0e51 0x9d420386e9020e 0x216c055800f121e) (w 0x123c0af810b127e 0x42e35385c7088e 0xacc03a824911b9 0xdc410e8339048a)) (q (w 0x16541bc85e106ea 0x1d5c1e286e705ae 0x42c353862b0c46 0x15c24781070156) (w 0x24fc42d800f0112 0x794017884a80eb 0x21ac398808b03c6 0x3c03a8709018a)))) (q (q (q (w 0x17e449f885b0156 0x42c2e785b305b6 0x39c05280ce805f 0x34cc380872501a2) (w 0x1d635385c70d7e 0x1d449f802f17bd 0xbe24780070216 0x1b5a052c17b01b1)) (q (w 0x3660558069080e 0x29406c80690d95 0x181206cc9a10202 0x321c3454101897a) (w 0x1b7435385c70812 0x1bc38740d981b2 0x1c06c86da820f 0x1d2a06cc02f00ae))) (q (q (w 0x216c203800f01ce 0x3b408380ab127e 0x41e0dd80ab003e 0x22464380e70fd1) (w 0x52404783790c46 0x1c04392877b0d4e 0xbc06c81071a66 0xe3c1a9402f80ae)) (q (w 0x169c0f285df0256 0x1cc4435808b182a 0x1bc04380a90eae 0x216c343800f0dba) (w 0x18ac2e380ab127e 0x135c2e785b30d4e 0x39c27f40878dbe 0x173c2d9886b03ca))))))) (q (q (q (q (q (q (w 0x216c49f800f0156 0x314070886a801f 0x3c38287090e0e 0x2ac34386dd00de) (w 0x171c16d85f90a8a 0x3e2e785b30d4e 0x24c1c4846902a5 0xd0c4f08089190e)) (q (w 0x62c0a4843b06f2 0x1c9403a877b0b62 0x3c3908d330e02 0x199c4198675010e) (w 0x15c2a286a30d76 0xff2007c02f000e 0x1d1438784ef0152 0x24fc03785c70c56))) (q (q (w 0x111400f886d0d4e 0x3c437440758156 0x243435383c30b8e 0x111403a86dd1102) (w 0x15c017800f0dbe 0x1dc2007c6e1000e 0x2582017c9cd0726 0xbc1dd83bd15aa)) (q (w 0x288c4b6837080eb 0x31a043c4a30a1e 0x2a623d80bb0892 0x24d40b481bf0a21) (w 0xfb41de40d9946e 0x24444580b281c3 0xa63a580390052 0xe62688a610afd)))) (q (q (q (w 0x254a048c7870ce5 0x2ce10a82170726 0x3c6190838d1231 0x22b2083c3931485) (w 0xa0c34c830d06f6 0x1fac0658c09199a 0x159c35188330136 0x14b43c381d48197)) (q (w 0x112405f410b8656 0x15d205dc47b0176 0x144429e8087037e 0x1c3c03486d702f6) (w 0x2ec16d85f901b2 0x123c355408780ae 0xffc06c84490e1e 0x2a42fc85ad0b66))) (q (q (w 0x1b7416d86a30b9e 0x2e5a043c057010e 0x86a054c5650f12 0x7841818a2105aa) (w 0x288c05481bf02fe 0x2162054c17b102e 0x106a05dc4bd11fa 0x11e21d8095008e)) (q (w 0x160c0b480bb0da2 0x111c26b80690d9e 0x159c35188330cce 0x1fe41658ad68177) (w 0xde41c98a230ed6 0x151405480bb0852 0x212054c2db0ca2 0x1a9c2e3818b0126))))) (q (q (q (q (w 0xd92042c6a30b5a 0x1b74042842906f2 0x21c35d86750152 0x5d2054c057001e) (w 0x5c08680bb8382 0x1b444fe89350876 0xb6c2fc86d70d9e 0x43e35f8744817f)) (q (w 0x10ec04a81270835 0x20cc333873f13ee 0x4d405d41118d46 0x27f449a8875021a) (w 0x45c255810f0222 0x277c0c580bf02f6 0x17e426b85450436 0x3c4034844705b6))) (q (q (w 0x40a034c6db020e 0x9cc4fe8875009e 0x214387818b1526 0x19d405480690dba) (w 0x1a8c35d85c70b5a 0x3c02b80870d4e 0x3dc1868b0a80d3 0x2874230836f0112)) (q (w 0x335a043c4810472 0xd6c2628561017a 0x14dc18188b90642 0x2a63fc821b1502) (w 0x288a05dc8fd1396 0xc342e083930082 0x112428185070a32 0x288c05d40418872)))) (q (q (q (w 0x222c06740bb91fa 0x1a9c2e380d101ce 0xd0c1ed864d017b 0xa3c373859516d2) (w 0xe844e587f90c26 0x1cc16d86510ace 0x1a8c419818b0082 0x184c0fd8038817f)) (q (w 0xe65c389cb01ea 0xfbc01c85391701 0x10405d80bf0dde 0x1a8c41980730316) (w 0xe602b800f00d2 0x28c084801113cd 0x1a1c01682730e26 0x16b4020c0931526))) (q (q (w 0x1b7435386a30b8e 0x192a01cc44b0072 0x2da407383430526 0x19441d086e70b2a) (w 0x171c068807305b6 0x288c05482490d4e 0x2fe02b856711fa 0x39c05e834300d9)) (q (w 0xb6c328859516d2 0x1a9c2e380d100e6 0x11e023841680db 0x2fc03687390e82) (w 0x199c2b383a10a8a 0x1aec33a86a31066 0x15e205fc057088e 0x146418688b114ba)))))) (q (q (q (q (q (w 0x1b6a081c5030a0e 0xe40078069017e 0x1aa425a84e0817f 0x10ec226884b0cf2) (w 0x21406587050e12 0x42400881c10b52 0x9cc389802d0146 0xd940498a930d0e)) (q (w 0x16b42d980bf0dba 0x1a8c2e786890b8e 0x151401c82db0d4e 0xe6034800f00ae) (w 0xdc4012835703dd 0x16d2012c3210b82 0x1c4a012c025171a 0xdbc04484570ac6))) (q (q (w 0x9f466d40bf86e2 0x2fc1bc8a230846 0x140c2838519061a 0x20cc16d86510316) (w 0x2fe22484390d46 0xfa409d81e91489 0x1b2065c6f90e96 0x123c4e580cb0d7e)) (q (w 0x17a065c0730742 0xcc0e181c1026a 0x7a449a88751252 0xb6c2fc874b0b06) (w 0x171c06885cf0b66 0x43a02fc18b0d4e 0xb6c2fc806d01d6 0x17c2ca837905ae)))) (q (q (q (w 0xe405f83a10196 0x1b6c02b800f00d2 0x269c008805a817f 0x1c2413980a303d2) (w 0x1a1c01680850e1e 0x1a8c2e385ad1526 0x1a405f86dd0d4e 0x3ac35f40bf8072)) (q (w 0xde403682db0bf2 0xe8402f82d70b2a 0x1560cd805480bf 0x27644fe80c500e1) (w 0x1c1438787090d7e 0xb6c34485f900be 0x1a401c80bf00bf 0x2c4a034c00f00ae))) (q (q (w 0x47452e894f04ae 0x244195847b13ba 0x1b603f84430166 0x34437380e70519) (w 0x1b6c19586a70b8e 0x15c034800f00da 0xfc18087c480db 0x133201fc1f10182)) (q (w 0x11ec0bd83011126 0x6fc27d895080e3 0x173c1bc8c8504c2 0x31c22180930106) (w 0x15c034800f007e 0xa201fc06d0dba 0x1da42c8805901ce 0xa616d86510126))))) (q (q (q (q (w 0x27f44ec8a5b0b1d 0xa438787090e26 0xde432886390ce6 0x24c04182db0d4e) (w 0x3c03686dd007e 0x279a014c05700d2 0x1914314403f8212 0x334437040598656)) (q (w 0x6f2036c3790dbe 0x62c5e680a3007e 0x1644421877a807f 0x13c3cd86de8107) (w 0x22404986dd0f66 0xc7c1c6865c8167 0x16442e380b2817f 0x255c20a40c18d4e))) (q (q (w 0x25843c140c7803a 0x186422a89cd1742 0xc2a065c28109e2 0x212a073c4351176) (w 0x54c03c819d08d6 0x199c0ed85070a06 0x173c2d986a31066 0xf5410940eb8112)) (q (w 0xd0417588830636 0x20a4283801703a6 0x1abc0c5843b0996 0x19d435188330b5a) (w 0x2ac05180a70d76 0xb6c34484ad0132 0x4a403680ea8133 0x62c398843b026e)))) (q (q (q (w 0x1b63b4808f1252 0x1be390806f0e7d 0xef418683c30099 0x2e94140887f009e) (w 0x24c06d86dc809b 0x1cdc65040db8112 0x1a9c2e387690fd6 0xcb42ea837081d7)) (q (w 0x12c13b86dc820f 0x42640e80be8097 0x4464008c471235 0x2c6c217848511d1) (w 0x1b72089c2f3192e 0x78407141178aae 0x33e02e80ce8233 0x15942b08a0d172d))) (q (q (w 0x20440b184a8823b 0x178410d881d0502 0x47e22388ff1446 0x1c5c33c84b509c5) (w 0x16c33e824b186e 0x13c0088ba51116 0x9cc04d802d0146 0xaac3438a930126)) (q (w 0x70c0e081238dba 0x1a2408f86dd00ce 0x173c2f5879305b6 0x194005412980ae) (w 0x260c244880317de 0x2ca424d8a2303ee 0x161c296853f03e6 0x1ffa095c54f01da))))))))) (q (q (q (q (q (q (q (q (w 0x7840bf81bf1476 0x194407683c30256 0x19f2095c2d305b6 0x13c10e8ba50106) (w 0x2a4c04986410136 0xde42e787930d0e 0x3fc0df87ff0107 0x15c094812b0dba)) (q (w 0x4a401c86e08253 0x4c601c86b68257 0x3b6076810b003d 0xde43ff81bf01fd) (w 0x3b436e80930506 0x345402b81290256 0x79c59d862481db 0x19c2a480e303c2))) (q (q (w 0x1b7444f85cf0b66 0x15c247811f11fe 0x1572085c44701da 0x14ac28c891d1666) (w 0x2f3404488df061a 0xe440c5811d037e 0x20cc2e785eb01da 0x22608580570d46)) (q (w 0x9cc3438011186d 0x38c0f2810b9526 0x1e4c03381c10a92 0x47e2e785b30bd6) (w 0xb6c2fc848f018a 0x19c0e1811e8253 0x1b7409486e680cf 0x25d469840898112)))) (q (q (q (w 0x47e14f889f1a4e 0x22607680570112 0x994289882f01e9 0x2f5c46c83ad061a) (w 0x1a9c2fc862b0cde 0xf0c1fc83e305b6 0x1ffc4d589a9037e 0x2242968ce1113e)) (q (w 0x472044c0ed00ae 0x302406740ed8722 0x4f40f1808f0b46 0x1e4c3fa8b2d0e26) (w 0x1afc37640cf8b9e 0x224094c48f023b 0x347c05584008257 0x4aa099c559022e))) (q (q (w 0x21c469341379a2a 0x4f606a8d310277 0x32b4657805d0ed1 0x1762e787930d7e) (w 0x4fe08b8caf02b5 0xf941ef82fb01ad 0x1f8444f8c3b0866 0x12ea06bc55701aa)) (q (w 0x24a408d88710156 0x35c08dc13f03d2 0x15c09b80890dce 0x1b72095c12b01aa) (w 0x1cc37e802b013a 0x1642015c5cf0f26 0x285c0d983d1011a 0x27f449a810d0382))))) (q (q (q (q (w 0x236247802b03d2 0x173c2d982db0bf2 0x4de04486ec813b 0x1364009c01308a5) (w 0x1dbc4d387a100b6 0x16441e8802d0e2e 0x7a44fe86a30cce 0xb6c2fc89350382)) (q (w 0x285c0d881b30312 0x27f449a810d0382 0xaac04e813703d2 0x4ac0448545091e) (w 0x173c2d982db0bf2 0x12c2ca402d80ae 0x1cd439f874b0e1e 0x188c16d8651091e))) (q (q (w 0x1c12025c3a10d4e 0x52402d84d90026 0x1a8c33382c30f42 0x29c2c881c113fa) (w 0xb6c2fc893507a2 0x25c4630401383d2 0x1ce438480d1013e 0x1e4c1e880a70026)) (q (w 0x6cc0d886a30cce 0x16cc0e08a170312 0x24d44fe810d0b9e 0x4e0f482db0bf2) (w 0xb4007848f0096 0x4ac02b80890a8a 0x17e4044808c805b 0x12e2e785b305b6)))) (q (q (q (w 0x4c3a581490e1d 0x1514247804b01b6 0xb4095808900ae 0x24d414483d08027) (w 0xb6c2fc813703d2 0x4f468a80138026 0x132009c0570026 0x1d32016c6870136)) (q (w 0xaa025c2ab11fe 0x1afc15589df0e9a 0x111c025848f00ba 0x198a015c0570026) (w 0x15c00982ab02ae 0x1b7404185608097 0x6fc5a2854f0a5e 0x12c4fe893502d2))) (q (q (w 0x4c0ab82db0bf2 0xae68a802b00ae 0xec074871d0b89 0x23c444f8c3b10fa) (w 0xac179805702ae 0x14e45bc402b8026 0x7640bc884503c2 0x217454081251432)) (q (w 0x86a025c9df097a 0x16e5118a4301e2 0x1afc38780850e69 0x12c02d86dd0107) (w 0x277c24785cf0b66 0xac02b818b088e 0x17202dcd150026 0x16c0af805d891e)))))) (q (q (q (q (q (w 0x4cc0158013088e 0xac009805b02be 0xac36d405b888e 0x1cfc049807a810b) (w 0x25c40d883f280f7 0x285c05380a31812 0x70c0e083d101a2 0x1bb40f489350dc6)) (q (w 0x135c2a2848f0752 0x16cc3c982db0bf2 0x21435186670b9e 0x16c02b801303e2) (w 0x195a02dc02b001e 0x16a044c20b0fde 0x12c0af405b9a2a 0x173c2d9818b023a))) (q (q (w 0x111c0158057091e 0x211c080404b8026 0xf9406d80ea811b 0x26840aa80a5003e) (w 0x6cc03e401f8722 0x24d408681c1142e 0x21403d81e913fa 0x17e4046848f0742)) (q (w 0x1b742e785b305b6 0xac02d804b003e 0x1c0203dc0570026 0x173c3c98aa100fa) (w 0x4340e08a170366 0x1ba40f489fd126a 0x16cc00f86dd00f6 0xb6c2e785f90f26)))) (q (q (q (w 0x16c046802b091e 0x7e02b804b0026 0x7c06a83c71a61 0x4e02b801300b6) (w 0x17ac0bf81391659 0x4a00fc18b0b9e 0x171c016402b806e 0x1b742478af70262)) (q (w 0xac00980bb005b 0xe447f833c806f 0x310201cc0130056 0x79434885f9018a) (w 0x2f3404485e50bc6 0x114407a81930316 0x123c01c86dd0126 0x2e1c2b385450896))) (q (q (w 0xdc58780130056 0x1a242f581228097 0x2416d85cf0b8e 0x1b7a02dc01315ee) (w 0x3d456483790d7a 0xac5c380390dba 0xdc0df8b0f0026 0x21c05440378096)) (q (w 0xe6009802b1446 0x2c07a82410f29 0x21a405a83b91462 0x130c1f5827d025e) (w 0x10e401580130072 0x422016c037005a 0x4c00480c1009e 0x31438b40098056))))) (q (q (q (q (w 0xb6c02d87690bf2 0x64c01cc6dd0126 0x2542025c02d0012 0x24c2e780390382) (w 0xb4004812d0dba 0x78c3488c408073 0x2f3404485e503ca 0x1514225848f0316)) (q (w 0x2436e80930ace 0x16e009802b020a 0xde40d6818b015d 0x6fc2af85650a32) (w 0x120c3ca821d00b6 0x1b74025803901ea 0x10e401580130012 0x26370802d006e))) (q (q (w 0x174407a85391595 0x11ec00c84bd16c2 0x26009802b0012 0xb62418a271249) (w 0x117c22e81151031 0x65435140378906 0x2668a80088073 0x14e46ab8b370ab9)) (q (w 0xde44f803701ea 0xfd44348b8701e9 0xde58780370986 0x12e6ab8c5110d1) (w 0xfd43f2889f0101 0xe2025c0f50096 0x227c090805b8a32 0xac00480370872)))) (q (q (q (w 0x10e401c407b8026 0xfd426185790a32 0xac01b804b00f6 0x171201cc0090026) (w 0x3bc43c842f14fa 0x2401c889f0032 0x16c2ae404b8056 0x227c02587e50902)) (q (w 0xac00480370872 0x16c43c404b8026 0x10e401c804b07ea 0xac0098009006e) (w 0x7c0e18c408013 0x62c0ec86bf03ca 0x1514009844b091e 0x1a8c41985cf0b66))) (q (q (w 0x3d40c98d150056 0xac5d88125170e 0x307201bc0130012 0xbc5118075020e) (w 0x32c22e83ff004e 0xac01b847b167a 0x2a013c0130012 0xfb457785f508c6)) (q (w 0x277c13e893901c2 0x9e0048013004e 0x141c04d830d0781 0x1a8c419818b0e62) (w 0xa042538125005f 0x242478082806f 0x49424f802e8073 0x288c012402f8872))))))) (q (q (q (q (q (q (w 0xdc68a8038804b 0x9436e84d50872 0xac0098009004e 0x1ef40bd8308806f) (w 0xeda01cc95d16e2 0x107a025c9610ee2 0x1ee4568875501a6 0x11ec01c849b0096)) (q (w 0xac01b80250196 0x9601380130012 0x9f4013802f094d 0xc342d7402f804a) (w 0x9c21c802f14ba 0x240944025804a 0x940048133004f 0xbe004805c804b))) (q (q (w 0x152439a80490e95 0x10c00f85b30d7e 0x36201bc2db0b9e 0x1bf201cc2db0bf2) (w 0x13404980b1083a 0x176435a40438b1a 0x1cd40f480930ae6 0x1b741e1818b0086)) (q (w 0x12ac19e800b00c6 0xa0425384c71552 0xac009848f000a 0xbc012812d0012) (w 0x112c2478036805f 0xac004802f0a8a 0x15040e640378026 0x52c260817d1316)))) (q (q (q (w 0x4c015802f006e 0x9407780f30012 0x35408d40259a2a 0xac01280d70dce) (w 0x30a2017c009004e 0xbc23d8af110ca 0x24012802701aa 0x86a004c0130056)) (q (w 0x8c33586c3094a 0x24b43d6800b018e 0x110c51280311216 0x24015800b91f6) (w 0xd438140238026 0x108401485910e5e 0x8e00980090046 0x215413e886701c9))) (q (q (w 0x5dc02c8031005a 0x110c47d8023007a 0x8e00480130056 0x21c407340259a2a) (w 0x2154698827d07ca 0x110c4858025007a 0x24011800b01aa 0x30a005c0130056)) (q (w 0x14bc4ea821b04aa 0x12cc00d8695012e 0x24221800b08f6 0xf9a004c0130056) (w 0x288c1b7400b842e 0x60411e88a7003a 0x2c446836e8027 0x9e4430401b9446))))) (q (q (q (q (w 0x1b8200dc01b042a 0x27f42c686e300aa 0x43c06286ed095a 0x1b9c16d86890bf2) (w 0x2400987e30036 0x195a002c00500ae 0x173c2f58bc7037e 0x6e03282368027)) (q (w 0x6fc1638b431031 0x1b745498657009e 0x2c10d80130036 0x173c2f587931142) (w 0x1436e80570012 0x49c439400b8316 0x16743d4803f04ca 0x9cc02780a70022))) (q (q (w 0x1e4c0498a930d0e 0x1aec33a85cf0bd6 0x43c06280118dba 0x4e16d85f90dce) (w 0x1ea421d80171845 0x29c01f81c10d32 0x2a4c34386571812 0x173c2f587930126)) (q (w 0x20cc0c586bb0cea 0x17e4062801b8d46 0x6a00ec10f05b6 0x1d2c20b88750f92) (w 0x17e4087801d0e72 0x62c2e785eb05b6 0x6c00680128037 0x2400286dd0016)))) (q (q (q (w 0x40a002c0570a8a 0x1a403980fd0e16 0x240c586a31066 0x9a419f8d448017) (w 0x2c442c680bd0a0e 0x1cd439787030e16 0x19d402f80731146 0x20cc0c583a10d76)) (q (w 0x2c02b80090d46 0x24002800b021e 0x1c8c05584ea800b 0xa2403b400b819e) (w 0x159c2a2843b019a 0x4e16d85f9018a 0x144045808f0a85 0x1dbc3b0879d0e62))) (q (q (w 0x173c3c980130e42 0xb6c2fc80c50016 0x804494400b8012 0x1d0420b8717012a) (w 0x2435d86750e72 0x1cac009872c8037 0x2400d82ab0016 0x1402b85450ace)) (q (w 0x1b404c8cae8017 0x1dbc037401b8012 0x148c38f401b8036 0x3400e40238e6a) (w 0x8c00d86dd0022 0x17e408780c9018a 0x242e785b305b6 0x62c00280570a8a)))))) (q (q (q (q (q (w 0x16002800f0016 0x24c17580a70405 0x62c08b85cf0bd6 0x140c35d8675002e) (w 0x20cc21d8507062e 0x2e08b818b0d46 0x1cf2002cd150009 0x78c425400d80a6)) (q (w 0x5fc07d807902da 0x17ac5978bcd165a 0xb6c2fc80c50b9e 0x199c02387388023) (w 0x1a8c41986bb0cea 0x1b741c88c668037 0x76002805700ce 0x40a011c4190e71))) (q (q (w 0x1a8c41983e3015a 0x960c580050012 0x1484010810b0db9 0x17ac3c986ed002e) (w 0x140c35d86750b9e 0x3140c586a31066 0x1b9c21d82db0bf2 0x9408780050dc6)) (q (w 0x3b45ef40178012 0x1c1400681bf0292 0x62c011843b003e 0x2472011c6a31066) (w 0x315428c86dd103a 0xfe437b40258a06 0x14004801d00e6 0x1514009801a803b)))) (q (q (q (w 0x159c371801d00ae 0x1bc2009c0170012 0x1c9425d807310f6 0x1b8c21d8057004a) (w 0x62c08786a31066 0x240098005002e 0x6e1c881d48027 0x62c36e80df0dfd)) (q (w 0x1b9200ec6a31066 0x9bc11640258012 0x264c00880fb049a 0x308c0e28a031246) (w 0x168c2d286110d3a 0x31435d86750cce 0x10ec28382db0bf2 0x78c0c586a31066))) (q (q (w 0x1c4437f401183ca 0x8a4008835d18aa 0x1a8c4198667001a 0x1b7a006c18b0012) (w 0x146400d86dd18aa 0x10ec2838503061a 0x1b8c0c586a31066 0x4c2b38025001a)) (q (w 0x363738005002e 0xc3428c801b00ad 0x8c00e85070a06 0x62c00286a31066) (w 0x3400b8013021e 0x841bf400d8012 0x140048017001a 0x4608f8056801b))))) (q (q (q (q (w 0x1b42009c00d000a 0x35436380dd10e2 0x1b8c00586ec802f 0x4c0028057002e) (w 0x7a002c009001a 0x230a005c44b109e 0xde437086e700c2 0x364e5831f017e)) (q (w 0x194400680690dc1 0x2c004844905b6 0x10436e400b800a 0x17ac3c9800b001b) (w 0x2e002844b0b9e 0x17ac3c980210019 0x14225800b0b9e 0x2006cd150017))) (q (q (w 0x2c002800d023e 0x600080048027 0xeac06e88710dad 0xbec693400581aa) (w 0xf0c2198435072a 0x1b9c00281e91106 0x4c0068001002e 0xb6c357800b01aa)) (q (w 0x68426840018012 0x400488010222 0x15e415087648017 0x18417889bd1162) (w 0x1b7404880b2801b 0x111400080ff0e26 0x173c3c980090016 0x23b42418a4e8027)))) (q (q (q (w 0x400981bf1192 0x5e004800b088a 0xa400b80730db1 0x15c004800b088a) (w 0x23b40b98118802f 0x4c00681bf0d9a 0x400584450a5a 0x15c00480730de6)) (q (w 0x2f7c0a4400d802e 0x3400387030122 0x240058445002e 0x345437380570002) (w 0x7d437240078dda 0x2400086e70a8a 0x1e68a800700ae 0x3d43ca821d0c81))) (q (q (w 0x364c684451336 0x10ac1868bc90d4d 0x1f940068bb30346 0xe441cb86dd17be) (w 0x14b4222806b06f2 0x400480570016 0x65c0bf400b800e 0x240058145001b)) (q (w 0x1b940fa86e68027 0x2c00985450dda 0x4ea000c0090002 0x1c698805701aa) (w 0x11c41cd40018002 0x67c0d081a303e6 0x1cb2003c8010222 0x7c07c8095019e)))))))) (q (q (q (w 0x19d42e785eb165e 0x2dc20d400b8d76 0x16cc21d80cd0027 0x20cc0c586670b9e) (w 0x9437181c30d46 0x159c26b80090016 0x5e02b80010a8a 0x16cc21d80150025)) (q (w 0x1aec33a86670b9e 0x70c35188330316 0x111400b80068027 0x302a003c0570012) (w 0x3dc29c8b2f037e 0x11245c3845f01ea 0x134a00ac47b0032 0x3fc59686dd02d2))) (q (q (w 0x11ec00a88c9037e 0x173c2f58009000e 0xfdc003c0570002 0x562e785eb179a) (w 0x38a00bc3911019 0x42c00981e50d52 0x17ac3c980930082 0x70c0e085cf0b66)) (w 0x426b80170dba 0x151400a81bf000e 0xac56700ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,240),(1,2031648),(2,1135044010395533345),(3,16980377632),(4,235),(5,579423642806789413351262191648),(6,16911892512),(7,123159933730848),(8,16980385825),(9,37481128144606731688534073),(10,16979484704),(15,63228764160032),(25,172627352502283),(28,76171514199764857542041632),(29,16174932113),(34,708135554312868811098665779210),(43,248),(56,623997044324473761918780317810),(62,69517440890861783844388886),(63,124259512541298),(74,7342539321923665311814897436655648),(80,120406858940439),(92,1121528813870243985),(113,4026925088),(135,1135035756676202528),(136,1139547610090471538),(137,623997044324487281515031126223),(209,139102986346675),(277,9335174030110970667224),(321,69521499696976107013406742),(365,413),(383,114859759901112008570535968),(468,16911826976),(483,1121528813467205789),(488,32989174300698),(496,1121528813467689120),(507,1843223),(511,623997044324473768516387455091),(548,15705333875),(593,1121528813870227632),(657,172631714914354),(663,136905641074802),(664,136905640812658),(683,1761313),(695,1711436585663037500),(697,1711436585126035516),(722,220455571390504),(729,3547451),(740,1017933926604423282),(743,432),(826,3416427),(861,416),(969,3547423),(975,15033565217),(1024,1139547610090455154),(1051,9298244509318241452204),(1059,9335174030110500823154),(1065,132505379938511),(1080,1121520013012082833),(1082,8389017642),(1090,9187564043226246914162),(1103,136904298930380),(1178,175930249510944),(1216,76171514199766513923891408),(1219,9187564043226247209074),(1254,76171514199764863985188979),(1278,8389001248),(1285,9298244509318174744777),(1323,9298244509318174679241),(1455,16174710961),(1541,1121530463808970936),(1556,1121528813467697312),(1602,1121528813870317752),(1646,9335174030110903509197),(1674,1835041),(1675,119857237147681),(1683,1179681),(1688,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2333052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x211c40081a30221 0x40048445002a 0x8aa00ac00700ae 0x5423d8cdd113e) (w 0x1e02b8001000e 0x1e00380111a2a 0xb6c2fc89350015 0x46009873e8017)) (q (w 0x21d401981350089 0x70c00881e913fa 0x43c00580118382 0x173c2d9879309ae) (w 0x7a005c18b0a8a 0xb6c2fc8935012a 0x2009c6bb0cea 0xc00480070016))) (q (q (w 0x4400940039a2a 0x1e4c26b80570a8a 0x43c00085cf0b66 0x2e00480070316) (w 0x148c43883e11a2d 0x402b80051a4e 0x1c2e785b30006 0xe0c5800b01aa)) (q (w 0x15cc2b783d30a4d 0x13cc2d284ab0d3a 0x1abc071816902d6 0x1bb2002c54505b6) (w 0x14370400b800e 0x1b1436f85c910a6 0x160e181c10076 0x86c150829d09e5)))) (q (q (q (w 0x15941e18485077a 0x1b74141837905fe 0x3c03f85c90142 0x43578445000a) (w 0x6fc4fe81690006 0x7a41e880ab0136 0x2416d85f9126a 0x1b7a002c0570016)) (q (w 0x1f436e400b8226 0x11141fb807f0db6 0x7a41e880ab0006 0x2416d85f9126a) (w 0xf44055800b0dbe 0x437681e9126a 0x2400382db0bf2 0x3454001c00500ae))) (q (q (w 0x34c41e38056800b 0x4002800301aa 0x1605c80708007 0x400380390dd9) (w 0x1e7a005c0570006 0x2c2ab83ff0172 0xc00380090892 0x32007c00100ae)) (q (w 0x2d7c251400d800e 0x295c29785310436 0x340df8c851816 0x402b80070012) (w 0x1e7a006c00f0006 0x3c0068557000a 0x15c0008003000e 0x20dc0b483a8800b))))) (q (w 0x24003800b110a 0x4001805708f6 0x27344c3400b800a 0x2c06a8c291302) (w 0x2402b80051416 0x8003000e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h23 h55 h59 h61 h76 h95
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u87 := (R (R (R Z3922 u12 12) u23 23) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u27 := (R (R (R Z3923 u12 12) u76 76) u91 91)
  have u29 := (R (R (R Z3924 u12 12) u76 76) u93 93)
  have u32 := (R (R (R Z3925 u12 12) u76 76) u96 96)
  have good : Claims4 f s2333052 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1617 32),Z2377,Z3618⟩,⟨(R u65 Z447 65),Z1892,Z2681,Z3813⟩,⟨(R u87 Z962 87),Z2055,(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨(R Z1234 u96 96),Z2229,(R Z3228 u125 125),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),Z1752,Z2456,Z3684⟩,⟨(R u29 Z628 29),(R u98 Z1937 98),(R (R Z2747 u119 119) u125 125),Z3849⟩,⟨(R u82 Z1011 82),Z2091,Z2972,Z4127⟩,⟨(R u82 Z1319 82),Z2276,Z3321,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1792,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨Z720,Z1991,Z2783,Z3885⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),(R Z3016 u114 114),Z4158⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z2328 u111 111) u125 125),Z3462,(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u87 Z336 87),(R u98 Z1839 98),(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨(R u32 (R u15 Z787 15) 32),Z2031,(R Z2881 u55 55),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u87 Z1167 87),Z2174,(R (R Z3120 u123 123) u128 128),(R u87 Z1167 87)⟩,⟨Z1500,Z2357,Z3546,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 (R Z1628 u31 31) 32),(R u63 Z2388 63),Z3633⟩,⟨Z512,(R Z1900 u97 97),(R Z2696 u114 114),Z3826⟩,⟨(R u18 Z972 18),Z2059,Z2946,Z4110⟩,⟨(R u29 (R u27 Z1247 27) 29),(R Z2247 u12 12),(R u63 Z3266 63),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1764,Z2472,Z3691⟩,⟨(R u15 Z633 15),(R u98 Z1950 98),(R (R Z2752 u119 119) u125 125),Z3861⟩,⟨(R u29 Z1043 29),Z2100,(R Z2990 u50 50),Z4132⟩,⟨(R u82 Z1329 82),(R Z2297 u61 61),Z3327,(R u82 Z1329 82)⟩⟩,⟨⟨Z288,Z1799,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨(R u15 Z729 15),(R (R Z2010 u111 111) u119 119),Z2793,Z3906⟩,⟨(R u82 Z1113 82),(R u34 Z2137 34),Z3086,Z4163⟩,⟨(R u32 Z1407 32),Z2332,Z3467,(R u32 Z1407 32)⟩⟩,⟨⟨Z377,Z1855,Z2653,Z3789⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2040,Z2898,(R (R Z3937 u12 12) u76 76)⟩,⟨Z1182,(R Z2196 u59 59),Z3194,Z1182⟩,⟨(R u32 (R u29 Z1504 29) 32),Z2362,Z3577,(R u32 (R u29 Z1504 29) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1719 34),(R u63 Z2396 63),Z3642⟩,⟨(R u15 Z530 15),(R u34 Z1906 34),Z2719,Z3835⟩,⟨(R u18 Z985 18),Z2070,(R (R Z2960 u123 123) u125 125),Z4114⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2255,(R u63 Z3270 63),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1770 u33 33),(R Z2483 u111 111),Z3716⟩,⟨Z651,Z1971,Z2767,Z3874⟩,⟨(R (R Z1074 u81 81) u93 93),Z2109,Z2995,Z4138⟩,⟨(R u27 Z1343 27),Z2307,Z3337,(R u27 Z1343 27)⟩⟩,⟨⟨(R u15 Z302 15),(R u34 Z1811 34),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R (R u15 Z749 15) u31 31),Z2016,(R Z2802 u114 114),Z3913⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),(R Z3093 u59 59),Z4167⟩,⟨(R u29 Z1453 29),Z2339,Z3493,(R u29 Z1453 29)⟩⟩,⟨⟨Z402,Z1872,Z2664,Z3799⟩,⟨(R u82 Z907 82),Z2044,(R (R Z2907 u119 119) u128 128),Z3951⟩,⟨(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),(R Z3200 u61 61),(R u32 Z1200 32)⟩,⟨(R u32 Z1512 32),Z2367,Z3593,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1739 98),(R u63 (R u15 Z2402 15) 63),Z3670⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61),Z3842⟩,⟨(R u82 Z1007 82),Z2083,Z2965,Z4120⟩,⟨(R u18 Z1299 18),Z2270,(R u63 (R u32 Z3274 32) 63),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1780,Z2488,Z3722⟩,⟨Z694,(R Z1983 u55 55),(R Z2778 u50 50),Z3881⟩,⟨(R u18 Z1082 18),(R Z2115 u97 97),Z3004,Z4154⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2324 u111 111),Z3385,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1828 98),Z2630,Z3764⟩,⟨(R u32 (R u15 Z780 15) 32),Z2020,Z2872,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u95 (R u87 Z1160 87) 95),(R u98 Z2163 98),Z3111,(R u95 (R u87 Z1160 87) 95)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2351,Z3500,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z421 1),Z1880,(R Z2673 u50 50),Z3806⟩,⟨(R u27 Z926 27),Z2051,Z2912,Z3957⟩,⟨(R u87 Z1215 87),Z2223,(R (R Z3224 u125 125) u128 128),(R u87 Z1215 87)⟩,⟨Z1545,Z2371,Z3614,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1618 32),Z2380,Z3619⟩,⟨(R u65 Z449 65),Z1893,Z2682,Z3816⟩,⟨(R (R Z967 u81 81) u91 91),Z2056,(R (R Z2934 u59 59) u61 61),Z4105⟩,⟨Z1235,Z2231,(R Z3229 u128 128),Z1235⟩⟩,⟨⟨(R u65 Z128 65),Z1753,Z2458,Z3686⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z1942 98),(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨(R u82 Z1012 82),Z2093,Z2977,Z4128⟩,⟨(R u82 Z1323 82),Z2281,Z3323,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1794 u97 97),Z2525,Z3737⟩,⟨Z722,(R (R Z2005 u111 111) u119 119),Z2787,Z3886⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),(R Z3017 u114 114),Z4160⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2329,Z3463,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u87 Z342 87),(R u98 Z1840 98),(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨(R u32 Z791 32),Z2033,(R Z2883 u55 55),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u95 (R u87 Z1169 87) 95),(R Z2191 u59 59),(R Z3121 u123 123),(R u95 (R u87 Z1169 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z2358,Z3572,(R u32 (R u29 Z1501 29) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 (R Z1629 u31 31) 32),(R u63 Z2390 63),Z3635⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1901 u97 97),(R Z2697 u114 114),Z3829⟩,⟨(R u18 Z974 18),Z2060,Z2948,Z4111⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2250,(R u63 Z3267 63),(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨Z194,Z1765,Z2476,Z3697⟩,⟨(R u29 (R u15 Z634 15) 29),Z1958,Z2753,Z3866⟩,⟨(R (R Z1046 u17 17) u23 23),Z2102,(R Z2991 u50 50),Z4135⟩,⟨(R u82 Z1331 82),(R Z2299 u61 61),Z3328,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1800 34),Z2594,Z3745⟩,⟨(R u15 Z735 15),Z2011,Z2794,Z3908⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3087,Z4164⟩,⟨(R u32 Z1412 32),Z2333,Z3488,(R u32 Z1412 32)⟩⟩,⟨⟨Z387,Z1866,Z2654,Z3791⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z2041,Z2901,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u32 Z1196 32),Z2198,Z3196,(R u32 Z1196 32)⟩,⟨(R u29 Z1507 29),Z2363,Z3579,(R u29 Z1507 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨(R u27 (R u15 Z531 15) 27),(R u34 Z1910 34),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u82 Z997 82),Z2076,(R (R Z2961 u123 123) u125 125),Z4115⟩,⟨Z1288,Z2257,(R u63 (R u32 Z3271 32) 63),Z1288⟩⟩,⟨⟨(R u1 Z211 1),Z1777,(R (R Z2484 u111 111) u128 128),Z3718⟩,⟨Z653,(R Z1979 u55 55),Z2768,Z3875⟩,⟨Z1076,(R Z2111 u97 97),Z2997,Z4139⟩,⟨(R u27 Z1344 27),Z2311,Z3339,(R u27 Z1344 27)⟩⟩,⟨⟨(R u15 Z305 15),(R u34 Z1813 34),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R (R u15 Z750 15) u31 31),Z2017,(R Z2804 u114 114),Z3914⟩,⟨(R u87 Z1156 87),(R u98 Z2157 98),(R Z3094 u59 59),(R u87 Z1156 87)⟩,⟨(R u29 Z1455 29),Z2341,Z3495,(R u29 Z1455 29)⟩⟩,⟨⟨Z403,(R Z1874 u33 33),Z2665,Z3800⟩,⟨(R u82 Z910 82),Z2045,(R (R Z2909 u119 119) u128 128),Z3952⟩,⟨(R u32 Z1202 32),(R Z2220 u123 123),(R Z3201 u61 61),(R u32 Z1202 32)⟩,⟨(R u32 Z1513 32),Z2368,Z3595,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2435,Z3680⟩,⟨Z618,(R u34 Z1922 34),Z2732,Z3845⟩,⟨(R u82 Z1008 82),(R Z2086 u33 33),Z2966,Z4122⟩,⟨(R u18 Z1303 18),(R Z2271 u76 76),Z3317,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1789,Z2499,Z3724⟩,⟨Z700,(R Z1984 u55 55),(R Z2779 u50 50),Z3882⟩,⟨(R u18 Z1083 18),Z2117,Z3010,Z4155⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3395,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R Z323 u23 23),(R u98 Z1829 98),Z2636,Z3765⟩,⟨(R u15 Z781 15),Z2021,Z2875,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u87 Z1161 87),Z2166,Z3112,(R u87 Z1161 87)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2354,Z3505,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z424 1),Z1881,Z2678,Z3808⟩,⟨(R u27 Z937 27),Z2052,Z2920,Z3959⟩,⟨(R u87 Z1218 87),Z2224,(R (R Z3225 u125 125) u128 128),(R u87 Z1218 87)⟩,⟨Z1546,Z2374,Z3615,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1620 32),Z2381,Z3620⟩,⟨(R u65 Z450 65),Z1894,Z2690,Z3817⟩,⟨Z970,Z2057,(R (R Z2935 u59 59) u61 61),Z4108⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2235,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u65 Z129 65),Z1754,Z2459,Z3688⟩,⟨(R u15 Z631 15),(R u98 Z1943 98),(R Z2749 u119 119),Z3858⟩,⟨Z1023,Z2096,Z2978,Z4129⟩,⟨(R u82 Z1325 82),Z2283,Z3324,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1795 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨Z723,(R (R Z2008 u111 111) u119 119),Z2788,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3071,Z4161⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2330,Z3464,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R u87 Z345 87),Z1852,Z2647,Z3786⟩,⟨(R u32 Z793 32),Z2034,(R Z2884 u55 55),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u95 (R u87 Z1172 87) 95),(R Z2193 u59 59),(R (R Z3122 u123 123) u128 128),(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z2359,Z3574,(R u32 (R u29 Z1502 29) 32)⟩⟩⟩,⟨⟨⟨Z88,(R u32 (R Z1630 u31 31) 32),(R u63 (R u15 Z2392 15) 63),Z3639⟩,⟨(R u15 Z525 15),(R Z1903 u97 97),(R Z2699 u114 114),Z3830⟩,⟨(R u18 Z981 18),Z2064,Z2958,Z4112⟩,⟨(R u29 Z1254 29),Z2252,(R u63 (R u32 Z3268 32) 63),(R u29 Z1254 29)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1768 u33 33),Z2479,Z3703⟩,⟨(R u29 Z637 29),Z1962,Z2755,Z3868⟩,⟨(R u87 Z1053 87),Z2103,Z2992,Z4136⟩,⟨(R u82 Z1332 82),(R Z2300 u61 61),Z3333,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u34 Z1801 34),Z2598,Z3749⟩,⟨(R (R u15 Z747 15) u31 31),Z2013,Z2795,Z3909⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3091,Z4165⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z2335,Z3489,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z394,Z1867,Z2655,Z3793⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2042,Z2904,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u32 Z1197 32),Z2211,(R Z3198 u61 61),(R u32 Z1197 32)⟩,⟨(R u29 Z1509 29),Z2364,Z3589,(R u29 Z1509 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1735 98),(R u63 Z2399 63),Z3661⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1911 34),(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨(R u82 Z998 82),Z2077,(R Z2962 u123 123),Z4118⟩,⟨(R u18 Z1290 18),Z2261,(R u63 Z3272 63),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1778,(R (R Z2485 u111 111) u128 128),Z3719⟩,⟨(R (R Z665 u79 79) u93 93),Z1980,Z2769,Z3879⟩,⟨(R u18 Z1077 18),(R Z2112 u97 97),Z2998,Z4140⟩,⟨(R u27 Z1355 27),Z2320,Z3341,(R u27 Z1355 27)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨Z777,Z2018,(R Z2805 u114 114),Z3916⟩,⟨(R u95 (R u87 Z1157 87) 95),(R u98 Z2158 98),(R Z3096 u59 59),(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u29 Z1464 29),Z2343,Z3496,(R u29 Z1464 29)⟩⟩,⟨⟨Z406,(R Z1875 u33 33),(R Z2670 u50 50),Z3803⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2046,(R (R Z2910 u119 119) u128 128),Z3955⟩,⟨(R Z1205 u23 23),(R (R Z2221 u111 111) u123 123),Z3220,(R Z1205 u23 23)⟩,⟨(R u32 Z1515 32),Z2369,Z3596,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z2446,Z3682⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z1932 98),Z2736,Z3847⟩,⟨(R u82 Z1009 82),(R Z2088 u33 33),Z2968,Z4123⟩,⟨(R u18 Z1306 18),(R Z2273 u76 76),Z3318,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3726⟩,⟨Z703,Z1985,Z2781,Z3883⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),(R Z3013 u114 114),Z4156⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3451,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨Z330,(R u98 Z1836 98),(R (R Z2641 u119 119) u123 123),Z3769⟩,⟨(R u32 (R u15 Z785 15) 32),Z2025,Z2878,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2170,(R (R Z3118 u123 123) u128 128),(R u95 (R u87 Z1163 87) 95)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2355,Z3521,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z443 65),Z1886,Z2679,Z3809⟩,⟨(R (R Z940 u17 17) u23 23),Z2053,Z2921,Z3960⟩,⟨Z1224,Z2226,(R (R Z3226 u125 125) u128 128),Z1224⟩,⟨(R (R Z1547 u93 93) u96 96),Z2375,Z3616,(R (R Z1547 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1623 32),(R u63 Z2385 63),Z3632⟩,⟨(R u65 Z452 65),Z1898,Z2691,Z3823⟩,⟨(R u18 Z971 18),Z2058,(R (R Z2938 u59 59) u61 61),Z4109⟩,⟨(R u29 Z1242 29),Z2240,(R u63 Z3265 63),(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z130 65),Z1763,Z2460,Z3689⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z1948 98),(R (R Z2750 u119 119) u125 125),Z3860⟩,⟨(R u29 Z1032 29),Z2097,(R Z2989 u50 50),Z4131⟩,⟨(R u82 Z1328 82),Z2285,Z3325,(R u82 Z1328 82)⟩⟩,⟨⟨Z275,(R Z1796 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u15 Z725 15),(R (R Z2009 u111 111) u119 119),Z2789,Z3896⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3085,Z4162⟩,⟨(R u27 Z1403 27),Z2331,Z3465,(R u27 Z1403 27)⟩⟩,⟨⟨Z353,Z1854,Z2652,Z3787⟩,⟨Z818,Z2039,Z2897,(R (R Z3936 u12 12) u76 76)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2195 u59 59),Z3177,(R (R u87 Z1178 87) u119 119)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z2361,Z3575,(R u32 (R u29 Z1503 29) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 (R Z1631 u31 31) 32),(R u63 Z2394 63),Z3641⟩,⟨(R u27 (R u15 Z529 15) 27),Z1905,Z2700,Z3833⟩,⟨(R u18 Z983 18),Z2065,(R (R Z2959 u123 123) u125 125),Z4113⟩,⟨Z1271,Z2254,(R u63 Z3269 63),Z1271⟩⟩,⟨⟨(R u1 Z206 1),(R Z1769 u33 33),(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨(R u29 Z638 29),Z1965,Z2762,Z3873⟩,⟨(R u87 Z1065 87),Z2106,Z2994,Z4137⟩,⟨(R u82 Z1334 82),(R Z2302 u61 61),Z3335,(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R u34 Z1802 34),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R (R u15 Z748 15) u31 31),Z2014,Z2799,Z3912⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R Z3092 u59 59),Z4166⟩,⟨(R u29 Z1452 29),Z2337,Z3491,(R u29 Z1452 29)⟩⟩,⟨⟨Z401,Z1868,Z2656,Z3794⟩,⟨(R u82 Z906 82),Z2043,(R (R Z2906 u119 119) u128 128),Z3949⟩,⟨(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),(R Z3199 u61 61),(R u32 Z1199 32)⟩,⟨(R u29 Z1510 29),Z2365,Z3591,(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1736 98),(R u63 (R u15 Z2401 15) 63),Z3665⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R u82 Z1000 82),Z2080,(R (R Z2964 u123 123) u125 125),Z4119⟩,⟨(R u18 Z1297 18),Z2266,(R u63 (R u32 Z3273 32) 63),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1779,(R (R Z2486 u111 111) u128 128),Z3721⟩,⟨Z671,(R Z1982 u55 55),(R Z2776 u50 50),Z3880⟩,⟨(R u18 Z1081 18),(R Z2114 u97 97),Z3003,Z4153⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3372,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1827 98),Z2623,Z3763⟩,⟨(R u15 Z779 15),Z2019,Z2859,Z3917⟩,⟨(R u87 Z1158 87),(R u98 Z2160 98),Z3097,(R u87 Z1158 87)⟩,⟨(R (R u29 Z1468 29) u31 31),Z2345,Z3498,(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1877 u33 33),(R Z2671 u50 50),Z3805⟩,⟨Z917,Z2047,(R Z2911 u128 128),Z3956⟩,⟨(R u87 Z1212 87),(R (R Z2222 u111 111) u123 123),Z3223,(R u87 Z1212 87)⟩,⟨(R u32 Z1516 32),Z2370,Z3613,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1751,Z2449,Z3683⟩,⟨(R u15 Z622 15),(R u98 Z1936 98),Z2745,Z3848⟩,⟨(R u82 Z1010 82),(R Z2089 u33 33),Z2969,Z4124⟩,⟨(R u82 Z1316 82),(R Z2275 u76 76),Z3319,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1791,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨Z719,Z1988,Z2782,Z3884⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),(R Z3015 u114 114),Z4157⟩,⟨Z1394,(R Z2327 u125 125),Z3460,Z1394⟩⟩,⟨⟨Z333,(R u98 Z1837 98),(R (R Z2642 u119 119) u123 123),Z3771⟩,⟨(R u15 Z786 15),Z2028,(R Z2880 u55 55),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2172,(R (R Z3119 u123 123) u128 128),(R u95 (R u87 Z1166 87) 95)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2356,Z3524,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),Z1887,Z2680,Z3810⟩,⟨(R u87 Z950 87),Z2054,Z2922,Z4103⟩,⟨Z1227,Z2228,(R (R Z3227 u125 125) u128 128),Z1227⟩,⟨(R (R Z1548 u93 93) u96 96),Z2376,Z3617,(R (R Z1548 u93 93) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
