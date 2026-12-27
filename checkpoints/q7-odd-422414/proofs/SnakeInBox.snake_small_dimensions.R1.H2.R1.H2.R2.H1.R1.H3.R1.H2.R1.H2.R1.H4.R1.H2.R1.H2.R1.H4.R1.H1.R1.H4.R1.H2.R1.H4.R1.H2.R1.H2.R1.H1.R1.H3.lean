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
private def s2536394 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123158187999296) (lf 141838208024582) (lf 141838208024582)) (lf 11142049619144025096206) (lf 132505178579089) (lf 13724936103172250435636)) (node (lf 113811198697607) (lf 1499191) (lf 66526426882121) (lf 3522847)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 3490145)) (node (lf 56628540153895) (lf 113813212455051) (lf 68726792233005) (lf 1835104))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 133605092925651) (lf 66528305946681)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 1558296054712647706) (lf 3359031)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 194620672491619) (lf 3359091)) (node (lf 7046766631) (lf 7315529805) (lf 925775) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 131957099724906) (lf 13624254603) (lf 13624254603)) (lf 106114751733905) (lf 6241853525) (lf 1711436585663037500)) (node (lf 99516339626131) (lf 1414163272303001626) (lf 53332555816989) (lf 3506497)) (node (lf 10805829783) (lf 118211393167559) (lf 127008761233574) (lf 3219847)) (node (lf 129204227498123) (lf 5436465223) (lf 132507057856721) (lf 102266258800686))) (node (node (lf 25840603766799) (lf 837769598330101906) (lf 1540279456911474758) (lf 3285391)) (node (lf 963870386419851410) (lf 68723570860077) (lf 121510733455517) (lf 3342675)) (node (lf 123705863954577) (lf 7047159881) (lf 1925227) (lf 119856431841296)) (node (lf 12684992683) (lf 53331750412305) (lf 134706483716275) (lf 131953610063926)))) (node (node (node (node (lf 9799024774) (lf 136352327729216) (lf 9799024774) (lf 9799024774)) (lf 11879702695) (lf 132506252353681) (lf 139104664576213)) (node (lf 7600842271574581174410) (lf 1396146124410372118) (lf 136903762043093) (lf 3260709)) (node (lf 120407194820747) (lf 1581215) (lf 1585320401323098144) (lf 3228003)) (node (lf 10847144907794660253702) (lf 129207314800843) (lf 132507057873069) (lf 1982578))) (node (node (node (lf 109962438189190) (lf 131956025983066) (lf 109962438189190) (lf 109962438189190)) (lf 35737416572945) (lf 133605361377491) (lf 1693419987324829752)) (node (lf 1812127763) (lf 66524816023605) (lf 121510733439131) (lf 3522871)) (node (lf 8117414157133615939732) (lf 12953460897) (lf 16242262243) (lf 3539315)) (node (lf 12416524455) (lf 14027432139) (lf 876591) (lf 100066161770526))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 7084346957107568115856) (lf 14564368595) (lf 139104664527037)) (node (lf 47832446984211) (lf 12685107371) (lf 68725987057749) (lf 3195205)) (node (lf 1318945) (lf 127008023109831) (lf 13282160193960348811304) (lf 3441021)) (node (lf 837765199746654346) (lf 12322785372643846045710) (lf 132506990739664) (lf 126455514972206))) (node (node (lf 43432789794827) (lf 3825639445) (lf 119311441748167) (lf 3449251)) (node (lf 32437673631771) (lf 68723839311901) (lf 139103322218709) (lf 3490135)) (node (lf 123708011454609) (lf 13490512009) (lf 130307900334283) (lf 131951059927056)) (node (lf 12684992653) (lf 62128917192721) (lf 134156727894194) (lf 113262180548666)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 1728595) (lf 139104933028021)) (node (lf 82209907429036952849072140) (lf 12416639143) (lf 136904298930389) (lf 3211559)) (node (lf 8043492070650799079562) (lf 1499311) (lf 123709890896033) (lf 3309929)) (node (lf 127005875364007) (lf 1053962173398221003) (lf 139104396091597) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 128657893703776) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 981902380739747986) (lf 136905574121688)) (node (lf 5570453523) (lf 136901614297257) (lf 990912328639266970) (lf 3473723)) (node (lf 1302559) (lf 1679561) (lf 128108608643271) (lf 3252619)) (node (lf 15637881001) (lf 14832771277) (lf 13503521123394619293742) (lf 119857371365406))) (node (node (lf 42333143965709) (lf 63225878470707) (lf 14832836821) (lf 139104597409980)) (node (lf 47832446984199) (lf 12550824091) (lf 68725987057693) (lf 3342661)) (node (lf 35736342749201) (lf 963883583378350214) (lf 136904835915977) (lf 1179664)) (node (lf 3288703019) (lf 114363102478534) (lf 1085497268139327664) (lf 102266795671606))) (node (node (lf 87420906365067) (lf 12685058227) (lf 118761685926038) (lf 3178765)) (node (lf 50029859659795) (lf 139100906021021) (lf 139103322218653) (lf 3440987)) (node (lf 434221) (lf 14564270217) (lf 129758144512170) (lf 1294366)) (node (lf 1433647) (lf 123709085573321) (lf 68727597867123) (lf 126456320278586)))) (node (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 63227757748243) (lf 1117027414004367540)) (node (lf 114910844690577) (lf 12282290327) (lf 1117012018962530504) (lf 3359023)) (node (lf 1286173) (lf 1581121) (lf 123709823844512) (lf 3244399)) (node (lf 1035927981128999046) (lf 5436448843) (lf 1135037413930401964) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 128658296356966) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 1744981) (lf 1121530463204868280)) (node (lf 14161207443) (lf 1531963) (lf 1810525) (lf 3375425)) (node (lf 1288047087694561294) (lf 1630279) (lf 127558852821190) (lf 3449251)) (node (lf 58827831894059) (lf 14832738445) (lf 7584194609) (lf 131951999451166))) (node (node (lf 918828891648401546) (lf 133602810945683) (lf 16443416725) (lf 3162371)) (node (lf 118209782210711) (lf 35738222026797) (lf 123709890977997) (lf 3342667)) (node (lf 53328528777233) (lf 5436416071) (lf 132506789159081) (lf 100065222246416)) (node (lf 3288702989) (lf 1712209) (lf 1666395641519816754) (lf 119858981978166))) (node (node (lf 113811198713999) (lf 12416622741) (lf 1777753) (lf 3359007)) (node (lf 50031738707987) (lf 139101174472861) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1482925) (lf 58829979639883) (lf 129207784521898) (lf 1572928)) (node (lf 3288719375) (lf 123709085573265) (lf 68727329415221) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 132506252353737) (lf 139104933028083)) (node (lf 113811198828687) (lf 1396146674501828646) (lf 66526963769429) (lf 3178789)) (node (lf 102814874558603) (lf 1581243) (lf 1843297) (lf 3514795)) (node (lf 30239724199943) (lf 129207314784459) (lf 13429734148749316948012) (lf 1884262))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 133605361361107) (lf 1693419988130267224)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 1558296054712582170) (lf 3408183)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 133606435250403) (lf 3391859)) (node (lf 3825606697) (lf 5436448781) (lf 925743) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 136355146301546) (lf 10403045515) (lf 10403045515)) (lf 132504104607913) (lf 7852466261) (lf 1711436585662906428)) (node (lf 1237015) (lf 1414163272302936090) (lf 68725718605909) (lf 3522881)) (node (lf 10805829775) (lf 127007486189767) (lf 1908841) (lf 3375485)) (node (lf 129205167055019) (lf 5436465167) (lf 132507057856689) (lf 105564793733166))) (node (node (lf 43432789811215) (lf 1482805) (lf 1540279456911474710) (lf 3293443)) (node (lf 963870385950048390) (lf 68723570860061) (lf 139103053766861) (lf 3359063)) (node (lf 123708011454623) (lf 14027399367) (lf 7315742763) (lf 123154966773776)) (node (lf 15906218155) (lf 62128917192781) (lf 134706483585203) (lf 136351656640566)))) (node (node (node (node (lf 1543626759) (lf 138551351017536) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 8265082710607389065360) (lf 139104664576181)) (node (lf 7600842271574581174406) (lf 12416639155) (lf 123709622509769) (lf 3309861)) (node (lf 120409073868947) (lf 1532087) (lf 1585320401323032608) (lf 3309923)) (node (lf 127005338443943) (lf 120410416439435) (lf 139104127639757) (lf 2031736))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 120410953375891) (lf 13872496542763149099064)) (node (lf 3422740499) (lf 66524816023593) (lf 121510733373595) (lf 3359035)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 1892455) (lf 3277173)) (node (lf 15637749927) (lf 14832738507) (lf 843855) (lf 102265185058846))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 8855301943827363070096) (lf 14832804051) (lf 139104664395965)) (node (lf 30238650327047) (lf 12685107355) (lf 53332555767837) (lf 3227973)) (node (lf 18144022470673) (lf 118211393151111) (lf 136905372803303) (lf 3506557)) (node (lf 1053937981860438154) (lf 114912858300615) (lf 132506990739632) (lf 128654538260526))) (node (node (lf 25840603750407) (lf 7852204085) (lf 119311441748119) (lf 3514795)) (node (lf 50029859676187) (lf 106115557187741) (lf 123709890928797) (lf 3539287)) (node (lf 864779649745649808) (lf 14564335817) (lf 130307900334251) (lf 136349106503696)) (node (lf 15906349229) (lf 123709085573325) (lf 134156727763122) (lf 117660227125306)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 11745452175) (lf 50033618231379) (lf 136905641074869)) (node (lf 88520417992841) (lf 12282388647) (lf 136904298930377) (lf 3309863)) (node (lf 8043618172539944263826) (lf 1499295) (lf 123709622460577) (lf 3244397)) (node (lf 127005338427527) (lf 981897982156300426) (lf 139104396091565) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 131956428636256) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 1089988771796639890) (lf 136905574121656)) (node (lf 10403094675) (lf 136902151184565) (lf 120960977617050) (lf 3506491)) (node (lf 17044242358287) (lf 1745097) (lf 128108608643239) (lf 3375481)) (node (lf 15637749897) (lf 15906513101) (lf 1974385) (lf 123155906297886))) (node (node (lf 9887797121271134789642) (lf 11289920813158069854226) (lf 16443449557) (lf 139104597278908)) (node (lf 118208171532435) (lf 846779546229620890) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 136904835915945) (lf 85771570872336)) (node (lf 4094009387) (lf 114363102478478) (lf 1990771) (lf 105565330604086))) (node (node (lf 113809185431691) (lf 12148170901) (lf 972895731106496662) (lf 3457297)) (node (lf 32437673615371) (lf 106115557138589) (lf 139103053717661) (lf 3490139)) (node (lf 160532187676712) (lf 15638012041) (lf 1062978719843958954) (lf 1425454)) (node (lf 26941189349415) (lf 132505178595529) (lf 66528306159701) (lf 128655343566906)))) (node (node (node (node (lf 10134610055) (lf 138552290541646) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 12470404365078758055954) (lf 1135041812513849524)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 1117015867454554312) (lf 3211569)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 123709823778976) (lf 3285391)) (node (lf 1384489) (lf 6241755211) (lf 1135039063399170220) (lf 123155772080156))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (lf 106114751766673) (lf 5973385299) (lf 2072701)) (node (lf 12013756563) (lf 33539064487963) (lf 53332555817045) (lf 3408193)) (node (lf 1288046537603203086) (lf 47834058006599) (lf 127558852821158) (lf 3506553)) (node (lf 10994736874783114616842) (lf 15906480269) (lf 7584161873) (lf 136350046027806))) (node (node (lf 1171471) (lf 133603213631667) (lf 9003002018649834406036) (lf 3187075)) (node (lf 118209782145159) (lf 35738222026781) (lf 139103322218715) (lf 3359055)) (node (lf 53330676293661) (lf 5973286983) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 7315267629) (lf 53331750412365) (lf 1666395641519685682) (lf 123157516910646))) (node (node (lf 113810124955787) (lf 16443187381) (lf 53332287348821) (lf 3408159)) (node (lf 50031738707979) (lf 139100905971869) (lf 9298167940976811344028) (lf 3375457)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 1941613) (lf 1687630)) (node (lf 3154468903) (lf 132505178595473) (lf 68727597867061) (lf 113262583201856))))) (node (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 123709085524113) (lf 136905641320661)) (node (lf 6420178585566483398790) (lf 1396146674501828630) (lf 66526963769417) (lf 3195173)) (node (lf 120407060603019) (lf 1581239) (lf 53332555800657) (lf 3539297)) (node (lf 56628540203047) (lf 120410282221707) (lf 139104396091627) (lf 1917034))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 120410819158163) (lf 1693419988130267192)) (node (lf 1204243) (lf 66524816023607) (lf 1558295504352788506) (lf 3424567)) (node (lf 121506572230797) (lf 12953559201) (lf 15705358563) (lf 3424627)) (node (lf 7046832169) (lf 7315628109) (lf 876647) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 138554169589866) (lf 11476787339) (lf 11476787339)) (lf 132503030800529) (lf 5973385237) (lf 1711436585126035516)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 68725718605901) (lf 3547567)) (node (lf 10671546511) (lf 127008023060679) (lf 66527500755017) (lf 3391869)) (node (lf 129204361715851) (lf 5302214671) (lf 132507057660081) (lf 113261375242286))) (node (node (lf 43433863553039) (lf 3825639475) (lf 1540279456911376406) (lf 3326211)) (node (lf 963870386419851398) (lf 68723839311925) (lf 121510733389981) (lf 3408215)) (node (lf 123705863938193) (lf 14564270279) (lf 7181459531) (lf 126453501706256)) (node (lf 12685025453) (lf 53331750395921) (lf 133605898215603) (lf 138550679928886)))) (node (node (node (node (lf 2617368583) (lf 119860592590926) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 8855378520966094717072) (lf 134706483601589)) (node (lf 1187857) (lf 101717107957927) (lf 136904298930391) (lf 3326245)) (node (lf 120409073868939) (lf 1532079) (lf 1585320401054597152) (lf 3342691)) (node (lf 127005875314855) (lf 129206509461643) (lf 139104127639725) (lf 2064508))) (node (node (node (lf 1006739467) (lf 138553095848026) (lf 1006739467) (lf 1006739467)) (lf 62126769446929) (lf 133605092909203) (lf 136905641238745)) (node (lf 3422773267) (lf 136901614297269) (lf 120410684874907) (lf 3391803)) (node (lf 8117414155484147122316) (lf 630857) (lf 7047274535) (lf 3309941)) (node (lf 12416589993) (lf 15906480331) (lf 843823) (lf 105563719991326))) (node (node (lf 13624500363) (lf 1466419) (lf 16443416787) (lf 139104127525053)) (node (lf 47830836371463) (lf 103916399648939) (lf 68725987057741) (lf 3260741)) (node (lf 35736342749213) (lf 127007486173319) (lf 132506789404873) (lf 3539325)) (node (lf 1053944578930204810) (lf 114912858300559) (lf 132506990543024) (lf 131953073193006))) (node (node (lf 43432789794823) (lf 7852236853) (lf 118211661586583) (lf 3547567)) (node (lf 50031738724379) (lf 139100906021045) (lf 139103322218701) (lf 3359067)) (node (lf 1008911880453079196) (lf 15638077641) (lf 130307900137643) (lf 138548129792016)) (node (lf 15906218125) (lf 132505178595533) (lf 133605831098546) (lf 119859250413626)))) (node (node (node (node (lf 9597689991) (lf 131955220676686) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 63227757764691) (lf 139104664330421)) (node (lf 97317584773263) (lf 12282388631) (lf 9150593986187843240136) (lf 3244331)) (node (lf 8043618172539944263818) (lf 1433759) (lf 123709823844560) (lf 3309933)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 132507057627309) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 136354475212896) (lf 2885902347) (lf 2885902347)) (lf 106114751783057) (lf 1089990970819895442) (lf 136905573990584)) (node (lf 10403111059) (lf 136902151184553) (lf 120960977551514) (lf 3522875)) (node (lf 1288047087694594070) (lf 1745101) (lf 128108608413863) (lf 3408249)) (node (lf 1400875) (lf 14027432077) (lf 7584194665) (lf 126454441230366))) (node (node (lf 95118293082253) (lf 133602945179827) (lf 14564368533) (lf 139104060407996)) (node (lf 118209782145171) (lf 1548349) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 53330676293663) (lf 1035945575462789254) (lf 136905372803273) (lf 86871082516496)) (node (lf 3020251149) (lf 114363102445710) (lf 64329148424243) (lf 113261912113206))) (node (node (lf 113809185431687) (lf 16443154611) (lf 118761685827734) (lf 3391773)) (node (lf 50029859659787) (lf 139101174472885) (lf 139103053652125) (lf 3539291)) (node (lf 1417385) (lf 8560262142083443769480) (lf 129758144315562) (lf 1490998)) (node (lf 3288719403) (lf 114912858284177) (lf 66528306159669) (lf 131953878499386)))) (node (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 12470512453668838203410) (lf 1135043461982617780)) (node (lf 7674638247921714299016) (lf 1515577) (lf 1794139) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 123709555343520) (lf 3309935)) (node (lf 3288670247) (lf 7315497035) (lf 925803) (lf 126454307012636))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 132504104607917) (lf 6241820755) (lf 68727329235005)) (node (lf 14161240211) (lf 32439015923739) (lf 53332555817037) (lf 3440961)) (node (lf 10805829787) (lf 43435608825863) (lf 1044962122311188646) (lf 3539321)) (node (lf 129204361732267) (lf 1695823) (lf 7584161841) (lf 138549069316126))) (node (node (lf 17043571204107) (lf 133602945163411) (lf 1761367) (lf 3227907)) (node (lf 819742003734659206) (lf 68723839311931) (lf 123709890977949) (lf 3457359)) (node (lf 53330676293649) (lf 5973352521) (lf 1117020816129196200) (lf 105562780467216)) (node (lf 7315365933) (lf 53331750412361) (lf 1666395090623021106) (lf 126456051843126))) (node (node (lf 113811198697611) (lf 12685058197) (lf 53332287348809) (lf 3440927)) (node (lf 120407194837147) (lf 139100905906333) (lf 9298167940976811278492) (lf 3408225)) (node (lf 1368103) (lf 120410416455883) (lf 68727060930667) (lf 1753174)) (node (lf 3154468879) (lf 132506252353741) (lf 13724918087124272185396) (lf 117660629778496))))) (node (node (node (node (node (lf 1204363) (lf 131954281152576) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 132505178546321) (lf 136905641320629)) (node (lf 7600770206283894702214) (lf 1396146674501730326) (lf 123709622509781) (lf 3227941)) (node (lf 120407194820755) (lf 1581231) (lf 1585320401323098192) (lf 3162467)) (node (lf 56628540137479) (lf 129206375243915) (lf 132507057873101) (lf 1966192))) (node (node (node (lf 92368641532038) (lf 128657491050586) (lf 92368641532038) (lf 92368641532038)) (lf 62126769446957) (lf 133604958691475) (lf 1693419988130136120)) (node (lf 1543675923) (lf 66524279136297) (lf 121510733439179) (lf 3506487)) (node (lf 8117288054694580748428) (lf 12953526433) (lf 16242229475) (lf 3506547)) (node (lf 11879653543) (lf 6241755149) (lf 876623) (lf 95668115193886))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 132504104607889) (lf 7852433429) (lf 139104664527069)) (node (lf 47830836371475) (lf 12685107379) (lf 68725718605853) (lf 3178821)) (node (lf 720663361889681550) (lf 127007083520135) (lf 66527500754985) (lf 3416479)) (node (lf 129205167022219) (lf 5302181903) (lf 132506789224625) (lf 123156980039726))) (node (node (lf 25840603750411) (lf 7852171315) (lf 1540278906820018198) (lf 3350935)) (node (lf 1269787) (lf 68723839311917) (lf 139103053766813) (lf 3424599)) (node (lf 123708011454621) (lf 15638012103) (lf 7181262891) (lf 128652524994576)) (node (lf 15906250925) (lf 53331750363153) (lf 134156727894226) (lf 105565599039546)))) (node (node (node (node (lf 2617434119) (lf 123159127523406) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 8855446076609772716176) (lf 139104933028053)) (node (lf 44533509398543) (lf 101717107957911) (lf 136903762043081) (lf 3162407)) (node (lf 6862900449933387776138) (lf 1532063) (lf 123709890961617) (lf 3211625)) (node (lf 127004935774343) (lf 129207314768011) (lf 130307900154029) (lf 86871887822876))) (node (node (node (lf 2885787659) (lf 126458870415456) (lf 2885787659) (lf 2885787659)) (lf 91882494582086001678942224) (lf 133605361344659) (lf 136905641238713)) (node (lf 5570256915) (lf 136902151184567) (lf 120960977617098) (lf 3440955)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 6913024071) (lf 3342709)) (node (lf 15637815465) (lf 13758980237) (lf 647215) (lf 113260301500446))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 14295916693) (lf 139104597410012)) (node (lf 47832447049751) (lf 12550824107) (lf 53332555702301) (lf 3293509)) (node (lf 53328528793629) (lf 127008023044231) (lf 132506789404841) (lf 3383707)) (node (lf 1417261) (lf 114912858267791) (lf 132506722107568) (lf 136351119769646))) (node (node (lf 43433863667727) (lf 12416622771) (lf 118761685926086) (lf 3383707)) (node (lf 32437673615379) (lf 139100906021037) (lf 123709890863261) (lf 3391835)) (node (lf 1008911880453079184) (lf 15638143177) (lf 129758144512202) (lf 1277980)) (node (lf 8707709976289488486540) (lf 114912858316945) (lf 2007157) (lf 123157785346106)))) (node (node (node (node (lf 11208302727) (lf 133054732320846) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 63228026216531) (lf 1135043461982863540)) (node (lf 114910844559501) (lf 100617327796375) (lf 1008925627905638600) (lf 3326251)) (node (lf 8043618172539877081226) (lf 864793395251757214) (lf 1013430876934635680) (lf 3342701)) (node (lf 819750800968704134) (lf 1053962173263995018) (lf 1080994218401956012) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 138553498501216) (lf 5033385995) (lf 5033385995)) (lf 132504104607919) (lf 1089990970954113170) (lf 136904768684216)) (node (lf 12013723795) (lf 864792845495992488) (lf 120410617757850) (lf 3350935)) (node (lf 1288047087694594062) (lf 14228750536) (lf 127008828350631) (lf 3424633)) (node (lf 32438747504683) (lf 15906611405) (lf 7584194641) (lf 128653464518686))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 16443482325) (lf 1139544861982818492)) (node (lf 118208171532423) (lf 35738222026805) (lf 123709890978005) (lf 3162443)) (node (lf 35736342732817) (lf 1646665) (lf 136905372803241) (lf 95667175669776)) (node (lf 7315234859) (lf 113813011087502) (lf 1666395641519816786) (lf 117659958689846))) (node (node (lf 113810124972175) (lf 12685090997) (lf 118211594469526) (lf 3490077)) (node (lf 50031738740763) (lf 139101174472877) (lf 9298167940976811344076) (lf 3244381)) (node (lf 1482921) (lf 1663051) (lf 1062978719843958954) (lf 1523770)) (node (lf 3288719399) (lf 132506252353743) (lf 68727329415253) (lf 136351925076026)))) (node (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 120410953392339) (lf 2039929)) (node (lf 7674638256168252850316) (lf 35737953558581) (lf 1558296054712647754) (lf 3277107)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 1859683) (lf 3482023)) (node (lf 3825541159) (lf 6241787981) (lf 925799) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 138553901154406) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 7852433491) (lf 1711436585663037532)) (node (lf 14161436819) (lf 1414163272303001642) (lf 68725987057755) (lf 3473729)) (node (lf 88521357582479) (lf 12027736546106405347334) (lf 127558852591782) (lf 3187075)) (node (lf 129205167038635) (lf 5436465227) (lf 7583965233) (lf 100067235512366))) (node (node (lf 17043571204103) (lf 133603213598867) (lf 48934106587159) (lf 3260675)) (node (lf 963857191810515078) (lf 33539064438813) (lf 139103053766869) (lf 3277139)) (node (lf 123705863954589) (lf 7047094345) (lf 1117024664621220008) (lf 113259361976336)) (node (lf 11879686315) (lf 62128917192783) (lf 134706483716307) (lf 128655075131446))) (node (node (lf 113810124955783) (lf 16443220149) (lf 66526963769431) (lf 3490079)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3440993)) (node (lf 30239724216359) (lf 129206509478091) (lf 68726792478765) (lf 1785946)) (node (lf 3154436111) (lf 123709085556881) (lf 13724936101522781667380) (lf 119859653066816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88e111822d0f85 0x88c3ab82210eb9 0x167c2d088108447 0x21361b583368eaf) (w 0x213e1eb836307a5 0x1f2641d85a30f91 0x1f242cf85ad0f99 0x19e63a786788f93)) (q (w 0x3dc09a48518d72 0x2156022808490a7 0x1e442bc3ef07a5 0x1b0e33686c290b3) (w 0x19fc191866b0d81 0x217639c873690b7 0xc8c312885f8d7a 0x218e07b87ee90c3))) (q (q (w 0x1a62432c5230a71 0x1ce437f46998e9e 0x143439bc73710cf 0x55428648698c4e) (w 0x21b600d800890d7 0x1cca437c6790df5 0x1d3c37d48718e9e 0x1aae3a786aa90e7)) (q (w 0x21d63dc83e90ea9 0x12ba438c8710d41 0xdb42af48778712 0x21ee0d5855e90f3) (w 0x2243ec01b07a9 0xea4426487f808e 0xcda441c3d51103 0xcda442c3ef07ea)))) (q (q (q (w 0x19b434048878702 0x22262ef856e8d03 0x554445c0cf10a5 0x223e16d87a0911b) (w 0x20ea448c33907a9 0x4da449c59d0b4a 0x225e0aa889581ee 0x1d8a441c88307ad)) (q (w 0x2244cc15502a2 0xfe41ea489b84be 0x1a0c39f869c913b 0xa0a34ec17304a6) (w 0xb7418e489f854a 0x228e13d861c9143 0x22961b1836b08e9 0x1942453c26f04c1))) (q (q (w 0x1ae2454c1e103c6 0xc7c15f88ab8d56 0x5ca456c15505ba 0x1722344c6610d12) (w 0x112444048af8b0a 0x12cc28c851b1163 0x1cc436548b3896a 0x134e269832f0dee)) (q (w 0x15ba45ac6030bd5 0x214409c48b78b0a 0x1b3419748b98642 0xbac3fc46618cc2) (w 0xbc43f346cd9016 0x1bf2366c6cd05f2 0x147245dc7450e8e 0xc1c3d348bd87ee))))) (q (q (q (q (w 0x19bc3a147a78612 0x1c063818700917f 0x230e28588c18d82 0x147236ec71f0db9) (w 0xbd40bd48c58806 0x19a633486a4918f 0x21bc28546a5850e 0x1d143a386ba9193)) (q (w 0x22466c3211197 0x22467c101020a 0x1bb207fc0ff0206 0x234637d81038e9e) (w 0x1ab2469c66b0d65 0x235633d86ad8e8e 0x1fb2469c8d30de5 0x1d0a07fc0ff119e))) (q (q (w 0x139c41b48d78206 0xcbc33386d091b3 0xfc419b48db8d1a 0x147427684e911bb) (w 0xd241e848df8a32 0x237626c88dc91c3 0xcda471c42b0011 0x12d2472c4ed09d2)) (q (w 0x11ba473c4e306fa 0x1c08948e98852 0xfac19b4113822a 0x23ae3a786a0822b) (w 0x1ae2476c85f0c4d 0x93416048ef91d6 0x23ce33586a691e3 0x1b9a47ac67f050e)))) (q (q (q (w 0x23e633e88f78e72 0x1d3c37148fb88ca 0x23f6334867c8dc7 0x23fe33f88f30511) (w 0x1f8a480c4e3066d 0x1f5e3ed87d708fe 0x1d12481c6e30df5 0x19ac33f47458e8e)) (q (w 0x19fe0d5817a8cd7 0x1f6c40082a51069 0x241e363832e920b 0x24263dc85a10f5d) (w 0x201c485c5a10ff5 0x5cc333868c921b 0xcbc13486d10ccf 0x1a361c584b484d3))) (q (q (w 0x18d2487c0b90965 0x1a140b949118c06 0x244e46083208d0b 0x1dca0e1c1c30ae9) (w 0x245e3c289158b52 0x15c248cc6030bd1 0x41c004491b8a46 0x1b6e3a786da923b)) (q (w 0x1bba48fc40311c9 0x248e37289218e8e 0x14fa492c6030c61 0x212493c18b0a9e) (w 0x24a61ea83d1008e 0x1eda495c38b095d 0x1eba496c7b90b3a 0x1e92497c7b50b56)))))) (q (q (q (q (q (w 0x1e72498c2dd05b6 0x1fea499c7f105b6 0x1f0e3e189358b5e 0x208a49bc85b0271) (w 0x15ca49cc79b01d6 0x15ce1bf81bd0b1e 0x24ee0d381ab0b9d 0x17342e5836d0ab9)) (q (w 0x16942cf8840927b 0x1ed4074879c927f 0xdbc2e749418fe2 0xea4207494386d6) (w 0x25161ea83d706d6 0x251e42085a90f99 0x251c2d1859d0f95 0x12c2ba85288f97))) (q (q (w 0x25262d48830928f 0x131c41147c78f8e 0x15d24a5c79b106e 0x166a4a6c1e103d6) (w 0xcd4207494f8766 0xd341ea49518666 0xb8c0dc82c292a7 0x255e10f832292ab)) (q (w 0x1abc392c7390e49 0x25661d483968e73 0x16623a7c74f0e41 0x256e2e785cb0766) (w 0x9224aec55d0b9d 0x232c18f495f835a 0x258e20f833692c3 0x259639187470d45)))) (q (q (q (w 0x22390c8bf0e41 0xf5245fc0d701a6 0x1d1439a496787b2 0x25ae312863f12d3) (w 0xc7a4b6c1df02f5 0x22ac160496f8d72 0x25ce39f865892e3 0x1dca391c7470e45)) (q (w 0x8642e649758106 0x210c152880492ef 0x196c32c800092f3 0x196e1b183548cb3) (w 0x176a4bdc02307a9 0x196c1e9497d8be2 0x112c280465b87ae 0x2606152878a92ff))) (q (q (w 0x1f3a4c1c8ab0585 0xcda3e7c7f70372 0x2d4004498587e6 0x19b633686b4930f) (w 0x1d0a35ac57b0c89 0x12c2bc49898d56 0xe241eb498b8092 0x17341b6840a931b)) (q (w 0x11c2bc498f8b96 0xa941914991808a 0x26562c285709327 0x193a4cbc5ef0bb1) (w 0xa943d649998b0a 0x240626f89009337 0x114c30c499d895e 0xbb4177817a933f))))) (q (q (q (q (w 0x195413f864e9343 0x193c13f86189347 0x94416049a58caa 0x26a61388260934f) (w 0x165a4d5c44d0865 0x19b415f49ad8b8a 0x26c62a685c8935f 0x5ea4d9c4570ca9)) (q (w 0x1cfc36b49b58b26 0x26de2f8881a8daf 0x237248ec91d1055 0x146428e88dd89ae) (w 0x26ee1fb85149373 0x14f24dec389096d 0x183c32949bf8a86 0x58e0b187709383))) (q (q (w 0x8843e6821f0ed1 0x15f432247cd83e2 0x271630e85e89387 0x11dc238836506a5) (w 0x122c1a08474938f 0x272e21484b69393 0xcda4e6c34907ad 0x136419b49cf8682)) (q (w 0x274e0b5851893a3 0xcda4eac2e30f29 0x229423889d788a2 0x20c1e949d98762) (w 0x276e1a083d08107 0x11d2125c1790495 0x6bc2ae48b19162 0xcda2aec5c90b9a)))) (q (q (q (w 0x122c19b49dd88a6 0xd2c23b49df890e 0x278e0af851a93c3 0xcda4f2c363066d) (w 0xd9419b49e78926 0x25de2bd897693d3 0x186a4f5c44b066d 0x27b6318863704f6)) (q (w 0x14624f7c4d713a1 0x9bc15b49f18282 0x18d40d8855a93e7 0x7ac2cb49f58c62) (w 0x193c4fbc6530b2f 0x4561f8811493f3 0x19124fdc3f707a1 0x1b1a337c66f0e86))) (q (q (w 0x25ce197800112e6 0x14624fec403066d 0x12644ffc51d0762 0xcda500c331066a) (w 0x236c0b94a03880a 0x146c1b5851891b7 0x281e16a8654940b 0x38a504c4530c9d)) (q (w 0x244c2844a0b8172 0x13ec19a84fc941b 0x13f61f4850c89f7 0x12d2507c42908e1) (w 0x179a508c4e30706 0x108c2598a1388ae 0x285e00e8008942b 0x194a50cc38907a1))))))) (q (q (q (q (q (q (w 0x6c431a4a1b89b6 0xd9423841b18c62 0x36c0044a1d88ee 0x21bc28440d581aa) (w 0x12dc1d584b2943f 0x96e12d85ec9443 0x19ea511c5370a4d 0x235409b4a258e8e)) (q (w 0x289e16e81510582 0x28a61b683630a7d 0xe52515c48d08e1 0x28b625984af0096) (w 0x28be14288fd0271 0xc7a518c2e9063d 0x59420648ed91da 0xcd419985150a32))) (q (q (w 0x28d61db85989467 0x19be24f866f0dd9 0xa2376c2430b95 0x173a00cc01906d2) (w 0x240c28643698a96 0x1bba51cc465146f 0x128c42986ef944a 0x150c2e74a2581ee)) (q (w 0x12444f34a3b8432 0x27f61fe89fc93cf 0x173c2e481e71469 0x28f6437850c946b) (w 0x18c1f08a3f826e 0x290e07481349483 0x29163a8814b0edd 0x28c04f80150051)))) (q (q (q (w 0x291e1a484768053 0x2926025804307a5 0x1284525c8d10a11 0x199435b86d8949b) (w 0x15ba527c00106f6 0x294e1bf8a518b16 0xa12479c8f30dd1 0xad40bd4a5591fa)) (q (w 0x1b9c433850894af 0x219e51e81348dcf 0x23ee06788fb0269 0x63451ec54f0a75) (w 0x296e1ee850c94b3 0xcba52ec1e30391 0x63c51e46d18da2 0x1a8251ec17b0b36))) (q (q (w 0x232c32246a190e6 0x297e1ec850a90e7 0x15e2530c5c10c61 0x1ba2531c59b03c6) (w 0x1c0e446e98e06 0x22533c26114cb 0x1b143544a69871a 0x11bc01184708d53)) (q (w 0xf4c00f83d08d8b 0x29b617182c094d7 0xa22537c3f714d5 0xd4c2374a718d52) (w 0x29ac1aa43538d8a 0x21bc09b4a7387a2 0x123428a486f8a16 0x29de067813494eb))))) (q (q (q (q (w 0x29e61db83b30a29 0xcbc383873f0d8d 0x1b3c37c872c8d8f 0x118a53dc32f0bfe) (w 0x18da53ec6ff11ee 0x29fe2a9853b0352 0x14ea540c28b0bd1 0x17a2541c553031a)) (q (w 0xd42542c60704aa 0xcba543c3930006 0x941a846cb8d96 0x2a2e29c8a898a76) (w 0x1502546c34d0a81 0x98243dc53910f6 0x152c3184a8f859a 0x2a4e301864e9523))) (q (q (w 0x12ba54ac37f14e5 0x190a54bc38309b2 0x9542f54a998bde 0x3dc2514a9b8c0e) (w 0x1b3e367832e953b 0x187254fc383095d 0x2a862f385ed04ea 0x17f2551c7370c45)) (q (w 0x12341a945fd8e5a 0x2a962ab817a8e5b 0x12da379c7030de5 0x33c1424aa7821a) (w 0x2aae26f864e9553 0xe4a556c48706a5 0x2abe2b8856f009a 0x1824558c4e90c9d)))) (q (q (q (w 0x2ad6138817a9567 0x2ade122823f02f5 0x2ae628d84510a39 0x172a55dc4d710ed) (w 0x23943274abd8a86 0xb340f081c8957f 0x2b0605b8008859b 0x11c2561c34908dd)) (q (w 0x26243214ac59582 0x2b262a585c8958f 0x18d2565c063026d 0x13ac51942af855e) (w 0x198e33180009467 0x2332c6650001 0x197c000465d8cba 0x197e34181728003))) (q (q (w 0x5ca341c68702e5 0x1b2419741738d16 0x1a1e38c85b0865f 0x19d22d8c71d0b61) (w 0x1c7c33946758e8e 0x19de38186768ce7 0x1a3a345c73f0e0d 0x1d04342468f8e7e)) (q (w 0xcbe3a0832e8d0b 0x1972364c7310e11 0x1cc4341465d8e62 0x1b2e39886ca8d07) (w 0x198a000c71b0001 0x1be436746638df2 0x1a5e35b86968d9f 0x26b2332c6b70cc9)))))) (q (q (q (q (q (w 0x1244a346b78766 0x1c0e0a98a408df3 0x5ea383c33907a1 0x65413047098c0e) (w 0xd3c0e4854102f2 0x2fc00482cf0862 0x241a784308e33 0x5d44ae471b817e)) (q (w 0x29b238ec59903ce 0xa3c453471f81da 0x1cfe16d831e8e63 0x236a3a0c3b70b99) (w 0x29ca2a2c5450a8e 0x3ac53b474786fa 0x251e2c8855c91b7 0x17b24aec44b1425))) (q (q (w 0xe5a4d6c5e9089a 0xf541e88a13808e 0x173c0f385989483 0x27dc55845998b92) (w 0x334063866493ef 0xb9c3334a6d8272 0x191446b84a29563 0x235e17184c701da)) (q (w 0xc82566c6051521 0x2e42184acf90e6 0x2b4e05f843095a3 0x146a56ac6650e19) (w 0x13bc1ff8ad782ca 0xc8c42f862895b3 0x172410c854315b7 0x10442f54add8b9a)))) (q (q (q (w 0x28d2570c24d15bf 0x8645674ae38a96 0x152c2e485cf0af6 0x2b962488acc959f) (w 0x295a573c6c3063d 0xd541ea4a578566 0xe5c574c0470006 0x214418f4aeb94e6)) (q (w 0xba4466864295db 0x166a466c5f1098e 0x298c2b74aef83c6 0x147c2f785d695e3) (w 0x2bd62c28aae95e7 0x1c562c186cf0e29 0x1c3c2a44af783ba 0x2b54290470f8d0a))) (q (q (w 0x2be629785d695ab 0x261a448c05b1121 0x2257dc4710d8a 0x2bf62568a4914d6) (w 0x5ea57fc11f02d5 0x1b5419f4b0184ee 0x183c4fc4b038cca 0x2c1e07384b2960b)) (q (w 0x193a584c0e70969 0xe245784b0b8c1e 0x2c360738a7695e3 0x1952587c54b1515) (w 0x7c23b4b1184fe 0x2c561d5856e9627 0x1efa58bc15b1419 0x1efe18987c104a2))))) (q (q (q (q (w 0x1f0627984f5066d 0xcd424d4b198caa 0x28262288a089637 0x2e421a4b1d934a) (w 0x160a58fc47508de 0x153429c47138e26 0x1762591c3451643 0xd1429c4b258a42)) (q (w 0x2ca62918b22964f 0x2cae1b383630b91 0x2cb62e6836d0b95 0x15ba597c5231541) (w 0x10842f34b318a46 0x182c2f44b338c12 0x2cde05c8008966b 0x135259cc2fb02f5))) (q (q (w 0x106a26ac6cb0dee 0x2c62ec85d70162 0x1b2e2c383830add 0xcaa1d7c3af0135) (w 0x161459546f7848e 0x2cf601081969677 0x142259fc34508dd 0x12d25a0c6431176)) (q (w 0x9d40bd4b43871e 0x2d1e3498188968b 0x2d262a083670a75 0x1422165c2cb0ca9) (w 0xb6c58b4a7d94fa 0x2cc41d58aae962f 0xd3c23a4b4b8a46 0x2c6e1988b1a969b)))) (q (q (q (w 0x4d25a7cb2b08dd 0xdbc4574b519192 0x9341424b5386d6 0x16145a98b4e96ab) (w 0x2abc2ef8650969f 0x12d405e843296af 0x13641c18a9716b3 0x27f428d4b5b866a)) (q (w 0x17ac07388f096bb 0x121c28c4b5f8966 0xd1458f4b6196ba 0x15342cc4b638666) (w 0x2d4c4624b658662 0x2f41ca84b496cf 0xe565168433000e 0x22bc557854d0a4d))) (q (q (w 0x6c59b4b698b0a 0x1394270833696d7 0x15e41db8aee89c3 0x17bc3194aef8ade) (w 0x1d1418f8643053a 0x142c38286fd0d86 0x6ea567cacf07b2 0x2dbe3418b6d8d2a)) (q (w 0x35c5a64b7183a2 0x2b3e2a58ace96e7 0x142c45dc8bb0c89 0x2dde26882e316eb) (w 0x193a5bcc025032d 0xc3c3df4b7b8b22 0x14ec5bc85388f7f 0xd14247847496f3)))))))) (q (q (q (q (q (q (q (w 0x18dc1488b7896fb 0x17225bfc53b14fe 0x15ba5c0c5870802 0x155419b4b838b0e) (w 0x123c2448336970b 0x163c02481c8970f 0x14e25c4c56f0af2 0x15445934b8b8aa2)) (q (w 0x2e3606d8b4c964f 0x2e3e29c83651515 0x2a445c8c45713d9 0xec44264b938a96) (w 0x15544f6484d88a2 0x27ac1a94b958666 0x2e662c385c8972f 0x19525accb59095d))) (q (q (w 0xc7a5cdc58d129a 0x4042594b9d85ba 0x2e8616e8320973f 0x18ca5d1c54b16fd) (w 0x29425d2c611055a 0xbb43294a518706 0x162c1654ba78c22 0xdb44f642cb9422)) (q (w 0xab431a4a118666 0x162453f817a9753 0x2eb617e86549757 0xac431b4baf8b1a) (w 0x172c0d686369763 0x5ea5d9c5850aae 0x77c1244bb58c22 0xea41d58a74976f)))) (q (q (q (w 0x2eee4fe88ae9773 0x28325dec2fd02f5 0xb6432f4bbf85ba 0x2e664fe8b989783) (w 0x190a5d4c6071751 0x29fc5bc496192c2 0x2f1621785ec9787 0x2b3a5e3c9011525)) (q (w 0xdac5b24bc985ba 0x2f360f586529797 0x2ec14582d104c1 0xeb42574bcf84de) (w 0x138c5494bd1876e 0x2f56224849697a7 0x2f5e1988335092d 0x2f662148bd1170d))) (q (q (w 0x2c225edc3b1066d 0x2f645e94b098972 0x164c3284bd3970e 0xcdc2c88a9297b3) (w 0x2f7e211890117bb 0x2b4e2f38ad30bd1 0x2dfa5f0c523164d 0xc06e4b7f8a46)) (q (w 0x127c1bb870697c7 0x1c1e371810308c2 0x14e25f2c587066d 0xd945394be78692) (w 0x112443b4be987a2 0x2fb6426864e97d7 0xcda5f7c37d16b1 0xcb419f4bf186fe))))) (q (q (q (q (w 0x2a43328a4f0daa 0x127c2508011006e 0x1a6a01bc46308c2 0x11d2054c22f0d0a) (w 0xf5a117c34b10fa 0x113419b432d80e6 0x1d403980088d37 0x241c36b837a90fb)) (q (w 0x177413386008daf 0x183c19b4bf38bae 0x2fde2c6865097eb 0x2fe622b844d10ed) (w 0x2fba582cb05066d 0x2fe45304bfb866a 0x2404585833697fb 0x2ffe43f83d49617))) (q (q (w 0xcfa600c4e10969 0x4623184610022 0x17c431185b50c7d 0xcdc2c589a48b6b) (w 0xde20b80369807 0x30161998341163d 0x15e4603c04507a5 0x11445f54c09871a)) (q (w 0x302e1a183d097d7 0x1bfc3a2885d0b69 0xc8a2dac5070dfa 0x2e0a606c6290b7a) (w 0x2f457e4b8386fe 0x2bf61c48877096a 0x1422607c5f10c85 0xbdc4634c118e6e)))) (q (q (q (w 0x304e19984f8918f 0x3056113822b0ccd 0x16ec31f89690c45 0x16d62f885b50b6e) (w 0x1c1a2dbc0cf0271 0x99434e4707882e 0x25a61bb83d284cb 0x17f260bc01d032d)) (q (w 0xeac4eb45fd8d9e 0x9b422185fc9833 0x306e1c683d284db 0x18fa60ec6050bcd) (w 0x12da136c64504da 0x215a60fc42f0216 0xeb42e4485786fe 0xfb42a588e11843))) (q (q (w 0x30961bf83d09847 0x16624c2c3ed1309 0x309e19b83f30aaa 0x11c2614c3f313b5) (w 0x152c5bf4c2b885a 0x2a561988a9496ff 0x16145a98a09066d 0x30be0d685ce985b)) (q (w 0xd244708a1307a9 0xcc419a84949427 0xcc41a08a40892b 0x1c761d6871c9863) (w 0x1662619c2dd0c85 0x1c742ae4c219842 0x1bb62a786ec8e3b 0x3dc25186ef0275)))))) (q (q (q (q (q (w 0x30de1d589ea986b 0x1bec3718103006d 0x19745b640378a12 0x259e19c896696db) (w 0x2a3261cc34d07ad 0x10bc5cf4c3b832a 0x30f61a6853e973f 0x112421a4c3f832a)) (q (w 0x11d405c8ac29883 0x2d45234c438692 0xdbc43d4c45817a 0x2a8c2864c478a72) (w 0x312637487269547 0x312e19a85911349 0x65a5c5c3431715 0xecc19b4c4d834e))) (q (q (w 0x193c1d98596989f 0xac431945978ca6 0x105c2314c518aa6 0x315620b846098a7) (w 0x11ba62bc5f111d9 0x119a62cc341085a 0xb0a62dc49f1246 0xd042374c5d91a6)) (q (w 0x23946014c5f8852 0x31861b28a409807 0xcc41b28b531481 0x3196308863498c7) (w 0xcdc46383b70ca1 0x11441b785570c5a 0x194c2c88bf498cf 0x15542ab88c70caa)))) (q (q (q (w 0x31ae22b833698d3 0x31b6327884d0c61 0x147428d849311c9 0x31c6305865298df) (w 0x31ce19b83b70b91 0x279a63ac59314ad 0xad431b4c7787d6 0x31ee26d89ba98f3)) (q (w 0x186a633cc6718d1 0x1282634c63308a6 0x148c43d4c7d81da 0x32060108b3698ff) (w 0x2efa641c34b08e9 0x11141344bbf897e 0x46c0d181d90746 0x230c5d041d9823a))) (q (q (w 0x148c2bc4269897e 0xf5c1f78396888b 0x321e1718644990b 0x11d4644c4491105) (w 0x2e82645c9e10696 0x3cc3324c8d90e6 0xb9418f4c8f81de 0x87432f4c918552)) (q (w 0x260c5d04c938436 0x13ac19b4c9585ba 0x130458b4c9789de 0x326e27989c09933) (w 0x86e10d821d02e5 0x195210ec37f10b1 0x82c626485989d2 0x13045264c4d803a))))) (q (q (q (q (w 0x114c22485e6993b 0xf5a650c523193f 0x11242184ca380fa 0x329e1388652994b) (w 0x2742511c5d31445 0x2f425749d188a2 0x2e644f34ca9896a 0x62c29d4cab8922)) (q (w 0x2b462248ad0995b 0x127a657ca050931 0x32c628488d191a2 0x32ce252892308c1) (w 0x4ba65ac3f90a35 0xa2059c12b0166 0x28e05181b306e6 0x298a0d9c1ab0331))) (q (q (w 0xcda1b9cb310a46 0x32845c78a6386de 0x181c2f44cb78a46 0x7942e64cb984ae) (w 0x255607689549977 0xcda65ec0eb026d 0x33064738cbf8686 0xf52661c1590f1d)) (q (w 0x12ca662c34b00ea 0x10c2584cc79202 0xe2c1e883d7109a 0x2e465c886309993) (w 0xa1a665c3f307a1 0x17bc14e85d712ca 0x85a666c6310c6e 0xbfc0ba81e50332)))) (q (q (q (w 0x11bc6408474999f 0x5d4118893c99a3 0x33561d4840a99a7 0x335e19b84510965) (w 0x11d24c1c9830641 0x112c5ed4cd99882 0x9825edc4b7096a 0x17b42f38cdb84ea)) (q (w 0x25664ac83d499bb 0xf5266fc1e302f5 0x10a42f648b19162 0x179c13a85ec99c3) (w 0x9842f64ce38852 0x335a671c42919c6 0x6ac0cb4cd79442 0xc82672c5390a82))) (q (q (w 0x11d2673c2db02ae 0x33a61a589e10892 0x87c41983fb0ec5 0xd146724ceb8442) (w 0x15e452e856e99db 0x33be1b7853e94bb 0x335e2388a1d19ad 0x2f6a678c3490a81)) (q (w 0x33ce1eb83d306c6 0x339267ac345066d 0xedc27c4cf78692 0x176a67cc6530ca2) (w 0x9442ed4cfb8e72 0x33fe1d8840e99fb 0x291a680c2510505 0x22c61a489cd1162))))))) (q (q (q (q (q (q (w 0x340e22484691105 0x11d2682c3490a7d 0x1de2683c36f06ce 0x7c2a04d09863e) (w 0xd1423a4d0b803a 0x343e22483369a1b 0x38a473c8e7066d 0x12d2688c003000e)) (q (w 0x2a9e55384330896 0x10ca4b4c3d912d1 0x61441744338896 0xcdc2118cc6830b) (w 0x16641b383d49a27 0x152c29d4d1587e6 0x6a422986329a2f 0x346629d8b791786))) (q (q (w 0x146a68dc07f12a5 0xd0c6774d1d9832 0x34861a188e49a3f 0xd525f2c94317c9) (w 0xd941aa4d2386ce 0x349e2aa85c89a4b 0xb3c2b8858d02f5 0x18d40d888a704de)) (q (w 0x129c5c38ad29a53 0xb3c16385790ca6 0x34ae30185e70bd2 0x298e4538a630c65) (w 0x179c05f8d291a56 0x15da694c6030bd2 0x19441d58271151e 0x19422bbc58b0c9e)))) (q (q (q (w 0x9bc0bd858d05de 0x2a3e31a81b1114e 0x15dc5478c9f1a51 0x180c2f485e7017e) (w 0x6b42e7859a8aef 0xdbc31982b702ea 0x15c42bc83371102 0x298c1678cb90606)) (q (w 0x17a42f380bf0aee 0xeb42bc4a63993e 0x18c5134a8f8ae2 0x1fd43dc88071092) (w 0x325265cc8150ed2 0x16843af881b045a 0x34ae2d087e89a53 0x32e46958d291215))) (q (q (w 0x27428d80e70292 0x1c6c00c8497096a 0x64c18a8541069e 0x240e48a6b1a16) (w 0x5e40bb81b5049a 0x27605f82cf04c2 0x3024672846906a1 0x27238dc003038a)) (q (w 0x9840bc81c9040a 0x72418380bf059e 0xeec2c3855b0e36 0xcc41db83b3075a) (w 0xb3c130817902ee 0x156a04ec0bf151e 0x81410785cd0a82 0xea456981c908d2))))) (q (q (q (q (w 0x2742b78383070e 0x229c0bb81790c66 0xcc454782cf04c2 0x179c05f857714c6) (w 0x1d5204ecc9f0bd2 0x1d7a032c06500de 0x19603287af00c2 0x1f6a38dc48d0f01)) (q (w 0x33c2314185830a 0x1eb40a9875c9217 0x136425a4a639002 0x12fc3c64cb98706) (w 0x1e5a696c77f1a53 0x34be3f487af01d2 0x1fd43dc80e90f41 0x34ce2c485709a63))) (q (q (w 0x9bc4538303056d 0x2fc04e81b10c6a 0x28ba04ec5e90bce 0x1bc3d64d35819e) (w 0x112c21a4d378ff6 0x26b44514d398952 0x304431348a38bd2 0x34ee29185409823)) (q (w 0x10c269ec5230a75 0x26cc30c4d3f8896 0x2f365e6864e9367 0x15c26a0c59319a5) (w 0x35160de8d438b1a 0x1e9230bc9b30c2d 0x173a4d9c4bf0982 0x13043c94d4793fa)))) (q (q (q (w 0x16142e54d498fde 0x353621689c69a97 0x26cc3cc84d11059 0x205e4db88169367) (w 0x26de28c89ff09fd 0x314a6a7c6030ca1 0x1d1435a46e78dce 0x2b7e2f78ade8d6b)) (q (w 0x3546198833309fd 0x28124a5c9b31295 0x1b1406e49b39aa2 0xffc5014d5388e2) (w 0x239448084f887ff 0x355622b87c10762 0x12d26abc1bd1a65 0x102a6acc38f020a))) (q (q (w 0x6b42e54d5b866a 0x357e1ef850a9abb 0x358664f895d0a29 0x14ec29c83631275) (w 0x5a428e45598ab2 0xccc4fe8b649ac7 0x161458889989acb 0x19446aa86549623)) (q (w 0x359e2a585ca9aab 0x19426b4c04b021d 0x14526b5c61105da 0x16143284d6d93fa) (w 0x35c6308864e9adf 0xcda6b9c3790945 0xbec3294d75880e 0x148c540809c9aef)))))) (q (q (q (q (q (w 0x35e625f87b09503 0x35ee1b7836510c9 0x10c26bec5530a75 0xcda6bfc351000a) (w 0x7226c0c5870a9a 0x254a6c1c1910616 0x12e432a4d85930a 0x36262a883369b0f)) (q (w 0xf4a6c5c29908e9 0x1e41e94d8d8712 0x316a6c8c3f91b1f 0x11fc3c04d93882e) (w 0x365e3be8d958f16 0xd4a390c7210c81 0x1926ccc46f06ce 0x336a6cdc3f70812))) (q (q (w 0x11c42f380b7052a 0x336e4d68c9f0842 0x256c319845317c9 0xcc468a4be58c6e) (w 0x36762ab895a9a2b 0x1eca36cc6970db1 0x226644c875502ba 0x22ca6cfc58b0ca9)) (q (w 0x121c08a4da189ba 0x277c28e4da38a36 0x369e30a83369b4b 0x355432983b313b9) (w 0x27424eec36b109a 0x79c35b49d18916 0x2b462358ad08d6f 0x1dd269cc0bd1a71)))) (q (q (q (w 0xc543df4da9860a 0x226644c8a628f7f 0x349a531c6091555 0xdac6314aab87e6) (w 0x36760ba8d9c98c7 0xa6a3a3c3310e8d 0xc0454d839b06 0x1407240898112)) (q (w 0x123c602408b81c2 0x3961988b6881c3 0x2712165c4e30595 0x6c58949c5935a) (w 0xc002810e9627 0x36ae174896096d3 0x2a226d6c4b90965 0x33ca544c8650a46))) (q (q (w 0x14d40d94daf8712 0xf843b641b3804a 0xf843cb45359036 0xde446b4db18ea6) (w 0x36ce1d4839291af 0xf4c19c83771965 0x14ec5a4855e9b6b 0x146c4eb851c9b6f)) (q (w 0x2bf26ddca011b73 0x1340e44dbd87b2 0x18ca6dfc5710ade 0xb8c6074dc184fe) (w 0x15c4547859a9b87 0x371e17f86529b8b 0x3726001838d0cb5 0xeee2e483bb0b31))))) (q (q (q (q (w 0x4426e5c44d08e1 0x185c5ec4111816a 0x13bc4ef4dcd8b26 0x374601180de9b9f) (w 0x1f8a6e9c44d0c35 0x342c0044dd58be2 0x37662898be89baf 0x179a61cc0811871)) (q (w 0x10a43624ddb8852 0x377e1c685789bbb 0x19426f0ca990c69 0xd944eb4de38c2e) (w 0x26fa4ebc47108ee 0xdac31b49bf8672 0x1c8c2ec4de586da 0x36b62088dac9bcf))) (q (q (w 0x2b7e2508adf0c85 0xa126f4c38914e5 0x1c842ec4deb84a2 0x2f0c68c89e88e43) (w 0xc543b94bc38a96 0x310e62180089a33 0x39c2088cfb0589 0x172a67dc4b5095e)) (q (w 0x173a324c6330c92 0x155c6f6c63713ba 0x35542e64def8486 0x37c630783370b22) (w 0x15546f88c670c69 0x170c3194c679bda 0x16a441c4ded8ca2 0x3a43cc4df18b5a)))) (q (q (q (w 0x37d609b88951be7 0x319a6fbc0cf0ee9 0x152c5bc4ded9bda 0x37bc5da8dec9bf3) (w 0x231c633cc67047a 0x37be392867c9bdb 0xb040dc80e90f3d 0x37d433d86ad057e)) (q (w 0x37f630186329bf7 0x37fe40783791045 0x19226f9c0f71be5 0x319c6f682430aae) (w 0x1462633cc750c93 0xde45124c7591ca 0x295e52b86489bdb 0x19242e5862f17b1))) (q (q (w 0x319c52b82f7047a 0x295e067877c8c93 0x1d42633c27b02f5 0xf402c415982b2) (w 0x1e3a01ec12f0252 0x1e4a02cc0ed01ee 0x295c3ba412981d6 0x380e03087509c03)) (q (w 0x173a702c5a90f09 0x10a466b4e0787f6 0xd9c1b788e899af 0xd8c1b588e89c13) (w 0x241c58d989c17 0x23a42f58531016e 0x306422b895d1bba 0x335c4e58e09066e))))))))) (q (q (q (q (q (q (q (q (w 0x288621484b31442 0x350a706c0cf050d 0x214453b4d43837e 0xc15680dc9c1f) (w 0x7ec1434e11800e 0x19f435686690586 0x18449b4e138cf6 0x105c67e4e15843e)) (q (w 0x1f34111880699fb 0x1f3643988a08447 0x21ce2d785a91025 0x4aa70bcc5d0945) (w 0x13243674e198972 0x2ac61728ab09c37 0x387626684c90da1 0x386a52dc48514b5))) (q (q (w 0x64c5464e1b899a 0x387e0078188951b 0xa8615382a10ccd 0x254a710c17704c1) (w 0x199470e407580ea 0x38960d38b789c47 0x29aa713c38b1901 0xe2c1e94a6b8712)) (q (w 0x3cc32c4e2980e6 0x38b61c48a6e9c57 0x35f2717c54b0c65 0x38c62918d7d8316) (w 0xc82341c6830e25 0x1732389c64512ee 0xdfc2ba49778812 0x177271ac5871c67)))) (q (q (q (w 0xe0c2ba441b8836 0xfe428e4e378b0e 0x38ee119817a9c73 0x147428c84eb07fd) (w 0x17b44d684309c7b 0x1d144908ade9c7f 0x1d1e1f5874695bf 0x2fbe19a84d917dd)) (q (w 0xb0c720c8d50275 0x181c15986349c87 0x391e06586589c8b 0x29c005835d12e5) (w 0x190c1d1802d088e 0x4dc09a85090a16 0x1c043a1811d0236 0x1acc35586770cd6))) (q (q (w 0xb8c07484d10582 0x3dc25f8b50805b 0x111e2a78d4a8747 0x164c32a8b2d0f81) (w 0x392659689008cef 0x31f2725c1150a29 0x277428d4e4d8982 0x10fc3004e4f8a32)) (q (w 0x1a3e347865e8c03 0x351a728c70d0a41 0x124428c4e538aaa 0x17bc4cc4e5596ba) (w 0x396630186529caf 0x1ae472dc6ab134d 0x397e32386309cbb 0x33fe4278cff07a5))))) (q (q (q (q (w 0x269a52fca5f0b99 0x2f0a730c7050cda 0x2f0e29188651706 0x17344a183b7066d) (w 0x39961238e069cc7 0x197c715c0ef1c55 0x391e0628e469ccf 0x39a655c8e630a35)) (q (w 0x359a735c4850a0d 0x279c28e4e6d8af6 0x13ac27781151cdf 0x147427789e69ce3) (w 0x39a445e4e738a36 0x183c4c24e6987ee 0x176430085dc9ceb 0x199c345872f0a42))) (q (q (w 0x148c2bb46018cbe 0x39de51489b08aef 0x17d42ec4e798f82 0x17d638581730a42) (w 0x173273dc6090ca5 0x102428d4e7d8b0a 0x3a062288e629cff 0x173a741c4790a29)) (q (w 0x162c4f34e8587ee 0x12fc07b8ade9d0f 0x26440248cf29d13 0x23c474449918af2) (w 0x79c2ba4e8981ee 0x16545c24e8b83be 0x35d25c2c5cd0b9e 0x2e165c284018802)))) (q (q (q (w 0xb0c15f80ad04c9 0x99670d8710815b 0x194202ac055013d 0x355204fc27b04ee) (w 0x2cd2388c5cd165a 0x3a362918d7584aa 0x17fa747c4071361 0x17fe31286290886)) (q (w 0x101e2a684070b9d 0x1a0a58cce8f1631 0x137456b4e9183b6 0x2ae4731851c95af) (w 0x1bc44a4ab98a36 0x3a4e4fe8ac89cc7 0x20e25f2cbe50b95 0x1e42449c893127e))) (q (q (w 0x12fc415493f854a 0x18f43134e959096 0x176a399c733063e 0x153c7034e97882e) (w 0x1b3c1d086449d33 0x19ea10dc29f0436 0x214409b4e9b95be 0x3a7e11483229d3b)) (q (w 0x29560678a5514ed 0x22e2750c4bf0c85 0x163c2ba4ea380c2 0x3a9617487968b1f) (w 0x272753c6e31215 0x359a2f1c5e30bca 0x16da2f2c1eb03ca 0xf7451c4ea9943e)))))) (q (q (q (q (q (w 0x3a8a19dc33b08fa 0x16744144ea3843e 0x169c2ce88149d57 0x16bc2d688109d5b) (w 0x3ac62a9853e9d5f 0xfec2ab82450b9d 0x3ad64c087749d67 0x1dc275bc9810ef1)) (q (w 0x3ae622e8e019c02 0x1dec75dc5a70f09 0x2f0e2a58bc29d7b 0x287a719c58b1c65) (w 0x1eda50fc8db0982 0x168c2d487b90b0a 0x3b0619c8c549d7f 0x2052761c5851065))) (q (q (w 0x1d62762c5af0b46 0x87c763c76b054a 0x281a764c321063e 0xe3c2ba4a078972) (w 0x1db425f87609d97 0x35e66bc87bc9d9b 0x132e26784cb0da1 0x1dd2267c6811979)) (q (w 0xc82754c4791d52 0x1ab435c82c303ea 0x1e5a767c67b0cf2 0x3252768c80d01da) (w 0x3b3c44a81f903fa 0x18da769c2dd01ee 0x33c3ec4ed58a96 0xe8457b481d903a)))) (q (q (q (w 0x383257bc63f0c86 0x8fc02a4ed791de 0x3b5e76b832280ab 0x7dc3524ed982aa) (w 0x2ac470e46a58cfa 0x1f2429187ca9db7 0x7be16a81ee9dbb 0x18d276fc0f70fa1)) (q (w 0x1f3c4214ee18c1e 0x3b8e6478e1c8f9f 0x3a62772c54f0b9d 0xf747354e99848a) (w 0xa9423f86289cd7 0x24fe49f87a29dcf 0x3ba63ea82a51031 0x1772775c15b0f2d))) (q (q (w 0x256a776c251082e 0x209a777c5cb03d6 0x229a778c845097e 0x3bce2f385e9017e) (w 0x198a77ac74d0c85 0x1e5207cc0f901f6 0x181c31940fb8d9a 0x3bde0a787948d9b)) (q (w 0x2b2277cc4c10f29 0x6bc4b64efb8b22 0x3bfe17b8dcc9dfb 0x32f2267c4cf0de9) (w 0x1d4a780c4c11192 0x2102781c14f02a6 0x1d52782c7f50372 0x1eaa661cf031986))))) (q (q (q (q (w 0x290a781c7e900de 0x1ad42e64f07829e 0x3c260a5879a8d6b 0x287a4e1c7431385) (w 0x5543bc4a1f829e 0x3c360aa87709e17 0x3c3e3b8814f0edd 0x1e1a376c5850dd9)) (q (w 0xf843a84f118b46 0x1dea789c50b0ef6 0x5643b74f158b5e 0x11140f18b3082b3) (w 0xf7e1ef87869e2f 0x3c663a881530ee1 0x36fa77fc1791dfd 0x23e44294f1b8b0a))) (q (q (w 0x1bc6974f1d98a6 0x20b2697c139026a 0x11d278fc7f901ee 0xec427b4f21988e) (w 0x1d8407b875a9e47 0x3c9609c813500c2 0xcb2790c3491e41 0x389c470432d871a)) (q (w 0x21ec43c8ac316c6 0x36dc1a48be7188e 0x2b0c2268b1e90f7 0xd2423a4e278692) (w 0x3ca60e385789e4f 0x1bc78180f71019 0x2fda781c139026a 0xd244414bf785ee)))) (q (q (q (w 0x35266a487ec9e57 0x18664cf8dcb0c31 0x23842e683ad1481 0x214c3cc4dcb8692) (w 0xe244704f2d9486 0x6340d7853a9e5f 0xe0c5778b589e63 0x26141e94f33866a)) (q (w 0x1e1c2d0877a9e6b 0x88e0f882229e6f 0x3bfa75cc2811d71 0x13a44fb4eff8c92) (w 0x37360bc8dcc93ef 0x3a8a729c3331ca5 0x54470a4ea382a2 0xb60a7802c9c2b))) (q (q (w 0x27da79cc5230bcd 0xdac50849f78c12 0x1f3616e87cc9423 0x3c025c2c23f1709) (w 0xbf433b414f829e 0x3c063658f328cef 0x33626adc3331ab5 0x1d4a589cb13003e)) (q (w 0x327266cc7610982 0x3b43cf4c9d81da 0x3cee0eb82be9e67 0x27f279ec0ed0f49) (w 0x52c65e4f3f89ae 0x1db441687a500c2 0x29143b84f418f7a 0x146c4408b58948b))))))) (q (q (q (q (q (q (w 0x14746308dba9103 0x3b44124a019402 0x136c28d4c618f3a 0x1fac23f87ee9e87) (w 0x20ec2d588148fd7 0x167c3c147578eae 0x3d1e18887729e8b 0x25063bd85ab1281)) (q (w 0x3d2642285a5107d 0x3d2e41785ab101d 0x1e0a7a6c5ab1035 0x1d927a7c77b0b56) (w 0x1dec7a8c0630b56 0x1d8c78487b29ea7 0x167c3c34cc39986 0x20dc23f88209e13))) (q (q (w 0x1e1c2ce87849043 0x1fcc2d287f09eab 0x1e742d2879e9eaf 0x20942d288269eb3) (w 0x3d7603087669eb7 0xf4a7afc4bf1049 0x1e0a7b0c575040e 0x2b8463e4f639e12)) (q (w 0x3d9635581030582 0x33c479081ab10f5 0x10a4257487b97ce 0x3d9e07482c09e43) (w 0x2cfc19b4f6985c6 0x11d44ff8cf4967f 0x3dae1a489fa93ff 0xcda6e1c4c71b85)))) (q (q (q (w 0x3db626b84d91aca 0x20fa408c5a71021 0x239432a4f4d9e9a 0x1fd42cf87f09edf) (w 0x20cc2cf882e9ee3 0x104425c88769ee7 0x207c23f88329eeb 0x1fac3fb481f908e)) (q (w 0x3de6260882a9eef 0x3dee02c8df30f61 0x20f227ec15309f9 0x3dfe4238f7d8b3e) (w 0x3e067858f0d0f59 0x32a27c1c4570bd5 0x2bbc6544f858712 0x4146004f878712))) (q (q (w 0x3e2e18287789f13 0x29f2473c34111cd 0x12dc25a84110972 0x3e360398c1a94fb) (w 0x1eb27c7c38914b9 0x10fc36b4ef79dee 0x1d5a21fc4a30942 0x17aa36bc8931bbe)) (q (w 0x21746064ddf8842 0x303638286ff0d86 0x14342df85bb15b5 0x3be43ff45bb981a) (w 0x56c0aa878e95b7 0x5543d74c0d9dee 0x139c2594ef78ff6 0x9ce139812c9df3))))) (q (q (q (q (w 0x2f127c8c4e70f45 0x16944024bc584ba 0x301a7cac8031f27 0x37c43b94c07809a) (w 0x1e142d287829f2f 0x3a7e1558e9e9f33 0x30c47cdc947066d 0xc447cb4c31930a)) (q (w 0x3e7e2d687f09f3b 0x3c6c4ca81e11b99 0x3e8e2c48cd29f43 0x3e964ca81e11e35) (w 0x39227d3c5f11681 0x16b43c14e498c9a 0x1fa27d5c7731f53 0x3eaa7d6c7f10b56))) (q (q (w 0x9d46534faf8622 0x20464088838994f 0x1e5241cc98507a1 0x1a727d8c80b09a2) (w 0xb8c7d34fb383a2 0x3ede4c580089f6b 0x20442d285ab1025 0x1ed42d287b69023)) (q (w 0x3eee0b7803c9f73 0x3ef602580430cb5 0x17b27dfc27705fd 0x1d427e0c0bb017a) (w 0xfec7c64fc382ba 0x3f164ae84f69f1b 0x38a27e3c3fb07a9 0xb747444e2987f6)))) (q (q (q (w 0x2f346e34fc98d5a 0x3f2e1be89e69b8f 0x3f361c48bdb1431 0x263452e834d0a4d) (w 0x286a7e7c0030712 0x3a2c0e44fd1823e 0x27827e9c5cd0aea 0x27860028ce9086a)) (q (w 0x2afa589c0051625 0x377a55fc3310b16 0x11c1ea4ce98c12 0x3f5647285149bbf) (w 0x3f5e12e842d0bd9 0x2a9e003810d154d 0x2d621c2c385095d 0x3e6a7ecc335075a))) (q (q (w 0xfdc24684870916 0x306e03d8c1a9fb7 0x12ba1c2c3851459 0x2c727eeca2d071e) (w 0x3f7e24689df0766 0x2b0a7f0c41f0229 0x1ce44d34fe38842 0x3f9e1be89de9fcb)) (q (w 0x354a7f4c2a50ee9 0x3fae2598471016a 0x1772553c38b154d 0x277a39cc9a70e72) (w 0x161c4ef4fed86fe 0x122c7f688e10aba 0xd340044fed9376 0xfac4fb81149fdf)))))) (q (q (q (q (q (w 0x291a7f9c3f71fe3 0x5c0cb4ff58186 0x14fc1ba893b0412 0x1dca7fbc54d0b9e) (w 0xeac5094ff9861a 0x30dc5774ffb91c2 0x5aa7fec95d1542 0x27bc28a4fff846e)) (q (w 0xcd42118a2ca003 0x30ae0698c2aa007 0x401617485f112c1 0x23a25a1c1091685) (w 0x27cc2f4500799ea 0x2e3a4f9c6350362 0x69c6ce4b8f8a96 0x36766fc854b0a76))) (q (q (w 0x1cb2804c9310eed 0x402e2468acd0842 0x152c30982b70c6d 0x33da806ca9114fe) (w 0xe5c1eb500f862a 0x404e1b1846ea023 0x337280ac9ef2005 0x15ba80bc3530a46)) (q (w 0x25c418e50198766 0x3adc3e949719262 0x3cf679e882ca037 0x1fea1c8c3ab0721) (w 0x210280ec8050b4e 0x204a80fcead0b42 0x6e433c88271cc6 0x32561908c950d72)))) (q (q (q (w 0x1fec405857d11ad 0x201c3ca87ff100a 0x1d14498871291af 0x1c4e33c86b90cf6) (w 0x1d4a810c0071aa5 0x1282811c151029a 0x18c3b6502581ee 0x214c3779024a04f)) (q (w 0x325c2a68810a053 0x40a2815c511146a 0x1472816c0c30822 0x40ae27589fd2056) (w 0x2b2a791cd5b1e45 0x169c3db876701ee 0x1e0478987050d02 0x3c643c04f138efe))) (q (q (w 0x3bde77b880ea05f 0x40c641881551009 0x1e02819c1550ffd 0x5743af50359f02) (w 0x1ec281bc80f0ff6 0x40c43db5033a066 0x1dcc11c875ca073 0x1e543d689551596)) (q (w 0x255602c82191742 0x1e9440582db0641 0x1b0c340866d12aa 0x86402c8d730dea) (w 0x1dcc11c876092ab 0xb743898c951596 0x1ec441687ff1be6 0x8e43b3503b8432))))) (q (q (q (q (w 0x1c4c64a8acb0ee6 0x1edc422880505ba 0x86481d805912aa 0x143c2458e81192e) (w 0x16470b47138972 0x5343cc495586f2 0x6e449889550f62 0x1edc0a6879e992b)) (q (w 0x8e43b98779192a 0x122c7408c97148a 0x1dca64ac4b90a1e 0x3a0470b82390372) (w 0x22641d882dd01ee 0x20c44008dff0f66 0x325427b88371046 0x32563bd84510972))) (q (q (w 0xde407682e31c2d 0x40ee11887729bff 0x40f664b815f1189 0x148c1db895d09fd) (w 0x21cc3b9503f9696 0x2eda821c3152083 0x15742ba85cd0aae 0x58453c83ab1732)) (q (w 0x112c4db84ff0a22 0xc546a8903f06a6 0x586821903d0612 0x258435c85ef1ec9) (w 0x53415282e3173a 0x1edc3cf88430fbe 0x40f602c83110b4e 0x3a6a822c1b912a9)))) (q (q (q (w 0x5346fd8e63049a 0x41143db879f00de 0x2042731c2dd00b2 0x3a6e80589fd15c6) (w 0x1dec7318773207a 0x40740b084b91aa2 0x398c2d388269cc7 0xc1c8204e638ef6)) (q (w 0x85a731ce632017 0x102411c8a350366 0x30c3b6831108ea 0x2b2c0da877300b6) (w 0x255482288951bda 0x1e943de8931029a 0x21146b986f50d02 0x10246b149558972))) (q (q (w 0x202c18387731e82 0x35cc37a868112aa 0x398c422882d1e7a 0x25560b084b90ef6) (w 0x18d40bd82ad062d 0x177c0ef8329040a 0x15bc2ba85cd0aae 0x29e41d58b990aba)) (q (w 0x112c4db84ff0a22 0x35444aa903f06a6 0x3a724aac1610572 0x3dc75a8b9d1ea2) (w 0x8cc30382b6936f 0x155472986310c6e 0x59464b8b29136e 0x1de40a487710622)))))))) (q (q (q (q (q (q (q (w 0x26de3bf8c97118a 0x1dca53cc8f115bd 0x26de4db8adf8b5e 0x1dec4db85ab107d) (w 0x5848158c971652 0x325c462816712aa 0xccc27b416192aa 0x181c54849558662)) (q (w 0x358e7e18780936f 0x3aba6f6cc2b202d 0x112c27b83b71696 0xc543b983131bda) (w 0x410c0b089550572 0x12e4789877a9bdb 0x2032729c1611bda 0x394a731c8270b4e))) (q (q (w 0x394e0b08ded1132 0x3f24789c6bb1739 0x13da79ec80f1dd2 0x17342f583b10896) (w 0x8e412685ef0af6 0x1dcc16086430c8a 0x40c0dc866d0e86 0xde46b98e170dea)) (q (w 0xde625c903101ee 0x152c5668b8512b5 0x3d0681988229ae7 0x210c7e482a51e25) (w 0x3cf42d388310fbe 0x3c4e43987730622 0x1dc478983791ded 0x35cc731901d05ba)))) (q (q (q (w 0x21cc40887730472 0xde66f681611ca6 0x2d2c29183b71f89 0x86435a86fc9ae7) (w 0x1d541f082690a16 0x1ad616e87b30f5e 0x115c33688f10bd5 0x191427b874d0896)) (q (w 0x23c625c857b076e 0x1ae435d86ab14f1 0x173410c8ba114f3 0x3c8c35a80f711e2) (w 0x378235ac2dd0972 0xec43a04de1853a 0x23c437e8a5e8e83 0x3dc25c82dd1f92))) (q (q (w 0x1fec2d5880291e3 0x1ad411c88f094bf 0x16ac41246b582aa 0x297c35a88f1901a) (w 0x24bc7578f4b0ee6 0x5846f683791ae6 0x3dc62e902486f3 0x24be18387728d6b)) (q (w 0x37b61d883b70ab9 0x394e1d58e8b0e81 0x402c6b98eaf125d 0x2ec20b0c16106f2) (w 0x5843c643798aae 0x2ec60a8875082c3 0x204e756901f1025 0xddc3374ead82c2))))) (q (q (q (q (w 0x25745508aef0822 0x1d5c5a585230af6 0x1fec16e8aa18972 0x1016202851c9def) (w 0x2a842d082dd100d 0x2a860b08ead1dee 0x2cf277bcd730ead 0x2d2418389ff02ea)) (q (w 0x2d2c291859b1ffa 0x27fe0b384ef09d6 0x40fa59ec42d04c1 0x584182875713fe) (w 0x3ab477b8aa11d5a 0x35ca4ffc77f02c2 0x3ab45f0903f192e 0x5860b0875713fe))) (q (q (w 0x21043d08f051bfd 0x2dc39848418572 0x13e044804e93ff 0x19ec044c6ad1d11) (w 0xec41dc80a29543 0x18c429885e68147 0x17a41598b3c97c3 0xabe15786350bce)) (q (w 0x11ba59ec1671ce5 0x5843c64dff97c2 0x22840768a7882c3 0x3ad410c82dd0ede) (w 0x12e41898e81203a 0x15f47994e89a07e 0x3ad418e87cd14f2 0xc4c42082dd0442)))) (q (q (q (w 0xc543b98e8911ae 0x1dec246850f0972 0x1c4a110c161207e 0x204c281877b192a) (w 0x1dfc0b0903f0442 0x1572110c1611b9e 0x1dba2bec48b091a 0x15f43ab4713829a)) (q (w 0x143c22884ff076e 0x5846e7822102c2 0x1dcc81f88728443 0x1d5a110c221060e) (w 0x8842bec3b70aba 0x12342458dcf13be 0x126a110c1610a1e 0x8840b0845112aa))) (q (q (w 0x21062d087868f9b 0x35cc3e68ae31025 0x58422884f70762 0x235e40887cd8442) (w 0x3a0453cc2050ee5 0x1dec3ab85af0aea 0xedc1d587cd11ae 0x114411084f70762)) (q (w 0x169c418416182c2 0xc1c56f4221901e 0x1e3246bc77b0f9b 0x292c54e416182c2) (w 0x362c7fb4a4b82aa 0x40b46cc4c958a7e 0xb6c4b74e899a0e 0x1e6c0a687b292df)))))) (q (q (q (q (q (w 0x17b2756cc0d1002 0x3bde2388cdd016e 0x101a47ac8f50269 0xc4c6764f058472) (w 0xedc5998315066e 0x2dce5a5852316e6 0xc54676ceaf0ee5 0x58475e8b731e27)) (q (w 0x11d406190289e47 0x1dc459f83450822 0x2eec7448770967f 0xcdc59f8757066e) (w 0x58425c84ed09d2 0x16847618b4a9d13 0x584744880f1e96 0xcda744cf231d7a))) (q (q (w 0x148c1db8b33167e 0x2cfe0b084b91696 0x1e02761c5851659 0x2ccc27c4f3389e2) (w 0x3cf65a58523076e 0x15f2744ce890efd 0xd4c22584f90762 0xcc4609457d8a06)) (q (w 0x3af479e857d1827 0x15f6744850302c2 0x1c140618a710fb1 0x93423a817d1b16) (w 0x17a41a28b491abe 0x191c40687c11052 0x2d2c2918b3f0b0a 0x2d5a538c1610972)))) (q (q (q (w 0x3b0c7d182331672 0x1d5c3b98585169e 0xaa432f4b399d5e 0x13d459c87c0967f) (w 0x15f47918a7102c2 0x13e22becebd1d12 0x23941a98ded0896 0x29c45b38c1294e3)) (q (w 0x2192538c5851696 0x1474472836d06c6 0x29c43ab8b399e7a 0x15f40a48ebd02c2) (w 0x357e0b08f3314e3 0x5246068b391e25 0x357c0b08ebd0afa 0x30366b187789673))) (q (q (w 0xbec17e817b048a 0xcdc5a78ec316ae 0x13cc27a85030b0a 0x1d5c5b98f809d13) (w 0x15f46af8b391d12 0x27ca2becebd02c2 0x341c29285e9051e 0x18c448888e50aa2)) (q (w 0x9dc15b428f8c06 0xc4c4538ce919f2 0x30ac30181b11222 0x28c027800893e7) (w 0x5b415b8b8d0622 0xbfc0f288a90772 0x112c27c8cf904ee 0xe440d88dff085a))))) (q (q (q (q (w 0x44c30186311222 0x5842be828f13e6 0x41143db404f8572 0x1946fd87b10f5e) (w 0x5b43b981e50052 0xee416a831105fe 0x934453826f0762 0x17a421684f919f2)) (q (w 0x13c29283531666 0x180c0d889110972 0x15f41478c1313e6 0x27cc75682b902c2) (w 0x5842be828f0572 0x17a421687308053 0x154468385251b32 0x244415c80290f82))) (q (q (w 0x5842be86030c62 0x13e3018a808053 0x1eb437a82db15cd 0x16481484a10f1e) (w 0xb6c5768a428147 0x1ffc3cc87b10227 0x30c0a481410146 0x23941b68d0718de)) (q (w 0xa7430186310972 0x253417f40a39222 0x304c67c8c3704ee 0x244430182b90146) (w 0x1d5a051c44b0822 0x366405187c10aaa 0x18c44888029009e 0xa60b0857d0c06)))) (q (q (q (w 0x84672404fa016 0x148c1a28b4908ea 0x5b60b484048147 0x16145ab8b4f066d) (w 0xa3c7628772851f 0x29c427a84f305f2 0x13c0b08029060e 0xa3e02c82c0809f)) (q (w 0x14c419b844b08dd 0x353c29283b70aa2 0xacc0bd88c717ee 0x244431881b1055e) (w 0xae4014804f0c06 0x122c472402982c2 0xabe77587fa809f 0x13c2288c130935))) (q (q (w 0x1dca1c8c1610052 0x21cc740853f0412 0xdbc1b2884d1022 0xe4401481610f82) (w 0x5841c884f5185a 0x223c40343918052 0xe461c88f368773 0x1de4202ceb50645)) (q (w 0xbfc0f28e808937 0x2b24292891904e2 0x5843018cf90572 0x114427c83b70762) (w 0x15f60148391091a 0x142428383df055d 0xa3c57084a087bf 0x40c382866d00b2))))))) (q (q (q (q (q (q (w 0x15f4409428f8df6 0x15f60768f648a0f 0x58428386491025 0x123c0b087c10722) (w 0x31f2283c0290722 0x28343ca80ed18ba 0x1c402481470292 0x1dc410282490392)) (q (w 0x17ac2088ad10d6a 0x8640bd81b504e2 0x39f42ab8575129a 0x180c23c82b9115e) (w 0x3d943cb407185aa 0x15f43b741479da2 0x1c6c03883df0df6 0x1c616a860308f2))) (q (q (w 0x51c2be85a10f41 0xc247878508828f 0x19243c081470df6 0x180c246847900e2) (w 0xedc1d5877f05aa 0x12e427c8cf90762 0x584301848d08a2 0x1f0428380290722)) (q (w 0x5840148391091e 0x1ddc18690408053 0x1c4c3b840718052 0x16743fa41478ef2) (w 0x3a9440d41618fe6 0x37b44ef8b968723 0x141e014877687bf 0x1d5a35ac44b1559)))) (q (q (q (w 0x13ec038903f07be 0xc0c3bb43df9aa2 0x13ec74d83de8e37 0x33b2398c8131aa2) (w 0x30dc2ba8741040a 0x1ad427f83b70e5a 0xf7c6a88731207e 0x22244fa488f89f6)) (q (w 0x30dc27f83b7111e 0x1cc481f872d0d6a 0x354427d83df091a 0x13ee186877687bf) (w 0x112c7c140298052 0x1fa42d387f28d6b 0x1cc62ce88328e5b 0x62c75848899062))) (q (q (w 0xd3c0c98540911f 0x72e0e582d2914f 0x70a169cf110ee5 0x33b20e1c3b70756) (w 0xc2c6e78c970146 0xf7c014850700e2 0xf7e2d688028053 0x2466225845106a5)) (q (w 0x13dc28381c319d9 0xa44aa8d731232 0x35ec051402980e2 0x13b418683370147) (w 0xa42918f3d1666 0x55c3aa41c38a0e 0xc3467644f78f1e 0x70e03881c30a0e))))) (q (q (q (q (w 0x3aba157c2af101d 0x1c418687730146 0xa40e185070f82 0x20d40aa87ba8053) (w 0x16146aa855c80e3 0x70e2d088328147 0xa6283830b0051 0x206227bd02309ed)) (q (w 0x169c4214507902e 0x169c42248179032 0x262438f49199036 0x262460749559b86) (w 0xefc43749898582 0xf0c28543bf878a 0x40c34086fb026e 0xefe1df84a30dea))) (q (q (w 0x86402d817d042d 0x1aa41918139050e 0x31e21e2c6c30d02 0x155c15a8c690aae) (w 0x2fa2437c64902ee 0x27ce24683f71f96 0x2b4a4fac2370ee5 0x26dc0bd47098e12)) (q (w 0x162474585cc936f 0x2ab60768e1694e3 0x26ea570c8f908cd 0x17045574ae793de) (w 0x234c63e4b3987fa 0x19ec49084a096af 0xd54810839696e7 0x4a25cbc3d507a6)))) (q (q (q (w 0x13fa094c13510a6 0x4e23a0cd6d0e82 0x18409c4be980c6 0x30ae1be88e097ef) (w 0xfbc0398b871885 0x2c4a1f7c9cd11c2 0x85c3b94b138036 0x3b5413d8dd298bb)) (q (w 0x9ec15b4c699522 0x31f61fe8efa98f3 0x33b644a88511739 0x35460748e9d19cd) (w 0x320a6afc07307a9 0x155434d40db81b6 0x142a34dc6370c6a 0x4b2641c3db097a))) (q (q (w 0x3a409b41ed83da 0xc00380de9ae7 0x10f405789729ba7 0x25ce2158a46815f) (w 0x2a4265dc5931975 0x79c1b44dfb8c1e 0x16246b34dff9592 0x26e092809a9c2f)) (q (w 0x393a04bc097025d 0xecc2ba412589e2 0xdac1b28a189c9f 0x3a6e62987fe9d13) (w 0x1502752c95907ad 0xfdc6ff4eb18322 0x3bae570813a9da3 0x3c4e2c28ec31edd)))))) (q (q (q (q (q (w 0x944791c0e914a9 0x3cf61288a549e67 0x3ee07b80eb01f5 0x5ea7a8c4170949) (w 0x194a7b7c9a31976 0x3e06308863504ee 0x33f2624cc4908cd 0x1bbc2524f839fca)) (q (w 0x3f0e4d1817a9f47 0x3f162a58cab1521 0x5aa7e4c3ab0725 0x2c0431a4fcb8106) (w 0x34866908a409fcb 0x261419b8ac91529 0x155c6174a959556 0x16442aa8aea985f))) (q (q (w 0x39f42e683690b9e 0x170c317865095d7 0x155472f462f95d6 0x3dbc32a4e5f9556) (w 0x3ff646a8a769edf 0x236e0758fa311b5 0x18da72fce5f1201 0x179455a5017985e)) (q (w 0x14a40d48e590bd6 0x38bc2a585390a7e 0x23e647c8462956b 0xf5280fc29b062d) (w 0x40862e68b2b012a 0x7760ee81d70585 0x127a80dceb52035 0x13b462550238972)))) (q (q (q (w 0x1b966f386e4a057 0x379e27881650a31 0x40b6278815f0a31 0x36665488d990c61) (w 0xe4a462c8c518e9 0x29843274c75800e 0x239428880e4a067 0x11344cc40e589b6)) (q (w 0x15542e7503d88de 0x2eb62c98baca07f 0x249453f8bb30a51 0x18443184bb38aae) (w 0x2252820c5c102f6 0x3a4a821c0f71f46 0x361c2854e939bf6 0x1f144ab86c10e02))) (q (q (w 0x1d7c40790370462 0x17947498d6707b2 0x5ec2c98dff170a 0x18445d98dfb0ff6) (w 0x1f1676a829d1522 0x1f144c28dff02f5 0x2a446fd8bb30c22 0x164c6178bb48f8b)) (q (w 0x2ed62e486370c62 0x26d65da85571369 0x3e5a552caa51769 0x353c29389950462) (w 0x2a9465d85cd03be 0x4440e549b5936a 0x2bac4eb830f1c22 0x170c67c844b061a))))) (q (q (q (q (w 0x1f0447285910b0a 0x15545d38d6b1cbe 0x9dc1378179176a 0x4464da86110c6a) (w 0x3d5c7ac896f1f29 0x2e5c02d81390cf2 0x3e5a0e5c771028e 0x30c0e5826f862a)) (q (w 0x1f042258aeb13ae 0x9dc14e86531cbe 0x170c3088635055a 0x16142aa8591066e) (w 0x4465da89b50222 0x27a0e5c9010ca5 0x72c317822f0222 0x26d4308863504ee))) (q (q (w 0xb0a04fcbb50aaa 0x109422d411191aa 0x27a13ec27d0012 0x355c7c9409f8f8a) (w 0x1bec7b287730a4e 0x53c28587e700c2 0x20043ae82ef01f6 0x5ec40187ff0f2a)) (q (w 0xb5444c863b0f5a 0x29c2d28a4e81f7 0x2a74005805d00a2 0x4a465e811d0236) (w 0x1ecc3b189390fde 0x2684411882f0f36 0x40c33a87010a16 0x1ae435d86c10cf2)))) (q (q (q (w 0xb5444c80fb063e 0xf644c28b0b0c1e 0xfec1fb83ed07e6 0x4102053c7c5013e) (w 0x2ef405340fb8b26 0x2612053c09f01f6 0x27c053829d1dc2 0x1fbc39f879a814f)) (q (w 0x164c6aa40fb9002 0x270208dc17b07e6 0x18be1f989850f82 0x29e04f80a70235) (w 0x29c4c2860f0361 0x4a43f640a7813e 0x184413b86348237 0x46e796811a8253))) (q (q (w 0x184408d8a611ad5 0xf6428587050d02 0x30c4ec8e008237 0x24e408d87809273) (w 0x194c31a844b055a 0x2614094862f0396 0xfcc05386110ee2 0x27c1fd83f71132)) (q (w 0x46e73a9032814f 0x29e04f80a70972 0x4a62ab8d5d0c71 0x18be326864b1fca) (w 0x244231cc5a51061 0x5e43268129056e 0x4a6189864b0c5e 0x4a4293899504dd)))))))))) (q (q (q (q (q (q (q (w 0x3552094c62f03c2 0x4a41f98e7514c2 0x18be2c28d548253 0x200208dc1290235) (w 0x29a094c1591ac6 0x27e3e2809f0236 0x46e2b783a9155d 0x14e204fc09f0ef5)) (q (w 0x1fea0acca8b06c6 0x1b640dd464b9dd2 0xe41cd837b86f6 0xb0481284a503a6) (w 0x1c9c33686f3058a 0xe607b85dd0e52 0x74e40985230ead 0x14221cdc3fb0b99))) (q (q (w 0x214409a464d897e 0x1f1613b8dc08db3 0x1b3249cc5310c61 0x31e431b46cd8566) (w 0xdf465f496f8c62 0x268644283d307aa 0x2394274854d1a8d 0x1c3e0d2870e936b)) (q (w 0x172410c854310c1 0x21345d948618b9a 0x5dc2c286551bc6 0x14a4293854f115e) (w 0x298662683d49383 0x1dc1ea453d8a7a 0x37ac3108cfc9517 0x1bd435480cf1216)))) (q (q (q (w 0x105c378872511ee 0x2bae1d583d0954b 0x12dc514842f142d 0x115c4424b9797b6) (w 0x41c05d80850bd6 0xf5c5cb84a90012 0xb442f5410787a2 0x138419b8b6908ae)) (q (w 0x41c03f801d1452 0xec41eb8b970952 0xfcc76e401d87a2 0xc0218ce517b6) (w 0x761eb83d1003a 0x41e23d847d0da1 0x1f92168c9df1375 0x8a459f44a99622))) (q (q (w 0x2cfe190831f044a 0xf4c1ea83651831 0x2e9e16a8e42972f 0x2ed62578d690965) (w 0x6a40498015004d 0x18dc1ba853f07aa 0x124c2a883430a3a 0x2114263879e802b)) (q (w 0x119440e87b0804f 0xa943f3409398aa 0x3dc3fa43758fee 0x3c2c40044939052) (w 0x5d42c9893c977b 0x30be46a8f68927b 0x31e623288f31bd5 0x2e7267ccc2d013d))))) (q (q (q (q (w 0x7326aecdeb11de 0x85c60381e30ada 0x119c21d841c9ad3 0xf1c232441d88ca) (w 0x2a562c38a948877 0x35ae32a81e10ae1 0x35a26c3c2d702e5 0xe6c1e983d50366)) (q (w 0xc4411c80791c0e 0x7142bc4d6987f6 0x2fe44cc4dc1871a 0x38461f989851202) (w 0x5ea721ce9d0641 0xe244c84e5f9622 0xebe1d483ae9323 0x22ba487c0b5121d))) (q (q (w 0x213a749ce7d035e 0x199c0834e9d8712 0x3ba610c84469dc3 0x25a04dc1210135) (w 0x27a431b40978132 0x2fda04cc6330c1e 0x2b842db412182a2 0x25fc25b4151819e)) (q (w 0x2134740497f896a 0x2fde39285d893d3 0x232e19088cb1d41 0x393a3fece9b0ff9) (w 0x144c4a24e4f8752 0x113421a451387aa 0x3a066bc87b2928b 0x14a274dc5a31065)))) (q (q (q (w 0x3d6667889cd071a 0x13ac0b283ff1ce5 0x146c2488a0287ff 0xffe56c83ff0a32) (w 0x38ba248c2b71c5d 0x125a156c2ad0c0e 0xda4229894313fa 0x128224bce2f1daa)) (q (w 0xc7de4a038de6 0xf5c1d483d495b3 0x30be6178a429ecb 0x3d0c28d8c6311c9) (w 0x3a827c9c3f711be 0xb047cad0250baa 0x19ec35689210e8a 0x3ef625f889501ee))) (q (q (w 0x11825f2c55717c9 0x3c2c3c04fe58822 0x19e435c8d089e17 0x2fee2718bfa9a13) (w 0x250e19b89431ad9 0x72a819c85d1dcd 0x1422820c3330c1e 0x107c663504588fe)) (q (w 0x155c2e750478666 0x114c7ef8880a093 0x2402229c5191e86 0x108c2f548818aa2) (w 0x357c494504b8c12 0x3a9e2088ea6a09b 0x1e543d6814b0eb9 0xcd45cc44f789ee)))))) (q (q (q (q (q (w 0x413e30185e69733 0x5204fc649013d 0x6fc699401587e2 0x27de19a89f6837f) (w 0x278a828c4e31895 0xedc7ec49e389e2 0xe1649583849fb3 0x29ca495c92b1fb9)) (q (w 0x4c46974ae995d2 0x3c0e0988f029a5f 0x3fb2780ca511e01 0xcc46f64fdd87ee) (w 0x35460a68d509bdb 0x413267cc64919f1 0xfec8104fed8006 0x41362c88654a043))) (q (q (w 0x24a13ec27f04f9 0xc6c10d409388ba 0xfe403b83d28437 0x11761fb8b3884ff) (w 0x2ad2287c50f1fbd 0x87c7214ab59332 0x29dc3be4b3980c2 0x3f7e1d485149c87)) (q (w 0x3042829c33908cd 0x266c3d4505588fe 0x26ec7f885149337 0x415e42688e09fe3) (w 0xe1400450599832 0x41764428cc4a0b7 0xd240018f2b19a1 0x417e67b8cf11a16)))) (q (q (q (w 0x313e4278c4f07a5 0x1e6a830c1670a31 0x30b4516506381da 0x3d0c5ae83fd0892) (w 0x16562ca85cca0cb 0x31c2833c4172051 0x39c70c42f585ea 0x1ef2638c4a5093e)) (q (w 0x3fc3c94e19a04e 0x127425c84d1096a 0x10c0238bdaa04f 0x41ae4878008a0d3) (w 0x17aa836c4490d35 0x34b428549ff93fe 0x2f863028be09a5b 0x5ea837cf0f0f01))) (q (q (w 0xc1c8185071994e 0x3dc18687f2a063 0x1dcc2d38e63077e 0x19dc3cf50738b5e) (w 0x40c48398ef10982 0x204c2d787730462 0x398e11085a71cc6 0x1bbe25086ef026d)) (q (w 0x225e16e8aa1112d 0x1722550c59b155d 0x161c08d85cd1dfa 0x9a43d64efd951e) (w 0x40c63d887ab0f7a 0x1ebc40680f70fd1 0x10b412f85eca0e7 0x41d6021811684bf))))) (q (q (q (q (w 0x1f42038c0711011 0xa94423437586ea 0x2bd283bc7e1100e 0x7ac54950799dfa) (w 0xa945ce507b9cb2 0x1ee41168754a0fb 0x206a3aad0310f5a 0x182c6bb5031897e)) (q (w 0xec83a812ca0ff 0x40c6818880ca0eb 0x420640c85ab1079 0xcdc30482c70ca5) (w 0x420e28a846f06c6 0x10ce25a8433096d 0x421610585330b9d 0x15e2646c2dd1919))) (q (q (w 0x38e266fc56f19be 0x26cc1fc827f1a3a 0x26ce1c58f8884ff 0x34762ae848b0a29) (w 0x94425288d30589 0x23cc2334e39882e 0x31ac28a48f38512 0x2e647e28cab002a)) (q (w 0x20fa635c54b07ee 0x1ed27c4c8490b3e 0x31ca843c7dd019e 0x18da639c451109a) (w 0x240c230508993ce 0x422e05a89d69207 0x25362c6894d1a9d 0x42362918a7f19bd)))) (q (q (q (w 0x272824c2332091 0x2e1a847c607150a 0x261c25950918706 0x10a4362838f08e2) (w 0x423c66f49879e42 0x329c68785eaa127 0x2dc2687c17b0c16 0x2dc616082bf006a)) (q (w 0x76206cc0d90ee1 0x377c61441d986ba 0xcda6efc341130a 0x134a826c7c1209a) (w 0x27cc80044d3874a 0x152c6398b9293e7 0x25561288954a003 0x17342a1857b12d5))) (q (q (w 0x35a40b5496b8b9e 0x2cec3c25095861a 0x1e0c3c385a511ca 0x133c2514b3b9e8a) (w 0x20943ce87b501d6 0x16b47ff8772899f 0x5248108143099e 0xddc02d88e51f26)) (q (w 0x27ec1ea8e7d0b0a 0x12e47a783f71482 0x2cec26d84ed09e2 0x2fd443c44cf9ec6) (w 0x210a59dc17506da 0x264e40287df1326 0x2fd627684e91b11 0x1f9a6a7cd4f0f11))))))) (q (q (q (q (q (w 0xa944304fff8616 0x3ac02c8792a043 0x4d26f9cdf30fda 0x164c4d84b7396e6) (w 0x426630181b0a12f 0x426e3cb82db0ff5 0x1f62121c2431dc9 0x8cc2234edf9dbe)) (q (w 0x427e23c864ca13b 0x310a850cb9913bd 0x8bc47083d5008e 0x11941e0886a808f) (w 0x19e437d867d11ee 0x142c0ec85088783 0x1ae437d8321063e 0xb6c33d86790cea))) (q (q (w 0x21ae0028d4c83b3 0x35aa6a6c5d31729 0xecc1b44d6b8b1a 0xcd454a50a39ace) (w 0xcdc4c2903e952b 0x17ac5e78634a07f 0x2f6c302842317d6 0x2f3e1c483f3130a)) (q (w 0x1fba852c35d0e29 0x1e6c3d988011aa2 0x244484c8b00a14f 0x148c7e04b019cb2) (w 0x35ec6688b489cb3 0x2b12668c523068a 0x2b1621089ad193e 0x3bf273dc4f31cf5)))) (q (q (q (w 0x3bcc31a4efd8d96 0x1e040ad87789de7 0x29543d9415b8ede 0x414461650998fb6) (w 0x2fac7448336a153 0x2b1e56382c2a157 0x92242cc8591805 0x2c02856ce7d1d26)) (q (w 0x2c5457a4b01a0f6 0x69c6fc4b158b0a 0x1de2857cd171ace 0x2a9481250b19762) (w 0xe346515025882e 0x42d662183492167 0xcda85bc5f119f9 0x22ba85ccca11af6))) (q (q (w 0xec425750bb8c5e 0x382c214840b19aa 0x26be4d78704a17b 0x108c5b484e110ed) (w 0x146285fc3331b5e 0x39cc63bce7118ee 0x39ce85887709ce3 0x30fa860c37f14b9)) (q (w 0xc4416950c38a96 0x214a861d0c3218b 0x1dca863cb9d10a2 0x430c7d750c98b5a) (w 0x5247388146a187 0x4336030876ca197 0x20924bdc01b12f5 0x1e34867c7b51da6))))) (q (q (q (w 0x434e2d690cea1a3 0x7ba86ac5ad105d 0x7be191831f0432 0x435e1c68c070ae9) (w 0x436605c80b51379 0x1a6c22683811071 0xedc2e8438188de 0xc140a350db8762)) (q (w 0x1c4e389878ea1bb 0x1dca125c1770495 0xc2c80450df8b46 0xce402d8150a1c3) (w 0x2a5e54b89dea1c7 0x1bac37186c30e65 0x128649184a08e67 0x16e62dc85bf16e9))) (q (q (w 0x248e672846d19b9 0x20125bac8c11739 0x14ea872c767045a 0x171c5304e259c4a) (w 0x29861a48be719e2 0x322a873c1b50589 0x33c467b8c170042 0x322e7b28336982f)) (w 0x11c7fd8d7b1831 0x35ee014834907a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,846849518089030855946956030024),(10,1121523315909451977),(12,13356040329),(14,4929197528786737898674918973161646),(19,9298212941231439978587),(20,1094496220117393614),(22,4612122900030191558685),(27,19109802627395240610011181250073182240),(28,19109802617489906538005272892369387551),(30,544755279439118145865691332752),(35,8523368657784785199302),(39,1139534415615697111),(42,72845455256526777952116878),(44,711654509138894875),(50,927828394320977935),(56,9150593972440189042721),(58,1040445877024596103),(65,936862535503962271),(68,1032515439619671655611281924127),(69,117659959279767),(73,846816880043695580120248672326),(75,66498631664601462463430801),(76,9335174025161289031864),(77,66800826086393288456257672),(78,9187577560622870315190),(79,1139547611097399374),(81,76473708761182573486997692),(83,626472924402976964624937893966),(84,33851841631294956146851856),(86,6368958884011645846577117779017768),(87,28110587807869520008265734),(88,916177787583101432530488442964),(89,8117414157133615882380),(106,118209782145162),(108,118209782145054),(109,972895730905047175),(112,9187568539678377894089),(114,626470808782878217314353397921),(124,1824007880823758854),(125,792349332072929274772731658272),(127,707150362641645626),(129,3383643),(131,1837521980254511180),(136,1292566082363932698),(137,19647221536757595215470614),(138,123709286916303),(141,8707921672962785812686),(144,10551830369978246414353),(146,1139534413400637597),(148,1008911880117420065),(163,105563720744993),(167,3579078221848289452046),(168,26297162157928485549760526),(172,8560329705974331482318),(173,123158188490785),(176,131957100331066),(177,123708011454494),(182,1013428676904624273),(185,222104838832168),(194,8486511180284925698087),(216,136905573990569),(217,128106460790951),(223,1085496717980688557),(225,131956428505167),(229,1139544860841803964),(233,133606770761934),(236,710606902395427608525661249562),(238,1414190210337841178),(246,71636972226331059042861204),(247,792352958149339777467081490464),(269,517249968773450285720801619279105248075823),(270,1058459725644292241),(272,128657894522976),(273,1080969473349263407),(279,972895730972352647),(289,1085494517749522601),(293,1080969475833340048),(301,1094498968359362743),(303,1094498968694907027),(306,1625868191467806792),(308,309514329630138468605683433504),(310,7707625170669437038695704552898632),(311,15705358495),(313,66497856869826268782346380),(318,544759813944144032382082695302),(319,623989789920897730672067838097),(327,7160294778276284340555670570369083),(336,1842038771873669164),(342,9187573055923462529205),(343,8265069192108703334433),(357,1139539913039519931),(358,851278747542053002),(360,8892344074404871397580),(361,1966254),(378,1139544311153041589),(406,1058459725174284427),(407,216059672625224),(413,3579060206902842753046),(425,8486475169637500305608),(436,1121528813870252208),(441,76171292834334579537576138),(442,9150449853955188408377),(444,1121528812863414441),(445,262466865186225998015146319882),(448,5050926654774266365506549070626955),(450,1053963273782313099),(456,9298086840439994327101),(458,599233709292125307270466224332),(461,1085497266461343889),(465,309514329630138465305336471574),(471,7564079388915934544008),(476,8855301932278463569979),(477,9298244509318241714317),(479,29319845736435318991872026),(480,710606902247952746125117874198),(482,8782716688776668839248514517295126),(495,126456722620463),(503,75264155635160452833616006),(511,1121520013012082833),(512,132505379938449),(514,11807033199941621514272),(515,1085494517279621265),(525,7505328435577908255056601729613842),(526,846853145309220564801958363154),(537,8929210537655118545042),(541,12617969311018599497743),(543,57491484122092335728539755907505143818),(546,1094503917571096746),(547,9335137998015349260457),(553,76473598085216232627986592),(558,72846451650959024357851345),(584,616567892931486949886678958248),(585,8855419042361449373723),(586,1117015867454570701),(587,9187564043225508806832),(589,11807033205447031390240),(592,1544785255830536218),(596,72846451592388036992663606),(613,1837521980522823709),(615,139103657795805),(617,32946770778245046251094044),(618,37480131907821365445066780),(624,121510733349021),(635,864778000343892001),(637,1433658),(638,12987016787981636984849),(643,9298276038911934242894),(647,9335142496116479287505),(649,72543555996159725750321294),(666,9298086833846011830353),(670,574474002033364376239985836209),(674,36573880323514957748928556),(684,1085494518957547689),(686,9150670557827942711496),(697,8670987641972487217325),(699,9335174031210683621558),(702,1022612225890252600466699935773),(711,1058458625931321514),(714,1085481873164337325),(715,9335151511563212128465),(716,9298244509318241714380),(728,14905473672996545216558),(730,37783396492999085485949016),(731,10551929453568162258958),(732,37783101264017565484982304),(733,36574175444400737622622240),(753,9187573052623585460403),(754,1121528813870096557),(762,8195009592078595304595239553302568),(766,36272091640008665385730100),(767,931043344219167655751412285492),(768,61479310120983581885907971940762877992),(779,9150688575525389566132),(780,9150688575523980214422),(791,9335137998013873062076),(796,128657893679200),(804,139104932995265),(805,9150512907648506642489),(806,12987070831177367224352),(812,213856219643910),(813,8486466158039661658246),(814,218254266155014),(815,213308745809960),(816,220457719136328),(817,222652312666118),(818,224851335921670),(819,224853617901608),(820,3449143),(821,3514655),(822,3547451),(823,37782916774058281973399612),(825,3481873),(826,3416349),(827,1139543208688459933),(828,3383583),(831,128105185640615),(832,3547423),(833,33853944816841031007174696),(834,216057524879400),(835,14610325767817192390702),(836,220455571390504),(837,3187043),(838,990912328437547147),(839,162181455118376),(843,3350827),(844,3383599),(845,9187564034978970435768),(846,34456378341592113233592338),(848,2892087),(850,10588683330128273858582),(852,3547447),(853,3383611),(854,3416379),(858,133605495578802),(859,130307833077937),(865,3547457),(866,118761685926023),(867,195168951697480),(868,3252579),(869,1085496717980950733),(870,1121529913448865973),(871,222656742391880),(872,224306009833544),(875,1080990369574109323),(876,1445673074652561430),(877,3383631),(878,3481935),(881,3383639),(882,1544798451580813362),(883,284755528881373903497283764246),(884,3514711),(886,9335137998015349399721),(887,27808651527870649867649038),(889,3514715),(891,8892199941622528737425),(892,1090000867430719627),(896,3514721),(897,3579064710499651502097),(899,1022601344229814078840305811543),(900,616567590146571189319584022696),(903,33853797224871843798065196),(904,1139543212715114672),(905,711654507393851420),(906,33853944816845430664527916),(908,4685796233235572398658551666794634),(909,1581114),(910,623996742093032377856596467912),(911,11585118278274758623261),(912,37783212025555599678210098),(913,3416435),(914,3449203),(918,128656686399546),(920,131956428595296),(921,849264650346164774728439889952),(923,3088737),(924,284755830743754298146871984154),(927,11806208973589243494429),(928,623994625882480176606483972252),(930,3416445),(931,8486515704233438339277),(935,3383667),(938,343044507118220237439298888728319677956126),(939,16108011726),(979,12952387614),(991,87418892345390),(992,139103053611165),(993,113262583988288),(994,136904768463029),(995,128657894260832),(996,16108011694),(997,16108044462),(998,1581135),(999,9150639005139001606187),(1003,9150593984536427307062),(1013,8265105217604838694970),(1022,846816881224440323224990384150),(1032,15705358542),(1033,16108044494),(1035,136355147006072),(1038,8043744286519219970071),(1039,9150666047630171045977),(1040,9298167937122211668057),(1052,1085484072322023622),(1056,1966159),(1062,14832836817),(1063,113813011112078),(1064,2629919),(1065,10551947470165694996502),(1066,6420237140058287759494),(1067,1058459725644046478),(1068,626472622208505636502988456124),(1069,1292568830941724704),(1070,3449209),(1071,3088705),(1072,596758433233301089616807788576),(1073,8264979067335235330075),(1074,1094503917638443206),(1075,29319698112917294823981078),(1076,36574286124865180886564896),(1077,8966153565948462940307),(1078,83022926962826),(1079,1121529364297031849),(1080,3088695),(1081,15705161775),(1082,8855148803293056737310),(1083,1058466873409683663),(1084,1117024664621293736),(1085,74962330121229603585056975),(1086,113809252556943),(1087,111610229284998),(1088,9335174025712856965339),(1089,977397681265098894),(1090,116562259992721),(1091,954876934080757899),(1092,131957100642400),(1093,86441553801713007995387935),(1094,708131022280062442320593084447),(1095,1121523314097250473),(1096,114363101405199),(1097,16108044518),(1098,10551947470165694996494),(1099,601676641603635984366515249166),(1100,1008911880251637793),(1101,1094477525801844870),(1102,1013423728900579470),(1103,11437526296992653131814),(1104,11806479192865622130736),(1105,9298276039463032791218),(1106,118211527385238),(1107,1040455773166362759),(1108,139104596893867),(1109,2629947),(1110,309514328670813196232205615135),(1111,1139543212648366288),(1112,1040449725315334286),(1113,1013430877135569050),(1114,1139547611231568050),(1115,1139543212648317130),(1116,19647258394216945615552526),(1117,1589839395187032124),(1118,1085491219751624864),(1119,118208171532426),(1120,2892097),(1121,1445708812874547232),(1122,1139543211977146528),(1123,139101174472872),(1124,1292586425543950368),(1125,309520072249192106574746091552),(1126,309521584070549411513952895005),(1127,120407060603014),(1128,1589821252104241226),(1129,2842939),(1130,2580767),(1131,1687745),(1132,8265136760946588352608),(1133,225331384312115152915699851293),(1134,1013431426891784399),(1135,1139534415280070816),(1136,1040449725382910154),(1137,986406530055225478),(1138,139103322218696),(1139,76472638732920062094139546),(1140,1094495120471548102),(1141,3383607),(1142,36574286084320138514333728),(1143,2629943),(1144,126458468614234),(1145,26297162157928486757777430),(1146,16926990787607296603275286),(1147,3449175),(1148,1292581477406097430),(1149,26599578080272879938953242),(1150,2547999),(1151,1292563332980850710),(1152,139103053766856),(1153,1589819052812550214),(1154,9150593972441799458873),(1155,213310893555784),(1156,131955221053470),(1157,12617969311018801094687),(1158,131955221332032),(1159,120960977133715),(1160,1139547611231617208),(1161,1589806406616612896),(1162,1425515),(1163,1917102),(1164,138554170261628),(1165,1094504467595583658),(1166,74959267578856266007511130),(1167,1139543211977187537),(1168,3416411),(1169,40379986168199147558125788063388024966),(1170,1139547611231748312),(1171,1085494517078286505),(1172,62871780463815627174445190),(1173,990912328639283339),(1174,131957100101662),(1175,1581102),(1176,1134992872366907451),(1177,8486340029205837258813),(1178,113262583087151),(1179,19647110820264355939139598),(1180,9187577554025263595719),(1181,132505111175335),(1182,9335169526511208628397),(1183,9150404801458388541468),(1184,8486430117694817927195),(1185,8892344074404670046384),(1186,1103514964244193426),(1187,76473708761179823231574216),(1188,128657893621807),(1189,1135030266030686301),(1190,9335174031210683383981),(1191,1135039063399211180),(1192,1080987070167130256),(1193,1040445877024571527),(1194,37783396492986988307603485),(1195,11806208971939372072977),(1196,70730204160228680669446282),(1197,9298244509318241452204),(1198,133605831188693),(1199,7084382987553988771984),(1200,37783211921949166198521888),(1201,986406530055766216),(1202,3039543),(1203,113808983597127),(1204,113808983597131),(1205,596749969571990183645884940344),(1206,98967926169768),(1207,9187523502581048852648),(1208,623968930305139101836910133274),(1209,8523382168583599734931),(1210,113810124955694),(1211,1085497267669303441),(1212,9150639008432972570679),(1213,114363102060679),(1214,13651153631026661179442),(1215,76170591763467142023053466),(1216,136343804387383),(1217,19647258443765338347929626),(1218,132505379938511),(1219,8966176086696251818199),(1220,309521584070553912365539541018),(1221,129207784136843),(1222,1058466322848465038),(1223,72846488503903778604712080),(1224,1058470171944542347),(1225,792356587177400500631468638240),(1226,1139543212648317098),(1227,1666466560019808306),(1228,1139544862318485724),(1229,7084369466306188484638),(1230,1139531116342493384),(1231,1117027414004408500),(1232,8523382166934332252302),(1233,139104060407989),(1234,9335169527061367455956),(1235,11585073225236054728730),(1236,851282596369686674),(1237,1103514963975757970),(1238,133605831123122),(1239,1589803657770450986),(1240,1085497268072218825),(1241,986402131270672523),(1242,9335137995815923720368),(1243,75264598474125007253766312),(1244,1013430327178813600),(1245,1085491220020134095),(1246,1058466323049865370),(1247,1040455769877454919),(1248,9335142504913243177129),(1249,15200680128819680215100),(1250,9298276039463032750258),(1251,8486470663288824971398),(1252,1013428127551529110),(1253,1094495120404332698),(1254,1040449725315760270),(1255,968390482010407111),(1256,1013431426891849943),(1257,68010194893598406512705680),(1258,7084252354570109820987),(1259,995413729243398294),(1260,995413729243439254),(1261,968388282987135177),(1262,139102785249468),(1263,123709622509772),(1264,8929206034605582499975),(1265,1139534414742806685),(1266,116562259968199),(1267,136904298930380),(1268,132505983983792),(1269,121510196510920),(1270,9298280542513307254996),(1271,123709890977992),(1272,1013430876934234263),(1273,616566985831266862540575596744),(1274,132504104607790),(1275,9335147007963584798933),(1276,9335151511563212128460),(1277,1085491219147604166),(1278,132506252378321),(1279,9003105598140916899991),(1280,614088989948012807706455433376),(1281,1932094823784398874),(1282,123709823721632),(1283,139104059367485),(1284,139104060383445),(1285,963886330949066886),(1286,29319845722916825407553568),(1287,1094495120471548054),(1288,1135044011537080521),(1289,70730683825120790760251596),(1290,1094498968963555482),(1291,91819019985034),(1292,1058466322915647686),(1293,1139544861244612796),(1294,118211594494102),(1295,29319808829440772280672285),(1296,1094502817254269082),(1297,124807925784691),(1298,27808651491856696322809878),(1299,309504657042854804172140847118),(1300,127007620407462),(1301,1121520016703504534),(1302,8634067138824709456076),(1303,16926990841650492131688462),(1304,11806479192865420607517),(1305,8855450584058294812829),(1306,9298244509318241820880),(1307,1544788004408262688),(1308,29319698144468883111936022),(1309,132505110650929),(1310,623993417178057513059625566343),(1311,29319698112917294823981070),(1312,8634058125577939419334),(1313,10551803340134145040406),(1314,86871888756769),(1315,1040449725517127830),(1316,114363102093451),(1317,240188176272918688670088126495),(1318,29319845736440270149648410),(1319,32039412254177976394006534),(1320,1139539913509396685),(1321,1139539913509298381),(1322,26296202859679909463449626),(1323,117651435413527),(1324,1085494518957400233),(1325,12987052816778052313120),(1326,8670987639222433071242),(1327,126457663193152),(1328,72846304045475188767637681),(1329,1139544312226996437),(1330,837765199746654355),(1331,56221766037669437796352171),(1332,1058459725509836934),(1333,1058466322915647623),(1334,123623216985036756824997898),(1335,1085491219147604103),(1336,1085496716772851885),(1337,8486466158589753508040),(1338,1121520017039089872),(1339,10551929453568162258970),(1340,11879669806),(1341,37481017459623294560436276),(1342,542278793642921171429886263318),(1343,1121523315976634537),(1344,9187577560622870356153),(1345,1121523315976364201),(1346,1121529913046130869),(1347,65894353303314524758671559),(1348,73450914556265487358607560),(1349,936862535235395729),(1350,1040455772629491847),(1351,129207784546474),(1352,1121530463808970968),(1353,1139547611231781084),(1354,9187564045424532250829),(1355,8670983144970735247570),(1356,1711502556964552764),(1357,1121529911972389045),(1358,12765561280205473407007),(1359,1058466873409683661),(1360,623994324019996184319509495980),(1361,36574286156395326617550880),(1362,859166961513258265664530341919),(1363,8929210537655454359691),(1364,11437373169657520209951),(1365,1121528814205788361),(1366,27808651491857247890653213),(1367,8707921672962785788108),(1368,1842040971433844776),(1369,1139544312227045589),(1370,626472924513770032253898473670),(1371,132503232192657),(1372,1085491219214500000),(1373,8670983144970466771151),(1374,132506990280809),(1375,1139544861915750605),(1376,98416425255046),(1377,1040450275608510671),(1378,8966135551550423122054),(1379,37783211921946417352228890),(1380,1121528814205984976),(1381,10551893412126692425745),(1382,9187573055923462799573),(1383,5050916748228279694518374927663136),(1384,119861331779735),(1385,9003105606939157643476),(1386,3911169165215450349574),(1387,1013430326641533073),(1388,1035945575932190859),(1389,8043645193034236928064),(1390,596758433233301074223644999712),(1391,1425487),(1392,1292580927314640918),(1393,76171514199766513923891408),(1394,9187573055923462873301),(1395,8892344073855182692552),(1396,8486466158589753491595),(1397,995409880751382726),(1398,1292568831210225696),(1399,9298240006267967611082),(1400,76171182131347190535807180),(1401,1666466567536140370),(1402,76473450479738995181469900),(1403,7707625169460437423097580949741640),(1404,13651113095330674655303),(1405,972895731106144394),(1406,1058466873409667279),(1407,7084400993155331350672),(1408,1139547611231650008),(1409,30830486416546749686562822),(1410,76473745650166570851860680),(1411,120960977616923),(1412,120410079993883),(1413,9335174027361318961352),(1414,10552235715936553009183),(1415,75264524642109967228846280),(1416,1139543212648267957),(1417,1089990971020664967),(1418,76473450479738995382894798),(1419,29319845722916825340444701),(1420,76473450484245341574242449),(1421,136354476007629),(1422,9335169527061367455961),(1423,8929206035155875692742),(1424,1085494518957547718),(1425,1085494518957662409),(1426,111838699131638170830815282),(1427,1121523315976626377),(1428,8966203116541158547657),(1429,132506990485703),(1430,132506990485680),(1431,76171477315286115515269330),(1432,1094504467595583690),(1433,1139544311555875029),(1434,1139544311555596466),(1435,116008611299462),(1436,19647258389713345988214801),(1437,76473598076213430681436333),(1438,1121520016233603229),(1439,117277610963797497126060049),(1440,37783211944482009621430304),(1441,1058466873409265803),(1442,134702188298408),(1443,14905428604010761609222),(1444,127008761258150),(1445,73450951463264434129682638),(1446,1040450275608019079),(1447,9335137998014275797193),(1448,29319845686869884500394006),(1449,1139543212648243401),(1450,1396214294534086678),(1451,11621863147636018077725),(1452,8929215044004330766538),(1453,8929282601297611768013),(1454,1085491220020101280),(1455,777500098112323837167787278395),(1456,1085491220020125856),(1457,8929264583050610270409),(1458,9298244509318174605513),(1459,9335137998014946812064),(1460,837756402579759239),(1461,116008611340426),(1462,32038231518424478720802822),(1463,32038452888361113923944458),(1464,6368939076971017257972522568499240),(1465,27808651527870649867649046),(1466,13023964301730452537376),(1467,37782916796570231252451357),(1468,8560329705972183711912),(1469,1139544862318362829),(1470,1121523315238314134),(1471,75264598474127207284015278),(1472,1085496718383489169),(1473,1085496717980852429),(1474,1121528812594897041),(1475,136903762043084),(1476,71032730754029767500349595),(1477,1121523315976560841),(1478,1040450275608289415),(1479,75264524642109967430238414),(1480,9298280542513307295960),(1481,76171514204273961841959128),(1482,9298280542513911234761),(1483,995414828620832910),(1484,1085496718383653069),(1485,1139539913106604205),(1486,11806479192865622130720),(1487,1094495670428213395),(1488,11806479192865622065184),(1489,9187564043226314375342),(1490,1139547610493149365),(1491,57123921881760154756759566),(1492,1121529912375042229),(1493,616566986089566322167060824244),(1494,1139543211641249949),(1495,1139539913106366621),(1496,79169199546399),(1497,9335174030110903435433),(1498,66499000698567076326113426),(1499,7084346957107501006992),(1500,1121520016703463627),(1501,9335137998015416770772),(1502,1008911873942495263),(1503,309514329630174497402702397472),(1504,14314966168713455632424),(1505,616567590700050082070049243310),(1506,1094498968963309715),(1507,9335174031210750632136),(1508,5050916748228279694518374927654944),(1509,9298244509318174679241),(1510,139104597278893),(1511,75264598474127206478651599),(1512,130306826453197),(1513,9335174031209609765079),(1514,1008925627905630408),(1515,123159866687693),(1516,1139544862318100653),(1517,986403230916870298),(1518,76473745663681218024734920),(1519,76473745663681217957617864),(1520,75264598429080764441837767),(1521,819742003734659211),(1522,76171514199739022441808041),(1523,1044962122311327951),(1524,10551893412126692392977),(1525,1058466323519676623),(1526,1139544861982793937),(1527,8929237562002467578061),(1528,1058462474557808840),(1529,921139219441970303187357958226),(1530,9335174025712856998109),(1531,1896079222515712050),(1532,1103511116020621519),(1533,9335142492817743012045),(1534,5050916750045727257143868984533199),(1535,7674777891399758135430),(1536,986399382491603098),(1537,76473708765686172778922184),(1538,8929206035155875651785),(1539,114363102224523),(1540,1058470171206344843),(1541,1040445877025063113),(1542,123158188392481),(1543,14020088512500852293692),(1544,36574286124867380446691360),(1545,1008927827197239452),(1546,1842034374364004401),(1547,69823804979453883109982376),(1548,121510599155912),(1549,1058460275534192779),(1550,1121529913046376658),(1551,1094495119531794579),(1552,9298244509318241714379),(1553,9187564043225576104141),(1554,1058460275534569670),(1555,76171514199766512648708300),(1556,1085485721589465289),(1557,8523382168583667310797),(1558,1139543212648243404),(1559,37781108803955435071840278),(1560,5132063720829772909830683879964879),(1561,14020088509750529499195),(1562,27808651491856696255627278),(1563,121510196502728),(1564,1040445326933483655),(1565,1040455772629557383),(1566,1044962121035858055),(1567,1044962121035997319),(1568,1089990971155439762),(1569,8523368657784717525126),(1570,1040449725315375251),(1571,9150666051479267909830),(1572,1670883296013762582),(1573,9335169527061703000269),(1574,100067437764751),(1575,1067469673812541582),(1576,1121530463137489065),(1577,12618090910408166268950),(1578,12618090910408166268998),(1579,309521584070535900715876286496),(1580,8966090515553747280019),(1581,27808651550416138681237526),(1582,792727004046802990),(1583,8966104026902922125513),(1584,8486484144393913065499),(1585,9335137988668561154249),(1586,1139547609419415733),(1587,134702590951592),(1588,76171514204273961841918163),(1589,9187564045425673248975),(1590,9335174031760506552529),(1591,1139547610023592096),(1592,856711332602670283501880361034),(1593,1085495068377948360),(1594,981897982156300435),(1595,9187491973536373014685),(1596,284752808613717738307371589654),(1597,9335137992516986142927),(1598,9335174030110903509197),(1599,74962367014719950362837190),(1600,116009685147786),(1601,12986944727088460570656),(1602,579421832554398342737652990090),(1603,14020088505352482938909),(1604,977397131509285006),(1605,954876933879414926),(1606,37782916774043986778521632),(1607,1842004685268148230),(1608,11806479223652350337056),(1609,1747432393037717551),(1610,596757225156459598778295984326),(1611,123709890822301),(1612,29319808829428677921341469),(1613,1139547609218121885),(1614,29319808829438023770046493),(1615,133605831155925),(1616,1094503917571219669),(1617,932356186829086859),(1618,981904030141407378),(1619,139102986346675),(1620,120960977551507),(1621,9187564045425740357849),(1622,1044962122311000233),(1623,74961702841851407526166688),(1624,29319845736440270149992480),(1625,27506309415048039130251290),(1626,1013430876330262673),(1627,73450914551754191149842636),(1628,1058469622188712090),(1629,1139543210836074669),(1630,10551947455322220896270),(1631,1040448076048335047),(1632,76473081472792229632860314),(1633,1008893188419747873),(1634,968388282986668167),(1635,1139531116342476954),(1636,8080651300866537078923),(1637,1085481323207401670),(1638,5050894460773731803735194545209366),(1639,313091682872998208164800610350533086134406),(1640,8966176092743297212554),(1641,9150670557827942441133),(1642,8265082710607321956496),(1643,1094495120403939478),(1644,8043483056850581823504),(1645,1094498968695120058),(1646,8966135548799832473746),(1647,1058470170803470504),(1648,1094498968963571890),(1649,73450582456316567458594962),(1650,8523413684433464967302),(1651,11806208973588706598929),(1652,1139544310817661106),(1653,67707557569739948162424879),(1654,309512515282083774287235506190),(1655,1040450824424702118),(1656,1040455773166624934),(1657,986402131404865678),(1658,1040449725651321031),(1659,69823804979453883109982342),(1660,9335174030111171772494),(1661,544759813427198308464242081834),(1662,111829918476942290041921591),(1663,72543814313632103021019278),(1664,11437499272096421175334),(1665,977399330801049742),(1666,1044962121573064870),(1667,128107534688406),(1668,1292638650198589472),(1669,127008760782983),(1670,1040450275608436886),(1671,626471110239488793536271581352),(1672,117659959222411),(1673,9335146996416699236506),(1674,9298244509316563935374),(1675,1121528813870399654),(1676,1302574),(1677,1040445877024710791),(1678,614091105974079552172769075408),(1679,1040450824827379878),(1680,5132029055486026288220689879654604),(1681,1049465171377447046),(1682,1035947225669755014),(1683,1121528814205796553),(1684,138544975421531),(1685,113262180835386),(1686,12987642854850899345440),(1687,708163969013839053447290413078),(1688,8855274911783164182555),(1689,1085496717980573866),(1690,26296202859679909463449614),(1691,7600923336362504347663),(1692,133055739748507),(1693,1094503917571063974),(1694,1094503917638443174),(1695,995415378779332754),(1696,9335169526511208620205),(1697,1139539913509134509),(1698,1139539913509036205),(1699,1085495068646342832),(1700,8265123232005697019962),(1701,1139543212648366256),(1702,9298280541962477576307),(1703,1139547610761625714),(1704,19647221500728248306376718),(1705,7969961829223346978962),(1706,1139540462124204220),(1707,1085496717980590253),(1708,1058466873409249419),(1709,1008923428546789520),(1710,309519768837001462063827255318),(1711,936862535235281035),(1712,1094498969366208720),(1713,123154966519841),(1714,9298244509318174744777),(1715,1121528814205984944),(1716,1085481322133446801),(1717,1139539913509404845),(1718,1085491220020134100),(1719,1139544862318485692),(1720,1139547610761887925),(1721,10551803340134145040398),(1722,1139544311555612853),(1723,1139544860908757149),(1724,9298140884736309698590),(1725,8966158072847431033040),(1726,1121523315976298665),(1727,65894353330339971014918343),(1728,8892398125847945208020),(1729,571983915489858026226276548746),(1730,8892371091604051705991),(1731,14905261979072161218600),(1732,1121524415823773900),(1733,972895730301067431),(1734,1058466322915647630),(1735,936862535503962257),(1736,1013423729169260689),(1737,34760011924705551143452694),(1738,136354474958935),(1739,136354475982937),(1740,75264635367604908268863694),(1741,8892344068353730928655),(1742,623997044324487282064853745838),(1743,1139539913106628796),(1744,1013430323420307610),(1745,8302025744398761451680),(1746,1013428127618662560),(1747,1139545409590984885),(1748,1581110),(1749,37783211921949165929889821),(1750,120406858768467),(1751,1058466322848104590),(1752,7600761199081552486428),(1753,981899631557959818),(1754,4219253764885110406635521900691482),(1755,9150666051479267508390),(1756,1013424279059497120),(1757,9150598488137800417440),(1758,1058466873409658961),(1759,8707921672960638042284),(1760,1058470171138973835),(1761,114852565094406981922807837),(1762,9298240006267967209642),(1763,76473561092630749182853276),(1764,8671005660219421343883),(1765,596757829619378413292138127536),(1766,9335169527061702738093),(1767,1013431426757615773),(1768,963879732268687506),(1769,117658348609675),(1770,9150404784419448447030),(1771,1040455768535589002),(1772,69521536640073127620591777),(1773,1099011914909573335),(1774,1094495120471548039),(1775,8892299034010014261387),(1776,114857140314784724117061689),(1777,9335169527061367193780),(1778,136903225057464),(1779,1139534415279661201),(1780,71032878391039350506381512),(1781,11437499272096421175318),(1782,1117025214175879373),(1783,3039519),(1784,15705358383),(1785,8043618172539943247899),(1786,86446239585456102966550542),(1787,100061396852759),(1788,75264524642109965081100456),(1789,9335174030110903435477),(1790,1139547611231748280),(1791,1121528813870252205),(1792,117659959279639),(1793,79167991570447),(1794,1916975),(1795,1085495067438088337),(1796,1094502817254269129),(1797,1094495120404390089),(1798,11437373169657520111647),(1799,11843201538727830872090),(1800,9335137998014544224463),(1801,710595718614070529746301829142),(1802,2398328957001978265617),(1803,9187564045425672847533),(1804,9297870661063897899023),(1805,1824026575072108616),(1806,1837537373954220104),(1807,10847144907794660253719),(1808,837769598262911122),(1809,37782510950181810334679046),(1810,8560329705972183736494),(1811,74055635715979087561023695),(1812,1085487920612253835),(1813,1751932692720738310),(1814,8892389113150192607367),(1815,1121530463808970936),(1816,9187573052624927580329),(1817,1139539912234213546),(1818,1085496716705767594),(1819,1085496717511073962),(1820,284753715308100463677694885914),(1821,1085466478122492076),(1822,1013428674152865937),(1823,8966135553199758000274),(1824,1418650926796947470),(1825,10552501410720838311962),(1826,1121529912375124149),(1827,1751930493697449994),(1828,9335137990317962666160),(1829,1013430876934668495),(1830,12765583798204147130397),(1831,129206643695786),(1832,224307486441571),(1833,1085496717645291693),(1834,1121528813467697312),(1835,1139543212648267893),(1836,1094503917570711699),(1837,15237528551830545948698),(1838,11843327642267988451354),(1839,9335137998014611030184),(1840,13023919262985399754778),(1841,70730425570698808674344991),(1842,1085495067438227601),(1843,17833574498879822037737478),(1844,1085491219147391136),(1845,12987052816778924777545),(1846,1121528813869989997),(1847,1121520016233693344),(1848,1121520016166224029),(1849,105563720646689),(1850,9335174032310597722319),(1851,1085497268072161446),(1852,76473450484245343788908701),(1853,1139544310683238557),(1854,1139543212648169648),(1855,1085491220019675281),(1856,9298167939323516395550),(1857,123709823778905),(1858,1085495068646301872),(1859,9335174027912148689113),(1860,1058466323519627465),(1861,129206173704365),(1862,9335147005214604058805),(1863,1085497268072161425),(1864,33853944816841031007215656),(1865,1139543212648169641),(1866,9298276025712023183453),(1867,13651113095329869389874),(1868,1085494517682217105),(1869,131956428505135),(1870,1058466322848489614),(1871,11806461178465904492561),(1872,14020088509750865256508),(1873,2398346971400487747601),(1874,8634058125027579117706),(1875,15237960912789815353375),(1876,537320986753730234229943689230),(1877,131956025942106),(1878,1008911880251736097),(1879,15436726319),(1880,1040455772025577647),(1881,1121528812259319953),(1882,136351656190009),(1883,136352327213111),(1884,86867257516055),(1885,1917007),(1886,1917134),(1887,1139541008456212510),(1888,12618469225971206258775),(1889,1139543212648112304),(1890,16107814959),(1891,9150404794861318774800),(1892,792356585258722879859044245536),(1893,1062978719373934731),(1894,9298140877039728304144),(1895,86742825904327641916506138),(1896,9187564043226247192749),(1897,37782289463144991374442527),(1898,1121528813870317752),(1899,215421213946507966182341214239),(1900,240186664156269352916145717279),(1901,37782510950181813489213480),(1902,133606770761902),(1903,8043618185727237677083),(1904,29319735037954830299922472),(1905,309514329703889412803088572422),(1906,1085494517749383337),(1907,113643491624268673533354039),(1908,9335137998015349202993),(1909,26297162157915291007500302),(1910,111829881506892948957519927),(1911,9298244509318241558704),(1912,9298212975316300472413),(1913,75264635376617605148655798),(1914,1945623766286172220),(1915,73450582442805770187129014),(1916,1139531116342124698),(1917,9335174030110903369933),(1918,8892389113699075989684),(1919,1139543762806513837),(1920,8929282601847367581901),(1921,708167596529302768272017711126),(1922,1085494517279613073),(1923,10551974491763392094230),(1924,1966183),(1925,123158187483167),(1926,86867928686625),(1927,86871888371745),(1928,1966127),(1929,9335137998014946705584),(1930,1687599),(1931,1094503917571096749),(1932,86871083065377),(1933,76473450479738993033724076),(1934,284753715345052498618726211606),(1935,9298140900131283918875),(1936,1094495670428688586),(1937,215419400557778545337688121373),(1938,708167595791243854139286085654),(1939,1040450275608486038),(1940,1058470170803527819),(1941,8523373161384681005198),(1942,86446239585456102966550550),(1943,8671010166568365195471),(1944,1040455771018895529),(1945,284752505349182113926925770781),(1946,1085484072322023566),(1947,1966286),(1948,1099011915513651410),(1949,11585046203638290464813),(1950,284752505349182113926925770778),(1951,1085491220087267537),(1952,8265123235304366096417),(1953,1139534415481405600),(1954,1884273),(1955,1499182),(1956,138554170458236),(1957,126458871267424),(1958,138553901826172),(1959,1884366),(1960,12765664862997775466522),(1961,1035941173656805391),(1962,1966314),(1963,128658297012282),(1964,73148535450834849361936523),(1965,128658297274458),(1966,8633724803119682150415),(1967,8486484127351483146333),(1968,71335294263840300300902575),(1969,1966310),(1970,113813212414094),(1971,11584825526706189361181),(1972,11585118260681968443421),(1973,8892371098751414689994),(1974,76171219020334487509377243),(1975,9335137998564367138984),(1976,131956831895610),(1977,131956832206944),(1978,1058466322847604819),(1979,9150593984536695742522),(1980,9150566911255912357917),(1981,981871590654828571),(1982,136354877866097),(1983,136355549855864),(1984,1139547609688113333),(1985,287236849089221411937397956634),(1986,1058466873409659027),(1987,76171182131347190535807123),(1988,138554573111420),(1989,1499200),(1990,1085496716705276043),(1991,71032730817082911062605962),(1992,9335169515515353694236),(1993,1139543211977072800),(1994,517286689366230118061172669833153459150879),(1995,15705358510),(1996,1917158),(1997,76473708761179823500034248),(1998,15705358519),(1999,126456319918127),(2000,626472622208528154501192302766),(2001,1292583126337929242),(2002,76473450479738993235148974),(2003,309521584070576447957808676896),(2004,1884207),(2005,1884334),(2006,126457663143994),(2007,1884343),(2008,9298023790046486437952),(2009,282266651374322594358569009170),(2010,2535600816706162261670368614023197),(2011,1058470167649075334),(2012,128658296782878),(2013,37222846517228019213326998165016182928),(2014,2535585955985303143781221217329166),(2015,7084401006901038776476),(2016,133605830647955),(2017,1139540462862172328),(2018,9187577559523358728417),(2019,1085481322938507406),(2020,995415378242396298),(2021,515045625707232644543013945488),(2022,8670956116774760267930),(2023,599234011486632664189098901639),(2024,76473561115163589048770715),(2025,596758434229817130051825942666),(2026,1139534415280079048),(2027,1094498968694874259),(2028,1090001416650145997),(2029,76473450457220447221768399),(2030,74962293205220159091564751),(2031,1013430876934611147),(2032,8302021239699354034383),(2033,8966158070098450620623),(2034,1540347076943732806),(2035,8302021240799134081227),(2036,100063678832697),(2037,66499000725604620498813086),(2038,7674777888649368551563),(2039,1040445326731919498),(2040,76473524262211140770791631),(2041,9335147004664445804751),(2042,1040449725517127703),(2043,72846304000435343800713398),(2044,1531950),(2045,70730683838633239379574991),(2046,11621840609843316252698),(2047,105565397712954),(2048,76171514204273961841959112),(2049,8966171583096624423118),(2050,309521584070553915114117136413),(2051,73450766923757856256327884),(2052,1135009371148263485),(2053,15705161921),(2054,616566985868164852638690050230),(2055,69823804979453883109859462),(2056,70730204160229230425260170),(2057,972895731106586825),(2058,73450877631245545411035336),(2059,9187564043775399035049),(2060,1058470171273437386),(2061,136352328237113),(2062,128656686448704),(2063,475425196925401661345327464598),(2064,596758433233301089616807780384),(2065,1558366973212639306),(2066,299616249518986732075724759071),(2067,542278794823679445675146977338),(2068,27808651527885493341773846),(2069,9335169527061703041229),(2070,1139534415279677597),(2071,123155906691105),(2072,9298140911124588765262),(2073,127243907094933251748798519),(2074,123158188507169),(2075,8265069192107898028065),(2076,8634085138376321482785),(2077,132503030833198),(2078,626470506329994825829929623750),(2079,9187564032779678744752),(2080,1139547609620979900),(2081,27506087995559712257204238),(2082,12987052816778924843040),(2083,1139531116678127770),(2084,1121528812326477993),(2085,1139544311086096562),(2086,9335137985368885264541),(2087,1139547611231699154),(2088,9335169527061702992077),(2089,1540340479806816278),(2090,36574286124867380379582496),(2091,8523391176882903441610),(2092,8523391176882903441608),(2093,8634067138824708964486),(2094,968390482009923719),(2095,69823804979456633566838958),(2096,1013430876934512797),(2097,8264843959346414444571),(2098,626470505961059946005140193440),(2099,284754017687187866718277197846),(2100,986403230782185611),(2101,990912324679319686),(2102,9187564033329702994104),(2103,123155906789409),(2104,1139531664017686696),(2105,8043708259925788049435),(2106,36558191914900458220800452084559372427),(2107,9150666030035837517881),(2108,76473450479738995181469876),(2109,1139547611231649965),(2110,96718677800160054364004384),(2111,1139544311152943261),(2112,136354878570616),(2113,42041764549371168404957674997466751155),(2114,72846304049974937956704399),(2115,8486322015906839584791),(2116,1121523865665241272),(2117,8154429269961918865555),(2118,75264598447103409489789108),(2119,1121529913650462901),(2120,9187537015030876397771),(2121,9187573052624592257192),(2122,72845418448615270058803356),(2123,9335137995814782705837),(2124,4543710409148386094868209466605594),(2125,7600923335263932358715),(2126,9335137998015349252265),(2127,12987485177736650776608),(2128,8892389116998886039767),(2129,1121528813870227632),(2130,277331515939620290400600293420),(2131,4543735176413940246811616043212814),(2132,76473708765689471984951513),(2133,1058466323519627468),(2134,626470506329940769437509845136),(2135,75264524664630714949877934),(2136,105562780213279),(2137,1058459725174530187),(2138,71032915271017248731816070),(2139,916113412467674390415538610231),(2140,1094503917571219660),(2141,9335137998015416565948),(2142,73450508669340274164088976),(2143,4929207431702367910972120286478471),(2144,71032730763038616022532234),(2145,136903090692231),(2146,1966263),(2147,309512515282083774287235506198),(2148,1425511),(2149,9187491972435854737441),(2150,9297807599668830658575),(2151,4665493998454194643506903682244640),(2152,5111736738430579021288643240517664),(2153,569518310358178036727345963040),(2154,126458870366255),(2155,1062978718636040331),(2156,1058466322848080019),(2157,1085495068377850032),(2158,100615918420001),(2159,1425521),(2160,1135007721880821821),(2161,60149335686491133622616095),(2162,8633940996796946661425),(2163,1414224295198343194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536394,get4 s2536394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ec4c2884d1fc5 0x27fc31a4fe38052 0x27fe210860508e2 0x29c42e68f610391) (w 0xfb471a837f0b0e 0x155e2ab90169c6b 0x9ca1a9d01306a5 0x322a139c2611352)) (q (w 0x2b0c21089a98692 0x24e649c846e9917 0x404e23785311ded 0x17ac29880b708ed) (w 0x14c412f50178bce 0x405c316846f2026 0x405e379849ea027 0x210a874c2551c7d))) (q (q (w 0x17c71550eb8b3a 0x3a5202fc139026a 0x3692876c4b91622 0x3e3a877cb611e7e) (w 0x2eb40bd4f8f9322 0xbbc2c98654a1e3 0x42b465d8dcca1e7 0x3da446a8d72a15b)) (q (w 0x160c34b8716a1eb 0xbc02885630376 0x158e08e864503aa 0x754017805106f5) (w 0x248408e82c30946 0x2662017c6750d5a 0x2e5c28e40519c92 0xdee761862e823b)))) (q (q (q (w 0x39f22c1c2a51db1 0x2041eb437b86f6 0x332a1a5c3890696 0x259c28646978686) (w 0x19e447b86fb08ca 0x18c67647178cfa 0x6bc0d3853e92cf 0x277c1f58c24835f)) (q (w 0x43de223817a87d7 0xe24a3c331128d 0x179418050f9882e 0x43ee07687948603) (w 0x43f608a89fd1e6d 0x16943bd8f6b0f05 0x2e641d687850b4e 0x82c3b94f6b8b92))) (q (q (w 0x14a43c28cf10b52 0x82e1a489a9184a 0x8dc3bc82dd09f5 0x82c3bd85af0ee6) (w 0x18fc2bd85cd0aba 0x150c31187350e8a 0x122c23c861f1ed6 0x82e24390fd13be)) (q (w 0x1dec3c183491849 0x16742d0859f0f0a 0x277c87e820b0f0e 0x27d43bc420b890e) (w 0x1e14188891493eb 0x1de480d8adc9ed7 0x372c5b082370292 0x16a42ce87730f0e))))) (q (q (q (q (w 0xdf41d583ad1ed6 0x11e43c28f9911c2 0x454246878b13be 0x3f7287ec4870ef6) (w 0x23843c18f091bda 0x1dec08a90fd06fe 0x43f624389df091a 0x437a5d8cbb10ee1)) (q (w 0x161c68e50ff860e 0x3d143c389fd1bda 0x347624389df091a 0x161c48d820515bd) (w 0xc2c194849a9bdb 0x27d224dc1490432 0x1ddc5d089f58b5e 0x188c39e86c30936))) (q (q (w 0x1e24601878d0be2 0x11e45b081491bda 0x43f4246878b0916 0x173410c8b990a86) (w 0x121c4fe89df0b0e 0x82c607449b9a3a 0x17c431187350e8a 0x27bc3c68fe30f12)) (q (w 0x150c24d84b911ca 0x277c24584791732 0x82e68e848d0f16 0xba4171871b0ef1) (w 0x43f4105884085d3 0x17bc2148b5e8417 0xc4480d448b8f12 0x43f41058eba8937)))) (q (q (q (w 0x1e0c2d68ff88417 0x300e2d5877a8e6b 0x406c3b890b11739 0xc1c18a8d690ef2) (w 0x16b42d587730ef6 0x30ca68ec7770d86 0xc1c4dd87790972 0x16b42d587730ef6)) (q (w 0x1e341058d1d0e9a 0x30ce39a87770f06 0x14546b6842106a5 0x50406e43539376) (w 0x377487785eb016e 0x82c26c8429141e 0x321c2be87429a3b 0x325c2bd876f05c6))) (q (q (w 0x12e439a87770aba 0x347401483f70efe 0x17c43c483530bde 0x82c3c5878d1866) (w 0x31646ef80088e6b 0x8bc39a833318b3 0xd4c68e802907ee 0x30cc2f785f10f12)) (q (w 0x1cd63c5878d0416 0x1cd2619c3331bbd 0x26ec60147359f5e 0x2fa40b187789807) (w 0x52436186811462 0xccc62c8b9482c7 0x28c407586d8972b 0xc9c0a087790ee2)))))) (q (q (q (q (q (w 0x18d414e80c30292 0x26ec22584571456 0x3f2a193c20b117a 0x2548648237846e) (w 0xcdc3a08bb907a6 0x325c3bf876f064e 0xfdc1178b9513e6 0x1cd47a789bb117a)) (q (w 0xc9e3c6820b0f06 0x1b661fb8349008d 0x325239ac8e91fc5 0x1cd458f89ef0a9a) (w 0x1cd628a846f0896 0x1d0610c88cd13e9 0x5243a048cd8b9e 0xc44183901a8e83))) (q (q (w 0x1d243b9885d0c4a 0x17342bd863f0b5e 0x17c446685430e82 0x35ec3c48b930f16) (w 0x325c4f7876f0efe 0x12e40a48735068a 0x1dec3c685150a3a 0x1cd610583270db2)) (q (w 0xc1c3bc849b1b55 0x1e2426381490be2 0x1dec56f878d0f16 0x1d0610583270db2) (w 0xc343bb849b12cd 0x1de43b885af0ee6 0x1d043b7906102be 0x1b643bd81490a22)))) (q (q (q (w 0x10243a8820b064e 0x290a24dc78d0e6a 0x1a047c580d902ae 0x370c4aa874d0eea) (w 0x16bc3b984fb0186 0x13ac225876f08e2 0x1dec3c5849b16c2 0x27f410583270db2)) (q (w 0x1e2439a84090ea2 0xba477a40d98f1a 0x1dda0b1c4c702c6 0x1dc44b38e151ff2) (w 0x1dbc830815f0ef2 0xc9c36c877b02c6 0x1e3439a84090ea2 0x30c10585190292))) (q (q (w 0x31a414e85ef1456 0x36476a8a911726 0x41aa06cc20b064e 0x11c436281639256) (w 0x3643bf89ef083e 0xff420189fd0416 0x97c6a940d98e6a 0x336c12d895d13e2)) (q (w 0x10842388ebd0a46 0x1b6439a89fd01b2 0x3f8a06cc20b064e 0xa54130425b89b6) (w 0x329c2389083016e 0x35b41fe8ce90842 0x316212dc25b0a2a 0x13a42888029045e))))) (q (q (q (q (w 0x96c1a988e509b6 0x96e10580d9118a 0x36410584cf1ad9 0xba42748c0285d3) (w 0xba610580d90f06 0x2c444cc81410c31 0x5ea0a0c5a70f0a 0x2c445d78327a13a)) (q (w 0x16bc2d387730f0a 0x35b46fd814102d6 0x231424e8b6311ca 0x1b643bd825b01b2) (w 0x506046820b05d2 0x107c823892b15f5 0x136c28a8d6d07fa 0x21621a9c0d90416))) (q (q (w 0x169c3c28585064a 0x37ec36c877b118a 0xd4c5b188e51ada 0x82c06c825b05d2) (w 0x10243a8877f0282 0x3645b188e50a2a 0x96c1a982e90416 0x50648d878881b3)) (q (w 0x1e0c3b990b50ef5 0x167c2d185a10f0a 0xc5486f425b8b3a 0xd4e06c82e98f0e) (w 0x147c3bf82510071 0x229c1a584110eea 0x1dcc3bd86c5171a 0x168412d87850f06)))) (q (q (q (w 0x126e2ce859f0b46 0x1dc406c87870416 0xd4e3bb878906a6 0x1e0c3b98523114d) (w 0x167c2d1825b0f0a 0x3643c383530b3a 0x37845ce420b8416 0xc3486f425b85ba)) (q (w 0x82c06c878706a7 0x148c3658cb681b3 0x17242b4853a8417 0x14c42e1857089d3) (w 0xc3c05081c909d2 0xc4c74c8019032e 0x1d403b83d300aa 0x1e141fd8a8b1f1a))) (q (q (w 0x16a43c387830ef6 0x1dcc2d185ad0b5e 0x25bc6ca4019862a 0x34ec3c4405588f2) (w 0x241a274c3390143 0xcda275c4bb097a 0x56a27dcb8713fe 0x358c78683190032)) (q (w 0xafa00cc7810292 0x7ce1288d0103e6 0x1e0c3bd83fb1e5d 0x168c2d685af0f0e) (w 0x1dcc70283070ee6 0x33843c44511860e 0x1b6685c89868b87 0x1de41848511205d))))))) (q (q (q (q (q (q (w 0x2243c445118032 0x1d6403187d48113 0x1dac03188188e6b 0x1dac0a988348e83) (w 0x23ec3b848598f76 0x23a626d8d20919b 0x13e462804f16c1 0x136c7c990651189)) (q (w 0x24ae23c88bc9237 0x35ca4aac0d90ef9 0x184074814b0222 0x259e1fb83d28297) (w 0x1e222f6c5ed0f11 0x33c4aa49f3a02a 0x27d65a5878892ab 0x28c618185231b7d))) (q (q (w 0x1e22545c3650a7d 0x1bdc81748b5916a 0x91c1cd46f78292 0x2d2e0148a9295f7) (w 0x21e2545c5511515 0x171e29c83d50b8e 0x201a435c86b0f11 0x13b44744b8d8b3a)) (q (w 0x26de6ff89b691d3 0x1a04371843b0b6d 0x10ee06787050df6 0x206c4068ed30fd1) (w 0xc1c5de4b958b5e 0x2fa600c8778977b 0x22843d54c038a06 0xf262cc7ad0f7a)))) (q (q (q (w 0x9e413b812f076a 0x148c22e8a88807b 0x3dc16e82c0825f 0x2cbc3068f3884f3) (w 0x94414f8b70876b 0x148c847460d8346 0x10a62148788992b 0x1e2212ac2550f11)) (q (w 0x9643c4425784ae 0x181e303878884b3 0x1e22305c60b0f11 0x179c3c445e98bd2) (w 0x17ae2f587888bcf 0x186a291c5230f11 0x226c3c4461b8ba6 0x14a62e985289137))) (q (q (w 0x1e222f0c5e10f11 0x174c21a45df8bbe 0x180e3018788886b 0x1e22304c6090f11) (w 0x108c3c444218842 0x109e21387888847 0x1e2221bc5d3086d 0x10b43c4442f885e)) (q (w 0x18163028788885b 0x1be212ec25d0f11 0x272c3c446f98ba6 0x26ae2e989aa9397) (w 0x267a293c5d30a4d 0x174c4f6499f8ba6 0x285650a878893db 0x1e22549ca930f11))))) (q (q (q (q (w 0x2acc3c44a9b9536 0x27de4fb87889567 0x2692597cb2f0f11 0x174c58f49a58ba6) (w 0x2b365668788963f 0x1e22572cae50f11 0x2ca43c44b339666 0x219643287889653)) (q (w 0x1e224aec95d0f11 0x298c3c449ad935a 0x2e4e2e98b9294c7 0x1e225bfcb7f0f11) (w 0x174c5b14b319662 0xe562e9839496c7 0x1e225e9cbd30f11 0x174c5ac4b5f96be))) (q (q (w 0x28462e98a1096b3 0x1e225efcbdf0f11 0x2ea43c44ad395a6 0x307e60f87889753) (w 0x2d6a602c5d31809 0x174c58e4b5b8ba6 0x312e2e98c4a963b 0x1e2263fcc7f0f11)) (q (w 0x317c3c44c9f993e 0x3862e980e098bf 0x1e22650cca10f11 0x338c3c44b9f973e) (w 0x27604e878899c3 0x1e221b9c3730f11 0x174c5c84ce39a26 0x32de65b87889723)))) (q (q (q (w 0x34e230bc5d30c2d 0x2a043c44d138ba6 0x34766b087889503 0x1e22451c8a30f11) (w 0x2a243c449c5938a 0x34866ed87889513 0x1e2269cc5d31b99 0x2cd43c44cdb99b6)) (q (w 0x34ee2e98de2966b 0x1e226a9cdfd0f11 0x2f1c3c44cdd99ba 0x28865108788978f) (w 0x1e226b0ce0b0f11 0x38243c44cd799ae 0x244648887889ac7 0x1e226bdce8d0f11))) (q (q (w 0x2a143c44d759aea 0x36ae71f8788950b 0x1e222bbc5770f11 0x174c5f74bc39786) (w 0x1116222878897df 0x1e226e1ce310f11 0x3c5c3c44dcd9dba 0x21ee2e9887a9bb7)) (q (w 0x1e2230cc5d30c31 0x174c7134ddd9e72 0x37862e98efe9bbf 0x1e226f1c5d31e01) (w 0x2f143c44ded9fae 0x33a66748788978b 0x3f626fec5d31f41 0x174c8284e098ba6)))))) (q (q (q (q (q (w 0x2c4e2e98b129c17 0x3f3a4f0c5d313c1 0x174c2874e158ba6 0x2a9e2e98aa68a1f) (w 0x1e22713cfc10f11 0x3bdc3c440298052 0x38fe80187889c63 0x1e22746cf210f11)) (q (w 0x15f43c4428f851e 0x3aee80387888afb 0x141a2f1c5e30f11 0x174c43745078ba6) (w 0x31a62e98c6890df 0x1e2276ec5d32055 0x413c3c447098e12 0x249649287889deb))) (q (q (w 0x1e225eecbdd0f11 0x174c0724e459c8a 0x34f669e878881cb 0x1e22366c6cd0f11) (w 0x174c4e0401d803a 0xab615687889383 0x2fea77bcff10f11 0x174c6204bfb8ba6)) (q (w 0x114e2e984529883 0x3d6277fd04b0f11 0x174c4a24f018ba6 0x2f865f08788928b) (w 0x10ca60ecc1d0f11 0x41ec3c444338ba6 0x25364a687889e1b 0x1e224c3c9870f11)))) (q (q (q (w 0xbd43c44f17a11a 0x3c8683f878885eb 0x1e22797d08f0f11 0x97c3c44bcf979e) (w 0x343e687878884bf 0x1e2244bc8970f11 0x3f8c3c44f39a126 0x39ee73d87889e8b)) (q (w 0x4002668ccd10f11 0x43a43c44f598ba6 0x396672c87889f1b 0x42b27d0d0b90f11) (w 0x248c3c44fc18ba6 0x322e64587889247 0x1e22580cb010f11 0x2b143c449ff93fe))) (q (q (w 0x283e5078788958b 0x1e227e5d0bd0f11 0x3fcc3c44ef39de6 0x3f5e85f87889f9f) (w 0x1e222e9c5d32151 0x1ad43c44fd9a026 0x82e10587888d6b 0x1e2227dc4fb0f11)) (q (w 0x28c43c446d98db2 0x2d2e5a587889463 0x1e224dbc9b70f11 0x4bc3c441d383a6) (w 0xed61da8788825f 0x1d723c4cc950f11 0xee43fa4c959d8e 0x3de67bc88349d8f))))) (q (q (q (q (w 0x20427f1c2a52009 0x1c7a7f8c8130a96 0x23ac6f5471f96ae 0x369a5abc72d0d72) (w 0x369e32a86530b22 0x3fce411847f1055 0x20aa060c0c10259 0x31543bf5001913e)) (q (w 0x3aac41350038dd2 0x2cc08b812a9d57 0x20d472687a28167 0x1f7c2ce87e0822f) (w 0x23fe47f813a8257 0x1252695cd2b0fe9 0x138c5ac449589da 0x2d62726c3350706))) (q (q (w 0x1902802c4af0892 0x134e2f88c0f09a6 0x401e32081db0ccd 0x38f2809c0bb0bd5) (w 0x368c8304e3d82ca 0xfc46d24da382ce 0x59c6d18c9709de 0x11c210811487e3)) (q (w 0x2e7c82d404788de 0x8642bd8c8c89df 0x1aec3a286409b47 0x59c63b8b3ca02b) (w 0x155c2aa896e967b 0x40ae1868b7898ef 0x329c32982c704c1 0x353c0f28e48a097)))) (q (q (q (w 0x41462c9904f9e1a 0x35866b18d610b91 0x1fdc3f7837520a9 0x192c1f08c949ac7) (w 0x416e23f90551546 0x416c400890510c1 0x286484085c90a86 0x416e59589b10a4a)) (q (w 0x4152832c5af1031 0x203a835c1291d6e 0x4194835907b8b5e 0x35843be905b130a) (w 0x4a43b986510bde 0x8fc11e823103ca 0x164c5318281165a 0x240426d84e70972))) (q (q (w 0x419648a8804a0b7 0x41ae3e39055054a 0x17bc83589151085 0x79409489950ca2) (w 0x8fc11e823112da 0x12e42c9817502f2 0x1df459684db09ce 0x358482d89010b26)) (q (w 0x24f26b0c5931202 0x358432a905b83ca 0x11fc551506b8b26 0x3a343be8221102e) (w 0x27f466a85430252 0x172c1ec89850802 0x41ac0a08b2d1976 0xbdc0f281e10bde)))))))) (q (q (q (q (q (q (q (w 0x358432a8bad179a 0x164c827859314c6 0x349e2c98d2699ab 0x21343b985af013d) (w 0x155459685c90462 0x27a6b0c5931202 0x20442e583bd0c5a 0x7842938995209f)) (q (w 0x164c32a85e503ca 0x35866b08bcd19aa 0x33546b0905b1a71 0xa940f9831ca0d7) (w 0x1aa436187730f9e 0x1f3e128866d057e 0x52448d83151d59 0x269c7fe877c9d5b))) (q (q (w 0x2ed451680e7188a 0x3ab418a8771198e 0x2f344d2844d20ff 0xb547058de11202) (w 0x164c59682fd05de 0x358469c906b03ca 0x17bc312508399aa 0x39241528bcd211b)) (q (w 0x1f3c48a873d1086 0x150c17782d52106 0x34e40f285930b96 0x1dca3e7ccd51ac2) (w 0x16a45e6844d20fe 0x1f3c4028e49066e 0xbbc16a8e0b1bc2 0x164c8358b2d05fa)))) (q (q (q (w 0x33546b08d3903ca 0x17bc7bb88ec8f9f 0x113475683f71586 0x24543968bcd163a) (w 0xdd43f98e49066e 0xa043e787f70fce 0xbbc16a8e0b1bc2 0x7942c98b2d05fa)) (q (w 0x358469c906b1976 0x406c68447cf99aa 0x1dc402d877d0b6e 0x3ab418a821708de) (w 0xbf416a8de10502 0x15c429985310ba6 0xcdc22685cb03c2 0x164c0288b2d1c16))) (q (q (w 0x34e40f287cf20d6 0x34ba299ccd51ac2 0xb543b880cf1a12 0x32ec70882fd05de) (w 0x1dcc6b08d390f9e 0x342666a8de10a66 0x23b435c8e5b0fed 0x246c6cb87c303de)) (q (w 0x342466380e7027a 0xbbc16a8de10efa 0x78465d8e1103d2 0x382c19b844d0bde) (w 0x1f3c2c98051165a 0x33546b08d3903ca 0x16bc15741e98a66 0x3adc0f481491236))))) (q (q (q (q (w 0x1134299877308de 0x174c2988051066e 0x172c3e785711c22 0x7848358b2d1976) (w 0x382c69c82fd03ca 0x164c66a8de11ac2 0x23146f08be883d3 0xbf469c41ef8292)) (q (w 0x17440f28d38855f 0x114424a833706de 0x267c5e68593109a 0x34ea0f7c17903de) (w 0x2b7a24ac17905de 0x26c41ef45338462 0x18240ae8337130a 0x26c486a45d18ca2))) (q (q (w 0x1d923e7c337130a 0xcdc4c289b10b5a 0x14cc81b87cf0ba2 0x7bc2c986510c12) (w 0x13d411e82310ee6 0x1c42299c5930caa 0x14ce29985d18b26 0x164c3e7c23d0e21)) (q (w 0x267c2998128933f 0x4a411f85d08253 0x14ce27683368253 0x2d9c84b8c631021) (w 0x4a44fe851d0a66 0x164c32a86510c12 0x4a60f7814903d2 0x2acc299c9fd0b99)))) (q (q (q (w 0xbdc0f2815b0b26 0x4a60f7812905fa 0x52402782f717d1 0x4a40a4804e82b7) (w 0x2cac0a283d4809f 0x157444c85c91a0e 0x3d14304823f130a 0x195432887110052)) (q (w 0x13c4cf85931a72 0x13e0f4812902b6 0x52472a891f18dd 0x13c3248be88253) (w 0x37e2094c04f0252 0x5160ba8d670462 0x56e5d68d270f81 0x353c2938b151021))) (q (q (w 0x27c1de82fd0b26 0x65c0018db283df 0x8c42948e771d16 0x7bc6b381450f82) (w 0xa0404f83bd02b6 0x164c6a781e902ea 0x20420adcbad05fa 0x37fc3e08c2d1556)) (q (w 0x2eb427a815b109a 0x2cac590415b8b26 0xabe0ad82ae83df 0x17460ad8d411f2d) (w 0x40ec4d8898510e5 0x39ec2e8904d0cee 0x17462c982fd055e 0x26142d690211005)))))) (q (q (q (q (q (w 0x20f233bc1411d5e 0x1dcc0a086770b5a 0x17441bd823112da 0x56c094817502f2) (w 0xabc32885ef1cf6 0xbf43e7859305fa 0xbdc4cf415b8b26 0x1fac50f87aa855f)) (q (w 0x1df43c987ed0fde 0x1746118891485ef 0x1fc46a18df11ff1 0x355c1868f568cef) (w 0x149c33b85ad0ee6 0x17345f6809e8cef 0x8c46698d57209e 0x164c2d585ad0ee6))) (q (q (w 0x3fc450489848f9f 0x17342b085a7013e 0x864300883d0b96 0xc8414f82a3054a) (w 0x1aac39286b90e7e 0x200c16d89a70d5e 0x18ec3e78c610f3a 0x56c0948593039e)) (q (w 0x94429381e9055e 0x241407d46778cee 0x1fae87d87fe8f9f 0x42ec32a84031825) (w 0x152c56485e50a52 0x1fba48fc593028a 0x193c25c89b50a16 0x217438086250bde)))) (q (q (q (w 0x1f9c18f86bd0d82 0x172c2a187f706ea 0x2c868318822933f 0x1aac38089a70a16) (w 0x3982596c6b90d82 0x1ffc3ca850b01da 0x2cb6596831f01f6 0x24fc15280ed1055)) (q (w 0x1c1433689a70fd6 0xa0459689050a16 0xf644cf84b9136a 0x34e416a81e51976) (w 0x7a40ad891f092a 0x164c09482af0cee 0x217c18f40ed8502 0x20643fd89b58c4a))) (q (q (w 0x32543124b2d8c96 0x21746fa8acb0e82 0x269c35986af0cd6 0x1dcc18a87711ef6) (w 0x25dc1fb8b2d0b5e 0xf644cf85cb0a86 0x34e416a81e51976 0x7a40ad891f092a)) (q (w 0x164c09482af0cee 0x3b45e685ef0502 0x1abc28f8bf692ef 0x3dec73189a715ea) (w 0x16bc3b983150ee2 0xf644cf8251077a 0x34e416a81e51976 0x164c09482af092a))))) (q (q (q (q (w 0x56c33b891f1896 0x2f342f7828103d2 0x208a565c97701da 0x1abc41587ff2066) (w 0x400257ac9a71f06 0x1d3c15f8e9703f6 0x3b2435c88eb0d56 0x3dec3f583150ee6)) (q (w 0x377c1cd877d15ea 0x17bc4bb8acb165a 0x9440768b1d179a 0x172c1ec8543133e) (w 0x125416a81e51976 0xa0433b891f1a72 0x56c09481e90b26 0xa944da40ed855e))) (q (q (w 0x27a42d5809e892b 0x182414746779e1a 0x24544c2850b062a 0x210c40b8f79051f) (w 0x205e1ec87a31056 0x40744028adb051d 0x7a440b84950ffe 0x150c157815b0252)) (q (w 0x5042e683d90b96 0x164c49e871103c2 0x1254400428f81da 0x172c2a1828f106a) (w 0xa3e15781290b26 0x1c462c98cbb1a9d 0x1ad44a68c7504c1 0x3bcc27c83bd0a4a)))) (q (q (q (w 0x1c4442683b1013e 0xa3c6b38f0d0c06 0x7a42c981790502 0x27e15c80ed02b6) (w 0x13e47298231122d 0x19540f4865108ae 0x56c2c9809f03ca 0x79455e8494813f)) (q (w 0x164c87986550fee 0x174455e428f8252 0xae63fb87f3092a 0x150c48a84951085) (w 0x13e41d8830d0b92 0xae4177865108ae 0x56c09481e90b26 0x416a15cc09f051e))) (q (q (w 0x18242258d6f1bba 0xa3c15c8e5309f2 0x27c076815b03d2 0x13e47299064851f) (w 0x1954186865108ae 0x164c14787e705de 0x27c157815b03d2 0x79433b87f0851f)) (q (w 0x353c15cc5e505de 0x3b42c9809f051e 0xa3e380850a813f 0x173418f83d91185) (w 0x1f9c3f782b906ea 0xae60f282ef0b26 0x21741608ee70fd5 0x1c1437f88170cda))))))) (q (q (q (q (q (q (w 0xabc25c82b90a16 0x17ac12683d90252 0x5042e585430896 0x24f47a2877d1152) (w 0x56c2e683b109f2 0x164c3278bd903ca 0x3b404f85ef03d2 0xc5448a45d18502)) (q (w 0x241459090991062 0x5047a2877d0ba2 0x112c2f5824d127a 0x22a42e683b109f2) (w 0x56c0f482b903ca 0x2f642c9864f0972 0xabc076809f0bde 0x24422e8c2810252))) (q (q (w 0x1ae442680fb053a 0x208c3cd857d0e22 0x164c32784b90572 0x142a07dcbd905de) (w 0x32ec2be83d90df6 0x3ec33b879d104a 0x79415c85d10bca 0x17bc3278bd90972)) (q (w 0x7a42c98281013e 0x3b4157815b0252 0x239207dc4cf013f 0x27f404f80fb212e) (w 0x3b404f85931566 0x19540f2853281f7 0x27c2c98ab301f6 0x26c4267409f81da)))) (q (q (q (w 0x194422b88e513fa 0x164c04f82d50caa 0xabc48a897881f7 0xec42e682311ca6) (w 0x3ec328845709f2 0x353c0ad865503d2 0x3b42c9809f05aa 0x245482a884283cb)) (q (w 0x12e47a2877d0f8e 0x8c43b981e51be2 0x13e472983b10b9a 0x353c2f7845701f6) (w 0x27c16a86550ca2 0x7a4094815b01da 0x387c141409f8b26 0x16943ee40ed850a))) (q (q (w 0xcdc2038df081f7 0xc1c3b984f509e6 0xbe4817824706f6 0x33ba094d03520de) (w 0xc1c169415b86ca 0xabe1848be883cb 0xae620b84a118a5 0x335a177c8f90271)) (q (w 0x33842e18e27016e 0x298c0f78336816f 0x7be29186cb0b0a 0x3bb2203c5a10fe9) (w 0x34b2250cd0112ca 0xa3c39344f587b2 0x3b546338a90851f 0x25ba299c2330462))))) (q (q (q (q (w 0x3a5441a457d9766 0x19de152831e8ba3 0x1c465878b8f1a99 0x1fae80489d51015) (w 0x411240bc74304b5 0x3402454c6771182 0x230419148f991d6 0xa9423f85ba923f)) (q (w 0x21b603d886c927b 0x20e2468c8d10a15 0xf5a443cc33110e 0x35243ec0b910fa) (w 0x20e416940d580fa 0x266487040d581aa 0x1e7c0a787c6929b 0x22e24bbc915104e))) (q (q (w 0x252c2858801129a 0x103c09389771332 0x19e437d830502de 0xf4406c83d90272) (w 0x53c3ca440f8186 0x103a0a7c7ff1002 0x113422580430076 0xccc19a841f089e)) (q (w 0x1dc4651887d01aa 0x49c27b440f80b6 0x3364285494d8292 0x49c0a78ceb043e) (w 0x27ec1e8816f07b2 0x103c33c82230df6 0xec3b9894d0272 0xc140618ca30086)))) (q (q (q (w 0x107c02d877110fa 0x2406a844b089e 0xf5c23580db0172 0x53e07b8fa281ab) (w 0x3ffa111ca691be1 0x103e03087ff2086 0x1d7243ec0d91131 0xe2c1bb8411081e)) (q (w 0xc1443e82231886 0x11ac06d80b90ee2 0x28a4645440f81aa 0x31c44bb487d9e02) (w 0xfdc48a882702de 0x19ec16a89210f96 0xf6409080611d46 0x104207875103e2))) (q (q (w 0x88c621838b071a 0xf5418283770822 0x1dc423580db01aa 0x214a090c0c30172) (w 0x18e4417414f829e 0x21fc0908f46881f 0x35423580db0172 0xa6443e8fae81ab)) (q (w 0x354039846b07aa 0x2e423580db0012 0x6c4c68f9c81ab 0x36e06a80b901be) (w 0x1fc486789990f19 0x1dcc2d68df10f92 0x34fc7c5830b0622 0x36c05c8431089a)))))) (q (q (q (q (q (w 0x28480840db81aa 0x37e2188437066a 0x14a45148423066d 0x15044c6897b1eca) (w 0x6c06f81218036 0x35405c80db0012 0x2b5c65240db9902 0x51c5d88e3d07f2)) (q (w 0x3e2c06d80b9206a 0x3b3a06dc0d5060a 0x20143f9879f05b6 0x374c06d40df922a) (w 0x24547ae40d581aa 0x55440340db8ee6 0x3542368dd08c73 0x208442540d58172))) (q (q (w 0x1fac80487e690fb 0x20a42cf88248fd7 0x142a490c14f10ff 0x23424a6c7631d9a) (w 0x25ec1eb83d906ee 0x22a468c01b0046 0x417406e408b81aa 0x22c21080d50172)) (q (w 0x267e25f88d092ef 0x261401080a10f91 0x374117842108da 0x22c23580b901aa) (w 0x1dc44908f70936b 0x26141bb89b5061a 0x6c11780a107ae 0x25dc06e902f0042)))) (q (q (q (w 0x2e420880c30842 0x22c236846b01aa 0x1ec46bc88d09243 0x267c3c048d18f66) (w 0x25444cc877f0f1a 0x104406e902f045e 0x112c05c894501aa 0x11ac2368921163e)) (q (w 0x267c3bf422f8116 0x21241a987f892a3 0x1e04061814f133e 0xfec20888d10efe) (w 0xf5c1bb822f198a 0x2e406a80dd0036 0x193a1a9c08b08da 0x167c3c18cf10ad2))) (q (q (w 0xd4c00d878707ae 0x35406e8cc507f6 0x2c7c22580b9128a 0x22c235846d1242) (w 0x1e1a1a9cc81045e 0x168c3d3449b8936 0x1c6c81a849b0f72 0x37466283fb206a)) (q (w 0xd4c06a80b9045e 0xcb4045892108d6 0x8be045846d045e 0x1c1434081391d7d) (w 0x139c6618e9b0a16 0x12e40cb8175129e 0x1dcc25a85751452 0x10c02290690a4e))))) (q (q (q (q (w 0x16c1c489912166 0x2450c83d9131a 0x286400d8839110a 0x10a420f898d0712) (w 0x35405c80c3045e 0xf5a117c08b08da 0xcb6045846d16d6 0x20e41968ca30f95)) (q (w 0x8bc045841f08da 0x32046788892865b 0x8bc294832d0716 0x221a9c08b0852) (w 0x2e41a9898512f6 0x22c196838b083e 0x20b40a787f8865b 0x35405c8be286a7))) (q (q (w 0x126e4c2897a81ab 0x2e4004801b1d49 0x354117832d08da 0x364045401b8116) (w 0x11244f8401b8036 0x22e08a844b0036 0x11b428e813f07a9 0x356045801b08d6)) (q (w 0x22c06a897b1415 0x33ca045c01b0626 0xc4c00d40d58716 0x8be1fd8750827f) (w 0x1e02196c4a71a7d 0x35c80744a78116 0x28da38dc13f0036 0x365c4bd846307b2)))) (q (q (q (w 0x1044061877d01c6 0x1e9e09f808b0172 0x1dfc260812d0edd 0x1bec18f850b05aa) (w 0x88c3df412d8d72 0x10409688eb050a 0x112c20f83970096 0xf644c283ed089e)) (q (w 0x30c294871b17fe 0x1e9c23680d70172 0x221c00440418036 0x35c23680410842) (w 0x10600d80b90f4e 0x2a4418a82230ee5 0x11b45ff8985089a 0x6c05c80d708d6))) (q (q (w 0x9ba025c4a70082 0x126c224844d1522 0x2e4020804b01c6 0x1dd4253813f0036) (w 0x3d948364041827e 0x38c03f80230936 0x12e09f801b0172 0x11b431a83810011)) (q (w 0x406c02580d708d6 0x6c05c8041053a 0x1a6c80d4041827e 0x1043bc404b853a) (w 0x1dcc4ab87788083 0x1c14361804b062a 0xf6411789991a5a 0xcb4218897b089a))))))))) (q (q (q (q (q (q (q (q (w 0x4fc00d80b901c6 0xe24568837f094e 0x1041c688bf0082 0x35c59b40418036) (w 0xc546e6404b8036 0x4fc449900f0a52 0x12c1c6801b01ae 0x4844ac404b8082)) (q (w 0x8c00d807f0042 0x2e409f80e31a22 0x10602088930096 0x1e9c58089510f19) (w 0x1041c48c89086e 0x38c196807f0046 0x2e420884a70096 0x6c184813f0036))) (q (q (w 0x12e43683d68083 0x4fc011846d1415 0x8c05c804a8047 0xaba011c01b0082) (w 0x6e00d80230116 0xa2011c30517c5 0x2e0c77e4041886a 0x22e11e85948097)) (q (w 0xcd41988c9716b9 0x35e4288a428173 0x38e0a680cf0225 0x3c9a089c4691a49) (w 0x2e1c090cac30036 0x2aa209fcc23025b 0xb541bd42238576 0xc8c33b822f8432)))) (q (q (q (w 0x395c24a423d854a 0x3b0c2a182d50f82 0x9be2c285cb06f6 0xabe2918b831f41) (w 0x1b6215dcbeb1071 0x1b2c690833708ae 0xaea1c0c5231652 0xaee1c481210692)) (q (w 0x16146168c231639 0x30a427044358242 0x10de214838910ee 0x11ae4ec80c316a1) (w 0x292471a908b021d 0x10a421b89bd10ee 0x15e407390e68937 0x16562a1908c894f))) (q (q (w 0x4822e5c5231f1d 0x327c82f448d891a 0x317a34dc5230242 0x10a41c4899d1d12) (w 0x148c18680b68db3 0x136c5a98d6c8e37 0xf6423547a78666 0x2ea40bd446b8972)) (q (w 0x21b653887bf86f2 0x2dfc105c2af0415 0x23464748514917f 0x35ec4ca896d1cf9) (w 0x360a490c52314b2 0x228e0bc82551146 0x180c5808b7b170d 0x96e84f825a928b))))) (q (q (q (q (w 0x4824a8c2db1ecd 0x121c4414957a0ae 0x21e24b6c3490242 0xe4c4a981150c0a) (w 0x337c0a08a8f0b12 0x337413a82cf02f6 0x21940d585e70bda 0x148c68580050006)) (q (w 0x31fa13ac0a1032a 0x26b468e85e308ba 0x178e43285230666 0x16bc3e183911659) (w 0x9242f481650bde 0x1c640ef81490652 0xff45b08d810b9a 0x334419b8c7f151e))) (q (q (w 0x178c218896d0052 0x21940d5854304ea 0xc00285231a16 0x2840ca81930ee6) (w 0xea41d585148723 0x3ce4302862d066e 0x148c1c8809d0aa2 0x2840ca88650356)) (q (w 0x35ac72f8c7e8723 0x10c44b6802919a2 0xe442bb82750bc6 0xc0028d0b032a) (w 0x28443281ab0a46 0xa41b6851484eb 0x2a3c4b68fa1066e 0xc34107821519b6)))) (q (q (q (w 0x148c67288650142 0x109c60e439184ea 0x45422e88790753 0x6ac004839307aa) (w 0x33742f1843087fb 0x111454783fd000e 0x284186820f042a 0x9d42918ce510ca)) (q (w 0xa4c2f642158722 0x26b21c8c0a10a46 0x85405085230526 0x178c6c584308bc7) (w 0x148c5478fa10722 0xe4600382150142 0x36042af833106e5 0x9545428d75135a))) (q (q (w 0xe440268b3119be 0x28443281ab0a46 0x1bbc3bf4255842a 0x12e427887711be6) (w 0x237c32a83130292 0x17b402d89c50822 0xff42b6817903c2 0x29740e4825d0726)) (q (w 0x157c198830b0012 0x21940d58523188e 0x28410a819104ea 0x30dc7ef41e184aa) (w 0x17a42f683370c5a 0x148c2a88f390526 0x228c4e243918356 0x117414c82931242)))))) (q (q (q (q (q (w 0x284291839103c2 0x78612a821510ca 0xa4e4d6825d0011 0x191c27f8e3d1251) (w 0x4545698e4b0626 0x2a3c1c98fa1008e 0xa4c0f08141088a 0x9d410a819104aa)) (q (w 0x2cba023c5230142 0xa345a290890b1a 0xcdc5a48141031a 0x14520c8c523151e) (w 0x29fc81541e18c8e 0x64466e81e1165e 0x2b4c0038dab0862 0xd8c1b383450726))) (q (q (w 0x11140a083370686 0x11c2918a8f1f42 0x181454086348323 0x148c0c88a8f1f42) (w 0x241c68a88842b 0x5d46db855f004a 0x2a1a12ac5230b36 0x109c21082551376)) (q (w 0x2a3c7d084450282 0x6444ae8333008e 0x1f5213ac2150a46 0x366c2d7864b145e) (w 0x145406181490ee2 0x11c45b08303061e 0x32b41a88cdd0ee6 0x2d1451e8a590a9e)))) (q (q (q (w 0x3e840a08d331376 0x25741998047151e 0x179c0c889ad049a 0x85413a83b50a46) (w 0xa5c8158cdc851b 0x5d42388db70abe 0x504146859b04aa 0x11c5478fa1088a)) (q (w 0x148c0c889ad0666 0x347210ac275042a 0x85400383930796 0x6440238a8f088a) (w 0x28cc17f42158a46 0x146419282c70796 0x18243298ca70a2a 0x257410a89950b1a))) (q (q (w 0x2a3c7d08191135a 0x11c2918141088a 0x5a43048dc68323 0xd8c20683371bce) (w 0x85628a8519194e 0x2574323802915a5 0x7141694215842a 0x18246ee84270012)) (q (w 0x8541a68343066e 0x16140c88523059e 0x856023858b1f42 0x17a44d689e503c1) (w 0x148c2c58fa1042a 0x45408d4215808e 0x9d62348d7e84ab 0x2abc4fa83310a2a))))) (q (q (q (q (w 0x11c10a8ab304aa 0xd0c5f8428d8a46 0x41cc2d084928527 0x18ac3c54297826a) (w 0x255414b867d10ba 0x1dd480d85430ee2 0x5241888cad062a 0xc94166847920f2)) (q (w 0x17b42f78b450592 0x14546b589a30a36 0xa3455f86551526 0x9541498aaf13ea) (w 0x8545598b31009a 0x8560c880470a46 0x2cbc53a862d1511 0x11c29182750bce))) (q (q (w 0x2213ac515042a 0xcc413a428d885a 0x9541498aaf13ea 0x95659880470a46) (w 0x257455783cb0a29 0x2cc412a8335193e 0x347212ac0470a46 0xb3c66d42938a46)) (q (w 0xdcc4dd8293025e 0xcd464f89ad12ba 0x15b410a85230666 0x9d2097c19104aa) (w 0x95419b83b70766 0xc2c5324275825e 0x80c5a28b791b56 0xdcc6a38ad3034e)))) (q (q (q (w 0xcc45a48367068a 0x15b410a80470a46 0x4bc0c8825503c6 0x1dc40a88774834f) (w 0xc2c28d81430292 0xedc19c82112182 0x1df419b83b31812 0x313c02d85230692)) (q (w 0x15b402381a704ea 0x50e097819104aa 0x80e0bb85530c39 0x14ec10187091b6d) (w 0x226c2f6420395a6 0x8440a190c10822 0xd246278c090406 0x9d45c183b3069a))) (q (q (w 0x78c09781a7066e 0x64410a82550ada 0x25ba023c523008e 0x270c405412f8aa2) (w 0x25c43558807100a 0x3d409b41438582 0xa44a2419180d2 0x78e20085cc834f)) (q (w 0x4da101caed0269 0x4064535421190b6 0x43a10acaf10712 0x272a12ac4b51952) (w 0xfec04242758712 0xaec4e688e11626 0xa5e07b877e8527 0x1dca088c1110269))))))) (q (q (q (q (q (q (w 0x21d43aa42999b86 0xb3607b8110858f 0xb3e25e84bb14f5 0x261a18ac5231389) (w 0x17a2192c429152e 0x29447d043918b2a 0x34321dac523141e 0xa321fec3371f42)) (q (w 0x13458d8471169a 0x2cc41bf8b4b151e 0xff41da80470b16 0x2032146c5231666) (w 0x41ec2d790311962 0x161c0458a30876b 0xebc5db85cc8117 0xddc04583b50292))) (q (q (w 0x31fc2c38b310236 0x1dcc0238523151e 0xebe316809c8117 0x161432a82c91f49) (w 0x1041d78c7f0116 0x5c0c784110852 0x28423b8a8f032a 0x32847d08f2b10ca)) (q (w 0x342c4538cd108f2 0xc0028b4d069e 0x2b1459740178a46 0x1062918007085a) (w 0x1f84423907d0fe9 0x11c2045c849100e 0x3e841fe81958842 0x1dcc2c38ec4875f)))) (q (q (q (w 0x71459883b31812 0x5c0208009009a 0x10629183af151e 0x148c5418a8502f5) (w 0x11a47978f16809b 0x71c0268ce519ba 0x1c1c381c50382 0x148c1d78a8f002e)) (q (w 0x299a026c28d0082 0x964107819702ea 0x37b47ec85ed1a7a 0x134004842d04be) (w 0xebc54780170082 0x2932020c28d0a46 0x13640087ff097e 0x1df40e0c0c31161))) (q (q (w 0x23ac7068287038f 0x7fc0fc83230d72 0x1a942db420f80b6 0x83e067820f126e) (w 0x1432146cb151621 0x13447da438788fe 0xed672384ea875f 0x4d2146c28d20f1)) (q (w 0x2821fec28511fa 0x5e00b8021069e 0x311a010c9591399 0xec46c6445d8692) (w 0x21ac29290ab10ee 0x2ec05a85c3141e 0x1d142b140b5817a 0x68c05644bb8cea))))) (q (q (q (q (w 0x1b0c3368321063e 0x1d1454c85ea815b 0x290c617867b049a 0x189a27fc2e3019e) (w 0x35ca2afcaa910e2 0x438c50c456383b2 0x334715456d9b5e 0x3c1c46a89508b2b)) (q (w 0x1f2c02387c88bc7 0x34e06980408bcf 0x187625f88c31739 0x18ae33b88510b6d) (w 0x18b63ab80471025 0x124c323c25107f9 0x33c10146758fea 0x1c6640387e120ee))) (q (q (w 0x14243268267059d 0xd6442e86fb0c4e 0x219c52a867d0cf2 0x5540678a7711f6) (w 0x211c3f0880720ee 0x99c1af82ce8eab 0x189c31485090c9a 0x19f433c885d0df6)) (q (w 0x99e09a886707fa 0xb3e3e58dcd0add 0x35a206ec00701b9 0x4c46f94851861a) (w 0x8e003802290b7 0xf2435c13121b9 0x1c83a403d82f2 0x4846208a4690eb)))) (q (q (q (w 0x1da44428a489147 0x201c3dc8ec71672 0xc443b980e7060a 0x41418281470b46) (w 0x1dcc18583130846 0xe2c0218f350622 0x87c6a848fd8846 0x24543f9879f0ece)) (q (w 0x52a4a2c7730ee2 0x1eb43f387950372 0x1fac4a2875d100a 0x111466083431366) (w 0x38a4189830b060a 0x108c41c8985180e 0x1f43b9805b096e 0x35ca0a5c38b19e6))) (q (q (w 0x3a416d81b99d9e 0x1e762d6879c928b 0x1dc43ce89451f3d 0xf7e3b9814707be) (w 0x1f220a5c14b1f5d 0x35403e87cb06e6 0xe2c25a814b09ce 0x11143e543738662)) (q (w 0x16c022807d07be 0xdcc06a830b060a 0xdce189838b0296 0xcdc18883b7059d) (w 0x12dc211814b06e6 0x3fb20a5c38b096a 0xe2c42743738686 0x29221efc14b0086)))))) (q (q (q (q (q (w 0xc4c0038bb50762 0x52c082830b11fa 0x372414a89d68f3b 0xcdc4ae86b50a4a) (w 0x2ed41ef80430f3a 0x52c47e8007020a 0x373214ac3130616 0xec419b895d0622)) (q (w 0xf7c1c5804307a6 0xc2c0038105176a 0x1e760a588fd0626 0x1edc3b38b391009) (w 0x1e7471485a90ecf 0xa5422283110ee6 0x51c1ef899d0fd6 0x39c024810511fa))) (q (q (w 0xe2c18583130296 0x24543f9414b860a 0x112466442958622 0xf7e1a48121110e) (w 0x20043b18b390f65 0x1db459c87bc8f3b 0x2ddc3a948879016 0x2ddc3ca48fd8eb6)) (q (w 0x2ddc3c749458fce 0x23f44a28b390f56 0x1dcc2bd879d110e 0x1fac27b896707b2) (w 0x10c52483110df2 0x2a9c21980e7020a 0x2644189852707be 0xe2c0038e291ed6)))) (q (q (q (w 0x1ee21efc14b060a 0x1da227bc1090b46 0x13dc0738b390b46 0x1dcc1ef8f1089ef) (w 0x22941e843df8622 0x411c00d890111ce 0x1c21984b7096a 0x1be61ef814b0716)) (q (w 0xd041ea836b08dd 0x201a1b5cd131202 0xb5427b88878b46 0x313c4c288851aaa) (w 0x107c0a38a49109e 0xc141c5836b095e 0x1dcc1ef83130296 0xdae37c8043020a))) (q (q (w 0x38a40a389150ecd 0xa6c29b8f8f13f2 0x371c16a827104ee 0x1dcc18983050ca6) (w 0x11345fd810501ce 0x6c56c83d716b2 0xc2c1b583df095e 0x1be4021838b0296)) (q (w 0x52c42789008297 0xf7c1c586f90086 0x333c32a414b8622 0x240420f8c4f1346) (w 0x414186884f133a 0x27340a58049060e 0x9c603e80030716 0x107c207846b0709))))) (q (q (q (q (w 0x1b5c7dc898512ce 0x39c1e985271322 0x27340248307028e 0x414084807d0716) (w 0x166c2e2821684ef 0x9840bb81790332 0x149428085750d6a 0x3a3405b89ef0762)) (q (w 0x124082827104ee 0xf4c42780070006 0x1f41c589cd061a 0x1f41c58cf30296) (w 0x58479e812a8333 0x12bc22489d284e3 0x213c6c889ef022a 0xc1c1c5807d07a6))) (q (q (w 0x9c213bc1050212 0x26ac2248635053a 0x9440a142718efa 0x85c10c81610256) (w 0x2e4431a81b3053a 0xe1425c884d08ae 0x124073800704e2 0x50e08681050fd6)) (q (w 0x108c1c2884d17c1 0x6cc0a1892c8367 0x2b8453b41438212 0x24b40958271819e) (w 0xcdc1d884af0822 0x328c19c884f0286 0x196c0a5877d07a6 0xe2c001807d0332)))) (q (q (q (w 0x414084814701ce 0x40146344143860e 0x26140d98f59095e 0xf4c4278ca30286) (w 0xc03e81990cb6 0x401405341438716 0x2f1a0d9c3bd17be 0x6cc58283b317f6)) (q (w 0x213c0a1899d1202 0x6641c5807d07a6 0x1f6a0a1c3070212 0x38046ca8a39119a) (w 0xf6465183390367 0x39c1c5807d07a6 0x50c13b8109028e 0x4140a581990efa))) (q (q (w 0x36440d94143860e 0x166c4808dc70496 0x2fe42e28e8b0c62 0xecc62782172156) (w 0x15d422285311446 0xc1c0a381431322 0xf646518339109e 0x1f432d877d07a6)) (q (w 0x41402480e70716 0x52c0018109021a 0x16743cf41438332 0x1f40a18cf28333) (w 0x3a6c3b941438716 0x94406d90f48367 0x1f7c3f987b70f3e 0x40ba125c915108a)))))))) (q (q (q (q (q (q (w 0x9de06a807b00e6 0x418459e844f195d 0x137473984b1024e 0x1ec01d80730716) (w 0x291413b814901aa 0xee06a807b00e6 0x50c4f788dd06e5 0xa6e26e8a44824f)) (q (w 0xa6c2588fe10a35 0xe2c0a4803b04ee 0xee06a807b00e6 0x11e470082ef0ee1) (w 0x1f2a13bc4110efa 0x50c1c589fb1432 0x1ed214dc68d11ba 0x167c3f0430d8b5a))) (q (q (w 0xc340a8836b8fba 0xa6c19c84110efa 0x16c03d803b024e 0x52c0a1877301aa) (w 0xca40b541278d1a 0xa6c1b381271d0a 0x1cc02d82770a3a 0x23744f784dd0076)) (q (w 0x35403d814b0d1a 0x23744ed838b096e 0x1ce1c5868d13de 0x1dcc29389911be1) (w 0x255c1c589cb0286 0x542093c38b096a 0x50c7cb42778822 0x5442d487de8537)))) (q (q (q (w 0x1dcc14d801d0672 0xec06a805b0286 0x1c219814b0efa 0x12dc25a8411024e) (w 0x35403d87710716 0x1f5c4819044803b 0xce469186310fc6 0x1df44c288390ada)) (q (w 0x177c1db90ab0ee2 0x1142ba84451322 0x12d425c844b003a 0x1c21984b70822) (w 0x1ec01d8073024e 0xc1c5814b01aa 0x16dc1ec88c88537 0xa6c3e4430d8ada))) (q (q (w 0x10cc00e8045088a 0x50c06a8127000e 0x26142b640458716 0x1dc402287db0366) (w 0x12d4208844b003a 0x1cc093877d096e 0xe2c06a807b0076 0x23fa00ec1430296)) (q (w 0x11ac3b1818500c2 0x253c7148cc30ee2 0x93413080c302f2 0x2aec26f86b513ae) (w 0xecc3ba8e8d0852 0x36346e48527189e 0xe2c00389910aea 0x39c0a187730296))))) (q (q (q (q (w 0x43402181050092 0x1dcc6f8801d0212 0x414837403b8286 0x2912022c01d0212) (w 0x424082804507f2 0xe2c00e804307a6 0x740848770808b 0x313c4c282ce80e7)) (q (w 0x10c1c583d30286 0x13fc3cf407b803a 0x3562d487df108a 0x354093c5a90fe5) (w 0x108c4ce83850972 0x4140a1877300f6 0x27343be884f021a 0x1cc022814b0086))) (q (q (w 0x74024838b088a 0x24543ef407b8076 0x50c4ce841104e2 0xf5c19c884f01ce) (w 0x27343be8073008a 0x52c021838b0076 0x38a412540d5803a 0x4140a180d50f96)) (q (w 0x1ec0228109021a 0x30ba06ac14b003a 0x1e6c3f7883704a2 0x21dc55d84b916a2) (w 0x33c1388411133a 0x213c086810501ce 0xf4c1ec83d70672 0x1df403d8073008a)))) (q (q (q (w 0x1242ba8c4f139a 0x74021838b01aa 0x168c3f0403b8076 0x1ee3b9896700e7) (w 0x2ddc3f28e1100e5 0x1e443e8807b0fb6 0x3542ba857b0076 0x4341e983d9008a)) (q (w 0x7402481050086 0xe2c0a581430ee6 0x1dcc7c78df0803b 0x747c280088077) (w 0x11621484b28087 0x38d2039c25f016d 0x1ee1f6858721ae 0xa9431385d50509))) (q (q (w 0x4162d0884881ab 0x1432086cccb14e5 0x23429a815d123e 0x1e3413c877e8287) (w 0x3eb44a089828297 0xd4160415d94be 0x39741904035857e 0x1ab42b382c4830b)) (q (w 0x391a125c67b029e 0x774322425f80ba 0x36b4284429b85c2 0x1b04371870108c6) (w 0xc2478c42cf8d72 0x3fda194c50317d2 0x105c62443678686 0xdce28f85231dda)))))) (q (q (q (q (q (w 0x1ee21c2c52319b9 0x5543d5438b8c72 0x55440543b18fce 0x12fc37343b38f7a) (w 0x111672082c487bf 0x1fea227c1c51d95 0x11ae16e80f7077e 0x20a227bc3bf0ef5)) (q (w 0x206a27fc80d0b42 0x3d7a28ec8490b42 0x14de8188f4d0b56 0x13fc25f81052061) (w 0x15b678a8772820b 0x17164d388ab0ced 0x1c040c88a5b0769 0x391c09c43b58cd6))) (q (q (w 0x320c28589070786 0x18922efc66b0e02 0x1b0439d83230e1e 0x2c443fc46398bbe) (w 0x369a32dc4b9097e 0x3b92346c2fb0f82 0x3dc3f346b5848a 0x4044de46d78ffe)) (q (w 0x12244ff46f98856 0xe6c08d85cc8e77 0x1e1c70b85890a4e 0x1dcc2d487850b46) (w 0x8ee18c8bbd0476 0x5ec15982f30ded 0xad4195476790de 0x1d9c0f247b58482)))) (q (q (q (w 0x8ee3b8902f0476 0x123c2ad87891c09 0xbcc3668e450dee 0x3c3c11d81770566) (w 0xace3b985030a22 0x1e1a179c69b0f09 0x1ed417c90df17ca 0xacc0bd8241056a)) (q (w 0x3c3c8178149060e 0x2e1478842418a06 0x2ef418187730e76 0x144418c823b0482) (w 0x1dc47878503205e 0x1e1434d87828477 0xc1c3b989150b5a 0x90618287cd0ef6))) (q (q (w 0x1e1c195823521bd 0x12fc4c442358dee 0x1ddc3c680f704a2 0xace16a82eb05f2) (w 0x140c81781490469 0x1dd478787710566 0xfec3bd4235860a 0x12fc2f887cd12d6)) (q (w 0x16a43c2837b0f1a 0x1e1c12383070ee6 0x1dc4159902f21fe 0xa7418287751e1e) (w 0x8ec3c58241046a 0xc2428185110efe 0x8ee06c8780846b 0x2de2120c46d0141))))) (q (q (q (w 0x8d411d42b38a46 0xad623c8626846b 0x20dc3b681530f79 0xbae216901282a7) (w 0x8d611a80d917d1 0x12c218cc3b10fdd 0x20da1d8c42b0202 0x11e409043b38766)) (q (w 0xd0400d846e885b 0x1e43b945119392 0x1b3611c87728ab7 0x1bde23a8d0308ed) (w 0xc03a834d1909 0x27c17a817a8007 0x31e203ac3050fbe 0xf6428283d50672))) (q (q (w 0x11941ac850c85eb 0x14162668e1d020e 0x23ac2db800d0511 0x17aa3b3c0cf0cf2) (w 0x17bc35487b596aa 0x1ede28490550e0a 0x19da427c5f11821 0xa22442c65305aa)) (w 0x223c3b948a584a2 0x9c42978038911f 0xa5f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,70730683825116388485349511),(8,846849518089030855946956030024),(10,1121523315909451977),(11,1058472920454586482),(12,15032918049),(13,14161666199),(14,14698537099),(16,579425761895389517357620773002),(17,106113476518027),(19,9298212941231439978587),(20,995415378846400626),(22,4612122900030191558685),(23,4649849668905177246855952763819621033412083729),(26,1414163272303001611),(27,19109802627395240610011181250073182240),(28,19109802617489906538005272892369387551),(29,8486520207832595775662),(30,66498631651092862805975184),(32,1058472920454709362),(33,1058466873409659014),(34,990912328974418034),(35,1058472921126355058),(37,1085496717980836020),(38,4543799551108154024646519560601626),(39,9335169526507382431777),(40,76473561187229983072297136),(42,70125962543784709300363351),(44,711654509138894875),(47,117578587760862821385158673),(50,927828394320977935),(56,9150593972440189042721),(57,8338914727844826472562),(58,626470506293101325034971873386),(61,1085496716705767610),(65,936862535503962271),(68,1032479775902164654429017956383),(69,6490995069910590485377454237941792),(73,846816880043695580120248672326),(75,66498631664601462463430801),(76,9335174025161289031864),(77,66800826086393288456257672),(78,9187577556224219463794),(79,139104395567159),(80,1058472919313989746),(81,76473708761182573486997692),(83,626472924402976964624937893966),(84,33851841631294956146851856),(86,8782565628357388804040473824280608),(87,28110587807869520008265734),(88,916177787583101432530488442964),(89,4462669911486872350414054800588938),(90,69521315270104604231188594),(91,8338914727845095194738),(92,1085491219013042333),(96,66497856869814173953056908),(105,8671010164365583343730),(106,7626953570371634206016490975977494),(107,11843075425293813653526),(108,1843415),(109,1053937979980242959),(110,819742003734601862),(111,5821630970221717283651234472132634),(112,9187460451637516640371),(113,26296534919090934823247901),(114,626470506330017346576241139827),(118,767611684168065468537604784168),(124,1824007880823758854),(125,126456051884086),(127,707150362641645626),(129,3383643),(130,9298239996920775581789),(131,1837521980254511180),(134,72846267097939997529555142),(136,18136064199188913963876374),(137,1035947225468428422),(138,123709286916303),(139,856729468851143229779579912251),(141,8707921672962785812686),(142,8302030243050049241230),(144,127008090284239),(146,1139534413400637597),(147,128655343173679),(148,9335137991967364071457),(149,131957100298294),(150,1121523315238363340),(151,75264155639660753255317672),(159,1121528813870309583),(160,1062978720179241074),(161,5111677288896685996264274927157265),(162,75264524664630714949877933),(163,105563720744993),(165,94909974980581996682952735),(167,27506087995559712257204246),(168,26297162157928485549760526),(169,9298167906337228292129),(172,8560329705974331482318),(173,127008157278374),(174,38219483530619879556163613757370875936),(176,131957100331066),(177,8117553796213009211526),(182,1013428676904624273),(185,222104838832168),(194,284745856294081232413839851546),(200,10551947481160811274251),(202,972895731307430002),(204,128653330358300),(211,76473745654661374050680946),(215,127006882013353),(216,136905573990569),(217,131956429144160),(220,1318505194875462800580500705722382),(223,1085496717980688557),(224,1040449725315268631),(225,131956428505167),(227,1040445322906222615),(229,1139544860841803964),(233,131956630732914),(236,710606902395427608525661249562),(238,1414190210337841178),(240,9335156013512968044752),(241,1085497266796888209),(242,1966273),(244,1139543211574140983),(246,71636972226331059042861204),(247,9335137998015349612658),(249,6369444173129812637842476311650351),(257,19647258430245742634549270),(261,72846451641947976275509362),(263,4685749151916334920945208932958239),(264,19647110820264355939172366),(266,76171182131347190535807111),(269,517249968773450285720801619279105248075823),(270,1058459725644292241),(272,128657894522976),(273,767549120744280908782603853851),(279,1139543212646965297),(282,1761313),(283,4888575760105759737261836163317904),(285,1761376),(286,792358098593123057195991621664),(288,71032915266511447329529970),(289,1085494517749522601),(293,47688224791941319975341748846529298454),(298,66499000662538279307149450),(299,102816485367922),(300,99517816004722),(301,517287690242628605853346771535619414253600),(302,100617327632498),(303,14351814604369510408207),(306,1625868191467806792),(307,164715609056293214607258474154170909933590),(308,309514329630138468605683433504),(310,7707625170669437038695704552898632),(311,5132046387853694033956232042569760),(312,26297162157928485549760538),(313,544749839051600474697813344396),(314,8670956121173276180594),(315,63774047033422727061168142),(316,94905288935630121780789279),(318,544759813944144032382082695302),(319,623989789920897730672067838097),(326,9335137998015014060238),(327,1670888794243072032),(329,40047760311270734364288657925132599411),(330,128655344197690),(331,119850727104539),(332,9187537021624724111406),(333,114859537981668596111482906),(336,1842038771873669164),(342,9187564043223428407410),(343,8892389116448593272946),(345,71032952232041246404968562),(346,1693472765024043064),(348,34760011924706101771321366),(349,8892389116448727556303),(355,41875550185329618828039415127968317470),(357,1139539913039519931),(358,27505276271257128777539606),(359,794823699591872109683300106262),(360,8892344074404871397580),(361,1966254),(372,1966239),(373,1098996516981465202),(375,26599578134303431016497166),(377,69823399115041720048173162),(378,281777395940179522902717084389051325669398),(379,4543799557759496850596632258363447),(384,623997044324473749823011897524),(390,2620635682577669083426277507141292302430101518),(394,76171477279255116050219122),(396,8265006138415519318049),(402,8670983145520625279090),(403,76473450479741741410148524),(404,9664471073),(406,995413179554685074),(407,216059672625224),(413,3579060206902842753046),(421,8670956121173276352647),(425,5111707018196975146580953457221654),(435,72846304000435344203391158),(436,1121528813870252208),(437,131956831862838),(441,4766938253766190357717882698653718),(442,9150449853955188408377),(444,1121528812863414441),(445,1139543212648005808),(448,8892389116448727556210),(450,71032915243979706371031154),(451,12987052816778589241376),(453,8855301933377975492641),(456,113647624244424871515144248),(458,579422437386274564424498511987),(461,1085497266461343889),(465,309514329630138465305336471574),(468,1121520566324584562),(471,309521584070576445756839034909),(472,8117553798961654112403),(473,9298167925029865488417),(474,71282305685716634040921000708099268631),(476,8855301932278463569979),(477,9298244509318241714317),(479,29319845736435318991872026),(480,710606902247952746125117874198),(482,8782716688776668839248514517295126),(495,309519770017737215563647942678),(501,8670983143871089336518),(503,75264155635160452833616006),(504,1013428127551463581),(510,16926990841650492131721238),(511,1121520013012082833),(512,132505379938449),(514,11807033199941621514272),(515,131953878229050),(519,128658297323616),(525,7505328435577908255056601729613842),(526,846853145309220564801958363154),(528,118211795902578),(529,120410819158130),(531,117112149532786),(532,120410953375858),(534,127008023109721),(535,120410684416114),(537,8080637785666051260531),(538,626470506330044367624853905523),(539,72846451587902581052252274),(541,106690950599804599530684447),(543,57491484122092335728539755907505143818),(546,17833500702891379806879758),(547,9335137998015349260457),(551,1062978719373975691),(553,76473598008652290116026483),(558,74962256293718162717466831),(565,34231515423619814515075923824446013471),(581,777492843671939859775008243771),(582,1121523315909517519),(584,616567892931486949886678958248),(585,8855419042361449373723),(586,36574286156377732552253472),(587,9187564043225508806832),(589,4888642612495138361615667000754290),(592,284755831075917288663650066470),(595,94909347827387610566189106),(596,72846451592388036992663606),(605,567611759483417171079223152980776848670737),(613,1837521980522823709),(615,139103657795805),(617,63140865400600210088290008187105935388),(618,37480131907821365445066780),(624,121510733349021),(628,1058472917166080071),(629,1747449987975569480),(631,70730278001252016575266930),(634,12987642854858415677472),(635,62263258792884897795268634),(637,9187446934790850691186),(638,12987016787981636984849),(639,131956026753114),(642,8276094731445308140653526317793302),(643,9298276019114752237646),(647,9335065930524633210995),(648,1013428677844263113),(649,72543555996159725750321294),(654,138554572914812),(657,129208120270962),(659,15436898419),(660,15705333875),(663,86062900003003136018570180637081017500199809949360154),(665,9187564043225642967215),(666,9298086833846011830353),(667,9298194960924501876829),(670,574474002033364376239985836209),(674,36573880323514957748928556),(683,1121528812863619241),(684,1085494518957547689),(685,113809185431598),(686,9150670557827942711496),(687,299616551602849651702133833759),(689,1967621532168661969764119082123278),(694,1687726),(697,8670987641972487217325),(699,9335174026812368273522),(702,626472924403049035414726246582),(705,299610809168213914324107051039),(711,1058458625931321514),(714,14351958734951286005783),(715,9335151511563212128465),(716,9298244509318241714380),(728,14905473672996545216558),(730,37783396492999085485949016),(731,10551929453568162258958),(732,37783101264017565484982304),(733,36574175444400737622622240),(737,1017933926738837618),(738,299616248522722925113529073690),(739,614088083290492036487918715022),(741,71032915284523648158122098),(744,9298276029017134923869),(745,76473708761182572748939379),(751,583940660391986309421570524986969575120906),(752,134705409581170),(753,29318849468124207614500886),(754,1121528813870096557),(755,1080987620258201714),(756,134155586650226),(757,134154512908402),(758,124258908258418),(762,8195009592078595304595239553302568),(766,36272091640008665385730100),(767,931043344219167655751412285492),(768,61479310120983581885907971940762877992),(769,139104933027954),(770,136905641074802),(771,136905640812658),(772,139104664330354),(773,139104664068210),(774,52174531574125303540517569615538561070),(779,9150688572223633391731),(780,9150688560678224183411),(781,1135041810500321395),(782,309514329630138468605683499040),(789,299607786041985620508739362830),(790,1080987620258463858),(791,9335137998013873062076),(796,407816918597724227549122309963413363347768543753393391266080886087690),(803,284744042757759830836367278102),(804,139104932995265),(805,9150512907648506642489),(806,12987070831177367224352),(812,213856219643910),(813,596758130190459652250454941754),(814,218254266155014),(815,213308745809960),(816,220457719136328),(817,222652312666118),(818,224851335921670),(819,224853617901608),(820,3449143),(821,3514655),(822,3547451),(823,37782916774058281973399612),(825,3481873),(826,39881261899389527615064919489227513878),(827,11806461178467179749408),(828,3383583),(831,128105185640615),(832,3547423),(833,33853944816841031007174696),(834,216057524879400),(835,14610325767817192390702),(836,220455571390504),(837,3187043),(838,1139543210299138205),(839,162181455118376),(843,1085494517682487497),(844,3383599),(845,71032915266509249380204658),(846,34456378341592113233592338),(848,2892087),(850,10588683330128273858582),(852,3547447),(853,3383611),(854,3416379),(858,1085494517749325969),(859,130307833077937),(865,3547457),(866,118761685926023),(867,195168951697480),(868,3252579),(869,1085496717980950733),(870,132503030603822),(871,222656742391880),(872,224306009833544),(875,8043645209524696244251),(876,9335110967620418527346),(877,3383631),(878,3481935),(881,3383639),(882,1544798451580813362),(883,284755528881373903497283764246),(884,3514711),(886,9335137998015349399721),(887,27808651527870649867649038),(889,3514715),(891,968387732626915470),(892,8670956121173276205203),(896,3514721),(897,3579064710499651502097),(899,1022601344229814078840305811543),(900,616562451916671906465533198450),(903,33853797224871843798065196),(904,623997044324473768516387455091),(905,711654507393851420),(906,33853944816845430664527916),(907,710640149700285549333606301718),(908,41210936123061253803760776063729524762),(909,71032915284528045936205938),(910,623996742093032377856596467912),(911,37782326473739374294351901),(912,37783212025555599678210098),(913,3416435),(914,3449203),(918,128656686399546),(920,131956428595296),(921,849264650346164774728439889952),(922,7600878292668978028559),(923,3088737),(924,284755830743754298146871984154),(925,1121514519010951282),(927,11806208973589243494429),(928,9150512881256066441231),(930,3416445),(931,8486515704233438339277),(935,3383667),(938,2765619107595204950145381918234197714673066010),(939,16108011726),(947,124824800856404757194203143),(964,1121525515335147634),(974,4543735167950942730439379034308634),(979,9335137998014946959561),(986,93700753977060328970051606),(987,285857295099459439154265002365190611927062),(991,9187564034977091125362),(992,139103053611165),(993,113262583988288),(994,136904768463029),(995,128657894260832),(996,16108011694),(997,16108044462),(998,1581135),(999,6490985159134950370192605347315744),(1003,9150593984536427307062),(1013,1135012671697158205),(1022,846816881224440323224990384150),(1032,15705358542),(1033,16108044494),(1035,8357145113593232685493246939848736),(1038,8043744286519219970071),(1039,9150666047630171045977),(1040,9298167937122211668057),(1052,1085484072322023622),(1056,1966159),(1062,14832836817),(1063,309521584070576447957808644128),(1064,132505044115601),(1065,10551947470165694996502),(1066,6420237140058287759494),(1067,1058459725644046478),(1068,9150593953747551846433),(1069,981886983817388059),(1070,3449209),(1071,3088705),(1072,596758433233301089616807788576),(1073,8264979067335235330075),(1074,1058473471284658290),(1075,29319698112917294823981078),(1076,36574286124865180886564896),(1077,100615783194655),(1078,616566986015693764833307975794),(1079,1121528811319795827),(1080,3088695),(1081,15705161775),(1082,4462669911486872341406305186078859),(1083,1058466873409683663),(1084,1117024664621293736),(1085,74962256293718162583183475),(1086,9298276029016866521177),(1087,131956832157786),(1088,9335174025712856965339),(1089,977397681265098894),(1090,792358098703735967643838373920),(1091,131954280759343),(1092,131957100642400),(1093,86441553801713007995387935),(1094,708131022280062442320593084447),(1095,1121523314097201198),(1096,114363101405199),(1097,16108044518),(1098,10551947470165694996494),(1099,309519467786282299260091490318),(1100,1008911880251637793),(1101,842271545871089778),(1102,1013423728900579470),(1103,11437526296992653131814),(1104,11806479192865622130736),(1105,69823509831548701609443443),(1106,11437499272096353927190),(1107,1040455773166362759),(1108,299610809352780439751368302624),(1110,309514328670813196232205615135),(1111,1139543212648366288),(1112,1040449725315334286),(1113,1013430877135569050),(1114,1139547609016713330),(1115,1139543212648317130),(1116,19647258394216945615552526),(1117,1589839395187032124),(1118,1085491219751624864),(1119,616566986015761324875837718642),(1120,2892097),(1121,1445708812874547232),(1122,1139543211977146528),(1123,139101174472872),(1125,309520072249192106574746091552),(1127,120407060603014),(1128,76473192207307014848250063),(1129,2842939),(1130,2580767),(1131,1687745),(1132,8265136760946588352608),(1133,225331384312115152915699851293),(1134,1013431426891784399),(1135,1139534415280070816),(1136,1040449725382910154),(1137,986406530055225478),(1138,139103322218696),(1140,76473192207307015183794383),(1141,3383607),(1142,36574286084320138514333728),(1143,2629943),(1144,126458468614234),(1145,26297162157928486757777430),(1146,16926990787607296603275286),(1147,3449175),(1148,15237528551280588808230),(1149,26599578080272879938953242),(1151,16624574865262352122691598),(1152,139103053766856),(1154,9150593972441799458873),(1156,131955221053470),(1157,12617969311018801094687),(1158,131955221332032),(1159,120960977133715),(1160,1139547609419415666),(1161,1589806406616612896),(1162,1425515),(1163,1917102),(1164,138554170261628),(1165,1139543211977171104),(1166,74959267578856266007511130),(1168,76473450479741743289262194),(1169,38386042735230309766337391595998986354),(1170,1139547610493419634),(1171,1085494517078286505),(1172,62871780463815627174445190),(1173,1085491219147259993),(1175,1581102),(1176,1134992872366907451),(1177,8486340029205837258813),(1178,113262583087151),(1179,19647110820264355939139598),(1180,75264635322574959376261330),(1181,132505111175335),(1182,36574175444400187866800160),(1183,9150404801458388541468),(1184,8486430117694817927195),(1185,8892344074404670046384),(1187,9335169526511208890573),(1188,128657893621807),(1189,1135030266030686301),(1190,871585958248666644077842006032),(1191,1135039063399211180),(1192,11584848044704326213661),(1193,1040445877024571527),(1194,123698749366295),(1195,1040453024387555530),(1197,9298244509318241452204),(1199,7084382987553988771984),(1200,37783211921949166198521888),(1201,986406530055766216),(1202,3039543),(1203,1085491219147604110),(1204,113808983597131),(1206,1040455223410811022),(1207,9187523502581048852648),(1209,8523382168583599734931),(1210,113810124955694),(1212,9150639008432972570679),(1213,114363102060679),(1214,13651153631026661179442),(1215,76170591763467142023053466),(1216,136343804387383),(1217,19647258443765338347929626),(1218,132505379938511),(1221,129207784136843),(1222,1058466322848465038),(1223,72846488503903778604712080),(1225,792356587177400500631468638240),(1226,1139543212648317098),(1227,1666466560019808306),(1228,1139544862318485724),(1229,7084369466306188484638),(1230,1139531116342493384),(1232,8523382166934332252302),(1233,139104060407989),(1234,9335169523761758765171),(1235,11585073225236054728730),(1236,8523364152535823220878),(1237,1103499570611110003),(1238,124259109585010),(1239,1589803657770450986),(1240,1085497268072218825),(1243,75264524642104469267742834),(1244,1013430327178813600),(1245,1085491220020134095),(1246,1058466323049865370),(1247,1040455769877454919),(1248,9335137993614417010803),(1251,8486470663288824971398),(1253,986406529451376754),(1255,968390482010407111),(1256,1013431426891849943),(1259,995413729243398294),(1262,139102785249468),(1263,123709622509772),(1264,8043748803866770071667),(1265,1139534414742806685),(1267,136904298930380),(1268,132505983983792),(1269,121510196510920),(1270,9298280537014675341427),(1271,123709890977992),(1273,70730462468694406227099762),(1275,9335133493865563725938),(1277,1085491219147604166),(1278,132506252378321),(1280,614088989948012807706455433376),(1281,1932094823784398874),(1282,123709823721632),(1283,139104059367485),(1284,139104060383445),(1286,29319845722916825407553568),(1287,986407080079573106),(1288,1135044009322422387),(1289,70730683825120790760251596),(1290,1017933926604423282),(1291,91819019985034),(1292,1058466322915647686),(1293,1139544861244612796),(1294,118211594494102),(1295,29319808829440772280672285),(1296,1049459124130234482),(1298,27808651491856696322809878),(1299,309504657042854804172140847118),(1300,127007620407462),(1301,1121520016703504534),(1302,8634067138824709456076),(1303,16926990841650492131688462),(1306,9298244509318241820880),(1308,29319698144468883111936022),(1309,132505110650929),(1311,29319698112917294823981070),(1312,8634058125577939419334),(1313,10551803340134145040406),(1315,1040449725517127830),(1317,240188176272918688670088126495),(1318,29319845736440270149648410),(1319,32039412254177976394006534),(1320,1139539913509396685),(1321,1139539913509298381),(1322,26296202859679909463449626),(1323,117651435413527),(1324,1085494518957400233),(1325,12987052816778052313120),(1326,8670987639222433071242),(1328,72846304045475188767637681),(1329,1139540462795399282),(1333,1058466322915647623),(1334,123623216985036756824997898),(1335,1085491219147604103),(1339,10551929453568162258970),(1340,11879669806),(1342,542278793642921171429886263318),(1345,1121523315976364201),(1349,1121523315372531878),(1350,1040455772629491847),(1352,1121530463808970968),(1354,9187564045424532250829),(1356,1711502556964552764),(1357,1121511768218574962),(1358,12765561280205473407007),(1359,1058466873409683661),(1360,623994324019996184319509495980),(1361,36574286156395326617550880),(1362,859166961513258265664530341919),(1364,11437373169657520209951),(1365,1121528814205788361),(1366,27808651491857247890653213),(1367,8707921672962785788108),(1368,1842040971433844776),(1369,1139540463198052466),(1370,626472924513770032253898473670),(1371,132503232192657),(1372,1085491219214500000),(1374,132506990280809),(1376,98416425255046),(1379,37783211921946417352228890),(1380,1121528814205984976),(1382,9187564043225643262066),(1383,5050916748228279694518374927663136),(1385,9003029041347177382002),(1386,3911169165215450349574),(1387,1013430326641533073),(1390,596758433233301074223644999712),(1391,1425487),(1393,76171514199766513923891408),(1394,9187564043226247241842),(1395,8892344073855182692552),(1396,8486466158589753491595),(1397,995409880751382726),(1399,9298240006267967611082),(1401,1666466567536140370),(1403,7707625169460437423097580949741640),(1404,13651113095330674655303),(1405,1085497266461483153),(1406,1058466873409667279),(1407,7084400993155331350672),(1409,30830486416546749686562822),(1411,120960977616923),(1412,120410079993883),(1413,9335174027361318961352),(1414,10552235715936553009183),(1416,1139543212648267957),(1417,981902925864427635),(1419,29319845722916825340444701),(1420,76473450484245341574242449),(1421,136354476007629),(1424,8265123215508995792923),(1425,1085494518957662409),(1426,111838699131638170830815282),(1427,1121523315976626377),(1429,132506990485703),(1431,76171477279255118197964914),(1433,1139534964968824946),(1434,1139534962686836850),(1436,19647258389713345988214801),(1437,76473598076213430681436333),(1439,117277610963797497126060049),(1440,37783211944482009621430304),(1441,1058466873409265803),(1443,14905428604010761609222),(1444,127008761258150),(1446,1040450275608019079),(1447,9335137998014275797193),(1448,29319845686869884500394006),(1449,1139543212648243401),(1451,794828234982557883416661385238),(1452,8117553798412569755763),(1453,8670983144970533838963),(1455,777500097263769101223275757627),(1457,8523377665534265466995),(1458,9298244509318174605513),(1460,837756402579759239),(1462,32038231518424478720802822),(1463,32038452888361113923944458),(1464,6368939076971017257972522568499240),(1465,27808651527870649867649046),(1466,13023964301730452537376),(1468,8560329705972183711912),(1469,1139544862318362829),(1470,1121523315238314134),(1471,75264524660127114651353202),(1472,1085496718383489169),(1473,1085496717980852429),(1475,136903762043084),(1476,71032730754029767500349595),(1477,1121523315976560841),(1478,131954281111616),(1480,9298280537015010918515),(1481,76171514199764863985320051),(1482,623987673857896919475488555039),(1483,995414828620832910),(1484,1085496718383653069),(1485,1139539913106604205),(1486,11806479192865622130720),(1487,990912325082046578),(1488,11806479192865622065184),(1489,9187564043226314375342),(1490,1139547610493149365),(1491,57123921881760154756759566),(1492,1121515066753458290),(1493,616566986089566322167060824244),(1494,1139543211641249949),(1495,1139539913106366621),(1497,9335174030110903435433),(1499,7084346957107501006992),(1500,1121520016703463627),(1501,9335137998015416770772),(1503,309514329630174497402702397472),(1504,14314966168713455632424),(1505,616566986015761318276620468338),(1506,1017933924591100018),(1508,5050916748228279694518374927654944),(1509,9298244509318174679241),(1510,139104597278893),(1511,75264524660120517112094834),(1512,130306826453197),(1513,9335174018015335997554),(1514,1008925627905630408),(1515,123159866687693),(1517,986403230916870298),(1518,76473745654662473360932978),(1523,1044962122311327951),(1524,15033958433),(1527,8302021239149329752179),(1529,921139219441970303187357958226),(1530,9335174025712856998109),(1532,1103511116020621519),(1533,9335038907277064642675),(1534,5050916750045727257143868984533199),(1536,986399382491603098),(1537,12885696545),(1538,8043753311868269699187),(1541,1040445877025063113),(1542,123158188392481),(1543,14020088512500852293692),(1544,36574286124867380446691360),(1546,1842034374364004401),(1547,69823804979453883109982376),(1548,121510599155912),(1549,1058460275534192779),(1551,986399381619105906),(1552,9298244509318241714379),(1554,1058460275534569670),(1555,76171514199766512648708300),(1556,1085485721589465289),(1557,8523382168583667310797),(1558,1139543212648243404),(1559,37781108803955435071840278),(1560,5132063720829772909830683879964879),(1562,27808651491856696255627278),(1564,1040445326933483655),(1565,1040455772629557383),(1566,1044962121035858055),(1567,1044962121035997319),(1570,1040449725315375251),(1574,100067437764751),(1575,1067469673812541582),(1576,1121530463137489065),(1577,12618090910408166268950),(1578,12618090910408166268998),(1579,309521584070535900715876286496),(1580,792357794553666578273781809182),(1581,27808651550416138681237526),(1582,792727004046802990),(1585,9335137988668561154249),(1586,1139547609419415733),(1588,76171514199764863649734771),(1589,9187564045425673248975),(1590,9335174031760506552529),(1593,1085495068377948360),(1595,75264524574546076341108918),(1596,284752808613717738307371589654),(1597,9335137992516986142927),(1598,9335174030110903509197),(1603,14020088505352482938909),(1606,37782916774043986778521632),(1607,1842004685268148230),(1608,11806479223652350337056),(1609,1747432393037717551),(1610,9150449851753615007760),(1611,123709890822301),(1612,29319808829428677921341469),(1613,1139547609218121885),(1614,29319808829438023770046493),(1615,124259378307186),(1619,139102986346675),(1620,120960977551507),(1621,9187564045425740357849),(1622,1044962122311000233),(1625,27506309415048039130251290),(1626,1013430876330262673),(1627,71032915275520298536501362),(1628,1058469622188712090),(1630,10551947455322220896270),(1631,1040448076048335047),(1632,76473081472792229632860314),(1633,1008893188419747873),(1635,1139531116342476954),(1637,1085481323207401670),(1638,5050894460773731803735194545209366),(1641,9150670557827942441133),(1642,9335137989215363416119),(1643,986406526230118514),(1649,9335038901779036323954),(1650,8523413684433464967302),(1651,11806208973588706598929),(1652,1139528917520367730),(1654,309512515282083774287235506190),(1656,1040455773166624934),(1658,1040449725651321031),(1659,69823804979453883109982342),(1660,9335174030111171772494),(1661,544759813427198308464242081834),(1662,111829918476942290041921591),(1663,72543814313632103021019278),(1664,11437499272096421175334),(1666,1044962121573064870),(1669,127008760782983),(1671,626464158805286995980201558130),(1674,9298244509316563935374),(1675,1121528813870399654),(1676,1302574),(1677,1040445877024710791),(1679,1040450824827379878),(1681,1049465171377447046),(1684,138544975421531),(1685,131955221282874),(1688,8855274911783164182555),(1690,26296202859679909463449614),(1691,7600923336362504347663),(1692,9335169526508390031475),(1694,1058473471284396146),(1696,9335169526511208620205),(1698,1139539913509036205),(1699,1085495068646342832),(1700,8265123232005697019962),(1701,1139543212648366256),(1702,9298280541962477576307),(1704,19647221500728248306376718),(1705,1139547610493157490),(1707,1085496717980590253),(1708,1058466873409249419),(1709,1008923428546789520),(1710,309519768837001462063827255318),(1711,936862535235281035),(1713,41210611604508806885528399841291878432),(1714,9298244509318174744777),(1715,1121528814205984944),(1717,1139539913509404845),(1718,1085491220020134100),(1719,1139544862318485692),(1720,1139547610761887925),(1721,10551803340134145040398),(1723,1139544860908757149),(1726,1121523315976298665),(1728,8892398125847945208020),(1730,8892371091604051705991),(1731,14905261979072161218600),(1732,1121524415823773900),(1734,1058466322915647630),(1735,936862535503962257),(1736,1013423729169260689),(1737,34760011924705551143452694),(1738,136354474958935),(1740,75264635367604908268863694),(1741,8892344068353730928655),(1742,623997044324487282064853745838),(1743,1139539913106628796),(1744,1013430323420307610),(1745,71635385522569407101362208),(1746,1013428127618662560),(1747,9335137989766931775669),(1748,1581110),(1749,8338910223695174844530),(1751,1058466322848104590),(1752,7600761199081552486428),(1754,4219253764885110406635521900691482),(1756,1013424279059497120),(1757,9150598488137800417440),(1758,1058466873409658961),(1759,8707921672960638042284),(1760,1058470171138973835),(1762,9298240006267967209642),(1765,596757829619378413292138127536),(1767,1013431426757615773),(1769,117658348609675),(1770,9150404784419448447030),(1771,1040455768535589002),(1772,69521536640073127620591777),(1773,1058472919582482546),(1774,1099007517198532722),(1777,8670987648570161209459),(1778,136903225057464),(1780,71032878391039350506381512),(1781,11437499272096421175318),(1783,3039519),(1784,15705358383),(1787,100061396852759),(1788,75264524642109965081100456),(1789,9335174030110903435477),(1790,626472622171607639805522198643),(1791,1121528813870252205),(1792,117659959279639),(1793,79167991570447),(1794,1916975),(1795,1085495067438088337),(1796,1067473522573025395),(1797,9335169526510470668403),(1798,11437373169657520111647),(1799,11843201538727830872090),(1800,9335137998014544224463),(1801,710595718614070529746301829142),(1802,581898014790542441863391010931),(1803,9187564045425672847533),(1804,9297870661063897899023),(1805,1824026575072108616),(1806,1837537373954220104),(1808,837769598262911122),(1809,37782510950181810334679046),(1810,8560329705972183736494),(1813,1751932692720738310),(1814,8892389113150192607367),(1815,1121530463808970936),(1816,68312278770055771986509938),(1817,1139539912234213546),(1819,1085496717511073962),(1820,284753715308100463677694885914),(1821,1085466478122492076),(1823,8634067138824910782578),(1825,10552501410720838311962),(1827,1751930493697449994),(1829,1013430876934668495),(1830,9335110967620351402099),(1831,129206643695786),(1832,224307486441571),(1834,1121528813467697312),(1836,1058472916428152946),(1842,1085495067438227601),(1843,17833574498879822037737478),(1844,1085491219147391136),(1845,12987052816778924777545),(1846,1121528813869989997),(1847,1121520016233693344),(1848,1121520016166224029),(1849,105563720646689),(1850,9335174032310597722319),(1852,76473450484245343788908701),(1853,1139527816330846322),(1854,1139543212648169648),(1855,1085491220019675281),(1856,9298167939323516395550),(1857,123709823778905),(1858,1085495068646301872),(1859,9335174027912148689113),(1860,1058466323519627465),(1861,129206173704365),(1862,990912328974811250),(1863,1085497268072161425),(1864,33853944816841031007215656),(1865,1139543212648169641),(1866,9298276025712023183453),(1867,13651113095329869389874),(1868,1085494517682217105),(1870,1058466322848489614),(1871,11806461178465904492561),(1872,14020088509750865256508),(1875,15237960912789815353375),(1876,537320986753730234229943689230),(1877,131957100593242),(1879,15436726319),(1880,1040455772025577647),(1881,1121528812259319953),(1882,136351656190009),(1884,86867257516055),(1885,69823546729544850863652978),(1886,1917134),(1888,12618469225971206258775),(1889,1139543212648112304),(1890,16107814959),(1895,86742825904327641916506138),(1896,9187564043226247192749),(1897,37782289463144991374442527),(1898,1121528813870317752),(1899,215421213946507966182341214239),(1900,240186664156269352916145717279),(1901,37782510950181813489213480),(1902,9335169526510873321587),(1903,8043618185727237677083),(1904,29319735037954830299922472),(1905,309514329703889412803088572422),(1906,1085494517749383337),(1907,113643491624268673533354039),(1908,9335137998015349202993),(1909,26297162157915291007500302),(1910,111829881506892948957519927),(1911,9298244509318241558704),(1912,9298212975316300472413),(1914,1139547610090717298),(1915,76473192180282668304949362),(1916,1139531116342124698),(1917,9335174030110903369933),(1919,1139531116543623282),(1921,708167596529302768272017711126),(1922,1085494517279613073),(1923,10551974491763392094230),(1924,1966183),(1925,123158187483167),(1926,1139547609687761010),(1928,1966127),(1929,9335137998014946705584),(1930,1687599),(1933,76473450479738993033724076),(1934,284753715345052498618726211606),(1935,9298140900131283918875),(1936,1139531664151781490),(1937,215419400557778545337688121373),(1938,708167595791243854139286085654),(1940,1058470170803527819),(1941,8523373161384681005198),(1942,86446239585456102966550550),(1944,1040455771018895529),(1945,284752505349182113926925770781),(1947,1966286),(1948,9187537018878160076914),(1949,11585046203638290464813),(1951,1085491220087267537),(1952,8265123235304366096417),(1953,1139534415481405600),(1954,8892371096552592826482),(1955,1499182),(1956,138554170458236),(1957,126458871267424),(1958,138553901826172),(1959,1884366),(1960,12765664862997775466522),(1961,1035941173656805391),(1962,1966314),(1963,128658297012282),(1964,76171514199764863985188979),(1965,128658297274458),(1968,71335294263840300300902575),(1969,1966310),(1972,11585118260681968443421),(1973,1917111),(1974,76171219020334487509377243),(1975,9335137998564367138984),(1976,131956831895610),(1977,131956832206944),(1978,1058466322847604819),(1979,9150593984536695742522),(1980,9150593986731289845789),(1982,136354877866097),(1983,136355549855864),(1984,1139547609688113333),(1985,287236849089221411937397956634),(1987,76171182131347190535807123),(1988,138554573111420),(1989,1499200),(1990,68312352552513623454531698),(1991,8670987648569691291822),(1992,9335169515515353694236),(1993,1139543211977072800),(1994,517286689366230118061172669833153459150879),(1996,1917158),(1997,76473708761179823500034248),(1998,15705358519),(1999,126456319918127),(2000,1058472920589369458),(2002,76473450479738993235148974),(2003,309521584070576447957808676896),(2004,1884207),(2005,1884334),(2006,126457663143994),(2007,1884343),(2008,9298023790046486437952),(2009,282266651374322594358569009170),(2011,1058470167649075334),(2012,128658296782878),(2013,37222846517228019213326998165016182928),(2014,2535585955985303143781221217329166),(2015,7084401006901038776476),(2016,5132063720829809704225343093735539),(2017,1139540462862172328),(2018,9187577559523358728417),(2019,1085481322938507406),(2020,995415378242396298),(2021,67707926540712351242518642),(2022,8670956116774760267930),(2023,9335106467318923386994),(2024,76473561115163589048770715),(2025,596758434229817130051825942666),(2026,1139534415280079048),(2027,4766908538978287230469930816168050),(2029,76473450457220447221768399),(2030,74962293205220159091564751),(2033,309521584070553915114050027549),(2034,1540347076943732806),(2035,8302021240799134081227),(2036,100063678832697),(2037,66499000725604620498813086),(2039,1040445326731919498),(2041,9150593986729276547159),(2042,1040449725517127703),(2043,72846304000435343800713398),(2044,1531950),(2045,70730683838633239379574991),(2046,11621840609843316252698),(2049,15828288263189386944582),(2050,8117553800061971415155),(2051,1012749804700512923612082479144),(2053,15705161921),(2054,616566985868164852638690050230),(2058,1445724207648178236),(2059,1932094823784398922),(2061,136352328237113),(2062,128656686448704),(2063,475425196925401661345327464598),(2065,1558366973212639306),(2066,299616249518986732075724759071),(2067,542278794823679445675146977338),(2068,27808651527885493341773846),(2070,1139534415279677597),(2071,123155906691105),(2072,9298140911124588765262),(2074,123158188507169),(2076,8634085138376321482785),(2078,626470506329994825829929623750),(2079,9187564032779678744752),(2080,1139547609620979900),(2081,27506087995559712257204238),(2082,12987052816778924843040),(2083,1139531116678127770),(2084,1121528812326477993),(2085,9335151500564605853842),(2088,9335174030110097776754),(2089,1540340479806816278),(2090,36574286124867380379582496),(2092,8523391176882903441608),(2099,284754017687187866718277197846),(2104,1139531664017686696),(2105,8043708259925788049435),(2107,9150666030035837517881),(2109,123159127523375),(2110,96718677800160054364004384),(2112,136354878570616),(2114,72846304049974937956704399),(2115,8486322015906839584791),(2116,1121523865665241272),(2120,9187537015030876397771),(2122,72845418448615270058803356),(2124,4543710409148386094868209466605594),(2125,7600923335263932358715),(2126,9335137998015349252265),(2128,8892389116998886039767),(2129,1121528813870227632),(2130,277331515939620290400600293420),(2131,4543735176413940246811616043212814),(2133,1058466323519627468),(2135,75264524664630714949877934),(2136,105562780213279),(2139,916113412467674390415538610231),(2141,9335137998015416565948),(2144,71032730763038616022532234),(2145,136903090692231),(2146,1966263),(2147,309512515282083774287235506198),(2149,9187491972435854737441),(2150,9297807599668830658575),(2152,5111736738430579021288643240517664),(2153,569518310358178036727345963040),(2156,1058466322848080019),(2157,1085495068377850032),(2159,1425521),(2162,8633940996796946661425),(2165,136355146301553),(2166,614091105937131996633853861981),(2168,9335137989765589434525),(2170,37781108803955435071840270),(2171,76473450479741741410156716),(2172,19109802617489906722472713629464903711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1352455c0470f09 0x314c41548c9873e 0x239e1ec8adc919b 0x193247ec2dd18ad) (w 0x148c146490396ea 0x247e25c8508920f 0x1dc2496c0f704cd 0x5f427447558eaa)) (q (w 0xdc57c8c5489d3 0x1b8c25f84170be2 0x251632686fb0e9e 0x10ec09c83c30a19) (w 0x354231443b8782 0x35642e866911ee 0xf7e3f683df0ff1 0x256620b84bf2051))) (q (q (w 0x1f0e3b98b950f85 0x1f424aecb532175 0x1dca3d4c7a91e3a 0x105c3f6496ba092) (w 0x25c62ec85d704a2 0x1832431c8631045 0x18366f5831b8636 0x28fa4bbc3391471)) (q (w 0xf1c51c498781ce 0xf061e081390786 0x3ddc3f4843b0fcd 0x1d9c6474989819e) (w 0x30545d081850d72 0x12a24c8c2dd04a2 0x1f6401b89450972 0x2332254c47f0ac2)))) (q (q (q (w 0x23dc3fe88f701aa 0x12a625487e28ffb 0x1af483e823d1059 0x3c743fe882b0ffe) (w 0x2e823fec77d019e 0x1b0c354866d0c1a 0x18a44388d008c1b 0x33c45248718a86)) (q (w 0x233623f8944914b 0x21f43dd80cf12b1 0x207a4a2c7d708fe 0x3c7240fc47f1efa) (w 0x1694421499f819e 0x16943ef49b3907a 0x16967dc9087019e 0x4e228bcc970a2d))) (q (q (w 0x17143ba49b58d02 0x17c47c149c385ba 0x272623c8092938b 0x24fc3d1847f1259) (w 0xbdc3fb493f819e 0x6643d042f78fa2 0x1edc75386fa8333 0xb74044867a8f6f)) (q (w 0xd6400980ae939b 0x119448582870a1a 0x133407988eb0e02 0x80c35c86c10e66) (w 0xa9416e907d1152 0xd6421e88c8815f 0x21242ce8844887b 0xd4619883509193))))) (q (q (q (q (w 0x35ba4e9c5ab0fb9 0x78a4eac60b05f6 0x289c3b541e38472 0x41124ecc7f70f76) (w 0x11fc05748bb9176 0x1a3e34780ec815f 0x1dd22aac555192d 0xc4456f49db8622)) (q (w 0x185c0bb824893cb 0x34e41bd8d6f1632 0x3ba40bd46178b0a 0xb5417d82fd0642) (w 0x2eb47e142fb8c2e 0x5ea4f8c58505fb 0xb744d349f58d1a 0x27e640487e31096))) (q (q (w 0x27fe41a85d1077d 0x8861108ef1077d 0x39ac0c884830bbd 0x196c33c87010a12) (w 0x8f40bd86b90d82 0x16bc3b9809f213a 0x18e20c8c5a70fe6 0xb9c07a84850906)) (q (w 0x25841df8c1105ca 0x6443fc85f1097e 0x1f9c3fb87d106ea 0x6462d9852b0fde) (w 0x1e422efd0ed02f5 0x2c4417e817b013e 0x16141df84b90982 0x16bc3b9909d0f02)))) (q (q (q (w 0x6442d3878501ee 0x674347463993ca 0x1b0435383231a02 0xff416c82d7076a) (w 0x1f9412882a50b8a 0x3dc2d783bf097e 0xed616e85c4833b 0x3dc0ce88370fb6)) (q (w 0xefe25f83be833b 0x67432dc8011016 0x64407b863913fe 0x4c481a852b13ca) (w 0x2c4407288c48323 0x27c76e817b185a 0xef43c28775213a 0x3962d787730b4e))) (q (q (w 0x3dc15289c30fc9 0x18e64aa83fc833b 0x674347c77504a2 0x3943bc878b01ee) (w 0x3960c889e50eee 0x10240cec2391571 0x64407281492162 0x1df2072c5af0ee6)) (q (w 0x1e120c8c7ef1312 0x3942d38907920e 0xefc3f24989877a 0x90471843bf8fb6) (w 0x11e4410817d0082 0x20dc291826711ea 0x33c020877c8483 0x431c12042678186)))))) (q (q (q (q (q (w 0x90615280f704ce 0x8862d383bd0441 0xefc11082410cb5 0x1ddc07b898913fe) (w 0x8862d780e51e8e 0x882120c955218d 0x88607285a71156 0x2e42048d651b71)) (q (w 0x51c4839035008e 0x39411081492162 0x1dfc2d383bd0262 0x30b44d88fd48173) (w 0x2ca072cedd07ee 0x171c6af8057012a 0xd245098dcb1ff6 0x8f43ea405787f6))) (q (q (w 0x4162059c7fb1032 0x886090843516a6 0x206a1dfc42d0ef9 0x1fa440c87d520fa) (w 0x2e43bd442d8ff6 0x1ca43618320886b 0x111c2eb82190b4f 0x195417e85ef05aa)) (q (w 0xdc25c8d491332 0x14ac3f387ef1eee 0x105c28f85850ac2 0x281c76742fd8efa) (w 0x111e07b88950dde 0x1d4c22b885709f1 0xb6c30b8d6f0caa 0x7f4030898305aa)))) (q (q (q (w 0x1614223805b03f2 0x1de4223c0f70ee6 0x8843be841705fa 0x10d405c83111bfa) (w 0xb5402b892889f3 0x225451f8ecf07b2 0x11e41a480f70262 0x36a02bc7730242)) (q (w 0x37a2e3c05b1f8e 0x20142e3889500ae 0x3ac43b987c7122a 0x3dc61d8a590692) (w 0x23dc76083d080af 0x28fc33e837707b2 0x105c07b88952086 0x293c19c8cb281bf))) (q (q (w 0x12f406f80670b8e 0x3c7452680c7019a 0x1f1c48a884308fe 0x1df420b83110ee6) (w 0x14a414a80f700ae 0x15e21a80b909f2 0x3f0429880951139 0xc446fe88af1cfa)) (q (w 0x15c7c98f6b07ee 0x82473c4057886a 0x161413786170caa 0x194c346861880cf) (w 0x19c2948b230f82 0xb5484d877d0186 0x9442e28a5507fa 0x41cc40c87d50c96))))) (q (q (q (q (w 0x2e409887fb0fd2 0x12e45d78790852b 0x12a401b8c9d02f6 0xe412887db0fae) (w 0x427434386c90a42 0x15842d9852b03e2 0x11fc3fe44a9882e 0x111c3e988011012)) (q (w 0x39420b82210952 0x1614110877d0eee 0x39602b82950172 0x17040bd89e91345) (w 0x1dd46e5854f013e 0x14a40908a6117ce 0x944067824a888f 0x20243f18843111a))) (q (q (w 0x92e20b80f7106a 0x11fc12882a52131 0x36d41ea44a98fae 0x3a7c16c8d86897b) (w 0x13e632c8663167e 0x1d64382805d0d86 0x12f41ec83fb070e 0x31c06680df00b6)) (q (w 0x12a44cf8f1d0fb6 0x37e20b80f70262 0x1f4c400847f133d 0x1dd2125c24b01be) (w 0xfdc4688479133e 0x1ddc223877d0496 0x15e02b829501ca 0xb7418885c50fa9)))) (q (q (q (w 0x41cc40c881b0f86 0x39609887fb0fd2 0x28fa125ced31e8d 0x1dcc1ec83fb219a) (w 0x1de4125878c852b 0x20141258844888f 0x15c22387768a9f 0x71e02d81c6888f)) (q (w 0x19ac44a88531116 0x3dc3f189f90d66 0x1e341da87788b83 0x1ddc07b85c10eea) (w 0x2e402b80e5088e 0x2eb4790817a80af 0x111e1a28ff681cb 0xd9a2e0cfa50c5d))) (q (q (w 0x13cc3e0898518c6 0x13ce0b58f9286cf 0x277468781eb1411 0x17020f5c3ed130a) (w 0xc44490852307e6 0x18665758a408b83 0x15c21a85c11ed5 0xf541068dca8b83)) (q (w 0x318c157892703d6 0x7ae09083491e8a 0x5ec00482591669 0x42746ab8dc1151a) (w 0x11fc47d42598a46 0x196642187df1062 0x1f3c16182db127d 0x289435686b90ace))))))) (q (q (q (q (q (q (w 0x222c067867b0cf2 0x894056465b81ee 0x3264056c5670e0a 0x1e44525850905b6) (w 0x196c3ed87d70eb2 0x23a430c83390cb2 0x1ddc07b84b906ce 0x9640f5877d10a2)) (q (w 0x10d42e08131062e 0x11fc50f456780ae 0x210c3ef88310f3e 0x164410685cc8d0f) (w 0x24fa364ca4107aa 0x19e435c87cf0982 0x292a32dc88b0cb6 0xb6c64c9045015a))) (q (q (w 0x1f5c3ac87910982 0x1df432d87db0fc6 0x196e1198ee4815b 0x1df407b80ad0cb1) (w 0x7ac428877709e6 0xc5c12c86c90672 0x15c21a81310b82 0x13cc34690f089e7)) (q (w 0x159c36483430cb6 0x1704098831704b2 0x1a1a279c057086a 0x3f92056c77d015a) (w 0x33c2f586e90fae 0xb3400382730d66 0x734024803f0586 0xce41e78217036a)))) (q (q (q (w 0xb5435b818b124e 0x2eb473d864f02f6 0x182405683670d1a 0x13cc1fb83f3130a) (w 0x1df4428877701ee 0x4c418b825903d6 0xfe02b84350b82 0x11e423f88d11001)) (q (w 0x126364833911f6 0xf641fb83871001 0x222c33c86fb0092 0x96401f87d31012) (w 0x170418b81eb0efa 0x4c421a877701ee 0x376c0bd403f80ae 0x148c003838d1f1a))) (q (q (w 0xd0c2a688648093 0x2412e89ad066e 0x2e0c7d081210092 0x1262918a591876) (w 0x2b63f78f770c99 0x1ddc18889150a9d 0x15c01f84350092 0x48458d8a128317)) (q (w 0x219c863883683d7 0x108480d8a470186 0x11e40f583d9130a 0x85e07b8121055e) (w 0x16c80d82190421 0x85c1fb896d1b96 0x85e07b8121055e 0x10441ec8ff516a1))))) (q (q (q (q (w 0x200402681eb097e 0x202c07b812108f2 0xabc3bb821701b2 0x10d401f80570242) (w 0x33c863404d8316 0x33c75a90c680af 0xfc3bc878d0eea 0x1343bb818b0efa)) (q (w 0x217c311403f8efe 0x172410c85431742 0x188a026c5f10b9a 0x14e43a4854310ba) (w 0x17c42bd85690c82 0x2e8451d86228317 0x1d343a486c310ba 0xb74026857b0c82))) (q (q (w 0x5f4438404d8be2 0x4846788be708f2 0x4a44f887c683d7 0x21ac0a48f931d32) (w 0x42c405c877b0622 0x85e01f81550262 0xd0c747818b1995 0x28046dd847905ba)) (q (w 0x40d445e878b0f1a 0x8d40a482170eee 0x1dec09890b107f6 0x62e3bc803f0172) (w 0x5540248a010f8d 0xc441fd82350292 0xfc3bd818b2162 0x363a024c7790172)))) (q (q (q (w 0x2c447a887c706ee 0x4a4431817b154a 0x3e4c74c831900e2 0xfec3bf8149009e) (w 0x2e43bd81312162 0x8d43be80490eea 0x2712027c03f02aa 0x1c41d9886305ba)) (q (w 0x8d43be81310632 0x12e4812407182aa 0x1c428d878b0eee 0x8d43be8149009e) (w 0x1dec85883fb0efe 0xfc02487750172 0x16c19c8eea809f 0x3d441bb83d307a2))) (q (q (w 0x1b5c3f38809154a 0xfec3bf8417009e 0x33c85880b90ef6 0x8d43be80490eea) (w 0x11c5004049807e 0x1dec024903507f6 0xfc0a482352162 0x1dea01fc1310172)) (q (w 0x1684423404993ca 0x1c601f8786809f 0x4a63bd80b98b42 0x4920c5c1c3101d) (w 0x168c7a3412582ca 0x11e40908f768387 0x11fc090877c842f 0x59465a425988f2)))))) (q (q (q (q (q (w 0xd9e01f90c484e7 0x1fdc1ba85bb0fdd 0x97c42943cf842e 0x18043948681112a) (w 0x84212fc2510cbe 0xa8c52a83fd038e 0x61416c82d704be 0x94407b852b045a)) (q (w 0x97e1df85ba838f 0xefe3ac8763127a 0x12a406784fd0fb5 0x214c06188b10efa) (w 0x1b0402d86790e02 0x8b419182110d72 0x3dc0988fe9077e 0x30c32343bf879e))) (q (q (w 0x1f6a210c8b10eea 0x1df4254899f0b76 0xefc03c8eb50842 0x1dcc1e780f70f16) (w 0x4a409880710b46 0xa9412f43bf86ce 0x20a441187d9127a 0x4a401f83bf1056)) (q (w 0x406c31c425f86ce 0x1fdc3f180f704a2 0x4841a483ea877f 0x4c2408b0287d7) (w 0x242c07a80f108ce 0x105c53b80cf1c1a 0x23ac37183eb0efa 0xc8c0b086b90cf2)))) (q (q (q (w 0x3c61de852b045a 0x316c42d84b904e5 0x1df420b80cf04e2 0xf544b683770672) (w 0x1d6c1fc80791b22 0xdd42d1877301e2 0x1c41df803f0fa2 0x3c6094836704be)) (q (w 0x3dc3478fe9077d 0x1dfc12f836701e2 0x145a07acf0b01e3 0x12f41ea84790686) (w 0x1dcc73983f900f2 0x1c4c3bb80f70b46 0xfc09884170f0e 0x8d40a6877d0292))) (q (q (w 0x1dfc07a812901e2 0x3b147a340f18ef2 0x11b40be80a081eb 0x99c0208e3111ea) (w 0x1df423c881303a6 0x1f54325893d0b76 0x2e48398819101e 0x3c403881c30262)) (q (w 0x3c401f862d007e 0x4a622e81208173 0xc45880dd0041 0xf3c3fa400380f2) (w 0x11c1b380b9007e 0xd9c75a402181e2 0x1dac10e833681bb 0x9341168b49135a))))) (q (q (q (q (w 0x23d41fe832302fa 0x168c35c877301ba 0x1f8c13388530cf2 0x3c41b385230172) (w 0x536038802101ee 0x1c5c1f480791929 0x70e07b885310ce 0x74e3ed87d70b75)) (q (w 0x93469e885d0721 0x222c52a817d0cfa 0x148c0e9826711ea 0x4a406e877d01ee) (w 0x148c0108071029a 0x2e4078803f008e 0xfc0b0402186ce 0x167441840dd8042))) (q (q (w 0x11e475a85bb029b 0xa94095425f8242 0x74c49e814c84e7 0x43ac12f877d04e6) (w 0xd9c05c803f00e2 0xc872414d8042 0x168c10887730b3a 0xd244b68eb500b6)) (q (w 0xc8a001c0f70262 0xb5435c812521ca 0x80c33c8199108a 0x222c071859d218e) (w 0x1df47f48775019e 0x53403890eb0006 0xfc01080dd01ee 0x1df2001c3670172)))) (q (q (q (w 0x148c4118129127a 0x3aac4158829008e 0x2e41b380030fb2 0x2434001c0f1007e) (w 0xc7c54021807e 0x1dcc0e1892c80e3 0x4a43be85a308fe 0x11c29182671002)) (q (w 0x20243f387ff01e2 0x1f4c010803f100e 0x2012010c00300e2 0xc40380210b3a) (w 0x11c81a4003807e 0x3d5400180f10262 0x13342854003807e 0x411c4d2402187b6))) (q (q (w 0x1442268cc6807f 0x382c1bd8ec3066e 0x4d452d8ee280a3 0x1b433c87010a16) (w 0x22e435c86c10786 0x198a038c2dd1742 0x1484100870b001e 0x10442ed85d7057a)) (q (w 0x39c07980ef0966 0x19e42b081371172 0xc8435c874f0d32 0x2c629080b0801f) (w 0x323c38686e10a0a 0x1ac0fe82c30266 0x190c25c84c9001e 0x1b8c3a787450e02)))))))) (q (q (q (q (q (q (q (w 0x1ae435d86c10d56 0xb742b0849d0642 0x2c4425c850a801f 0x7a4360817b0e02) (w 0x409a035c23d213a 0xce428583c906ee 0x2d3423a86db0e02 0xc8c06186b90d82)) (q (w 0x1cdc31240b9926e 0xb9476d870f0a16 0x152206ec869090a 0x37424a896104ca) (w 0x121405c82250452 0x17c4434819108f2 0x1fdc001852b0ff2 0xf8403183750fa2))) (q (q (w 0x2b7a05cc7ef0fd2 0x1d6c1f080b900d6 0x1fa43fb87d10fde 0x1ae02485b30006) (w 0x5ec6a88f911621 0x8f205cc76b0e82 0x139c3c88db11186 0xb5416d86550972)) (q (w 0x26c44fa40dd8b0a 0x1df2078c3d91b62 0x142c1c384b9007e 0x4dc6b980e701e2) (w 0x17140998284807f 0x3c639a8251054a 0xfa092c0cb0cc5 0x19e4475870101e2)))) (q (q (q (w 0x37419086b90d82 0x2c4201fc0b90b0a 0x5ec03190a709ce 0x8c401f880f0ec6) (w 0x1ac0248131213a 0x382c2c2898f0432 0x12409883170006 0x19c40ea8052807f)) (q (w 0x391c15f80910042 0x3cc35586730e02 0x22e435c86bf0d82 0x354416e8ba113b2) (w 0x1d04425825107c2 0x14e09887e30ed6 0x1b4404883a70a15 0x120c64786730e02))) (q (q (w 0x32c35f86c1090a 0x84449b83230286 0x1f943b68535054a 0x29b438580b08123) (w 0x198436886cf0dbe 0x8452d80f30992 0x1d143808137181e 0x1aec36086790e9e)) (q (w 0xb742f88ba10d72 0x4cc03840918122 0x24439a8e19076a 0x492029c13100a6) (w 0x1aac01a807181de 0xed46ae82dd0b62 0x192c40d86b904a2 0x14c40c842d0faa))))) (q (q (q (q (w 0x14e001849d0a56 0x197c3358e4700bd 0x89418d829f0d66 0x32c5b640918452) (w 0x2446ae88ad0163 0x8944ec80f301de 0x1dac3a0884b04a2 0x3b2048c1310fc6)) (q (w 0x3b634985f512ca 0x11e45a688e308e1 0x198c01580f30e06 0x30c06280cb01da) (w 0x8a469a8a2f0efa 0x1db412882a5044a 0x1dd2015c52b0fca 0x386c07640f18092))) (q (q (w 0x25840d2836103a2 0xa9424a88ad18ae 0xb742f880f104a2 0x244001852b0056) (w 0x1ac01f85b300a6 0x3572015c5610092 0x386415283b50266 0x244098802b0e6a)) (q (w 0x1ac01f85b300a6 0x1c2015c5610092 0xed46ae85b101e6 0xac3ea864b1036) (w 0x158429580530122 0xfc03580490b66 0xd843a284d28057 0x1254029c6bb0882)))) (q (q (q (w 0x41f487a8c5712c2 0x18c16e85f104a2 0x1d8c41b87db120a 0x3a038c835101e) (w 0x1d7c283881b043e 0xfc038802b0b5e 0xc24e852b00d6 0x2adc87b400f8092)) (q (w 0xfe70e850a8057 0x16bc0f483270ee5 0x2a8a035c8190fc6 0x14c423787db0fae) (w 0x5ec1ec85431a8a 0x8e484e8e7d1a96 0x17143ea85af0ee6 0xb5425980e700d6))) (q (q (w 0x2c4432a85ef089a 0x3a3c48083371332 0x1ae70585850ba6 0x1b41ee833d0791) (w 0x148438586631c36 0x12d420883770bba 0x1c62b084b90966 0x110c0eb83dd0e29)) (q (w 0x28343218c8d0a16 0x1c0415f802100e2 0x1aac36d874f0e8a 0x1b0407380f301de) (w 0x2e840c286b90d76 0x24616e82510ac2 0x1d0c0ed80710c89 0x1aac05486dd0e4a)))))) (q (q (q (q (q (w 0xc6c14f86b10d5e 0xb7412885610346 0x1c607780f301ce 0x22b46ae81d10161) (w 0x158407980ef00e2 0x106a038c09104a2 0x1c3437084c90a42 0xf0c06286650a16)) (q (w 0x4d453b806900da 0x19ac3808725026e 0x1c44fc86b30d5e 0x9444258561093a) (w 0x1a640c85af0fc6 0x1b41e18c8f007d 0x32c2428e22807f 0x315c4b080f301de))) (q (q (w 0x17c4038c3b51aba 0x1dd4152878d05ba 0x2343bb806b00d2 0xc2d98049001e) (w 0x3a402940698a56 0x41f462b849512c2 0x241416e85f1076a 0x1a441a88370fb6)) (q (w 0x124007877700d6 0x1dec4208003093a 0x27940c887d0801f 0x101c00780030702) (w 0x1c0401f8a7680a7 0x22e435c86c10cf2 0x1a616e833b1742 0xa7c08385fd200d)))) (q (q (q (w 0x1bec18f80210346 0x19ec33c87450d72 0x1b8c20e402188f6 0xfc64786fb0dc2) (w 0x29dc03683c701de 0x1a41e080210272 0xcec3f1884b05ba 0xfe23f83c08043)) (q (w 0x1df44f28df70042 0xc24e81ef0702 0x3d4010c053001e 0x1a65cf800880a7) (w 0x1df46fb803f009d 0xc0108053016e 0x1dec3c0800f0a46 0xc447088fd2801f))) (q (q (w 0x8600e83890b0a 0xf6461f85431545 0x3e9a01fcafd0086 0xfc25c84e10fd6) (w 0xc4414a403f8be2 0x13846008afd01ce 0x1dca027c0210712 0x76409b831103f2)) (q (w 0x95407484b9162e 0xfc3fc804f0f4a 0xaec010877d08fe 0xe2434b801d0262) (w 0x2b1c0fe81b8807f 0x1e6c12a80e90972 0x17c43f782dd0262 0x39c1fd879c809f))))) (q (q (q (q (w 0x13c2708c0115fa 0x1fbc16e83110ee6 0x1a5c010803f106e 0x741c481310f16) (w 0x261a010c00f0006 0xfe70a805b07b2 0x27e2010c0212189 0x2bf40738e111ffa)) (q (w 0x178c3d184e11802 0xaec128877d019e 0x843fb87e3106a 0x3c00183890d2e) (w 0x29f433e8b0c809f 0xaec3be80cf01aa 0x14e1c482170fa2 0x1ae708890115f9))) (q (q (w 0x94415280e714a9 0xb743f587e51802 0x3e9c45487e480db 0x2404036c06d08fe) (w 0x1df461c80430972 0x2361c486970576 0x2bf4021803f0969 0x1df4036847f0972)) (q (w 0x14c04682bb00d6 0xc1c486970042 0x357201fc04f001e 0x1df4027c837019e) (w 0x1f6c48282bb00d6 0xe2434b803f0fde 0xfe0108003001e 0x12dc02d84110619)))) (q (q (q (w 0x1e8c27081011d3a 0x255c3be80cf0bc6 0x30e400480430972 0x20d4423825121be) (w 0x741c487f70fc6 0x1b606780d480a7 0x35cc480805b1d39 0x16d43f284e70f22)) (q (w 0x1a0403687d10fc2 0x11fc82287050dfe 0xe2425c89570efa 0x24661c82d2811b) (w 0xe2404680b18086 0x357446c879a811b 0x255c3be80cf1e46 0x168c3b98c390086))) (q (q (w 0x20cc3ed890504a2 0xfc029808d0fde 0xc00783890042 0x10bc72c89bc8043) (w 0x148c7c78a8d0012 0xc007801d0042 0x862c289a4801f 0x364007c00f0ef1)) (q (w 0x14e2d7881a807f 0x3cfc4f789d1088d 0x38dc10285cc811b 0x27f485089df1b02) (w 0x107c7f540c59ada 0xc5c04680c5090e 0x1e9407485c4811b 0x1d1460787f90fca))))))) (q (q (q (q (q (q (w 0x351c10c83210d76 0x137426d854d0fd6 0x31625c89ef09ae 0x11342048aff0965) (w 0x844cc86550a2a 0x32e48d85850ba6 0x295c06acd5d0f19 0x1ddc06587752036)) (q (w 0x3c046878b018a 0x23602481310006 0x8b43af40c59082 0x1ae46d0832302ca) (w 0x29543cb88eb01ce 0x33c1288f331bd6 0x31440a87d50c96 0x23401f877d0eee))) (q (q (w 0xfe001800f0092 0x135c577832d165d 0x8246a3408d8a46 0x27bc26b854d1692) (w 0x108c72c8384818b 0xc5a065c523142a 0x2dc1058d6d018a 0x562062c0cb0a46)) (q (w 0x3e8419b851506da 0x36629184db14a2 0x1fac2d08d310e31 0x1b8c82940ed8262) (w 0x22c0c986b90142 0x2476285a10ee6 0x10bc04680ed1ab2 0x31406c8b2f0822)))) (q (q (q (w 0x2dc3be8df70196 0xc01f80490a46 0x119a045c00f0262 0x23ac3718e0d09d2) (w 0x1f54325842d0d72 0x36459784110116 0x2dc3be8df70196 0x3c01f85230092)) (q (w 0x1a5c573403f8006 0x9545fc8fd08093 0x136c46f8e4b096a 0x302a045c01d0712) (w 0x242062c9ef11ba 0x31457e804307ee 0xc007803f0712 0xfd41e8400f8ef2))) (q (q (w 0x40d4007403f8686 0x39fc85840918262 0x137479b80d98292 0x3c0488131028e) (w 0xe2405840ed8006 0x51c26e80d901da 0xc00780910262 0x382c4b18a2c801f)) (q (w 0x3af2048c5291646 0xa940f540b1801e 0x165409c40d98eea 0x3b664981f9026e) (w 0x331c80d8d5d1095 0x25cc2158c450186 0x7459188a70012 0x14f42e740f18fc6))))) (q (q (q (q (w 0x261419b8cc10a9a 0x3d60808ef9084a 0x41e07a8a8d0011 0x49600e85291c16) (w 0x1d9c3318b471149 0x61435c80f311d6 0x3b82094c2510642 0x142c32283a10afe)) (q (w 0x1daa099c74d0e0a 0x14220a1c22510a2 0x23dc37d85050266 0x17c33e86790d02) (w 0x50c333865f0152 0xb7406788430b66 0x1f8c14f82a31096 0x614077812880bf))) (q (q (w 0xb743f182a300be 0x4944258d5d1096 0x1df406785e30f46 0x16a448a825101e2) (w 0x1fdc41a88430fc6 0x2c47b585290a56 0x1e4202fc003001e 0x7429482db020e)) (q (w 0x3dac7f440f19c16 0x42083c00f00be 0xcbc4a886d30baa 0xe1c1af839f09aa) (w 0x21743808629208a 0x1b042f986ab0dc6 0xc7c47686b90d7a 0xef424e852b01e2)))) (q (q (q (w 0x3643be847f0c76 0xbd41c340f18a52 0x34d437f805b208a 0x1b612880cf00da) (w 0x3643be847f01e2 0x26ac44240f18a52 0x139c07a8ef90d72 0x2aa43cd80e711d6)) (q (w 0x1f6c1288f332132 0x2452092c0d90262 0x41c3c2812501e2 0x1ddc06c877d1c16) (w 0x2c402f80031ed6 0x3ad2078c00f0a52 0x1f92083c00f1ed6 0x1b623f88fd00da))) (q (q (w 0x41c036804f0fb5 0x1ddc06c877d01e2 0x2c47b5852900be 0x1674423404f801e) (w 0x13c7aa405f9086 0x13e0989035001e 0x1f4c404901b03d5 0xb7c15084ca81b3)) (q (w 0x1ab437d89a7208a 0x219c33d867906b2 0x3a47998f0711f6 0x3d2078c0cf08fe) (w 0x16c13b40f59c16 0x20e41e984b10672 0xcd41be83ed09ca 0x17c480d855e820f)))))) (q (q (q (q (q (w 0x3c43ca80f51016 0x2406c877d08fe 0x1f4c1288915151a 0x2c400e85291f16) (w 0x201440487e70006 0x40d40278801001e 0x13c4028b8d0262 0x249c072404f801e)) (q (w 0x249a06cc4e7062e 0x3c60bd8009069a 0x3d621484e709dd 0x36607a834f01b1) (w 0x1c142fd868101d9 0x11fc8228b41141a 0x3c7b540ed85ba 0x1c1448f8ca681eb))) (q (q (w 0x30c30583c50bd6 0x3354523817b039a 0x10a423c8927054a 0x7409083490eea) (w 0x249c83885ea824b 0xce420884b90bde 0x119423185090c4e 0xf1437587050e7a)) (q (w 0xdd466a80cf039a 0xc18b800f0fa2 0x3fda099c47f0262 0x412a0a1c34307e6) (w 0x338c77f86090176 0x2ee48083ed130a 0x1194286843d0a11 0x1bac382814d9216)))) (q (q (q (w 0x33c07181cd078a 0x4cc3ba82a519aa 0xc5c092877d08fe 0x4c4007849d0c76) (w 0x25ea092c003003a 0x3114433800907b2 0x30c090847901ce 0x30644268b648267)) (q (w 0x291c09989cb008a 0x64600e81210852 0x33c23f87b72089 0x1fac04080688347) (w 0x7453b82030e2e 0x2046c24069819e 0x12cc21784230012 0xa9400e806901ce))) (q (q (w 0x1dca034c4b908fe 0x1df40d18069041e 0x4943ba82a50322 0x1e2c07a80b1001e) (w 0x35a034c003009e 0x291c3e7879b0186 0xc098842901b2 0x3d4058804f001e)) (q (w 0x3c206bc0690fde 0x1e6c2738b9f1e42 0xc5c06b877d01c6 0x74027813119aa) (w 0x1f6c3f780030162 0x35e07a8069120a 0x189c06185ef0f69 0x4842148479148e))))) (q (q (q (q (w 0x684240862881b3 0x1a4c20e8189067e 0x323c33186d50dc2 0x383400680f301de) (w 0x1df4067862b14ee 0x23ac371885d01b2 0x41f435c86bd0cf2 0x35c2d4883705ba)) (q (w 0x20c43f787db120a 0x3c24e852b00d2 0x1e2c07a80b1077a 0xa1a034c003009e) (w 0x12e40be85090d42 0x4cc51080451a0a 0x11e41528a470186 0x7409087750852))) (q (q (w 0x1a4007812a81af 0x24f43c340d981ea 0x2c406b877d01b2 0xc027878b01ea) (w 0x3c034888900d2 0x226442887c680d3 0x55439881550262 0x3c05880692072)) (q (w 0x35e7c580698262 0x366034800f2039 0x34144269085172d 0x11dc0998a21008a) (w 0x2dc09083490852 0x16744038915003a 0x13c40080d701b2 0x1a400788050006)))) (q (q (q (w 0x220c02d8ea881df 0x240426f83430286 0x182c2f540f18972 0xce4493907102f6) (w 0x335425980e711f6 0x261402d8952824b 0x10bc21182ef0012 0x492095c01d0822)) (q (w 0x1382078c7d301e2 0x1e5419c83d507e6 0x4e4783846500b6 0x1c1437d86810dc6) (w 0x49623f84b9208a 0x14240048b9f1f61 0x19e438b86fb0102 0x49425980e714ee))) (q (q (w 0x11fc067812b01e2 0x167440380ef0efa 0x20243f3804f122a 0x1f4c400800f100a) (w 0x36400e806901ae 0x21441c5404f8006 0x13c44c89150b3a 0x1a4402880101b2)) (q (w 0x3aea027c00f0262 0x1a626b84d913a2 0x246c22985971e85 0x2b5c3cf40d789b6) (w 0x3be7e78f4281b3 0x13c00184db1ed9 0x2d5c18f40f1801e 0x28b42268394824b))))))))) (q (q (q (q (q (q (q (q (w 0x24670580911436 0x2443968d5d1231 0x406c4aa812505aa 0x3c02780030eea) (w 0x3c40980f101ea 0xcdc104815a8123 0x3dba078cd6d1286 0x27f432d80f10b22)) (q (w 0x1262078c4db1c7e 0x27cc6b685030476 0xc5c0788d6513de 0x244027800f01ea) (w 0x3c40981310006 0x224469a40918ef2 0x25543bb825118f2 0x1dd423c877d2036))) (q (q (w 0xfdc7058c7b05a2 0x13c00184db0122 0x43944c940f181ea 0x23ac2ce81650d72) (w 0x3ccc6f587870332 0x1dd4067805f054a 0x3c443d877d0eee 0xc048852901ae)) (q (w 0x35e027800f01ea 0x214432d80e502d5 0xc26d80ef1f9e 0x13c06b8317001e) (w 0x39607a81310122 0x3a3203cc0791341 0x285c28940f19fce 0x3c424c83431a3e)))) (q (q (q (w 0x27dc03c816b173e 0x3bdc077831701ca 0x3c09884db01ae 0x24400e80f5009e) (w 0x255406a40798006 0x13c3ba87772036 0x1dd206ac0f500f2 0xa9487540d781ea)) (q (w 0x2044a940e5a0ee 0x146c0b58b9f0012 0x359418b89ef10a2 0x3c2077c01d07ee) (w 0x662034c12100d2 0x1fac101816101d2 0x1b54240833e81e3 0x1044647890b08ce))) (q (q (w 0x39c70684b3001a 0x80c31588eb0dc6 0x232483e82dd0d72 0x3c426e816100be) (w 0x1a43be80cf01ca 0x1e406a80ef01ae 0x3c001852b0262 0x2441de80f5009e)) (q (w 0x32d4739405f8ef2 0x51c26e80b10292 0xc027805f0262 0x149c1888dfc8007) (w 0x1f5202fc003009f 0xc02f87dd0b56 0xbfa02fc0031022 0x10042558b6904fa))))) (q (q (q (q (w 0x39f4028837b131e 0x3eb2028c5d30b0a 0x3740ae40798006 0x8cc11c80b91e96) (w 0xa0409880510432 0x113c02f809f14a2 0x16142b7828d1bfa 0xc2938995036a)) (q (w 0x9bc840405180f2 0x139c588817b0466 0x149c6fe828d00a2 0x204402f809f0006) (w 0x352425140518006 0x2ab202fc7ed10b6 0x40f203cc4c105b6 0x157419b87c10796))) (q (q (w 0x30b445b8389180a 0x2462938b830b0a 0x1e4404880df0ef9 0x1f6c3f187d900f2) (w 0xe241bb8995036a 0x2460278527116e 0x1f3c41580790f45 0xb1435586b9047a)) (q (w 0xf2c2ae407990b6 0x104401084730666 0x2a7425280c30972 0x1acc33586f3026a) (w 0x3dc71c82c50efa 0x30b41bb8995036a 0x149c45b8b830b0a 0x38ac5e040b184a2)))) (q (q (q (w 0xafc1318181030e 0x1aac0bd889f058a 0x9bc35c823311d6 0x2c44158825047a) (w 0x13c048825100f2 0x6d41bb83890eee 0x37f44ca8d57116e 0x13e02880030a4e)) (q (w 0x3e62028c0fb0fbd 0x13e02780798006 0x3d8a048c9db0ee5 0x3d3a027c04f0006) (w 0x3e5413c40b18006 0x1aec35581030e8a 0x10fa05cc2dd0d72 0x3a84019835d0732))) (q (q (w 0x1d0c54e864d0a16 0x1acc35586f30e02 0x3dc7de831113f2 0xb741de882b1d2a) (w 0x1912019c7f71096 0x1aac3a282c31612 0x390a06ac6b90d76 0x10c25a834b01ce)) (q (w 0x19ac3a186450972 0x1f8c18d86b30d56 0x3545ce8ba10622 0x15bc2bc857b036a) (w 0xb743b980330712 0x20f43fb884b0b5a 0xce2b080030a4e 0x1bfc42e8abd0c49)))))) (q (q (q (q (q (w 0x18fc57b857b0a16 0x304424284830b66 0xf9405440d5897e 0x142c31285470a8a) (w 0x1d2c3a4870110ba 0x16b42d9821901aa 0x35625f8c110906 0x1d143808af70a15)) (q (w 0x35419186bb0d82 0xb941738483090a 0xc441ba89611822 0x1dcc2f885b3097e) (w 0x2206ac7f10b5a 0x35e00e86f90696 0x358c3998f7508c5 0x1f443be8f77019e))) (q (q (w 0x3f8c3c940df86ea 0x37c1a580d7204e 0x1fb41c483110fa2 0x17c42d6877301aa) (w 0x158400187f90fe2 0x35602780b10066 0x2dba06bc04f0f19 0xc40e88c910556)) (q (w 0x232c56380b912c2 0x17c407b84bf1f7a 0x14b447c40b985ba 0xa9483e84950d72) (w 0xb742f888250fb2 0x2e676980b881bf 0xc06b8faf01be 0x13c05880330ac2)))) (q (q (q (w 0x39c2e240df81aa 0x10ac37c89bd0fd6 0x1b43be834b0012 0x1df2036c01d054a) (w 0x12e460088bb1852 0xb0c07384b512fe 0xb74320874d0cda 0x6d403687e51baa)) (q (w 0x15bc2bc857b0622 0x37c365803b0712 0xc293803301aa 0xce3c080b1009e) (w 0xc7bf80b910fd 0x85400e800880db 0x1b43ab80b99f0e 0xc2938f711f12))) (q (q (w 0x1e040198561009e 0x13e00189b30067 0x3ebc02882a500e1 0x35c16e804f0be2) (w 0x103c00180331eae 0x3f22019c0030066 0x1e9c2018b2b07aa 0x3c4c0518655040e)) (q (w 0x3be2027c1c50b0a 0xbfc226811b023e 0x2c4401085151376 0x231402784cf1332) (w 0x22dc76e8d57185a 0x149c2c28dfd132a 0x863c680330006 0x1e2027c875010d))))) (q (q (q (q (w 0x42ac04540218042 0xc0108f6280db 0x1c626e80428043 0x406a03cd015063d) (w 0x3dc26940879f5e 0x5ac38a811903ba 0x1454312840906c2 0x1464355874510ba)) (q (w 0x1af425c8441074a 0x1e423c86b90d76 0x21c47e8b9d12c2 0x15842d985030262) (w 0x132045c2dd0be2 0x22c3bb404d9d06 0x8401980030f16 0xa9418880508117))) (q (q (w 0x1dcc02684b912c2 0xb744088df107ee 0x22c3c585f10eee 0x3d8c01080330006) (w 0x1442010c7790006 0x9ba019cc971b9e 0x1cbc2ff408b9c76 0x14945998c308147)) (q (w 0x30b40ca833681ab 0x35437b807b0682 0x17602e84f881af 0x3f2c2c28b4f0ab9) (w 0xe1c25c8dbc81bf 0x1d1c03640e5a08a 0x345438e896680db 0x12e432140ef87ee)))) (q (q (q (w 0x17ac29285ef064a 0x1d14160824d0b86 0x22a078c4290d5a 0xcc7ee408b93aa) (w 0x25842f782ea8067 0x3ee315877c81eb 0x35e061805b01ad 0x26143e086091331)) (q (w 0x5ec1198e931d86 0x2acc6b6411993aa 0x3abc7a3411b899e 0x8cc1378774823f) (w 0x2c4432a817b05fe 0x3abc3b985850052 0x274c32540299022 0xb5418f4125854a))) (q (q (w 0x1c142f786c31ade 0x2b741ec838710d2 0xa43be847f024a 0x3d2c2c2877319a6) (w 0x142a014c8111d5e 0x1bf465e8ce7011e 0x130401781d90d76 0xc043402f85b6)) (q (w 0x216c0458ede810f 0x1d6401787908117 0x4d406b8136805f 0xc7c117832281af) (w 0x22c06b86790d72 0x3ebc01480d5010e 0x21e0018d410042 0xba06ac2390735))))))) (q (q (q (q (q (q (w 0xa9448287d90232 0x3542b081f1077a 0x1743ac402f8b0a 0x33c06380cd0d86) (w 0xe1c4338a3f0e0a 0x17623f8add07b2 0x1743ed8e0f0479 0x161404580d5005e)) (q (w 0x843bb8faf0052 0x21c3be80031a82 0x11fc152892c8053 0x103c7ad80510b4a) (w 0x4c4043877d0052 0xc01087771f5e 0xc7d78131062e 0x2eec1b78f9a8053))) (q (q (w 0x1614559811b13fa 0x2ba41cb8dd8805f 0x318c4a3851b1fb6 0xbc40883f71376) (w 0x840018029099e 0xee42cf89328053 0x33a471989ce810f 0x16c12681b50dee)) (q (w 0x1aac09b82c10586 0x80c35c80c30cf2 0x16f4051408b863e 0xc8c784883b182a) (w 0x19f433c885d0d72 0x1f046cf40a3854a 0x16c37b8341066e 0x28c09a81370186)))) (q (q (q (w 0x21c44987571cf6 0x1d5c04582d505ae 0xdac15280f71126 0x207c49e87548147) (w 0x4c47b980a30efa 0xc1b580210f16 0x782051c77701ee 0x194c73d89df022a)) (q (w 0xb5404386551b3e 0x133c44987570116 0x17bc15a8e4a8117 0x21c42e86531cf6) (w 0x29dc101867d05aa 0x133c045877d019e 0xdac07b82a50146 0x3ebc014875710fe))) (q (q (w 0xc01087770f16 0x10a406f40298f1a 0x22e07382ce810f 0x1df46fb847f00ba) (w 0x78c06e831f010e 0xbc3b98a631e96 0x3abc08f81250b0a 0xc3bb878b1022)) (q (w 0x432017c0210052 0x16140358e111656 0xbc7cc83890db2 0xbe01080290006) (w 0x1e1c49e831106d5 0x1b643be806d1ee6 0xbc3ab87c91126 0xa4001878b0262))))) (q (q (q (q (w 0x16c2b1402f8042 0x12e44f780b5106e 0x30a43d280e7021e 0x4c421b82751d1a) (w 0x29da02ec389003a 0x1f9415286770446 0x1b0c34086a90622 0x1f92036c0e50e0a)) (q (w 0xc4402d87eb0c56 0x20dc716896700e2 0x1dcc02e877d00da 0x167c2d683891092) (w 0xbc41f8f4d1e92 0x84001878b0052 0x14dc27b40298eee 0x23c407b80290c76))) (q (q (w 0x94a017c7770006 0x1a7c0dd817112aa 0xc432e80010d2a 0x1aac13c82c30156) (w 0x33b486386b90016 0x3d2c1888125173a 0x158447880f7005e 0x20448408eaf0f86)) (q (w 0xb7431d80210006 0x2a2005c7770052 0x18840478ac703a2 0x1bf45d0864d0a16) (w 0x12fc44b80890d76 0xa941548edf0fb2 0x1dfa017c2dd0556 0xbc5ce86bb0112)))) (q (q (q (w 0xb7409890d30b66 0x1dcc3c583110476 0xc3bb802921a6 0x1aea017c0210262) (w 0x3a42018d07d0112 0x2efc45d8a4b073a 0xa9415487d9097e 0x17623f82dd0556)) (q (w 0x240c3ec881d015d 0x15a02ec47f00ba 0x17441187db120a 0x1dcc2b0878b0622) (w 0xc3bb802921a6 0xbc3be85b30262 0x3e74454805080af 0x26cc7ad840f097e))) (q (q (w 0xc017877d00ae 0xbe3bb802905ba 0xfdc01990951b49 0x3804863403380f6) (w 0xcc3bf81312036 0xa486987730622 0xbc09880030eee 0x3ecc5d040338016)) (q (w 0x1ab435c82790586 0xaac15282a9014a 0x33b4004867b0cf2 0x16c03e8081112a) (w 0x26cc7ad80ef01ee 0x84005802f0066 0x434c3b982dd0c76 0x4c400187770052)))))) (q (q (q (q (q (w 0xc44018836a8017 0x434c3b982dd1ee6 0x21fc09887770052 0x84001800b1efe) (w 0xdac1528240805f 0x21fc7bf802f0622 0x4c486987730016 0x2e01487770006)) (q (w 0xbe05a805b026d 0x1142f584b91531 0x80c14280e7049a 0x122c47640318852) (w 0x271c5b4847909c2 0x30c66b8a0f143a 0x4c421487750062 0x1ae435588eb05ba))) (q (q (w 0xc65ce86bb0e8a 0x36ba019c08b0405 0x12e407a405780b6 0x1dd47468009054a) (w 0xe2400e82750696 0x4d40738a7c80bb 0x407982c280db 0x94c34e869f03a2)) (q (w 0x2dc403680c7019a 0x1b0c340866d1742 0x24143eb80e50e0a 0xb7415582a50552) (w 0x15a000c3890ac2 0x29dc2db806d81ce 0x19e438080e50fb6 0x45ce86b90d82)))) (q (q (q (w 0x2c4188805d0efa 0x2c3c582dd03e2 0x601087770052 0x1d945ed80e71671) (w 0x275a02ec3fb07e6 0x10bc86c877d00f6 0x29ac25c800901da 0xe24417805d15fa)) (q (w 0x1dcc75785ad003a 0x2c3c582dd0002 0xc01087770052 0x11fc2d280328003) (w 0x2dc83e82a50efa 0x14942078f9d00a2 0xc098878b0002 0x2c3bb802905ba))) (q (q (w 0x5947a940018042 0x4e407389411b42 0x1df433c8df70406 0x4945ce80310d72) (w 0x420475787730622 0x1ddc01482dd0006 0x409880210016 0x3a146d185c88063)) (q (w 0x2bf424d8d230972 0xe241fb8e2d13f6 0xa43bb80030062 0x409880210016) (w 0x1cc07d80508063 0x16c0408009178a 0x2044077803b003a 0x401885251366))))) (q (q (q (q (w 0xb7431d80210006 0x600587770052 0xd2c073802f0011 0x1c04072877d04ea) (w 0x41f435c86c10cf2 0x1ddc7b9831106d6 0x224c3e480210052 0x43ab801d1efe)) (q (w 0x3c2017c00b0006 0x29da018c27501ce 0xc43be862b00da 0x41f435c86bb0cf2) (w 0x3dfc017831106d6 0x43ab87c91126 0x1ddc01482dd0016 0x63bc80210006))) (q (q (w 0x12fc1d189691449 0x8678580008017 0x39cc3c383f90339 0x167c2d687730292) (w 0x4c40108f4f0f06 0x1002000c0010006 0x16144578c6d0c1e 0x24ec10482488007)) (q (w 0x37e2010cdff06d2 0x1ad40bd8239174a 0xa62a58dff06d2 0x10040ac84891bf5) (w 0x2aba014c54b0052 0x148c0258fa11756 0x31cc687402f8f12 0x3bec01081ad02b6)))) (q (q (q (w 0x354c4928dff06d2 0x155c4db40318a96 0x1462f0901e8067 0x176151822b0645) (w 0x2e4a036cc8f0da1 0x31a2038cf59091e 0x1c425984b52122 0x4144628817a80e7)) (q (w 0x12d2040c2ad0c06 0x77c1bd408795de 0x2267d289951e36 0x3662045c48f1a99) (w 0x23e214860317a6 0x152c00185290051 0x5f42088ccc8053 0x2df429f846f0186))) (q (q (w 0x3efa051c551068a 0x116c2c686350246 0x183c8209047083e 0x29648083371616) (w 0x29445c38a51164e 0x1b1422b81628153 0x2ae20f893908e2 0x2ae0558d8913d9)) (q (w 0x5a428c816d13dd 0x2c61708e66815f 0x11c423a841f19e9 0x11e40578e02816b) (w 0x48424489a8815f 0x1c1402d89b4816f 0x12e422885091e56 0x11e400e8133008a)))))))) (q (q (q (q (w 0x10a452380c30242 0x31e1838914808b 0x4206ac3050fbe 0x26f436a83570822) (w 0x39c64787911802 0x4e409b8d73019a 0x1c1437d86810dc6 0x14ac06a838901ca)) (q (w 0x1f5c3f1877d077a 0x1f92008c503060a 0x2f43c8899d075e 0x3a741a688cf021e) (w 0x3541c4898d1b5e 0x1f8c3eb801100b6 0x140c00e8131060a 0x2f606387848023))) (q (q (w 0x31e1778f750a11 0x177407384111379 0x3e3c0fd851f058a 0x365406340cd8ee6) (w 0x16dc33c86fb017a 0x443be80cf0a06 0x10c25c8b50818f 0x36bc1a683d901ce)) (q (w 0x16c05e898d1b1a 0x1df400880cf018e 0x31e29485408023 0x27bc23c89bb1ea9) (w 0x31c19c834308ca 0x19a447b88a502fa 0x36a406785b70cfa 0x35600887810efa)))) (q (q (w 0x245406d83f701b1 0x33c52183070f96 0x31a06bc7811b52 0x2294232817d0672) (w 0x35c33e866911ee 0x443be8da9019e 0x2bc49740c781aa 0x443c080d5018e)) (q (w 0x1e6c16f8684815f 0x39c0808691134e 0x104400984b70312 0x1ab406782ef08ca) (w 0x22940cf88f70cf6 0x34d42db867d0cd2 0x1384a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,9335174030111172001937),(5,4198810400709563766922617561538582),(7,9150643533478849101855),(8,2765606861916789549523436499808709140810039327),(9,11249908927074504615469637714978408796658907078738060752707598),(10,1121523315909451977),(11,1058472920454586482),(12,15032918049),(13,14161666199),(14,14698537099),(16,75264524642100070147481744),(17,106113476518027),(19,9298212941231439978587),(20,76473745654668520271782003),(21,76473450479741741410123921),(22,4612122900030191558685),(23,75264524660127114785833074),(24,626472924403044519169104150642),(25,9187564043225643221106),(26,1414163272303001611),(27,19109802627395240610011181250073182240),(28,19109802617489906538005272892369387551),(29,8486520207832595775662),(30,66498631651092862805975184),(31,1040445326933696657),(32,1058472920454709362),(33,1058466873409659014),(34,571994494771501847447356047391),(35,1058472921126355058),(36,72846304040973788767707338),(37,1085496717980836020),(38,40047557459937898337490874703765004320),(39,299484708531952886833202183952908365717638),(40,40712211953318274462248969795362013298),(41,138552290541615),(42,70125962543784709300363351),(43,1058466322848104463),(44,711654509138894875),(46,11806425149669825126432),(47,856722215074999740898906423327),(50,927828394320977935),(51,23112760260770772661238221772779503024629979996192),(52,8523409192380924551282),(53,9335137998014544208072),(54,25390246441298027364966406),(56,76171514199764863985311859),(57,5111783787106236708159583228739699),(58,626470506293101325034971873386),(60,37783211994006760236449824),(61,1085496716705767610),(64,76473745654668521144508530),(65,936862535503962271),(67,76171182131347190535766170),(68,9335137998015013798062),(69,9298280541962410467443),(70,343045836792535510081774765780566616981618),(71,76473745654661923806494834),(72,442414),(73,846816880043695580120248672326),(75,66498631664601462463430801),(76,9335174025161289031864),(77,66800826086393288456257672),(78,9187577556224219463794),(79,139104395567159),(80,1058472919313989746),(81,616563963000163946005651013687),(82,42041886268587288869232917222859997370),(83,626472924402976964624937893966),(84,5132066194896352052690998905012410),(85,5111783784083626957172986143670387),(86,7140022266452615480466820164960288),(87,2765610947299136023845782176949986200486412319),(88,309503448117044201690358833158),(89,53174251895117464725847500555589107744),(90,8523382169133892862102),(91,9187518998432672448654),(92,9298240006267967594703),(93,626470505739649470926513684594),(94,1917121),(96,66497856869814173953056908),(98,8523409193480704614602),(101,71032915284526946693070962),(102,503670080008732021037929577156183610245159),(105,8671010164365583343730),(112,9187460451637516640371),(113,26296534919090934823247901),(114,871580820129416288927610495008),(124,1824007880823758854),(127,707150362641645626),(129,3383643),(130,9298239996920775581789),(131,40047435733292929892423957012279459871),(136,18136064199188913963876374),(137,1035947225468428422),(139,856729468851143229779579912251),(142,8302030243050049241230),(144,127008090284239),(147,128655343173679),(148,10505680474750054669412210551738910717909617860626),(150,1121523315238363340),(151,75264155639660753255317672),(159,1121528813870309583),(160,1062978720179241074),(161,8892371093803075444918),(162,75264524664630714949877933),(163,105563720744993),(165,94909974980581996682952735),(166,3925396681824339067981861203870366324605812758),(167,27506087995559712257204246),(168,26297162157928485549760526),(169,9298167906337228292129),(173,127008157278374),(185,222104838832168),(194,284745856294081232413839851546),(197,131956429406304),(211,76473745654661374050680946),(215,127006882013353),(216,136905573990569),(217,131956429144160),(223,1085496717980688557),(224,1040449725315268631),(227,172873631210643075453255772109392545917534736700661777),(229,1139544860841803964),(242,1966273),(246,71636972226331059042861204),(249,6369444173129812637842476311650351),(267,74961924220789191112073274),(269,517249968773450285720801619279105248075823),(270,1058459725644292241),(272,76473450479741743759220851),(282,1761313),(283,4888575760105759737261836163317904),(285,1761376),(286,792358098593123057195991621664),(289,1085494517749522601),(293,55312968343251016309014559),(298,66499000662538279307149450),(299,102816485367922),(300,1040445321497026649),(301,517287690242628605853346771535619414253600),(302,100617327632498),(307,8671010108833265868823),(308,309514329630138468605683433504),(310,7707625170669437038695704552898632),(312,26297162157928485549760538),(316,94905288935630121780789279),(319,623989789920897730672067838097),(327,1670888794243072032),(329,40047760311270734364288657925132599411),(331,119850727104539),(332,9187537021624724111406),(333,114859537981668596111482906),(336,1842038771873669164),(342,9187564043223428407410),(343,8892389116448593272946),(345,71032952232041246404968562),(348,34760011924706101771321366),(349,8892389116448727556303),(355,41875550185329618828039415127968317470),(357,1139539913039519931),(358,27505276271257128777539606),(361,1966254),(372,1966239),(375,26599578134303431016497166),(377,69823399115041720048173162),(379,5030592244737567328732507689680954),(381,3568463638731180204319252985861559943076257824),(382,12706374328358259242629283834680607572222258261511692272222240),(384,623997044324473749823011897524),(390,2620635682577669083426277507141292302430101518),(394,76171477279255116050219122),(396,8265006138415519318049),(404,9664471073),(421,8670956121173276352647),(424,963883583713894534),(425,5111707018196975146580953457221654),(436,1121528813870252208),(441,4766938253766190357717882698653718),(442,9150449853955188408377),(444,1121528812863414441),(445,1139543212648005808),(448,8892389116448727556210),(450,71032915243979706371031154),(451,12987052816778589241376),(465,309514329630138465305336471574),(468,1121520566324584562),(472,8117553798961654112403),(473,9298167925029865488417),(477,9298244509318241714317),(480,240186967199484584104573526038),(482,8782716688776668839248514517295126),(495,41875103893066900871162440650368221206),(501,1058472921126330575),(503,75264155635160452833616006),(504,1013428127551463581),(511,1121520013012082833),(514,11807033199941621514272),(531,117112149532786),(534,6490995069909336106780441988153376),(535,120410684416114),(537,8080637785666051260531),(541,1967611635298177712997310776205334),(546,17833500702891379806879758),(551,1062978719373975691),(565,34231515423619814515075923824446013471),(582,1121523315909517519),(584,616567892931486949886678958248),(585,8855419042361449373723),(587,9187564043225508806832),(592,284755831075917288663650066470),(595,94909347827387610566189106),(605,567611759483417171079223152980776848670737),(615,139103657795805),(624,121510733349021),(629,1747449987975569480),(634,12987642854858415677472),(637,9187446934790850691186),(639,131956026753114),(642,8276094731445308140653526317793302),(647,9335065930524633210995),(654,138554572914812),(657,129208120270962),(659,15436898419),(660,15705333875),(663,86062900003003136018570180637081017500199809949360154),(665,9187564043225642967215),(679,5111746634093797832068130436022303),(682,9187564044325758935197),(684,1085494518957547689),(685,113809185431598),(694,1687726),(697,8670987641972487217325),(699,9335174026812368273522),(702,626472924403049035414726246582),(705,299610809168213914324107051039),(711,1058458625931321514),(716,9298244509318241714380),(723,1670871199909281824),(731,10551929453568162258958),(732,37783101264017565484982304),(739,72846414640361890040242191),(741,71032915284523648158122098),(744,9298276029017134923869),(745,76473708761182572748939379),(751,5030634339836985275918524013617245),(753,29318849468124207614500886),(754,1121528813870096557),(755,1080987620258201714),(756,134155586650226),(757,134154512908402),(758,124258908258418),(768,61479310120983581885907971940762877992),(769,139104933027954),(770,136905641074802),(771,136905640812658),(774,71947000857817276047921273643926290454),(779,42041866001037801945564245713115914355),(780,8634071641874446803142),(781,1135041810500321395),(782,309514329630138468605683499040),(790,1080987620258463858),(791,9335137998013873062076),(804,139104932995265),(805,9150512907648506642489),(806,12987070831177367224352),(819,224853617901608),(820,3449143),(821,3514655),(822,3547451),(823,37782916774058281973399612),(826,39881261899389527615064919489227513878),(827,11806461178467179749408),(828,3383583),(831,128105185640615),(832,3547423),(833,33853944816841031007174696),(836,220455571390504),(837,3187043),(843,1085494517682487497),(845,71032915266509249380204658),(850,10588683330128273858582),(852,3547447),(853,3383611),(854,3416379),(865,3547457),(867,195168951697480),(869,1085496717980950733),(870,132503030603822),(871,222656742391880),(872,224306009833544),(875,8043645209524696244251),(881,3383639),(882,1544798451580813362),(883,284755528881373903497283764246),(884,3514711),(886,9335137998015349399721),(889,3514715),(896,3514721),(899,1022601344229814078840305811543),(900,616562451916671906465533198450),(904,623997044324473768516387455091),(906,33853944816845430664527916),(907,710640149700285549333606301718),(909,71032915284528045936205938),(911,37782326473739374294351901),(912,37783212025555599678210098),(913,3416435),(914,3449203),(918,128656686399546),(924,284755830743754298146871984154),(925,1121514519010951282),(927,11806208973589243494429),(930,3416445),(935,3383667),(964,1121525515335147634),(980,30908242691770971038228546022875070486),(991,9187564034977091125362),(992,139103053611165),(994,136904768463029),(995,128657894260832),(998,1581135),(1003,9150593984536427307062),(1013,1135012671697158205),(1035,8357145113593232685493246939848736),(1038,8043744286519219970071),(1052,1085484072322023622),(1062,14832836817),(1063,309521584070576447957808644128),(1064,132505044115601),(1065,10551947470165694996502),(1066,6420237140058287759494),(1067,1058459725644046478),(1068,9150593953747551846433),(1069,981886983817388059),(1070,3449209),(1072,596758433233301089616807788576),(1073,8265123232001669980187),(1074,1058473471284658290),(1075,29319698112917294823981078),(1076,36574286124865180886564896),(1078,616566986015693764833307975794),(1079,1121528811319795827),(1081,15705161775),(1083,1058466873409683663),(1084,1117024664621293736),(1086,9298276029016866521177),(1088,9335174025712856965339),(1091,131954280759343),(1093,86441553801713007995387935),(1095,1121523314097201198),(1099,309519467786282299260091490318),(1100,1008911880251637793),(1101,842271545871089778),(1103,11437526296992653131814),(1104,11806479192865622130736),(1105,69823509831548701609443443),(1106,93695994163116321102151711),(1107,1040455773166362759),(1108,299610809352780439751368302624),(1111,1139543212648366288),(1112,1040449725315334286),(1113,1013430877135569050),(1114,1139547609016713330),(1118,1085491219751624864),(1119,616566986015761324875837718642),(1120,2892097),(1122,1139543211977146528),(1123,139101174472872),(1125,309520072249192106574746091552),(1126,2535600816706494325583344669671456),(1129,2842939),(1130,2580767),(1131,1687745),(1133,225331384312115152915699851293),(1136,1040449725382910154),(1138,139103322218696),(1139,596758430023418982762189094944),(1140,76473192207307015183794383),(1141,3383607),(1143,2629943),(1145,26297162157928486757777430),(1147,3449175),(1149,26599578080272879938953242),(1150,309521584070535900715809177632),(1151,16624574865262352122691598),(1152,139103053766856),(1154,9150593972441799458873),(1156,131955221053470),(1157,12617969311018801094687),(1158,131955221332032),(1159,120960977133715),(1160,1139547609419415666),(1161,1589806406616612896),(1162,1425515),(1163,1917102),(1165,1139543211977171104),(1166,74959267578856266007511130),(1169,38386042735230309766337391595998986354),(1170,1139547610493419634),(1172,62871780463815627174445190),(1173,1085491219147259993),(1175,1581102),(1176,1134992872366907451),(1178,113262583087151),(1179,19647110820264355939139598),(1180,75264635322574959376261330),(1181,132505111175335),(1186,23021416385294900060815467984345680526790976036896),(1188,128657893621807),(1189,1135030266030686301),(1190,871585958248666644077842006032),(1191,1135039063399211180),(1194,123698749366295),(1195,1040453024387555530),(1196,2535585955985303265378411156332566),(1197,9298244509318241452204),(1198,9335137998015416705212),(1199,7084382987553988771984),(1200,37783211921949166198521888),(1203,1085491219147604110),(1205,1121528812326428718),(1207,9187523502581048852648),(1208,916141522391061676920597569591),(1210,113810124955694),(1211,60147638590542702428028950),(1212,9150639008432972570679),(1214,13651153631026661179442),(1215,76170591763467142023053466),(1216,136343804387383),(1218,132505379938511),(1221,129207784136843),(1222,1058466322848465038),(1224,556722723802846370701950493530135640408095),(1227,1666466560019808306),(1229,7084369466306188484638),(1231,284753715345052498620269723679),(1233,139104060407989),(1235,11585073225236054728730),(1238,124259109585010),(1239,1589803657770450986),(1244,1013430327178813600),(1245,1085491220020134095),(1246,1058466323049865370),(1247,1040455769877454919),(1248,9335137993614417010803),(1252,846816881335075775312286113862),(1254,710615365687965782955581202463),(1264,8043748803866770071667),(1265,1139534414742806685),(1267,136904298930380),(1268,132505983983792),(1269,121510196510920),(1270,9298280537014675341427),(1271,123709890977992),(1277,1085491219147604166),(1280,614088989948012807706455433376),(1281,1932094823784398874),(1282,123709823721632),(1286,29319845722916825407553568),(1288,1135044009322422387),(1292,1058466322915647686),(1298,27808651491856696322809878),(1300,127007620407462),(1301,1121520016703504534),(1303,16926990841650492131688462),(1306,9298244509318241820880),(1311,29319698112917294823981070),(1315,1040449725517127830),(1320,1139539913509396685),(1321,1139539913509298381),(1322,26296202859679909463449626),(1324,1085494518957400233),(1326,8670987639222433071242),(1335,1085491219147604103),(1339,10551929453568162258970),(1340,11879669806),(1345,1121523315976364201),(1349,1121523315372531878),(1350,1040455772629491847),(1352,1121530463808970968),(1354,9187564045424532250829),(1357,1121511768218574962),(1359,1058466873409683661),(1360,623994324019996184319509495980),(1364,11437373169657520209951),(1365,1121528814205788361),(1368,1842040971433844776),(1370,626472924513770032253898473670),(1376,98416425255046),(1380,1121528814205984976),(1382,9187564043225643262066),(1383,5050916748228279694518374927663136),(1385,9003029041347177382002),(1386,3911169165215450349574),(1393,76171514199766513923891408),(1394,9187564043226247241842),(1399,9298240006267967611082),(1401,1666466567536140370),(1405,1085497266461483153),(1406,1058466873409667279),(1411,120960977616923),(1413,9335174027361318961352),(1417,981902925864427635),(1424,8265123215508995792923),(1426,111838699131638170830815282),(1429,132506990485703),(1431,76171477279255118197964914),(1437,76473598076213430681436333),(1441,1058466873409265803),(1444,127008761258150),(1448,29319845686869884500394006),(1452,8117553798412569755763),(1453,8670983144970533838963),(1455,777500097263769101223275757627),(1457,8523377665534265466995),(1458,9298244509318174605513),(1465,27808651527870649867649046),(1468,8560329705972183711912),(1469,1139544862318362829),(1471,75264524660127114651353202),(1472,1085496718383489169),(1473,1085496717980852429),(1475,136903762043084),(1476,71032730754029767500349595),(1477,1121523315976560841),(1480,9298280537015010918515),(1481,76171514199764863985320051),(1484,1085496718383653069),(1485,1139539913106604205),(1486,11806479192865622130720),(1487,990912325082046578),(1488,11806479192865622065184),(1489,9187564043226314375342),(1490,1139547610493149365),(1491,57123921881760154756759566),(1492,1121515066753458290),(1495,1139539913106366621),(1497,9335174030110903435433),(1499,7084346957107501006992),(1500,1121520016703463627),(1503,309514329630174497402702397472),(1505,616566986015761318276620468338),(1508,5050916748228279694518374927654944),(1509,9298244509318174679241),(1510,139104597278893),(1511,75264524660120517112094834),(1512,130306826453197),(1514,1008925627905630408),(1515,123159866687693),(1517,986403230916870298),(1518,76473745654662473360932978),(1523,1044962122311327951),(1524,15033958433),(1527,8302021239149329752179),(1529,921139219441970303187357958226),(1530,9335174025712856998109),(1533,9335038907277064642675),(1534,5050916750045727257143868984533199),(1536,986399382491603098),(1537,12885696545),(1542,123158188392481),(1544,36574286124867380446691360),(1547,69823804979453883109982376),(1549,1058460275534192779),(1551,986399381619105906),(1552,9298244509318241714379),(1554,1058460275534569670),(1555,76171514199766512648708300),(1557,8523382168583667310797),(1558,1139543212648243404),(1559,37781108803955435071840278),(1562,27808651491856696255627278),(1564,1040445326933483655),(1566,1044962121035858055),(1570,1040449725315375251),(1574,100067437764751),(1575,1067469673812541582),(1576,1121530463137489065),(1577,12618090910408166268950),(1580,792357794553666578273781809182),(1581,27808651550416138681237526),(1582,792727004046802990),(1585,9335137988668561154249),(1586,1139547609419415733),(1588,76171514199764863649734771),(1589,9187564045425673248975),(1590,9335174031760506552529),(1593,1085495068377948360),(1595,75264524574546076341108918),(1598,9335174030110903509197),(1603,14020088505352482938909),(1606,37782916774043986778521632),(1609,1747432393037717551),(1613,1139547609218121885),(1615,124259378307186),(1620,120960977551507),(1621,9187564045425740357849),(1622,1044962122311000233),(1626,1013430876330262673),(1627,71032915275520298536501362),(1628,1058469622188712090),(1630,10551947455322220896270),(1631,1040448076048335047),(1633,1008893188419747873),(1638,5050894460773731803735194545209366),(1650,8523413684433464967302),(1656,1040455773166624934),(1659,69823804979453883109982342),(1660,9335174030111171772494),(1661,544759813427198308464242081834),(1662,111829918476942290041921591),(1663,72543814313632103021019278),(1664,11437499272096421175334),(1669,127008760782983),(1675,1121528813870399654),(1676,1302574),(1677,1040445877024710791),(1684,138544975421531),(1685,131955221282874),(1690,26296202859679909463449614),(1691,7600923336362504347663),(1698,1139539913509036205),(1701,1139543212648366256),(1702,9298280541962477576307),(1705,1139547610493157490),(1709,1008923428546789520),(1710,309519768837001462063827255318),(1714,9298244509318174744777),(1715,1121528814205984944),(1717,1139539913509404845),(1719,1139544862318485692),(1720,1139547610761887925),(1723,1139544860908757149),(1726,1121523315976298665),(1736,1013423729169260689),(1737,34760011924705551143452694),(1738,136354474958935),(1741,8892344068353730928655),(1742,623997044324487282064853745838),(1743,1139539913106628796),(1747,9335137989766931775669),(1748,1581110),(1749,8338910223695174844530),(1751,1058466322848104590),(1757,9150598488137800417440),(1759,8707921672960638042284),(1760,1058470171138973835),(1762,9298240006267967209642),(1769,117658348609675),(1771,1040455768535589002),(1774,1099007517198532722),(1777,8670987648570161209459),(1778,136903225057464),(1780,71032878391039350506381512),(1781,11437499272096421175318),(1783,3039519),(1784,15705358383),(1788,75264524642109965081100456),(1790,626472622171607639805522198643),(1791,1121528813870252205),(1792,117659959279639),(1794,1916975),(1795,1085495067438088337),(1796,1067473522573025395),(1797,9335169526510470668403),(1798,11437373169657520111647),(1800,9335137998014544224463),(1801,710595718614070529746301829142),(1802,581898014790542441863391010931),(1803,9187564045425672847533),(1808,837769598262911122),(1810,8560329705972183736494),(1815,1121530463808970936),(1817,1139539912234213546),(1819,1085496717511073962),(1820,284753715308100463677694885914),(1829,1013430876934668495),(1830,9335110967620351402099),(1831,129206643695786),(1832,224307486441571),(1834,1121528813467697312),(1842,1085495067438227601),(1843,17833574498879822037737478),(1844,1085491219147391136),(1846,1121528813869989997),(1847,1121520016233693344),(1848,1121520016166224029),(1850,9335174032310597722319),(1856,9298167939323516395550),(1858,1085495068646301872),(1859,9335174027912148689113),(1860,1058466323519627465),(1861,129206173704365),(1863,1085497268072161425),(1867,13651113095329869389874),(1868,1085494517682217105),(1870,1058466322848489614),(1876,537320986753730234229943689230),(1881,1121528812259319953),(1884,86867257516055),(1886,1917134),(1890,16107814959),(1896,9187564043226247192749),(1897,37782289463144991374442527),(1898,1121528813870317752),(1899,215421213946507966182341214239),(1900,240186664156269352916145717279),(1902,9335169526510873321587),(1907,113643491624268673533354039),(1910,111829881506892948957519927),(1911,9298244509318241558704),(1914,1139547610090717298),(1921,708167596529302768272017711126),(1922,1085494517279613073),(1923,10551974491763392094230),(1926,1139547609687761010),(1928,1966127),(1930,1687599),(1935,9298140900131283918875),(1938,708167595791243854139286085654),(1940,1058470170803527819),(1942,86446239585456102966550550),(1944,1040455771018895529),(1947,1966286),(1948,9187537018878160076914),(1949,11585046203638290464813),(1952,8265123235304366096417),(1959,1884366),(1962,1966314),(1964,76171514199764863985188979),(1968,71335294263840300300902575),(1969,1966310),(1972,11585118260681968443421),(1980,9150593986731289845789),(1984,1139547609688113333),(1985,287236849089221411937397956634),(1991,8670987648569691291822),(1996,1917158),(1999,126456319918127),(2000,1058472920589369458),(2004,1884207),(2005,1884334),(2008,9298023790046486437952),(2011,1058470167649075334),(2013,37222846517228019213326998165016182928),(2018,9187577559523358728417),(2022,8670956116774760267930),(2027,4766908538978287230469930816168050),(2039,1040445326731919498),(2041,9150593986729276547159),(2044,1531950),(2049,15828288263189386944582),(2050,8117553800061971415155),(2053,15705161921),(2054,616566985868164852638690050230),(2059,1932094823784398922),(2061,136352328237113),(2062,128656686448704),(2065,1558366973212639306),(2068,27808651527885493341773846),(2070,1139534415279677597),(2071,123155906691105),(2072,9298140911124588765262),(2074,123158188507169),(2079,9187564032779678744752),(2082,12987052816778924843040),(2090,36574286124867380379582496),(2099,284754017687187866718277197846),(2105,8043708259925788049435),(2109,123159127523375),(2110,96718677800160054364004384),(2116,1121523865665241272),(2126,9335137998015349252265),(2129,1121528813870227632),(2130,277331515939620290400600293420),(2133,1058466323519627468),(2135,75264524664630714949877934),(2136,105562780213279),(2139,916113412467674390415538610231),(2144,71032730763038616022532234),(2145,136903090692231),(2149,9187491972435854737441),(2152,5111736738430579021288643240517664),(2153,569518310358178036727345963040),(2156,1058466322848080019),(2157,1085495068377850032),(2172,19109802617489906722472713629464903711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104428f84a7096d 0x31e1c485db0bb2 0x20d400486210025 0x94469a826b003a) (w 0x30e402180c7018a 0x19a445280cd03e2 0x19ec33e86ad0e46 0xe24128852b0b6e)) (q (w 0x1e6c3568f688027 0x2404270867b106e 0x39c0218a77018a 0x26346d78e9d069a) (w 0x2bc1c4801300b6 0x1df40088da904a2 0x148c1838f8e8023 0x463bb8011017a))) (q (q (w 0x2f9c0d58307182d 0xc14008852919e2 0xaec1f581b28027 0x311451f80091872) (w 0x2f6c02d83d901ce 0xe24744898d1432 0x11e41a4801d0026 0x1e02009c0110242)) (q (w 0x440098069008a 0xe7c03682c48023 0x41140fd818306b2 0x1bec45284650a1a) (w 0x1054356866911ee 0xbbc33d867d0cf2 0x11fc12880cf0b6e 0x4600888d68027)))) (q (q (q (w 0x1162a685590565 0x1d141708f3b0c81 0x28bc33d82a10d5a 0x1c8c59240698272) (w 0x4e4034867b0e1a 0x17c4415406984a2 0x17b2036c5d9105a 0x1ea200dc01b1582)) (q (w 0xc143eb87d91c02 0x2be3be85030262 0x1ba41ea83390125 0xa243b086a707f6) (w 0x4c02d81ff00c2 0x33c098899f1056 0x1bb42ef401384a2 0x105c4a29029013e))) (q (q (w 0x1e140098ff308fe 0xc141838773122a 0x2bc06785030262 0x4e3be801103ca) (w 0xf540bd83431b4d 0x1bec28683d90486 0xbbc37184b900b6 0x314c37382f9013e)) (q (w 0x85c17b83df082e 0x2bc06780130fda 0x4409883050efa 0x2bea009c1e50a06) (w 0x33dc04288390ad2 0x228c4f08449000e 0x48418288b1148e 0x34a451240af8692))))) (q (q (q (q (w 0x8c14983770efe 0x88409880af0186 0x4c0f28011017a 0x3392009c777060e) (w 0x23ec38b83391a16 0x33c008829714ee 0x4c48a87850a46 0xc1c2818d95060a)) (q (w 0x8e3bb877d1b52 0xc1c182891505e5 0xa22009c0130046 0x19a4011c2c503f6) (w 0x3c0c33d867d0d5a 0x4c42d790730fd2 0x2f60fe82c4815f 0x4e18380130ad9))) (q (q (w 0x59c3b0811d1969 0x1a43cc805b00c2 0x208c2f88c2f07ee 0x1a6128882b105a) (w 0x269c67e863d106d 0x12e435687231376 0x222c81484790cf6 0x1a407b8417133e)) (q (w 0x37bc7924069819e 0xdec2f782470bb2 0x37f428f88c70ca2 0x33c03485850dda) (w 0x245c48a87730a56 0x4c1698da904a2 0xfac3c040698022 0x4c48b80690efa)))) (q (q (q (w 0x179c41940698eee 0x1f7a063c7730b46 0x2802066c7db008e 0x1a0a06ac3f702ce) (w 0x93c709839d054e 0xb8c6438a250536 0x3dc4228027185e 0x1e7c33d87450d5a)) (q (w 0x90c474807481af 0x35c445407587ee 0x1fcc3be80d5019e 0x30d206ac8271086) (w 0x171c013895506ee 0x3541a483f111c2 0x1fcc41383f700ea 0x31c3b985a30f8e))) (q (q (w 0x4c48a8069019a 0x8a013c3050022 0x26b43568669049a 0x50c19b867b0cfa) (w 0x218c3f78b8310a6 0x11c13382af1046 0x31c06680270a46 0xc143b9891500d2)) (q (w 0x8e18380130022 0x4406780af125d 0x9e6d482510046 0x9c3be80130475) (w 0x18b40c540278eee 0x1e04023900a80d3 0x440098023004e 0xd6c36385208023)))))) (q (q (q (q (q (w 0x8e14b8a3e8027 0x3d648558c6910ed 0xe2415d8697152a 0x14a41838d9c804f) (w 0x1f9203ac649060a 0x2be3ed87d912b2 0x17e416280b1057d 0x7ec0c1817f105a)) (q (w 0x9444528eed0bb2 0x1ab43918669015e 0x3804792867b0cfa 0x192409883050efa) (w 0x147c09f87771cca 0x31ac013877316f2 0x19241828075060e 0x440f2886f0a96))) (q (q (w 0x1e1203ac3070ada 0xc1c18289151786 0x2be00881e500ea 0x21cc0178381117d) (w 0x79405783070ee6 0x26e2008c01100ea 0x8d40a48b5b2156 0x105c263871e805f)) (q (w 0x1d641487a11092 0x2be28d8a050819 0xfec73285311431 0x1840fd88fe8163) (w 0x1d8c2f88cfb01ce 0x21640a984e11802 0x9c0588cc30652 0xe247c7869700d6)))) (q (q (q (w 0x8d43be80cf0262 0x1dcc182877504a2 0x2c60f28011122e 0x19ac35680bd0275) (w 0xcaa05ec6a70d46 0xa740fd81ff174e 0x31e05e8deb114a 0x1dcc2d780b10ef5)) (q (w 0x33c0a480c68163 0x1dd412882350efa 0x1dcc1238297060a 0x2c6058801103ca) (w 0x2c40088131205d 0x146a058c777060e 0xbc1fb8b6513de 0xbe3bd81491236))) (q (q (w 0x12e43bf80f70571 0xfdc45e851b08f2 0x8d43be80cf0292 0x1112063c3050eea) (w 0x2294066c1fb03fe 0x24bc12880cf017a 0x1f3401780c720e6 0x1df418287750262)) (q (w 0x2c40f28011046a 0x148c022402f8eee 0x32c3658336808b 0x11414b80b18a46) (w 0xc140f2802f122e 0x2f40668288818f 0xcdc4d6824d018e 0x1df43ba80cf1706))))) (q (q (q (q (w 0x1142918773046a 0xbc0f28011122e 0x1dcc2d7877b060a 0xd52008c777060e) (w 0x3a744c683371fae 0xc1c0088faa805f 0x104425c830c8023 0xe244de805b096a)) (q (w 0x2b5477640459b5e 0x443b840bd81a2 0x1fb405687f88023 0x16145958a18815b) (w 0x3462035ce1100d6 0x3bb403640c79d8a 0x243c238406d84a2 0xc2400840cd8856))) (q (q (w 0x35607080b68023 0x65a041c0830ee5 0x6f43b940d783e2 0x36e0c9877281b3) (w 0x2152042c1f10109 0x7c40e440dd83e2 0x3860f8824881bf 0x1dca076c1f1062d)) (q (w 0x1f43b940ef8426 0x3c6106877280fb 0x1dca079c1f11251 0x7c44af40f58ae6) (w 0x4360f88b7e81f7 0x2e22087c1f116f1 0x8743b9411583e2 0x46e0f88ba28233)))) (q (q (q (w 0x339208fc1f114b9 0x36443b9412383e2 0x4ae0f88df8824b 0x1dca098c1f11b7d) (w 0x7c47c741339ec2 0x4de0f88e14826b 0x3672044c1f10111 0xf143b9413b83e2)) (q (w 0x5666be877282a7 0x1dca0aec8a70ee5 0x7c45db41619e0a 0x59e6a2877282c7) (w 0x1dca0b4cdc10ee5 0x32b43b9416d90a2 0x5fe0f890ae82e3 0x248a0c0c1f1182d))) (q (q (w 0x7c4860418783e2 0x6460f88e248313 0x1dca0c9c2370ee5 0x14cc3b941958696) (w 0x6665468772832f 0x1dca0cec1f10d35 0x7c401d419f8e36 0x68622787728077)) (q (w 0x1420d1c1f10565 0x42743b9405183e2 0x6ce0f882fa834b 0x185a0dcc1f10b95) (w 0x30e43b941bb83e2 0x70e11a877c837b 0x148a0a1cbcb0285 0xe4a0e2c51f1dda))))))) (q (q (q (q (q (q (w 0x72608f812306a2 0x600880010ee1 0x1de207cc0f902e5 0x346400041738022) (w 0x7460088be8839b 0x74e23f88e7070d 0x1b044a5870101c9 0x1e94498873f1152)) (q (w 0x16b441f40e5854a 0x75e7d481cc83ab 0x1b5a08ec11d0a35 0x29dc2db80e700ae) (w 0x15e00887ad0022 0x229453b800d1ccd 0x16e40c2400d8b6e 0x76e0af8e7083b3))) (q (q (w 0x7762d18ed31051 0x1120efc0112069 0x33e20f0ca7701ce 0xf4a0f1c3bd14a6) (w 0x261463b41e58ad2 0x4439d8b8709f6 0xdfc09985cc83d3 0xf5a099c58707da)) (q (w 0x127c02d833906ee 0x1b8c081813908ce 0x7ae38286fb0d02 0x353419b8bfd1bd1) (w 0x78c1c490ab0ade 0x436423841ef8a4e 0x740ca841f0012 0x12fc35c8816832b)))) (q (q (q (w 0x1e040a5877f0d56 0x6543b882510ef2 0x2e1c0f1808b066e 0x1ddc0f180110f1a) (w 0x149c0eb8f630266 0x3c7c20b852e8117 0x9443de883f105a 0x20044ac87fe8297)) (q (w 0x222c46a8278832b 0x19ba0fec77f03e3 0x15e42b883770af6 0x1eb406781948403) (w 0x80e12881fc832b 0x1c0435c874304b5 0x802102c6b30d56 0x105c10282bf036a))) (q (q (w 0x80c3d98e810f62 0x7bc0a5819505ba 0x44099808b0efa 0x149c0f183bd0ac2) (w 0x1ddc12881d71ec6 0xec86888028117 0x443bb808b0b5a 0x75c7b1852703c6)) (q (w 0x17dc852408b9a32 0x232c5068c8d0742 0xafc0fa81b704d2 0x94416e84bf040a) (w 0x200c417883f104a 0x22c2d6803b0fe2 0x1584008852703c6 0xee0eb8f630b66))))) (q (q (q (q (w 0x37a40788333207d 0x346403d8bcf005e 0x193438a826c805f 0x104c1f383e50536) (w 0x2d4435687450df6 0x19ec33c80cf2052 0x15c3d686d70eba 0x16cc30f85610022)) (q (w 0x3d8c03d81e90efa 0x15e25f828103ae 0x1dc444b805b0015 0x5b468c80571c02) (w 0xa0403d81e9005e 0x1dfc3c081d71ec6 0x33e4017878d0eee 0xec03d81e9077a))) (q (q (w 0x3ea414081d71ec6 0x419a017c01117d2 0xee3d687ff019e 0x15e3be80c31455) (w 0x5b40b5855512dd 0x279c73789bb1a32 0xa04008813312d6 0x3d8c01783f703ae)) (q (w 0x16b48698802805f 0x3c63bb878d0117 0x35ba017cfa9005d 0x23bc554413385aa) (w 0xf043bd414b863e 0xbe0178f4e83af 0x1dc20f4c0cf185d 0x3464008802f001e)))) (q (q (q (w 0x80e601818a83df 0x8f43be88c103a5 0x23f43de85850442 0xa043dd899b04b2) (w 0xbc00787ad0f56 0x23f43c641d38022 0x81e78881ee840b 0x714773817d137d)) (q (w 0x1d3c42e889f08c2 0x1ae435e88eb0dc6 0x14840fb84a08413 0xc8c16b8c930d16) (w 0x158420b82090cee 0x82615282510a56 0x82e816850f13c5 0x1aa433681f31141))) (q (q (w 0x4d20f9c2dd0d86 0x1a5c600420d8a3e 0x122107c38901fa 0xfac5ad83892156) (w 0x1ac17e87ec8093 0x1fa400880890442 0xf6457e87ec8423 0x304443484b9097e)) (q (w 0x85c10887f90be2 0x1fdc1ba87ef0fd2 0x4cc15f42118022 0x227c2ec81fb0bde) (w 0x1ae447586ab0e9e 0x45a099c251047a 0x1c9c36186f30366 0x20ac20b8eed0e52)))))) (q (q (q (q (q (w 0x2064110806b0efa 0x5cc044851f0266 0x7bc10385af0422 0x45e140802f0022) (w 0x3c3d981d30f5d 0x227a0e9c011005e 0x23ac35582bf03f6 0x10b440d86b905ba)) (q (w 0x84e2d782810022 0xa9409084790409 0x824107882c840b 0x1df441b887d01ca) (w 0x117c394897c81cb 0x39447e8d5d03e6 0xa9410982050efa 0x16bc0e98251005e))) (q (q (w 0x7d44d740e583de 0x11e44158bbf0c9a 0x16bc40c81210576 0x3f460041f585ba) (w 0x1fe03f8136840b 0x38dc86d8e8b01bd 0x24747e6897f0a62 0x1a5c102807f0086)) (q (w 0x127400e8389026a 0x1aac01a80bc80ff 0x7cc35c80c90e52 0xb741288b9d1aba) (w 0x324c2c08c8c806b 0x1c3434586cf0cce 0x86c28540bd8e16 0x1c043a18ba10193)))) (q (q (q (w 0x1ca4393874f0d86 0xa7c05e852100da 0x11ec23e80350546 0x1fc41585d1006e) (w 0x206442581f50efa 0x45c0e980e5106a 0x1584140821104a2 0x5cc103802f0a56)) (q (w 0x4ca01ac1ef0b5e 0x2582036c0890a3e 0x17c416e804d0972 0x1b410983f70f1a) (w 0x7bc152877704a2 0x1e2c01a8173040e 0x4460187ee806b 0x3440c18288809b))) (q (q (w 0x1fe601880080db 0xb1416a81bb1641 0x12840fb81fb063a 0x203c035882304a2) (w 0x1b0c33689050b5e 0x1ac41181c50e52 0x16bc03f8c03101e 0x70c0f780890a3e)) (q (w 0x441038035009a 0x208a05ec281005e 0x1ca485b85d9041a 0x203c41b85f103e6) (w 0x9440e182a51806 0x13405e807f0b5e 0x136008803503de 0x440268c031069))))) (q (q (q (q (w 0x30b4462404d806a 0x1243bd407f9dba 0x189c495880c817b 0x7cc394873d1d2e) (w 0xa9405e878d0be2 0x16bc12881c30ef2 0x228205ec14900fe 0x12e438386b92036)) (q (w 0x146c415821908f2 0xfdc0248e69117a 0x2f4404884b1032 0x1343bb85af00fe) (w 0x81c01a81490386 0x7bc008802f0502 0x1040698186806b 0x3c4200bc523002e))) (q (q (w 0xd40f785230112 0x98418a4049805e 0x1534217810f02ee 0x148c06580b1165e) (w 0x4400787711a32 0x43c05f8e20809b 0x17bc2a18ddd0bd2 0x11fc29190550c52)) (q (w 0x346c1a1812280ff 0x1fa044c985066e 0x193437f885d2036 0x202c3ff847f097e) (w 0x346400b877d1002 0x134008800f0ee2 0x1bfc42e807e8163 0x1fe43f680ad097e)))) (q (q (q (w 0x346400b877d0fde 0x134008800f0ee2 0x5dc213826080ff 0x150c2f7810f1bba) (w 0x11fc1528ee70c4e 0x3c3b880170efa 0x148c4d682810022 0xa0a056c035005e)) (q (w 0x1b0c354832303ee 0x26b412680ad0e7a 0x3c3b88d190a46 0xa94008802f006a) (w 0x2265c18088815b 0x2b4c2f790552062 0x5c3be8523015a 0x12468c85af009a))) (q (q (w 0xd400787710502 0x2b61528011005e 0x1aac15f81fb0505 0x26b435c824d11d6) (w 0x20dc04482dd20fa 0xa9403f80ad101e 0x346429185af0162 0x81c008800f0ee2)) (q (w 0x124140802f006a 0x3774213800880ff 0xf642f78d1b1836 0x2b616e861d12c2) (w 0x1bec3a180c90641 0x6dc07c40b18d72 0x1aac03682bf0582 0x11f4326406d91d6)))))))) (q (q (q (q (q (q (q (w 0xa7c03686fb0162 0x26b412680ad0546 0x16bc40c80890872 0x202441a884b05ba) (w 0x1fc41585d10fee 0x1df42918207009a 0x1dc40248d19002e 0xbc01a8011001e)) (q (w 0x21e428a406d8502 0x2d241a3818f10ca 0x241c18cb7066e 0x10bc0468b43023e) (w 0x6e4065804d165e 0x346400b806d008e 0x4400787710092 0xd4140802f0a46))) (q (q (w 0x22ca036c1d1002f 0x2345a1811f095a 0x32c0268b2f085e 0x12468c806d008e) (w 0x148c00b8149046a 0x4400780350ee2 0x25ba007c02f0502 0x75a00bcf811102)) (q (w 0x5c01ac4792156 0x5640b980cf02f6 0x1df452880ed02ce 0x44007802f0152) (w 0x42ac00b40498502 0x2944024817b1212 0xbc076816702b2 0x1261408011001e)))) (q (q (q (w 0x3c79b8a530259 0x174300404d805e 0x23ac16c87230d72 0x9446f5814b0d46) (w 0x19d40bd82630eee 0x1584026877d019e 0x56431d861f0a56 0x1dc40b3802f001e)) (q (w 0x4407681730092 0xd463240498502 0x1dc400780cf02f6 0x5640548a510efa) (w 0x3c01780ed02ce 0x1dda01ac2810022 0x319423c877f133e 0x564026877d02f6))) (q (q (w 0xa740b3802f001e 0x12414e80350ee2 0x5cc140801101da 0x2e1c05180a4806b) (w 0x126017800f0022 0x240bd834f111d 0x268c12a83b11736 0x162c27183830342)) (q (w 0x3c01780ed0092 0x12628f82810022 0x11e4855843b0ef5 0x2c2a026c77d019e) (w 0x25bc0bd85510b1a 0x124726804d002e 0x3c0178173006a 0x3cda00bc2810022))))) (q (q (q (q (w 0x6c430783370686 0x393400b888f009a 0x3b40b980350092 0xa04008800f005e) (w 0x27ac49c40178ee2 0x18445c38b631f02 0xeac4ab8f36809b 0x3c026858b1346)) (q (w 0x112c49c404d805e 0x2d8c19b860f179a 0xd2479b406d970e 0x1fe007802f111e) (w 0x3640368e331e6d 0x3c026807f02f6 0x15a4627404d805e 0x41cc02d86511936))) (q (q (w 0x295469a82d510b6 0x19d42d0800f0296 0x1f046bb407f819e 0x11e42a8899f0f32) (w 0x1fc14e8c650c66 0x18443bb82510bc6 0x5c026877d019e 0xbc0768173006a)) (q (w 0x2261408011001e 0x17c20b9023175d 0x265c03f405f8fda 0x1bd4394805f04a2) (w 0x1df4067851f02a6 0x3642c6857506ee 0x5cc00b8035009a 0x1fe140801101da)))) (q (q (q (w 0x2fcc62984430bad 0x1bc439588f70e4a 0x1fb402f8689082e 0x53a02fc1cf0c76) (w 0xa7c02f877f082e 0x15d41bb807f0546 0x147c30f858d01b2 0x5c026877d019e)) (q (w 0x3c0768173006a 0x180202fc2810022 0x1a8c16c82d70e46 0x1ddc1288deb0296) (w 0x18ec30f852b0ac2 0x66c026877d019e 0x1b9203fc02f001e 0x11e43bb809304a2))) (q (q (w 0xa7431986370bde 0x154c447833900fe 0x1df4044805f02f6 0x3c01780ed009a) (w 0x147c0b982810022 0x1e043b88017006a 0x5ec3088c6c802f 0x27c2c281a5115e)) (q (w 0x4407680170a96 0x5e017800f0502 0x14ec29c81a90131 0xba400b40358aa6) (w 0x14344898934809b 0x11e44ae82d50f02 0x31b407d8e751daa 0x22bc001821907b2)))))) (q (q (q (q (q (w 0x152c04f85851a96 0x4400b8d19009a 0x1ffa001c02f001e 0xbc00887e7038a) (w 0x445f48002802f 0x3e045fa86308007 0x279c01a817b0c22 0x268c0ac817a806b)) (q (w 0xd42c584ed0262 0x35ac5fa810e806b 0xd601a817502ce 0x1367c08e871345) (w 0x6a43078a29066d 0x279c84481b10a2a 0x3f417f405f8aa6 0x2d6c65c8d9f0092))) (q (q (w 0xd4008817b00be 0xc26d804d0502 0x4ba024c00f005e 0xe0c19b807f93ce) (w 0x5d45e68b9b0c1e 0xc00884db0092 0x126140802f001e 0x134276807f11c9)) (q (w 0x5479b404d82f6 0x279c02f8bb311ca 0x17e017800f0006 0x34ac48489550599) (w 0x82c2ba81b509fe 0x2e64024848d1772 0xbfc16a858b0aa6 0x17c0bb84ed1b3e)))) (q (q (q (w 0xbc0078003009a 0x34aa03fc0110502 0x392c70084ff06e6 0x2724140877d005e) (w 0x44076888f0672 0x1ba42a98b99066a 0x17bc3be89710e4e 0x17c276858b0c9e)) (q (w 0xc01a851f0092 0x2260078281005e 0x2e6404481db018d 0x5dc6cf82ff0aa6) (w 0x3c026805f09da 0xc0088281005e 0x13411a807e809b 0x17e02c8f82809b))) (q (q (w 0x2f3428a8b3b12dd 0x279c04f81750022 0xa040078003009a 0x105c02c8a0280ff) (w 0x13fc69587271a32 0x18c42f789711d8a 0x13c447280150aa2 0x1b43be807f0972)) (q (w 0xc01a851f13ce 0x124140802f001e 0x17a01ac04d013e 0x3b1427f8d2b1a32) (w 0x17bc1bf8bb90efa 0x2ebc5e68b9b05aa 0x27c01a84ed1b3e 0x3c0018049009a))))) (q (q (q (q (w 0xd616e82be8007 0x12600180b91e6d 0x2e1c03980cd1f6d 0x14e4388802500e2) (w 0x1242a58d17004e 0x960178003001e 0x262c08a815d0011 0x378c0438aef1952)) (q (w 0xbc01286cb0706 0xc640f040258006 0x1263f780110f56 0x741c480df0ae9) (w 0x1fac2df8320809b 0x1ae437d81010a16 0x1eac18c8679008a 0x1fbc00887e70092))) (q (q (w 0x1360268ec48093 0x2e4202ccb870155 0x3bc021898d0a62 0xe248558575037a) (w 0xc012859b1e6e 0x166c026802f001e 0x1b34205405f8006 0x1b65648d671422)) (q (w 0x1c66348b93095d 0x21340b080211515 0x15a4038900518e6 0x164013854b00da) (w 0x16bc0c287e88043 0x39c3f58be9126a 0x112422a84b3012e 0x5ec3e286131522)))) (q (q (q (w 0x8641228f59066e 0x2b246b38a110816 0x17c01080270a96 0xbc0078003004a) (w 0x14219406d8022 0x313428080d70136 0x2a2c1b8893b01c2 0x31cc42689e908a2)) (q (w 0x1b42b48071200a 0x17c2a580590042 0xc00782810022 0x33fa010c025005e) (w 0x4640de804301de 0xbc01083830aea 0xb7439c40599e6e 0x1474695890d04a2))) (q (q (w 0x30ac20884b501ce 0x38244a78bd1076e 0xc017801100b2 0x841c180250a3e) (w 0x3b12026c04d004b 0x134704894f1856 0x84001802f004a 0x2d6423481ae804b)) (q (w 0x1c453c8163153e 0x38dc8518b811eb2 0xcd41c180250a96 0x3c00880210662) (w 0xc82010c003005e 0xf8c2df86d11562 0xdc285847d08f6 0x300c012c4bf00ba))))))) (q (q (q (q (q (q (w 0x1bd408186c30df6 0x1fb425f8417093e 0x1f9c3fa87ef0ff2 0xbc29585610022) (w 0x654405404d8006 0x20b478f8e3880b3 0x943d8405d8f7a 0x89c00640258f72)) (q (w 0x1eca006ca770926 0x2e84151800d004a 0x1c0433486b9173a 0x1acc35786ab0cd6) (w 0x16402e82dd057e 0xbc29585610022 0x1df402682510006 0x6d40bd82631a32))) (q (q (w 0xc0078dc502b2 0x3601083bd005e 0x963de90f91059 0x141420c85b90251) (w 0x1c1439489910bba 0x183414f82a30dd6 0x20a43d8881d0296 0xb7412882810efa)) (q (w 0x1ee42dc85a680bb 0x1740f884bf038a 0x9443be852b0ac2 0x208a02fc2dd0a3e) (w 0x9402f87b303e2 0x9443be856100b2 0x3468c805f8a3e 0x13401780030022)))) (q (q (q (w 0x841de877d06ee 0x127c46982be801b 0x3dc3d68e8105ba 0x1b620b82511c72) (w 0xe43938e81202d 0x6d42b8851f038a 0x3d041d9841700da 0x3468c82510ac2)) (q (w 0xc0088377009a 0x1df401783bd0042 0x1eb43368034801b 0x105c0e280390e52) (w 0x3464012805f1e82 0x147c0da877704a2 0x1df4006856f0aea 0x3c2b08011025a))) (q (q (w 0xc2cd8021005e 0x105c1a9400d877a 0xd63de882d019e 0x11ac3c380f703b1) (w 0x14744868909020a 0x34ac00884ff0316 0x84026cd190006 0x440068203001a)) (q (w 0x4416387b2801b 0x16c1ec802280db 0x354470878108f2 0x8e007802f0242) (w 0x208c02e89911ca1 0x1763be8829105a 0x7c442481c70ed9 0x5640bd826300ba))))) (q (q (q (q (w 0x8c3be805f00b2 0x14ac2b0801100da 0xef4007861f005e 0x4643bb825106fe) (w 0x34640018021001a 0x340088119181a 0x166008890c801b 0x1640c581551211)) (q (w 0x84006804d1a32 0x20a476987b8801b 0x1362d188071092 0x1e32006cf110019) (w 0x12fc5e440598006 0x1643bf878100e3 0x1ce038877e80b3 0x443bb80590ef1))) (q (q (w 0x3c0068021005e 0x8468c90348043 0x79456440598022 0x381c1fd80770322) (w 0x1de2a59035181a 0x8403b8c0320f5 0xa04008800d00b2 0x122006c00f005e)) (q (w 0x178c3d240218006 0x1ef402280cf0202 0x323416e85b8808b 0x18343a64045808a) (w 0x1ecc16e80cf0c8a 0x841288045106e 0x1df43c384b902e6 0x4b468c80090086)))) (q (q (q (w 0x15d42c781bd0af6 0xbc2b0801d0712 0x3406c8003001e 0xf34011806c8043) (w 0x4b461289750ab6 0x3c017834901aa 0x8e3bb80210006 0x1a2c5b9847d09d5)) (q (w 0x148407b899f019e 0x20b401287bd082e 0xa7c02e402584a2 0x1df412881f10296) (w 0x105c100404585ba 0xb7402287b11d02 0x3406c852b004a 0x15840b9805f0efa))) (q (q (w 0x8401183bd0eee 0x96008802f0006 0x9441b80450f65 0xc017852b0ac2) (w 0x8c3bb81730042 0x4444340219a32 0x8678880208047 0x1ffc00b84bf051d)) (q (w 0x5e00888011016 0x1d3c0398eed1045 0x5c3c68ba10d72 0x8643be851f0eee) (w 0x385c09f83d9028a 0x840138dff0b12 0xc017800f0502 0x8679b8017801a)))))) (q (q (q (q (q (w 0x8fc6ad861b0921 0x5c0108dff1c2e 0xbc00782810022 0x340ba81790006) (w 0x6f2006c01117d2 0x1464021813d01da 0xe244f380c5096a 0x5e246801117de)) (q (w 0x130c262801304e1 0x105c4cf86d70072 0x202c3ff87ad0076 0xc29585610022) (w 0x5c246877d077a 0xa04017800f001a 0x4943b6401384a2 0x1ef401a81c706ee))) (q (q (w 0x187c2b08849105a 0x5c246877d0006 0xa04017800f001a 0x1dc2010c7770026) (w 0x1df4009802103fa 0x3c0068017091a 0x1ddc1288281005e 0x4402640139a32)) (q (w 0x3c00680170006 0x1ddc0098281005e 0x76c2d180748043 0x4c3bb82510042) (w 0x5c246877d0006 0xa04017800f001a 0x8600890ca8027 0x9fc3d081570ed1)))) (q (q (q (w 0x1de468c81db0b46 0x4400981490042 0x3c00680170006 0xbc6358281005e) (w 0x3cdc009c00d001e 0x34d402b8a2e802f 0x39b4390402580c6 0x40343f581ad0a3e)) (q (w 0x943d6815f12de 0x202c3fd875d04a2 0x4c14080110fce 0x27b46348fc50bde) (w 0x102476a829d1caa 0x32ac0018b910a2a 0x5c007802f0a96 0x7c0274025801a))) (q (q (w 0x15ac2b484af18ba 0x5640d4888f02d6 0x65c70b8d6702f6 0x145420480110602) (w 0x3b5413d89ed08b2 0x2e446348e551f8a 0x152c0068cab0006 0xbc0078013002e)) (q (w 0x7e008828101da 0x15ec03c80531a31 0x25bc3f581ad1ace 0xa74012801f02be) (w 0x2e442f78ed51caa 0x5c2a58fc51956 0xc01782810022 0x4e009800f001a))))) (q (q (q (q (w 0x152c6558b911ca9 0x340098149002e 0xe017800f0006 0xea438480f5066d) (w 0x5a4004801b0082 0x2e2c05c82990332 0x15dc011800d8a46 0xa040178003001e)) (q (w 0x7742d188488027 0x2e43bb800d0026 0xa0400785230aee 0x4e01780030ee2) (w 0x15ec31b829d00f1 0x32dc19b81410aa2 0x5ec2f7838301b2 0x148c3c4809d1e72))) (q (q (w 0x67c28e82dd0532 0x4c695890d0196 0xbc001800f0aee 0x214a00bc0110502) (w 0x1a427f851d139a 0x15dc008890d002e 0x34ac1338281001e 0xbc00187710026)) (q (w 0x32009c0131d8a 0xbc00785771e22 0x4a00bc0030502 0x4e00b8ec51a32) (w 0x1c1d48189066d 0x6e2cd8130802f 0x9842188179066a 0x3400b83851b56)))) (q (q (q (w 0x148c2bb80b91716 0x34640ef8012801b 0x13741ff80ae802f 0x346479c81470706) (w 0x4414c8017008e 0x8d400681490a46 0xbc00780030026 0x42404340178502)) (q (w 0x5d400d401f871e 0xe0c19b85510346 0x15dc065801f023e 0x5e4550401b8a46) (w 0x36ac2188261066a 0x72200fc523070a 0x148c00f8005000e 0x1c00d80ec800f))) (q (q (w 0x4c11a800d002e 0xbc00785770022 0xca003c0030502 0x18147d0833706c6) (w 0x1e2404e88650096 0xc29180070a96 0xe140802f001e 0xc70240079eaa)) (q (w 0x2e1c24b400d839a 0x6442c88bb30352 0x152c29d817f0256 0x4fc04781a6801f) (w 0x340414e8e2e8027 0x14ec0bd817d0c22 0x152c04f852902b2 0x6e0018f98802f))))))))) (q (q (q (q (q (q (q (w 0x1ddc00b90030d4d 0x35c42c88b870efa 0x11e41b281cb18e6 0x5ec30887c51522) (w 0x3c29c81710672 0x27c00182810a52 0x5e003800d0a96 0x33c22489771569)) (q (w 0x1eac1ec8985109a 0x4fc68c80310efa 0x1fbc39685a902da 0x180c00180110fe6) (w 0x152c00b892508f2 0x7e003800d0036 0x33c43380bb0dad 0xc43be83d907e6))) (q (q (w 0x200480e816d027e 0x11e400182810022 0x34643b8854b124a 0x34003801b002e) (w 0x11246398bdc8047 0x9340be88b502b6 0xa744928aa91c1a 0x4c3be854b1aa6)) (q (w 0x1c04445814c804b 0x94353866b0dd2 0x1dc401180cf01c6 0x249423c863b1a32) (w 0x4c3be8781053a 0x152c00b8d53003e 0x381400680070036 0x279c2be40138006)))) (q (q (q (w 0x4c00d854b18fa 0x3400382810022 0x395200fc1d10027 0x34003801f099e) (w 0x5c00fc0130292 0xcc46398b7a802f 0x8c4f38be88047 0x152c00b8603124a)) (q (w 0x440068013003e 0xf2c2584013800e 0x41c2088599002f 0x3d643ca810111e6) (w 0x740be80090672 0x66429c8b8b005a 0x14a412881951a2e 0x33c400880b0a96))) (q (q (w 0x7e09f877d0f5a 0x2e7a011c0db1879 0x74004814309c2 0xf647548032804b) (w 0x12fc00583a300b6 0x442005c13f0efa 0x3c1c074867b0976 0x943f58fb10f2a)) (q (w 0x33c00f800b0ffe 0x202c3d688010eba 0xc00980110fce 0x4fc3be816d0b66) (w 0x342a580230502 0x5a005c01b000e 0x309c2cc8017884a 0x7407f8009020e))))) (q (q (q (q (w 0x14e409f877d093a 0x14a45c58f590a96 0x1c00680130006 0x1594666401f8036) (w 0x11e425f84171b26 0x33c00f83df0fda 0x1fcc3fc87ef0f56 0x5f409f877d0026)) (q (w 0x14a429c83391a2e 0x6c006854b0006 0x3bbc0f6401f800e 0x27b422c8d6712b6) (w 0x39c23c8a91032e 0x19ac3748a7708ca 0x5f406788a50d4e 0x14a429c83391a2e))) (q (q (w 0x5c4c240258a96 0x308462683d2802f 0x5a016c54b06d2 0x1ec400e80090202) (w 0x943d987bd00e2 0x8c09f877d003e 0x3d642a585390016 0x14a468b802d1716)) (q (w 0x1c009801b001a 0x2b3a00fc2810006 0x1fe43f7879309a2 0x1fac006801b000e) (w 0x178a011c0110026 0x20dc3de87a5019e 0xbe0f4876e804b 0x1ecc3c784d11791)))) (q (q (q (w 0x8c1288025005e 0x4fc3be8013003e 0x2c00d8007001a 0xcc5eb8598803f) (w 0x5d47dd40258a96 0xa0401e8301056e 0x3400d8013000e 0x1eca017c01102de)) (q (w 0x1c045af84f51e5a 0x1ae436086790d56 0xbc3f58023063e 0x11247178eb9053a) (w 0x2b34302845108aa 0x7c01283ed130a 0x4fc0b6877d0016 0x3400180130022))) (q (q (w 0x3af2005c01b000e 0x2e68c800b0006 0x440b68d191131 0x407200fc00b000e) (w 0x44005801f0032 0x2e0018e050006 0xa7436188fb18b1 0x30471786eb01ce)) (q (w 0x2430387c508ca 0x20c03e817b1d72 0x3b44008896b0326 0x8641dd813f0efa) (w 0x145423c8a6f0292 0x2b8c28d8967012a 0x30844fd83391d0a 0xb468b85290a96)))))) (q (q (q (q (q (w 0xa04009800b07ee 0xc006801b000e 0xc75e80031c0a 0x1dd2003c0910007) (w 0xcc405b40038006 0xfdc08e400b825a 0xc1898000801b 0x4e18980028003)) (q (w 0x21200cc5a3000d 0x10c4808e9d007e 0x37200dc01d0712 0x3541bf8e3307de) (w 0x1e1a00dc01b025a 0x10bc45a40198032 0x430c00e800904ba 0x14c44268618803f))) (q (q (w 0x5ec4888d531e1a 0x3bd445a8a9b0516 0x8e3018c51003e 0x1a012cf9f000d) (w 0x149c00c81e303aa 0x4d4012808b0002 0x37c429380070022 0xa4404c4025800e)) (q (w 0x2fec2948d170a72 0xb609f854b00d6 0xbe1de8a9519f1 0x37fc2f28e750cad) (w 0x14a4541817b0b26 0xb46318c73005e 0x152c1de80a7174a 0x49c003402d827e)))) (q (q (q (w 0x5ec3e280c08063 0x40400b8dff0776 0x21145e484d10f3e 0xc42d48949100a) (w 0x2e2c29c80091eb2 0x9c00e85291506 0x94016854b2186 0x40018019000e)) (q (w 0x92c3bf40178022 0xb43bb87790f1a 0x40018019004a 0x209a00bc0170022) (w 0x33e201ac5a90a9e 0x400c83bd00f6 0x2f744c286188073 0x149477a8c9f0226))) (q (q (w 0x29c00f8c630072 0xc86183bd0022 0x21b200fc0190002 0x45e790ab0712) (w 0x2aaa01cc0190006 0x13ec81f87bf03ce 0x64001873b170e 0xe4078403b8002)) (q (w 0x64003801100f6 0x1a00fc017003e 0x43200fc01f1be2 0x2f445644039855e) (w 0x17ac3028c27130a 0x24040825d085e 0x2f52004d0c3003a 0xef4053802318c6))))) (q (q (q (q (w 0xc2011c009027e 0x240088023006a 0x1c00b80390006 0x1dc400c8001003e) (w 0x395404a80e08013 0x28d42948f3112ce 0x31ac1b4802d1842 0x44012854b1da2)) (q (w 0xfdc00080070006 0x3ca00bc0190012 0x2aac2e68355047e 0xde45d4817b0b12) (w 0x430c03d89e70076 0xfdc00080070006 0x240038df10032 0x374c028401f802e))) (q (q (w 0xac40c68c51010a 0x5ec72a809514b2 0x31cc4f383ad189e 0x2b241b48ae5055a) (w 0x4fc76880150066 0x4400b801f0a96 0x400380032186 0xe00c800907ee)) (q (w 0x4001802103be 0x1c2d7877b0026 0x2001c2570003 0x226c000400785da) (w 0x4608580008013 0x2009c2f10001 0x3fe400040158616 0x661878000802f)))) (q (q (q (w 0x200fc3030001 0xb2c00040218592 0x9660f80008047 0x2016cf290001) (w 0x7c3bc4001837e 0xce7d480168063 0xf646cd83fb1299 0xe67028016806b)) (q (w 0xee09c86a5126d 0x16bc33c86b90165 0x174c05a403d8272 0x4c033403f9c16) (w 0x1ae433c8cbd0f2e 0x7c40c80b3101a 0x33c3be803f0b5e 0x5c00f803d0186))) (q (q (w 0xcc00f8017126a 0x2182009c0390ee2 0x16146b7862f0bde 0xf4003802a807b) (w 0x19440c864b1d1e 0x5c009806f1a6e 0x27c3b88033003e 0x393a009c0390b0a)) (q (w 0x27046f283370042 0x31b407080fb0c1e 0x359c564854b0052 0x27c2c28013001e) (w 0xcc01c801f002e 0x8c589400f9e6e 0x5c005812d0036 0x6e78880168027))))))) (q (q (q (q (q (w 0xcc01c8013005e 0x8847884013801e 0x3c0198039002e 0xddc4fd8f788043) (w 0x3ac46d833916e6 0x6cc20b87a302a2 0x19e435c823d1056 0x8e067801f0b6e)) (q (w 0x7e414388ef0809 0x35ba014c98103fe 0x5ec19b80070c2a 0x1dac42b8e991d1e) (w 0x23bc14340078b0a 0x7fc00382a5047a 0x1ac011805b00c2 0x33c018801b013e))) (q (q (w 0x3c00980210efa 0xcc01c80170ee2 0x3c5400b40078eea 0x26340088fee801f) (w 0xa43bc40119b5e 0x3c00b800b0027 0x213a005c05b0066 0x1dfc11d878b097e)) (q (w 0x11e43c687791302 0x6c15d8121027e 0x860198007001e 0x11e408d8af31521) (w 0x9c3bf841718a6 0x19ec39180cf002e 0x8e2db867d11ee 0x8c3bc89810075)))) (q (q (q (w 0x5c010877d019e 0xcc003800f0036 0xcc0e0800a8043 0xda005c05b001e) (w 0x1d4425f8eb300aa 0x1e343bf83bd0f02 0x14ac635854b004e 0x5a011c77d0ac2)) (q (w 0x160c42540138026 0x2022013c80b106e 0xae3ff8801119a 0xbe41185831055) (w 0xf541bb833918b5 0x16c0f5803507a6 0xa9476b403180c2 0xbc20b80310ba2))) (q (q (w 0x33c1de80270056 0x236c0b28794804f 0xa43ff875d082e 0x364b3800d06ee) (w 0x1df406780230025 0x5c01080610016 0xcc003800f0036 0x4600e80108017)) (q (w 0x602005c01f0015 0x4e6788be70356 0x16a440289790075 0x20144bc8ed88043) (w 0x16a40ff81f91292 0x4c3be80cf0042 0x8e00b85290276 0x11e42248b0711f5))))) (q (q (q (q (w 0x27bc19b83391376 0xfdc6b28bef07aa 0x33c010805b0046 0x14a409d80130efa) (w 0x7e40134023802e 0x343be85a903fe 0x8402d80610046 0x33c003801b0276)) (q (w 0x2c29480130efa 0x7c00b8033001e 0x1e00a87750ee2 0x1a005c38d0059) (w 0x543ba400da06a 0x127c37888f71216 0x1dfc4fd841706ee 0x11e425c84dd06ca))) (q (q (w 0x432c28d81471b76 0x42c41fd800d117a 0x1c0e182350292 0x1dc400f800f0036) (w 0x946eb40078032 0x1c29183890022 0x26b465f400d803a 0x5400b80090246)) (q (w 0xc33f4009800e 0xd346d588650142 0x45c18009000a 0x540ce87848003) (w 0xe00b85a9000e 0x148c006800b0001 0x168c3c380031c0a 0xcc003800f002e)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h95
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2536394 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1150 u31 31),Z2053,(R Z2991 u50 50)⟩,⟨Z345,Z1341,Z2231,Z3467⟩,⟨Z651,Z1548,Z2381,Z3762⟩,⟨Z926,Z1882,Z2773,(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2093,Z3087⟩,⟨Z404,Z1398,(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3833⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u63 (R u55 Z2814 55) 63),Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1225,(R u34 Z2128 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z491,(R (R Z1470 u31 31) u61 61),Z2333,Z3618⟩,⟨(R u95 Z756 95),Z1777,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z1059,(R u55 Z1964 55),Z2897,Z4018⟩⟩,⟨⟨Z308,(R Z1282 u81 81),(R (R Z2191 u47 47) u59 59),Z3324⟩,⟨(R Z561 u76 76),Z1509,Z2362,Z3706⟩,⟨Z812,(R u34 Z1813 34),Z2700,Z3908⟩,⟨(R u82 Z1107 82),Z2020,Z2947,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4077,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u95 Z1160 95),Z2057,Z2997⟩,⟨Z350,(R (R Z1367 u31 31) u59 59),Z2252,Z3493⟩,⟨Z659,(R u127 (R u95 Z1589 95) 127),(R (R Z2458 u47 47) u64 64),Z3769⟩,⟨(R Z940 u17 17),Z1892,Z2783,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4129,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1199,Z2102,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u1 Z417 1),Z1407,Z2309,Z3579⟩,⟨Z720,(R u95 Z1640 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3841⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R u63 (R u55 Z2821 55) 63),Z3964⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1229,(R u98 Z2145 98),Z3221⟩,⟨Z528,(R u95 Z1475 95),Z2341,Z3633⟩,⟨Z777,Z1789,(R Z2670 u50 50),Z3876⟩,⟨(R Z1070 u81 81),(R Z1980 u47 47),(R (R Z2906 u119 119) u128 128),Z4028⟩⟩,⟨⟨Z315,(R u18 Z1302 18),Z2198,Z3333⟩,⟨Z621,Z1516,Z2367,Z3722⟩,⟨Z823,(R u98 Z1829 98),Z2732,Z3914⟩,⟨(R u82 Z1119 82),Z2031,(R (R Z2960 u123 123) u125 125),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,Z2064,Z3004⟩,⟨Z377,(R u95 Z1372 95),Z2261,Z3500⟩,⟨Z666,(R u127 (R u95 Z1597 95) 127),Z2476,Z3799⟩,⟨Z961,(R Z1899 u97 97),Z2793,Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4136,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R Z2112 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z426 1),Z1429,(R Z2324 u111 111),Z3594⟩,⟨Z724,(R u98 Z1735 98),Z2623,Z3854⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u55 Z2829 55),Z3971⟩⟩,⟨⟨Z262,Z1248,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z532,(R u95 Z1485 95),Z2345,Z3641⟩,⟨Z785,(R Z1794 u97 97),Z2681,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128),Z4034⟩⟩,⟨⟨Z328,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3372⟩,⟨Z631,Z1536,Z2371,Z3737⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),(R (R Z3919 u12 12) u76 76)⟩,⟨Z1129,Z2042,Z2966,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2080,(R Z3015 u114 114)⟩,⟨Z399,(R u95 Z1384 95),(R Z2273 u76 76),Z3536⟩,⟨Z671,Z1606,(R (R Z2484 u111 111) u128 128),Z3821⟩,⟨(R Z967 u81 81),(R u34 Z1906 34),(R Z2804 u114 114),Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4153,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,Z2117,(R Z3123 u128 128)⟩,⟨(R u65 Z447 65),Z1447,Z2329,Z3614⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z1038,(R u98 Z1949 98),(R u55 Z2863 55),Z3977⟩⟩,⟨⟨(R Z296 u66 66),Z1271,(R u98 Z2163 98),Z3317⟩,⟨Z557,Z1502,Z2357,Z3670⟩,⟨Z792,(R u34 Z1800 34),Z2692,Z3901⟩,⟨(R u18 Z1088 18),Z2011,(R (R Z2934 u59 59) u61 61),Z4040⟩⟩,⟨⟨Z336,(R u82 Z1328 82),Z2223,Z3460⟩,⟨Z637,Z1542,Z2377,Z3756⟩,⟨(R u82 Z910 82),Z1866,(R (R Z2752 u119 119) u125 125),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u55 Z1139 55),Z2046,Z2972,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,Z2054,Z2992⟩,⟨Z346,(R (R Z1363 u31 31) u59 59),Z2235,Z3488⟩,⟨Z652,(R u127 (R u95 Z1583 95) 127),Z2435,Z3763⟩,⟨Z934,Z1886,(R Z2776 u50 50),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2096,(R (R Z3092 u59 59) u64 64)⟩,⟨Z405,Z1399,(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),Z2525,Z3835⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R u63 (R u55 Z2815 55) 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4160,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1226,(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),Z2335,Z3619⟩,⟨(R u95 Z758 95),Z1778,Z2647,Z3873⟩,⟨Z1064,(R u55 Z1968 55),Z2898,Z4019⟩⟩,⟨⟨Z309,Z1288,(R (R Z2193 u47 47) u59 59),Z3325⟩,⟨(R Z562 u76 76),Z1510,Z2363,Z3716⟩,⟨Z813,(R u98 Z1826 98),(R u55 Z2704 55),Z3909⟩,⟨(R u82 Z1109 82),Z2025,Z2948,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2059,Z2998⟩,⟨Z351,(R u95 Z1368 95),Z2254,Z3495⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z950,Z1893,Z2787,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4131,Z194,Z194⟩,Z1200,Z2103,(R Z3097 u64 64)⟩,⟨(R u1 Z420 1),Z1412,Z2311,Z3589⟩,⟨Z721,(R Z1658 u128 128),Z2594,Z3847⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R u63 (R u55 Z2823 55) 63),Z3965⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1234,(R u98 Z2148 98),Z3222⟩,⟨Z529,(R u95 Z1476 95),Z2342,Z3635⟩,⟨Z779,Z1790,Z2678,Z3878⟩,⟨(R Z1072 u81 81),Z1985,(R (R Z2907 u119 119) u128 128),Z4029⟩⟩,⟨⟨Z317,(R u18 Z1303 18),Z2200,Z3337⟩,⟨Z622,Z1529,Z2368,Z3724⟩,⟨(R Z824 u76 76),(R u98 Z1836 98),Z2733,Z3916⟩,⟨(R u82 Z1120 82),Z2039,(R (R Z2961 u123 123) u125 125),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1169 95),Z2065,Z3007⟩,⟨Z384,(R u95 Z1378 95),Z2266,Z3505⟩,⟨Z667,(R u127 (R u95 Z1598 95) 127),Z2479,Z3813⟩,⟨Z962,(R Z1900 u97 97),Z2794,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4137,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1433,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z735,(R u98 Z1736 98),Z2624,Z3858⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z2859,Z3972⟩⟩,⟨⟨(R Z272 u2 2),(R Z1259 u17 17),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z551,(R Z1498 u125 125),Z2351,Z3644⟩,⟨Z786,(R Z1795 u97 97),Z2682,Z3896⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2912,Z4035⟩⟩,⟨⟨Z330,(R u82 Z1322 82),(R Z2220 u123 123),Z3395⟩,⟨Z632,Z1538,Z2374,Z3739⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R Z2749 u119 119),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1130,Z2043,Z2968,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,(R Z2086 u33 33),(R Z3016 u114 114)⟩,⟨Z401,(R Z1391 u123 123),(R Z2275 u76 76),Z3546⟩,⟨Z694,Z1617,(R (R Z2485 u111 111) u128 128),Z3823⟩,⟨Z970,(R u34 Z1910 34),(R Z2805 u114 114),Z3952⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4154,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1222,(R u34 Z2119 34),Z3177⟩,⟨(R u65 Z449 65),Z1453,Z2330,Z3615⟩,⟨(R (R Z750 u31 31) u47 47),Z1751,(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨(R Z1046 u17 17),(R u98 Z1950 98),(R u55 Z2865 55),Z3979⟩⟩,⟨⟨Z300,Z1274,Z2166,Z3318⟩,⟨Z558,Z1503,Z2358,Z3680⟩,⟨Z793,(R u34 Z1801 34),(R Z2696 u114 114),Z3902⟩,⟨(R u18 Z1089 18),Z2013,(R (R Z2935 u59 59) u61 61),Z4041⟩⟩,⟨⟨Z341,(R u82 Z1329 82),Z2224,Z3462⟩,⟨Z638,Z1545,Z2378,Z3758⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),Z2753,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u55 Z1142 55),Z2047,Z2978,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1157 95),Z2055,Z2994⟩,⟨Z347,(R (R Z1364 u31 31) u59 59),Z2240,Z3489⟩,⟨Z653,(R u127 (R u95 Z1586 95) 127),Z2446,Z3764⟩,⟨Z935,Z1887,Z2781,(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,Z2097,(R (R Z3093 u59 59) u64 64)⟩,⟨Z406,Z1401,(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨Z706,(R u95 Z1635 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R u63 (R u55 Z2817 55) 63),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4161,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1227,(R u34 Z2132 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),Z2337,Z3620⟩,⟨(R u95 Z767 95),Z1780,Z2655,Z3874⟩,⟨Z1065,(R u55 Z1974 55),Z2901,Z4022⟩⟩,⟨⟨Z310,(R u18 Z1290 18),(R (R Z2195 u47 47) u59 59),Z3327⟩,⟨(R Z563 u76 76),Z1513,Z2364,Z3718⟩,⟨Z818,(R u98 Z1827 98),(R u55 Z2712 55),Z3912⟩,⟨(R u82 Z1113 82),Z2026,Z2958,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1163 95),Z2060,Z3001⟩,⟨Z353,Z1369,Z2255,Z3496⟩,⟨Z664,(R u127 (R u95 Z1594 95) 127),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z952,Z1894,Z2788,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4132,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1202,Z2106,Z3111⟩,⟨(R u1 Z423 1),Z1424,Z2320,Z3591⟩,⟨Z722,(R u34 Z1719 34),(R u55 Z2601 55),Z3848⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R u63 (R u55 Z2824 55) 63),Z3966⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u98 Z2151 98),Z3223⟩,⟨Z530,Z1478,Z2343,Z3637⟩,⟨Z780,Z1791,Z2679,Z3879⟩,⟨(R Z1074 u81 81),Z1988,(R (R Z2909 u119 119) u128 128),Z4030⟩⟩,⟨⟨Z318,(R u18 Z1306 18),Z2211,Z3339⟩,⟨Z628,Z1533,Z2369,Z3733⟩,⟨(R Z826 u76 76),(R u98 Z1837 98),Z2736,Z3917⟩,⟨(R u82 Z1121 82),Z2040,(R (R Z2964 u123 123) u125 125),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4110,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1172 95),Z2067,Z3010⟩,⟨Z387,(R u95 Z1379 95),Z2270,Z3521⟩,⟨Z668,(R u127 (R u95 Z1599 95) 127),(R (R Z2482 u111 111) u128 128),Z3816⟩,⟨Z963,(R Z1901 u97 97),Z2795,Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4139,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1216,(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1438,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),Z2630,Z3859⟩,⟨Z1023,(R u98 Z1944 98),(R u55 Z2860 55),Z3975⟩⟩,⟨⟨Z287,Z1265,(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z554,Z1500,Z2354,Z3651⟩,⟨Z787,(R Z1796 u97 97),Z2690,Z3897⟩,⟨(R u18 Z1082 18),(R (R Z2009 u111 111) u119 119),Z2922,Z4038⟩⟩,⟨⟨Z333,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨Z633,Z1539,Z2375,Z3741⟩,⟨(R u82 Z906 82),Z1850,(R (R Z2750 u119 119) u125 125),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u55 Z1133 55),Z2044,Z2969,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R Z2089 u33 33),(R Z3017 u114 114)⟩,⟨Z402,Z1394,Z2276,Z3553⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3824⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u63 (R u55 Z2808 55) 63),Z3955⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1223,(R u34 Z2122 34),Z3196⟩,⟨(R u65 Z450 65),Z1464,Z2331,Z3616⟩,⟨(R u95 Z753 95),Z1753,(R Z2643 u119 119),Z3864⟩,⟨Z1053,Z1958,(R u55 Z2866 55),Z3980⟩⟩,⟨⟨Z302,Z1277,Z2170,Z3321⟩,⟨(R Z559 u76 76),Z1504,Z2359,Z3684⟩,⟨Z797,(R u34 Z1810 34),(R Z2697 u114 114),Z3903⟩,⟨(R u18 Z1094 18),Z2016,(R (R Z2938 u59 59) u61 61),Z4044⟩⟩,⟨⟨Z342,(R u82 Z1331 82),Z2228,Z3463⟩,⟨Z648,Z1546,Z2379,Z3759⟩,⟨Z917,Z1880,Z2755,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u55 Z1145 55),Z2051,(R Z2989 u50 50),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4075,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,Z2056,Z2995⟩,⟨Z348,(R (R Z1366 u31 31) u59 59),Z2250,Z3491⟩,⟨Z657,(R u127 (R u95 Z1588 95) 127),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z937,Z1888,Z2782,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4128,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1197,Z2100,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1403,Z2307,Z3578⟩,⟨Z719,(R u95 Z1638 95),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3840⟩,⟨(R u82 Z997 82),(R u34 Z1923 34),(R u63 (R u55 Z2820 55) 63),Z3963⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,(R u34 Z2137 34),Z3220⟩,⟨Z525,(R u95 Z1474 95),Z2339,Z3632⟩,⟨(R Z772 u111 111),Z1782,Z2656,Z3875⟩,⟨Z1069,(R u55 Z1977 55),Z2904,Z4025⟩⟩,⟨⟨Z314,(R u18 Z1297 18),(R (R Z2196 u47 47) u59 59),Z3328⟩,⟨Z618,Z1515,Z2365,Z3719⟩,⟨Z819,(R u98 Z1828 98),(R u55 Z2716 55),Z3913⟩,⟨(R u82 Z1115 82),Z2029,(R (R Z2959 u123 123) u125 125),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1166 95),Z2063,Z3003⟩,⟨Z363,Z1370,Z2257,Z3498⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2472,Z3794⟩,⟨Z953,Z1898,Z2789,Z3940⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4135,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1205,Z2109,Z3112⟩,⟨(R u1 Z424 1),Z1427,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2606 55),Z3849⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u63 (R u55 Z2826 55) 63),Z3969⟩⟩,⟨⟨Z244,Z1236,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z531,(R u95 Z1484 95),Z2344,Z3639⟩,⟨Z781,Z1792,Z2680,Z3881⟩,⟨Z1076,Z1991,(R (R Z2910 u119 119) u128 128),Z4032⟩⟩,⟨⟨Z320,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨Z630,Z1535,Z2370,Z3735⟩,⟨(R Z828 u76 76),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1126,Z2041,Z2965,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1178 u119 119),Z2076,(R Z3013 u114 114)⟩,⟨Z395,Z1381,(R Z2271 u76 76),Z3525⟩,⟨Z670,(R u95 Z1600 95),(R Z2483 u111 111),Z3817⟩,⟨(R Z964 u81 81),(R Z1903 u97 97),(R Z2802 u114 114),Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4140,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1217,(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R Z1441 u76 76),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3860⟩,⟨Z1025,(R u98 Z1948 98),(R u55 Z2862 55),Z3976⟩⟩,⟨⟨Z288,Z1268,(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨Z556,Z1501,Z2356,Z3661⟩,⟨Z791,Z1799,Z2691,Z3900⟩,⟨(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4039⟩⟩,⟨⟨Z335,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨Z634,Z1541,Z2376,Z3745⟩,⟨(R u82 Z907 82),Z1852,(R Z2751 u125 125),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u55 Z1136 55),Z2045,Z2971,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,Z2091,Z3071⟩,⟨Z403,Z1395,(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2488,Z3830⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u63 (R u55 Z2811 55) 63),Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4157,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,(R u34 Z2125 34),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),Z2332,Z3617⟩,⟨Z755,(R Z1769 u33 33),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z1058,(R u55 Z1961 55),(R u55 Z2869 55),Z4017⟩⟩,⟨⟨Z305,Z1280,Z2174,Z3323⟩,⟨(R Z560 u76 76),Z1508,Z2361,Z3703⟩,⟨Z807,(R u34 Z1811 34),(R Z2699 u114 114),Z3906⟩,⟨(R u82 Z1103 82),Z2019,Z2946,Z4045⟩⟩,⟨⟨Z344,(R u82 Z1332 82),Z2229,Z3465⟩,⟨Z650,Z1547,Z2380,Z3760⟩,⟨Z922,Z1881,Z2762,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u55 Z1148 55),Z2052,(R Z2990 u50 50),Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
