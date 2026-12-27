import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449594) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 972895731106496662) (lf 3326211)) (node (lf 1171471) (lf 1396146124410372118) (lf 123709890978005) (lf 3342667)) (node (lf 47832447049751) (lf 127008023109831) (lf 136904835915977) (lf 3539325)) (node (lf 1318945) (lf 113813011087502) (lf 1666395090623021106) (lf 16107044894))) (node (node (node (lf 9597689991) (lf 136353267253326) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 66526963769369) (lf 3391773)) (node (lf 97316511015053) (lf 33539064422427) (lf 9298167940976811344076) (lf 3244381)) (node (lf 119309428007049) (lf 13490512009) (lf 129758144512170) (lf 133050571571216)) (node (lf 15100813469) (lf 63227757748243) (lf 139104933028083) (lf 15033720928))) (node (node (node (lf 110512261243017) (lf 133055537627226) (lf 110512261243017) (lf 110512261243017)) (lf 16174686353) (lf 136903761928345) (lf 3522863)) (node (lf 3422740499) (lf 139100905971869) (lf 123709823844512) (lf 3309929)) (node (lf 120407060603027) (lf 129206509461643) (lf 132507057627309) (lf 133051108442136)) (node (lf 1384611) (lf 981902380739747986) (lf 66528305946681) (lf 15033172014))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 120960977551514) (lf 3350935)) (node (lf 10182981059645553156114) (lf 696397) (lf 7047274535) (lf 3309941)) (node (lf 103914386137229) (lf 14832738445) (lf 7584194665) (lf 133051376877596)) (node (lf 7046832169) (lf 14564368533) (lf 1711436585126035516) (lf 15704342582)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 1777753) (lf 3514795)) (node (lf 43432789811215) (lf 66524279136297) (lf 139103053766869) (lf 3277139)) (node (lf 83573018345606) (lf 963883583378350214) (lf 132506789159081) (lf 9663922192)) (node (lf 18144022437905) (lf 53331750412305) (lf 134156727763122) (lf 376867))) (node (node (node (lf 10134610055) (lf 14362124374) (lf 10134610055) (lf 10134610055)) (lf 3288719375) (lf 123709622509769) (lf 3440927)) (node (lf 97317584773261) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3440993)) (node (lf 7969822186296669536392) (lf 1044953874296258696) (lf 1941613) (lf 10200793112)) (node (lf 15100813457) (lf 102158438020455122562727954) (lf 139104664576181) (lf 16107044899))) (node (node (node (lf 1006739467) (lf 128657893703776) (lf 1006739467) (lf 1006739467)) (lf 63225878470707) (lf 9150593986187708924056) (lf 3408183)) (node (lf 5570453523) (lf 1548465) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 119857237680266) (lf 1053962173263995018) (lf 925803) (lf 10940022812)) (node (lf 1482921) (lf 6241820755) (lf 1693419987324829752) (lf 16107044910))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 12685090997) (lf 53332555817037) (lf 3227973)) (node (lf 117108525703317) (lf 1745101) (lf 128108608643271) (lf 3424633)) (node (lf 6936696433977169445004) (lf 5436465227) (lf 16175169768) (lf 1335326)) (node (lf 12416524455) (lf 9003002018649834406036) (lf 139104127525053) (lf 16912449590)))) (node (node (node (node (lf 1105927) (lf 117661569302606) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 66526963769431) (lf 3178773)) (node (lf 25840603750407) (lf 12416622745) (lf 139103053766813) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 5436416071) (lf 1925227) (lf 9664151568)) (node (lf 53328528777241) (lf 53331750363153) (lf 68727597867123) (lf 475171))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 11142049619144025096206) (lf 119311441666201) (lf 3195173)) (node (lf 792721505079378060) (lf 33539064438813) (lf 53332287299617) (lf 3162467)) (node (lf 32437673631771) (lf 99740291179273090748661770) (lf 139104396091627) (lf 10201022488)) (node (lf 417827) (lf 133605361361107) (lf 136905641074869) (lf 16644333688))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (lf 133602810945683) (lf 1558296054712647706) (lf 3211577)) (node (lf 14161191059) (lf 1450145) (lf 133056612294818) (lf 3285391)) (node (lf 51129237069845) (lf 7315497035) (lf 876647) (lf 10469531676)) (node (lf 30239724216359) (lf 6241820693) (lf 136905574121656) (lf 475190))) (node (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (lf 16443220149) (lf 68725718605901) (lf 3162439)) (node (lf 1237015) (lf 56630687948871) (lf 127558852591782) (lf 3539321)) (node (lf 8117414155484147122316) (lf 5302214727) (lf 16175136944) (lf 548894)) (node (lf 11879653513) (lf 1540279456911474710) (lf 139104060407996) (lf 14630469690)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 66526963769429) (lf 3490073)) (node (lf 113809185431687) (lf 16711622825) (lf 123709890863261) (lf 3391835)) (node (lf 101715094462613) (lf 7047028745) (lf 7181459499) (lf 123154966773776)) (node (lf 10805813401) (lf 50033618231379) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 14630559834) (lf 84122371432583) (lf 84122371432583)) (lf 132503030833297) (lf 136903762026649) (lf 3309863)) (node (lf 1543675923) (lf 16980091061) (lf 1585320401054597152) (lf 3342691)) (node (lf 32437673615371) (lf 129207314784459) (lf 139104127639725) (lf 123155503644696)) (node (lf 1466531) (lf 120410953375891) (lf 1117027414004367540) (lf 548910))) (node (node (node (lf 10403029131) (lf 16643981413) (lf 10403029131) (lf 10403029131)) (lf 7852171315) (lf 121510733439131) (lf 3440955)) (node (lf 12013756563) (lf 680003) (lf 958565) (lf 3424627)) (node (lf 86322065875085) (lf 14832738507) (lf 843823) (lf 123155772080156)) (node (lf 127004935774343) (lf 16443416787) (lf 68727329235005) (lf 14630469686))) (node (node (lf 112711552966797) (lf 31339772698647) (lf 68725987057741) (lf 3457353)) (node (lf 47832447000599) (lf 113812943986823) (lf 108807456308923179341512744) (lf 3391869)) (node (lf 1288047087694594070) (lf 113813078204559) (lf 64329148424243) (lf 15033171998)) (node (lf 15637749897) (lf 119311441748119) (lf 3195139) (lf 15704342586))))) (node (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 118761685926038) (lf 3350935)) (node (lf 17043571204107) (lf 1515577) (lf 123709890977997) (lf 3490127)) (node (lf 47832446984199) (lf 118211393151111) (lf 136904835915945) (lf 3383707)) (node (lf 18144022470681) (lf 53331750412365) (lf 134706483716307) (lf 16241279006))) (node (node (node (lf 10134560903) (lf 138552290541646) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 123709622509781) (lf 3490077)) (node (lf 97316511015049) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3318163)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 10805780625) (lf 63228026183699) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 9150593986187843240136) (lf 3162419)) (node (lf 5570224147) (lf 139100905906333) (lf 15101296800) (lf 3342697)) (node (lf 120407060603019) (lf 129207314768011) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 1417379) (lf 1089988771796639890) (lf 1693419988130267224) (lf 827438))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 120410617757850) (lf 3547567)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 57731273252903) (lf 3252619)) (node (lf 121506572181645) (lf 15906480269) (lf 7584194641) (lf 136349911810076)) (node (lf 7046897705) (lf 16443482325) (lf 139104664527069) (lf 16107044918)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 53332287348821) (lf 3547567)) (node (lf 43433863553039) (lf 66524279136281) (lf 121510733455517) (lf 3293523)) (node (lf 117657878806662) (lf 1035941177416278150) (lf 1080992019110232232) (lf 10939924496)) (node (lf 53328528793625) (lf 62128917192781) (lf 1099011914909499570) (lf 1335342))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 3154468903) (lf 136904298930391) (lf 3490079)) (node (lf 6493974569610265067656) (lf 1548349) (lf 9298167940976408625308) (lf 3490145)) (node (lf 7969822190145161576584) (lf 1663051) (lf 68727060930637) (lf 10939990040)) (node (lf 1335331) (lf 120410953392339) (lf 134706483601589) (lf 16107462768))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 1794139) (lf 3424567)) (node (lf 10134659219) (lf 1548449) (lf 133606435250403) (lf 3342701)) (node (lf 119857170497674) (lf 1679437) (lf 925799) (lf 10469359644)) (node (lf 1482925) (lf 7852466261) (lf 136905641238745) (lf 16241279022))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622741) (lf 68725987057755) (lf 3260741)) (node (lf 117110136348821) (lf 14228750536) (lf 127558852821190) (lf 3449251)) (node (lf 8117288054694580748428) (lf 5436465223) (lf 132506990739632) (lf 376862)) (node (lf 11342766217) (lf 1761367) (lf 139104597410012) (lf 548922)))) (node (node (node (node (lf 1006706695) (lf 119860592590926) (lf 1006706695) (lf 1006706695)) (lf 12684992683) (lf 53332287348761) (lf 3227925)) (node (lf 43433863667727) (lf 16711622837) (lf 139103322218709) (lf 3490135)) (node (lf 84628054252196339615170568) (lf 5973352521) (lf 7315742795) (lf 113259361976336)) (node (lf 53328528777233) (lf 62128917192721) (lf 66528306159701) (lf 1335354))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 136903762043033) (lf 3227941)) (node (lf 792721505079378056) (lf 68723570860077) (lf 1585320401323098192) (lf 3195235)) (node (lf 50029859676187) (lf 120410416455883) (lf 132507057873101) (lf 113259898847256)) (node (lf 811043) (lf 120410819158163) (lf 139104664330421) (lf 16912769148))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 98968060313746) (lf 1558296054712582170) (lf 3277113)) (node (lf 10403111059) (lf 103366442483872) (lf 827491) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 876623) (lf 113260167282716)) (node (lf 30239724199943) (lf 7852433429) (lf 136905573990584) (lf 548918))) (node (node (node (lf 112710479093899) (lf 136355683172466) (lf 112710479093899) (lf 112710479093899)) (lf 16443154581) (lf 68725718605853) (lf 3211591)) (node (lf 17044108140563) (lf 98531217785703672605851654) (lf 127008761233574) (lf 3187075)) (node (lf 8117414157133615890572) (lf 5302214671) (lf 132506990739632) (lf 13825064990)) (node (lf 15637815465) (lf 1540279456911376406) (lf 1139544861982818492) (lf 15033172026)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 53332287332377) (lf 3522841)) (node (lf 79174434898054) (lf 16711622809) (lf 139103322218653) (lf 3440987)) (node (lf 101715094462601) (lf 99135754527527676485877768) (lf 130307900334283) (lf 126453501706256)) (node (lf 123705863938201) (lf 63227757764691) (lf 112434528969722038816768052) (lf 14362632278))) (node (node (node (lf 110511187370119) (lf 126458467762266) (lf 110511187370119) (lf 110511187370119)) (lf 11879653521) (lf 136904298930377) (lf 3326251)) (node (lf 1812111379) (lf 12684992669) (lf 123709890961569) (lf 3178857)) (node (lf 50029859659787) (lf 129206375243915) (lf 130307900154029) (lf 126454038577176)) (node (lf 1859747) (lf 133605092909203) (lf 1135041812513849524) (lf 13825065006))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 4094107701) (lf 120410684874907) (lf 3473723)) (node (lf 14161240211) (lf 811075) (lf 1892455) (lf 3506547)) (node (lf 103914386186389) (lf 15906480331) (lf 647215) (lf 126454307012636)) (node (lf 92370185240710) (lf 14295916693) (lf 1711436585663037532) (lf 15033172022))) (node (node (lf 774704907479523466) (lf 1396146674501828646) (lf 53332555702301) (lf 3162443)) (node (lf 30238650327059) (lf 127008023060679) (lf 136905372803303) (lf 3416479)) (node (lf 1288047087694594062) (lf 13893189830) (lf 1666395641519816786) (lf 827422)) (node (lf 1400875) (lf 119311441649815) (lf 3227907) (lf 16107044922))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 118761685827734) (lf 3449251)) (node (lf 17043571204103) (lf 66524279136309) (lf 139103322218715) (lf 3244369)) (node (lf 118207768879251) (lf 127007486173319) (lf 136905372803273) (lf 83572547584016)) (node (lf 18144022470673) (lf 53331750412361) (lf 134156727894226) (lf 16643981342))) (node (node (node (lf 11208302727) (lf 119861129461846) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 136903762043093) (lf 3359007)) (node (lf 97317584773263) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3375457)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 129758144315562) (lf 138548129792016)) (node (lf 123705863905425) (lf 102157552558725185994768402) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 8265118743802991411352) (lf 3309875)) (node (lf 3422773267) (lf 1135011022027194524) (lf 15101264032) (lf 3178861)) (node (lf 85772310036618) (lf 981897982156300426) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 1482915) (lf 1089990970819895442) (lf 1693419988130267192) (lf 15435874350))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 1810525) (lf 3178821)) (node (lf 117108257235091) (lf 1679561) (lf 6913024071) (lf 3375481)) (node (lf 121508719730837) (lf 1062970472097464460) (lf 7584161873) (lf 138548935098396)) (node (lf 7046766601) (lf 14832803989) (lf 139104664527037) (lf 16241279030)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 66526426882133) (lf 3383707)) (node (lf 25840603750411) (lf 66524279021593) (lf 139103053766861) (lf 3359063)) (node (lf 1253401) (lf 1035945575462789254) (lf 1117020816129196200) (lf 9664053264)) (node (lf 53328528793617) (lf 53331750395921) (lf 133605831098546) (lf 442403))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 3154468879) (lf 123709622509721) (lf 3522847)) (node (lf 720655664502898824) (lf 33539064504349) (lf 1843297) (lf 3514795)) (node (lf 7969822190145161560200) (lf 50033081294923) (lf 68726792233005) (lf 10200924184)) (node (lf 319523) (lf 133605092925651) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 2885804043) (lf 133055940280416) (lf 2885804043) (lf 2885804043)) (lf 92484965266054652776169490) (lf 51133398278171) (lf 3506487)) (node (lf 10403094675) (lf 1515697) (lf 128658297348258) (lf 3162479)) (node (lf 1286173) (lf 5436448843) (lf 925775) (lf 10469425180)) (node (lf 98967590600866) (lf 5973385237) (lf 136905641238713) (lf 16643981358))) (node (node (node (lf 86321394720907) (lf 133057014022256) (lf 86321394720907) (lf 86321394720907)) (lf 16443187381) (lf 53332555816989) (lf 3293509)) (node (lf 954862087250813074) (lf 1630279) (lf 127558852821158) (lf 3473785)) (node (lf 8117414157133615939732) (lf 44535523106831) (lf 132506990739632) (lf 442398)) (node (lf 15637749927) (lf 47834326425623) (lf 139104597409980) (lf 13825065018)))) (node (node (node (node (lf 2617319431) (lf 123159127523406) (lf 2617319431) (lf 2617319431)) (lf 11611234445) (lf 66526426882121) (lf 3277077)) (node (lf 81605370723237347941498886) (lf 136901614280857) (lf 123709890928797) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 7047094345) (lf 7315742763) (lf 117657408552976)) (node (lf 53328528744465) (lf 101553901283135817486237712) (lf 68727329415253) (lf 13825064995))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 136904298930389) (lf 3309861)) (node (lf 792721505079361672) (lf 68723570860061) (lf 1585320401323098144) (lf 3228003)) (node (lf 50031738724379) (lf 129206509478091) (lf 132507057873069) (lf 117657945423896)) (node (lf 1368227) (lf 133604958691475) (lf 1135043461982863572) (lf 442414))) (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 133052920774802) (lf 1558295504352788506) (lf 3359035)) (node (lf 12013723795) (lf 581699) (lf 860261) (lf 3359091)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 876591) (lf 117658213859356)) (node (lf 56628540203047) (lf 14564368595) (lf 136904768684216) (lf 13825065014))) (node (node (node (lf 95118293082253) (lf 138554706460786) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759956) (lf 68725987057749) (lf 3293511)) (node (lf 30238650343447) (lf 118211393167559) (lf 1908841) (lf 3219847)) (node (lf 18144022454295) (lf 5302181903) (lf 1990771) (lf 14362001438)) (node (lf 12416524425) (lf 1540278906820018198) (lf 3162371) (lf 827450)))) (node (node (node (node (lf 4764917767) (lf 131955220676686) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 66526963769417) (lf 3244315)) (node (lf 113259295359110) (lf 136901614182553) (lf 139103053717661) (lf 3490139)) (node (lf 101715094446217) (lf 14564270279) (lf 130307900137643) (lf 128652524994576)) (node (lf 10805813393) (lf 63228026200147) (lf 112434676543674628493180980) (lf 14630469667))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 16174686377) (lf 123709622395033) (lf 3440943)) (node (lf 3422724115) (lf 16980091053) (lf 15101296856) (lf 3211625)) (node (lf 50031738740763) (lf 129207314800843) (lf 139104396091597) (lf 128653061865496)) (node (lf 434221) (lf 133605361344659) (lf 1135043461982617780) (lf 14362001454))) (node (node (node (lf 13624254603) (lf 131956831289446) (lf 13624254603) (lf 13624254603)) (lf 7852204085) (lf 120960977617098) (lf 3506491)) (node (lf 14161436819) (lf 630857) (lf 7047274595) (lf 3539315)) (node (lf 103914386186381) (lf 13758980237) (lf 13503521123394619293742) (lf 128653330300956)) (node (lf 1384489) (lf 14832836821) (lf 1711436585663037500) (lf 827446))) (node (node (lf 918828891648401546) (lf 1396146674501828630) (lf 68725987057693) (lf 3195211)) (node (lf 30238650327047) (lf 118210990497927) (lf 132506789404873) (lf 3441021)) (node (lf 1288047087694561294) (lf 13893189774) (lf 1666395641519816754) (lf 15435874334)) (node (lf 32438747504683) (lf 118211661586583) (lf 3260675) (lf 16241279034))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 94569476931722) (lf 118211594469526) (lf 3482023)) (node (lf 25840603766799) (lf 31339772715033) (lf 123709890977949) (lf 3162451)) (node (lf 118207768879239) (lf 127008023044231) (lf 136905372803241) (lf 85771570872336)) (node (lf 53328528793629) (lf 62128917192783) (lf 134156727894194) (lf 16912449566))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 119311441764505) (lf 3408159)) (node (lf 97316510998665) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3408225)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 129207784521898) (lf 85772107743256)) (node (lf 15100813465) (lf 102158438002440724053245970) (lf 139104664576213) (lf 15704809578))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 63225878454323) (lf 9150562459341049888920) (lf 3359031)) (node (lf 5570256915) (lf 1548473) (lf 1859683) (lf 3244397)) (node (lf 119857237680274) (lf 1053955576194228362) (lf 1135039063399170220) (lf 10469228572)) (node (lf 1417385) (lf 1744981) (lf 1693419988130136120) (lf 15704342574))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 53332555817045) (lf 3195205)) (node (lf 99516339658901) (lf 1745097) (lf 6913024039) (lf 3408249)) (node (lf 121508719730829) (lf 1695823) (lf 132507057856689) (lf 286750)) (node (lf 11879653543) (lf 16443416725) (lf 139104664395965) (lf 16643981366)))) (node (node (node (node (lf 89070240874630) (lf 16643981379) (lf 89070240874630) (lf 89070240874630)) (lf 7315365933) (lf 53332287348809) (lf 3244303)) (node (lf 43432789794827) (lf 11511308765289616048152) (lf 121510733389981) (lf 3408215)) (node (lf 31338296188951) (lf 1646665) (lf 1117024664621220008) (lf 9664118800)) (node (lf 18143888220177) (lf 62128917192777) (lf 2007157) (lf 1335350))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 136903762043081) (lf 3178789)) (node (lf 792713258540826760) (lf 68723570860085) (lf 53332555800609) (lf 3539297)) (node (lf 1269787) (lf 50033081278475) (lf 110016382146554406048989228) (lf 10200989720)) (node (lf 352291) (lf 118211795902611) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3522871)) (node (lf 12013707411) (lf 1515681) (lf 133056343859362) (lf 3211631)) (node (lf 33537319477275) (lf 6241755211) (lf 925743) (lf 10469457948)) (node (lf 1368103) (lf 7852499029) (lf 136905574121688) (lf 16912449582))) (node (node (node (lf 112709673787531) (lf 136355548954736) (lf 112709673787531) (lf 112709673787531)) (lf 12685058197) (lf 68725718605909) (lf 3342661)) (node (lf 954862087519248530) (lf 47834058006599) (lf 1044962122311188646) (lf 3506553)) (node (lf 8117414157133615939724) (lf 5436465167) (lf 16175169712) (lf 475166)) (node (lf 12416589993) (lf 1540279456911474758) (lf 139104597278908) (lf 14362001466)))) (node (node (node (node (lf 1543626759) (lf 13825253454) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 66526426882073) (lf 3375385)) (node (lf 113809185431691) (lf 12416524441) (lf 139103322218701) (lf 3359067)) (node (lf 84122774184073) (lf 5436416009) (lf 7181459531) (lf 119856431841296)) (node (lf 88521223381137) (lf 1728595) (lf 68727329415221) (lf 13825761358))) (node (node (node (lf 40134926082057) (lf 123159932829786) (lf 40134926082057) (lf 40134926082057)) (lf 16174686381) (lf 123709622493337) (lf 3326245)) (node (lf 1204243) (lf 12685058205) (lf 1585320401323032608) (lf 3309923)) (node (lf 32437673615379) (lf 113813212455051) (lf 139104127639757) (lf 119856968712216)) (node (lf 1400995) (lf 133605361377491) (lf 1135043461982863540) (lf 475182))) (node (node (node (lf 9597722763) (lf 16107044965) (lf 9597722763) (lf 9597722763)) (lf 4094074931) (lf 121510733439179) (lf 3391803)) (node (lf 14161207443) (lf 614467) (lf 893029) (lf 3391859)) (node (lf 88521223397517) (lf 5436448781) (lf 843855) (lf 119857237147676)) (node (lf 88859811084653856798556166) (lf 14832804051) (lf 2072701) (lf 14362001462))) (node (node (node (lf 112710479126669) (lf 138555109113976) (lf 112710479126669) (lf 112710479126669)) (lf 31339772796967) (lf 53332555767837) (lf 3342663)) (node (lf 47830836387863) (lf 127007486189767) (lf 66528037642313) (lf 3375485)) (node (lf 18144022454287) (lf 12322785372643846045710) (lf 64329148555315) (lf 14630469662)) (node (lf 15637881001) (lf 119311441748167) (lf 3187075) (lf 15435874362)))) (node (node (node (node (lf 4765048839) (lf 133054732320846) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 53332287234073) (lf 3375389)) (node (lf 79724190736521) (lf 33539064487979) (lf 139103053652125) (lf 3539291)) (node (lf 119309428007061) (lf 15638012103) (lf 129758144512202) (lf 131951059927056)) (node (lf 123705863938193) (lf 63228026216531) (lf 112434676557187076642734132) (lf 14631067738))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 136904298930329) (lf 3457327)) (node (lf 1812127763) (lf 16980091037) (lf 123709823844512) (lf 3228009)) (node (lf 85232590957988797898440714) (lf 120410416439435) (lf 139104396091565) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 1089990970954121427) (lf 2039929) (lf 14630469678))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 120960977617050) (lf 3522875)) (node (lf 1220629) (lf 696393) (lf 7047274567) (lf 3277173)) (node (lf 103914654638221) (lf 15906611405) (lf 1974385) (lf 131951865233436)) (node (lf 3825541159) (lf 16443449557) (lf 1711436585662906428) (lf 15435874358))) (node (node (lf 918828892453707914) (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 47830836371463) (lf 127007083520135) (lf 132506789404841) (lf 3506557)) (node (lf 1288046537603203086) (lf 13893157006) (lf 1666395641519685682) (lf 15704342558)) (node (lf 32438747488267) (lf 118761685926086) (lf 3293443) (lf 16643981370))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206243cc3b707fd 0x1f1243dc54b0a9a 0x1f2243ec85d0a9e 0x21f643e854b0ab2) (w 0x18f243fc7030c49 0x108439d463d8dd6 0x212c210873e9103 0x18404d488390de)) (q (w 0x21844408846910b 0x221e37586e89103 0x13aa444c13d0fe5 0x10c4175488b8996) (w 0x223e37586a8911b 0x4f43fb48918dd2 0x21fc35248939076 0x225e38186e4912b))) (q (q (w 0x195244cc7030d49 0x225c32346558e06 0x226e19e845c912f 0xdfa44ec1ed0a1d) (w 0xcdc175489f8052 0x18b6305862c9143 0x11b43af48a382f6 0xbb41bf48a5907e)) (q (w 0x22a617683ee914f 0x2172455c1070809 0x5ea456c5490aa2 0x1bcc32148af827a) (w 0x22c613685bc8c87 0x22ce0c580f502f9 0x15a245ac26104a5 0x1b8c30948b78a62)))) (q (q (q (w 0x22e621985d48c27 0x73245dc5a10b11 0xafc40048bd8522 0x1be437d86a6917f) (w 0x230e30686f69183 0x1a0a355c6ad0d55 0x181432546838d5a 0x231646186248c0b)) (q (w 0x3a463c895096d 0x1a5a464c1410286 0x233635288cb8e06 0x195a467c6090cb9) (w 0x234631386578df6 0x3a467c8cf0d39 0x232c37b479f8f3e 0x23563d9800e91a7))) (q (q (w 0x3a3d0c7a1001d 0xc041bd47938f26 0x236624b84c291af 0x131421e843705d6) (w 0x125c24982ea91b7 0x22f614b88bc91bb 0x237e246833308c1 0x18fa446c4271119)) (q (w 0x240a346078c0e 0x1c0c32341478292 0x18fe12182a48293 0x1a42470c6090c99) (w 0x239631488e38dd6 0x1c0c34648e787e6 0x18a2475c6e511d3 0x238414048ed8c0a))))) (q (q (q (q (w 0x1e3c00748ef8c56 0x190630586408f1f 0x1f9a478c48d05d5 0x23ce3ed87d70822) (w 0x1be247ac8e90d49 0xa6c09648f78df6 0x1826304862a91f3 0x18c2315c4330ba5)) (q (w 0x19460df86510dea 0xb8a3cdc79b0399 0x1ecc0e648fb8cca 0x1e042a687728f67) (w 0x153c2ac84f891fb 0x6fc301863691ff 0x18de2d085d28c07 0x3a480c53d0ad1))) (q (q (w 0x195c324490381b2 0x241e14082a5120b 0x3a484c5a10b0d 0x132c290490b80ca) (w 0x243e37d8698921b 0x244e22889118d1e 0x245641784fb1055 0x1f2248bc53d0add)) (q (w 0x192a48cc7c509f6 0x594077463d8c7a 0x26a0b2c26f07ca 0x192e1bf837b00c6) (w 0x130c1bd835905d5 0x2476473817c9237 0x117248fc76b0f7a 0x154c3bf4921867e)))) (q (q (q (w 0x1e2c00749238ee6 0x1e5e3cb800e924b 0x249e21383af0805 0x24a60f381ed0ae1) (w 0x24ae2a8854b10c9 0x1f22496c3230ae1 0x1f1a497c8650aaa 0x24be497854f0a92)) (q (w 0x24c6033852509a1 0x24ce3de84110f99 0x24d63e085551091 0x1d644288473106d) (w 0x24e627e8328926f 0x24ee109821f0a49 0xa9a49ec30506fd 0x1b62100c2b50402))) (q (q (w 0x24fe32c86d98dd6 0x19224a0c7030da9 0x230c36a49438df6 0x230e32a86e48dab) (w 0x17142ed88f70dcd 0x18f631e827a928b 0x18bc4a3c6f30be9 0x17124a4c1bf0002)) (q (w 0x164c2e3494b89ea 0x253e21085c6929b 0x1b5a4a8c5910f09 0x250437246d78df6) (w 0x2556192804292a7 0x24a8c9510f0d 0xdfa2fac5f70bea 0x16442bf45f78062)))))) (q (q (q (q (q (w 0x9fc44b85c892af 0x256e030820692b3 0x253a305c60b0cbd 0x6ec267465f8516) (w 0x253e32a86f6899f 0xe024aec5df054a 0x18c293495f867a 0x14c4290496180c2)) (q (w 0x17b42c7857c92c7 0x259e2c785ea92cb 0x25a62c782ab0bdd 0x16024b5c5310bd5) (w 0x1224478496d8492 0x25be1ef85b891e3 0x25c644681050801 0x17aa482c9050545))) (q (q (w 0xa924b9c5f104e2 0x8ec05549758492 0x25e627e856892ef 0x17c24bdc5290ad1) (w 0x1bcc343497d87c6 0x19ea4bfc6650d0f 0x1644411467b8de6 0x260e19e84629303)) (q (w 0xdfa4c2c1cf04fd 0x108c175498785ee 0x2626203840305ea 0x118a4c5c2f50809) (w 0x120c175498d876e 0xbc0198406931f 0x264e1ee82ea9323 0xbaa4cac2f506f5)))) (q (q (q (w 0x7cc28649978666 0xbaa4ccc5690ade 0xbaa4cdc3df064a 0x101a4cec4230852) (w 0x116c201499f8606 0x268e21d82ea9343 0x1a624d2c31d05d5 0xf5c17549439286)) (q (w 0x175413685ba934f 0x12044c749a98b9e 0x26b620b85c69357 0x142a4d7c58f0b9d) (w 0x26c62e785d303ee 0x3a4d9c1db09d9 0x1bdc2f0472b8e56 0x251c332460d8c1a))) (q (q (w 0x16f2332c2e30002 0x179e2f3894784e2 0x13120e0c1c1001d 0x26d617282e9088e) (w 0xa924dbc3df0bd5 0xc7418449b98c16 0x129417484a69377 0x129e1c984b8894b)) (q (w 0x22aa4dec3b70805 0xf8c2c249bf911a 0x270e1d8845f1383 0x174a4e2c33d06f5) (w 0x100a0fbc5cf03ee 0x12d24e3c407063a 0x272e0bc89c9912a 0x2736231835908bd))))) (q (q (q (q (w 0x189a4e7c0f702f1 0x6a426149d18df6 0x11444a1827c93a7 0x19924eac39f0492) (w 0x1612197c32d065e 0x19c1a349d78996 0x5f24ecc45f08ba 0x7324edc27d11da)) (q (w 0x7dc2f58269043e 0xd7c2a249dd8ba6 0x113c306869693bf 0x278611e856a8c1b) (w 0x278e01383210089 0x12e24f2c4fb0ae1 0x5e24f3c3f311ea 0x274434c49e9827a))) (q (q (w 0x4f422989e913a3 0x10f421b82ea93d7 0x268e21a89a293db 0x15c42b4821d13bd) (w 0x27c644a84b893df 0x27ce044838902f6 0x239a4fac13102f1 0x27de4e780f70826)) (q (w 0x27e617583ab0689 0x27ee38281850e4d 0x2d405880210089 0x11618084068043) (w 0x192a4fec46b08a5 0xdf24ffc37f0056 0x280e0338a0180be 0x233622888cd0969)))) (q (q (q (w 0x1a742bd86ad0db5 0x281e0fa8042940b 0xcc430086610d01 0x14dc28f4a098002) (w 0x73429a850e9417 0x1a4a506c5ab0b46 0x283e13e88e191c2 0x61c09680e90e95)) (q (w 0x23b413e4a118302 0x1f3a50ac1791427 0x14d40e64a178a62 0x7dc4d882611433) (w 0x285c3e44a1b8ba6 0x1a4444784b4943b 0xfc4472817c911f 0x27c64f88178943f))) (q (q (w 0x404473c8e702f1 0x288e27f84ec9443 0x1d2a512c3850971 0x62c3964a27830e) (w 0x11ac50b887c9453 0x189438186a5096a 0x18963b587b713d2 0x1cb2337c66f05c5)) (q (w 0xa0c0878181024e 0x1a3c2e384b507e6 0x1be437d86e70d4e 0xf9c3e7846b0bb6) (w 0x43e2c783df0b4e 0x12e423583871439 0xe40914a17896a 0x151c0ec8a22943b))))))) (q (q (q (q (q (q (w 0xcc2764a2b839a 0x28ac0e38a0d09d6 0x132c2c285ab0b4e 0x28644d84a2b85d2) (w 0x22d42e94a1983ee 0x28be20180d5145b 0x28c62d184250b12 0x28ce2e284e104fd)) (q (w 0x634508803d0e19 0x28cc14187b713d2 0x1dac43e8535039a 0x189c324865f0e5a) (w 0x176c37c86fb0dce 0x1ed4294878b08d6 0xf7c2d5858f0f8a 0x28462d387cf01e2))) (q (q (w 0x2844519c4bd0f81 0x28461ef83e30806 0x9f425a88990c8d 0x11ac3b580f50316) (w 0x90c43e85310f9e 0x1024213872d0516 0x191e50885890f6a 0x634386809706f9)) (q (w 0x100c078876b0c4a 0xb4c12080428c4b 0xfa42528199025a 0x94c0e4826504c6) (w 0x21f42988535117a 0x3c31284210e5a 0x12b4323840301aa 0x28c43e68a110b12)))) (q (q (q (w 0x236a1f4c7bf0f16 0x69c26244a5834e 0x262406a81090c4b 0x16241f487c1133a) (w 0x1e2c51887cd1422 0xdea1f4c7bf05d2 0x4f43db4647861a 0x191a45ec17f1133)) (q (w 0x155c3e243e987d2 0x1a4e35686928c8f 0xfa446dc5570f75 0x2410343e98f8a) (w 0x253c2f04a1184a6 0x90c3db82b5054a 0x1e2c464874b025e 0x12241f187cf0b12))) (q (q (w 0xfa4231845d08ca 0xd0400743e98a52 0xffc201830b01aa 0x138c1f682809193) (w 0x170c22787b5021e 0x1b9c324869701aa 0xd0437d8703001e 0x176c3dd86f90dee)) (q (w 0x14a43c5846b0aae 0x1634121858f0656 0x169c3e785a30f9a 0x94a1f6c51b0b0a) (w 0xfb451944e38f16 0x1efc3e283e307be 0x28ca1f6c51b0b0a 0xf8c1ef83ed1266))))) (q (q (q (q (w 0x1ef428d85850b46 0xd0c481845e87db 0xf7c1f188c907da 0x146c3c585850b1a) (w 0x198c32743e987d2 0xffc018840287db 0xdf4016837a8c9f 0xc0c01483809193)) (q (w 0x23243dd4381933e 0x28c61f487c50aae 0x26e2519c28b0f69 0x98c12949b9827a) (w 0x28d63c588dd0bde 0x16142c685ab09c5 0xfa40028a310a36 0x28c615a82a487d3))) (q (q (w 0x94a4d9ca0d1365 0x16ac3c5840301aa 0x132c2c2858d07be 0x71c4d94a0d87d2) (w 0xfb414049b38996 0x43c2ed80f10e02 0x1ed43e0893308d6 0x13b417681cf097a)) (q (w 0x151c0e684ff09d6 0x1efc50687bd1366 0x1e2c51582e90a52 0xf8c1ef85ab0b1e) (w 0x168c3e6858d0486 0x132c2c285a70f9e 0x19c481410f87d2 0xf8c08789c308ba)))) (q (q (q (w 0x132c51585850b1a 0xffa087c78b07d2 0xc32185c64f0616 0x5ea1f4c37b1192) (w 0x26ce25b8903912a 0x2836175853310f9 0x10ac25e4a2b821e 0x28e60328206946f)) (q (w 0x163429382671421 0x14ec51584cb0b0a 0x1e2c08782eb06b6 0x174c1498a18821f) (w 0x4043b54a118f16 0x53c0b6874a9433 0x11440c082ab025e 0x1bdc34d8a170bc2))) (q (q (w 0x1a4438186eb0d4a 0x1eec17883ef0d1a 0x1ef4508893307d2 0xf6c1ea83d907ae) (w 0x1f3c175846b075a 0x14a443e85310a66 0x1f043e2810f072e 0x1a360c6876a829f)) (q (w 0x3c04c86918e1a 0xbc43dd834106fe 0x24cc25a83ef05da 0x1bec352868f1436) (w 0x113c34b86990e06 0x21f429887cf08d6 0xf541ec87bd0b0e 0xd6c17583b5075a)))))) (q (q (q (q (q (w 0x1e2c0a7832b0a36 0x1f043e2810f072e 0xbc60808178829f 0x53c3df83b11419) (w 0xd7c25e414f821e 0x10ac508c2eb141b 0xf5c25e4a17875a 0x14cc50dc2eb07aa)) (q (w 0x53e087814f10fa 0x6040c3816b0e95 0x28ee35186e09457 0x28f6171859d0cda) (w 0x1aa451fc8e307e1 0x13b40f485d49483 0x14ec0e64a438a06 0x29161ec85a505d6))) (q (q (w 0x291e2658a430ba6 0x24524c2070a4d 0xbac1e0835b0a76 0xf5c4ee85ee9497) (w 0x14dc2d082eb07aa 0x60405a870c93bb 0x1a9c25984b50726 0x11ac2ed86f90df6)) (q (w 0xef448584608727 0x7ac0f383930f7e 0xd8c276852703b2 0x1f3c281835b06be) (w 0xf642d08a4505d6 0x43c294878b0b1e 0x1eea0ecc14f0996 0x242e46b83938a9a)))) (q (q (q (w 0x37417583c106b6 0x53c26581d90b0e 0x28ec33a41d9821e 0x97c00e82f30b36) (w 0xfbc1f88387071e 0x1bdc34784b30bb6 0x1a6438186fb0d4a 0xcac227860d0d2e)) (q (w 0x151c3de82170a4e 0x76417483c7075a 0x1f0c3dc844b08d6 0x43c1cb85290aea) (w 0x1f240a784cb09b6 0x11820ecc5d70b7e 0xd7c29d85271472 0x18361d882eb06b6))) (q (q (w 0x76433ac7bf0996 0x43c4ee87cf029e 0xf6452541d98f16 0x112c0a784cb0f16) (w 0x291a34cc10f142e 0xf541eb84c1059e 0x1a642c380dd0782 0x53c3c584cb0896)) (q (w 0x43c0ec87c1142e 0x76430687be83b3 0x53c265810f0f16 0x183633482e283b3) (w 0x29142c380dd1169 0x53c2658a43148e 0x764204878b021e 0x4bc515876a83b3))))) (q (q (q (q (w 0x1a9c34b84b508a2 0x1be437b86fb0e06 0x163c2de82730bb6 0xf02334c7cf08d6) (w 0x19a42c380dd1216 0x19a6265844b072e 0xff425b8181024d 0x143c37d84eb0d4e)) (q (w 0x9cc2ed81c90df2 0x1a662c788b10b7a 0x13ac276830703b5 0x72427146f98a1e) (w 0xe1c34c85870df2 0xeec46b872d0f76 0x19a420489330842 0xd7c1b187cf08d6))) (q (q (w 0x1e2c175835b0a6e 0x53c265810f0a52 0x138e0ec87cd0f92 0xcc00783410611) (w 0x143c29384eb09da 0x76a334c1c7042e 0x143c27584ed060a 0x1a640e482528d33)) (q (w 0x13b401983088d33 0x1a62458c4eb0df3 0xf642c383930996 0x43c3c584e3076a) (w 0x7643e4814f0996 0x13ac44e84f289c7 0x1e2c27186748d33 0x2842271c14f021e)))) (q (q (q (w 0x227608783ad07ee 0x112c087878b1495 0x1a6427187c1113a 0x242e0ec814f0996) (w 0x19a42c38a350a8d 0x242c17483b507b2 0x1f0444e810f0f16 0x53c265869909c6)) (q (w 0x43c3c5867503b2 0x13ec2e741d9829e 0x149c4ad837c89c7 0x19a6265800f0682) (w 0x13cc33ac02b06fd 0x132c334889d860a 0x242e1a28a488cd3 0xc18481db09e5))) (q (q (w 0x132c45884ff1216 0x14d43c586689217 0xed41d883ad1216 0x76429a853305d6) (w 0x43e0a7810f0f16 0x1ed414581a70e59 0x76609e876a829f 0x16842f546698552)) (q (w 0x2776514876a9217 0x28463c5800f020a 0x1daa50bc32b0a49 0xcd41f44a29830e) (w 0x117251cc2eb146b 0x176a51dc3390906 0x3dc3964a458b1e 0x292609e8452948f)))))))) (q (q (q (q (q (q (q (w 0x16f2336c66d05c5 0x292e2c2858d04ce 0x256a526c8910b85 0x14941be856f0422) (w 0x62c3b54a4f866a 0x1e2c52788da94a3 0x21f417587c5021e 0x100c082872c949f)) (q (w 0xb8a529c4090842 0x1094517497f92fe 0x22643b54a2f8f16 0x1c0c34b89fd14ab) (w 0x1a5e23584b50d4a 0x634381c2410e19 0x174a52cc76b14af 0x296434b8409059a))) (q (q (w 0x168c2b783e90656 0x1eda34bc10f10fa 0x19a612181fb0cd2 0x1a5e3e2869711b5) (w 0x114a52dc6ad0d39 0x4d419582a5119e 0x1d2c0e687b71276 0x1274155826303ee)) (q (w 0x242c2f6846507ba 0x297612185a30f16 0x43c52e86970f9d 0xb342b746978f82) (w 0x1a5c4d189b10ba6 0x1624174810f145e 0x28b234bca4f0b46 0x118c22e80d907ba)))) (q (q (q (w 0xfcc07b876a945b 0x28b419e88da945f 0x1a5c3df87c50f16 0x1a5e52785a30b12) (w 0x21f2516c10104f9 0x1a5c0878a4f9332 0x297609a87b68d2f 0x149452fc06106f9)) (q (w 0x147c034834494c3 0x124c2f54a638a42 0x4043da4a658b4e 0x130c1ee84c494cf) (w 0x29ae109820694d3 0x16141ef83e30979 0x12f42e588b094db 0x17c45258a6f946e))) (q (q (w 0x29b41758359066a 0x147c0348a6b0b0a 0x43c34b890d0996 0xaa43db4a6d8f16) (w 0x90c0fd89c3025e 0x29ce27a85c294e3 0x29d63e688b11266 0x1ba4375865914e1)) (q (w 0x364007864f14ea 0x16342c7878b1386 0xd142c285a307be 0x1ba63e082e900d2) (w 0x1a74375c1d913f9 0x19a43db865d0d5a 0x1a7618083fe8cd3 0x1ba419e86690f7d))))) (q (q (q (q (w 0x163448685a70f9e 0x132c28f832b0b0a 0x29b43e08697021e 0x17c433487ce8dd3) (w 0xbac19c83590f7e 0xcac53687c10dd2 0x163428f806914d6 0x43c34b890d0996)) (q (w 0x13ec2b446698f16 0x1ba60c189ce8d2f 0x19a23c5c3d50979 0x6ec2664a6d9436) (w 0x76e0da81da899b 0x81a268c1bb09a1 0x6e412a4207836e 0x94e0dc825284ab))) (q (q (w 0x179a45ac1b91169 0x6e453545e787c6 0x6be0d7820294d7 0x1672101c4d509f1) (w 0xb5c19844f989b2 0x167626c859e8663 0x93a2cdc4d90b35 0x6c4126424f8362)) (q (w 0x14be26b852e849b 0xe921d4c2d90751 0xb641d343a585b2 0x75e0d681d6874f) (w 0x1322179c2d505e5 0x135447f44c98366 0x23fe08289268b3f 0x256a493c2f71271)))) (q (q (q (w 0xb5c5044939836e 0x24c60dd893092b7 0x246a197c2d7065d 0x17fc000491b85ca) (w 0x180630080008bff 0x22fcc5f90001 0x17f400045fb8bf6 0x17f631781be8003)) (q (w 0x6fa317c631037d 0x18d40df46318c66 0x18ce33382e2837f 0xc6a171c66b05c5) (w 0x1b3c2ae431b8cf2 0x1576366855c8c6b 0xc6a310c6fb0c41 0x1ab430c431b8da6))) (q (q (w 0x188e35686228c33 0x1ac230dc6630c35 0x1bcc33846638de6 0x1576379855c8ccf) (w 0x19f2335c6f50d65 0x1bd42fc46718dea 0x18be37a862e8bf3 0x1ad2319c6f50c65)) (q (w 0x1b8c35f46798dc6 0x17ee37185fa8cfb 0x1832318c6e30c61 0x1b44000460d8dc6) (w 0xb8e36882e28003 0x17fa345c6a30d15 0x1a8c33645ff8d46 0x18ee330863a8cdb)))))) (q (q (q (q (q (w 0x3a300c6610c01 0x71400741b5836a 0x6ee0dd800e838b 0x3a0d5c1ab001d) (w 0x6e400741b7836e 0x70e0e1800e8373 0x3a330c769001d 0x1eb400746a38f46)) (q (w 0x1ac63d5800e8d5b 0x3a359c749001d 0x1e9c00746b58f62 0x3e385800e8d7f) (w 0x732003c0070399 0x340e6400b8016 0x134c16d84c8801b 0x13260328930839b))) (q (q (w 0x27da366c18d13e5 0xd6425e46cf8316 0x1f1451c88da8da3 0x1722369ca6d05d2) (w 0x18449246e39466 0x149446486f386fa 0x1f142ab87bb066a 0x43c53686690776)) (q (w 0x1bee176837a8deb 0x1b4a385c2d10989 0x8dc10346d38dea 0x174a3a4c56f0deb) (w 0x72c1294769916a 0x228a3d1c0dd040e 0x1d2c378808914ba 0x66c2e1870d0ed6)))) (q (q (q (w 0x22c422384f5034a 0x1f340c084090f76 0x1eae168856e8f4f 0x29bc3d383f70d32) (w 0x130c3d185870b1e 0xcd41748069097a 0x286c19c87bf06b2 0x132c28f8669121a)) (q (w 0x1f22369c6d3021e 0x14342b847a38f56 0x1e9e2a2821d038e 0x16123d6c1351461) (w 0x15443e247b1899a 0x1b4c46dc7c71147 0x27ce2a887c69263 0x1d2a4fbc2cb0bdd))) (q (q (w 0x1c0dc4a098342 0x3742c34a1b8016 0xd7c2b74a318782 0x19162ff86449467) (w 0x28e62e388eb07e1 0xfa2536c1a7088d 0x4cc1784a6f8666 0x27061eb89c094e3)) (q (w 0x29de2c383d90b19 0x1daa53cc2f10f69 0x18c1a44a7b82f6 0x29fe1bf837b14fb) (w 0x24bc4f78a8189d2 0x2a0e3e385530f76 0x2702542c5530f75 0x2a0e24084931506))))) (q (q (q (q (w 0x1b4c543c5530f8d 0x15c410e85449513 0x2a065408a8b8ad2 0x2a3622585d7125e) (w 0x17bc547c2cb0985 0x2a0c54687cf1523 0x2a243dd86d305d6 0x6840a24a8d9262)) (q (w 0x98c1294a938986 0x248406c8a92952b 0x162454687bf08be 0x1eec36982eb1506) (w 0x12f2546c9311512 0x2a0c5468a9387be 0x2a36369893105d6 0x2a0c5468a930b09))) (q (q (w 0x2a36369893105d6 0x2a4e2f7821f0a85 0xbac541878b1519 0x114a3c5c6d31262) (w 0x11cc09a85e111a6 0x144c2f04a83856a 0x273c46285e0951b 0x1cb415a8473026a)) (q (w 0x6840d3874b0ed6 0xc144924a978302 0x13ec2748a4a9533 0x11441cb892f0ad2) (w 0x1dac0bd8627121e 0xdec3a5808114ba 0xd7c1ac849906fa 0x131425e818108ca)))) (q (q (q (w 0x2a243dd85d705d2 0x2a26369878b1262 0x130a54dc6010d71 0x2a7e24c8a9d833e) (w 0x24ba550c1a10985 0xe5c4544aa38da6 0x189c47b8a8c9153 0x1c340c2817913d6)) (q (w 0x15bc3a58241056a 0x4f4232835f0932 0x1ed43db84c30202 0x111c3de876b034e) (w 0x1e2c17486d30f8e 0x27bc16884c2951b 0x1b4c54684fb0ae2 0x15c2546c9310bae))) (q (q (w 0x1eac48d4aa58e06 0x1eec46b830106b6 0x1f1c54682e90aa6 0x2a2455189310da6) (w 0x1c4924a898f16 0x1622546c00b001a 0x2a9e1218aa3872e 0x130a554c4970979)) (q (w 0x2aa42238aab834e 0x1f3c3c5849705d2 0x16845484aa99512 0x2a243e784971552) (w 0xb2c2f84a918f16 0x130c54288d706b6 0x2040bd42cb892e 0x1b4c16587c69553))))))) (q (q (q (q (q (q (w 0x1e2c54487cf1262 0x4cc4e742cb9522 0x69c0d0872d0e96 0x105c51f49cf8302) (w 0x299c3b54a3f8c52 0x2a12544c3f114cf 0x111c1db845d0666 0xba436987c7034e)) (q (w 0x1efc24184bd0986 0xdf2542c78b0596 0xb442b84a918666 0x130c49784fb155b) (w 0x163c2c24aaf8906 0x1efc5578a849563 0x1e2c49886d30596 0x15ec36a85da8597))) (q (q (w 0x114c1d1832e8da7 0x234c228432f88a2 0x114448883f08f17 0x234e1cf841701ee) (w 0x14a40bc88c50bb5 0xc2c4c480f11332 0x1cb409988d30f7a 0x16441eb81a70ed6)) (q (w 0x13140c082cb0f96 0x124c3e784950e96 0x21f423284810f7e 0x231617583dd0f9a) (w 0x232c15a86f70bbd 0x24c652e84510f6e 0xe7c3de869d0725 0x1d2c3e784651262)))) (q (q (q (w 0x1efc1eb849507ba 0x1f2c3e685910902 0xbac24987cf0596 0x298a1c9c7c9118a) (w 0x15ec2ed84c70a52 0x1a6c46586d90dee 0x3e451c493188a2 0x18b44e7876a9313)) (q (w 0x29741cf84510d3e 0x15a42748a629473 0x1f1c47b85db0a52 0x1dac0bc85530c4e) (w 0xffc20187bb01e2 0x297451c87bd0d3a 0xe4c3df84c50302 0x11943e68591118a))) (q (q (w 0x124c3e783d707ba 0xbac24084950e96 0x13121c9c2cb0f96 0xf8c1ee85d3059e) (w 0x2a32167c39305d6 0x11421c9c2930532 0x1e2c2ef449393a2 0x1daa3c5c2b5026a)) (q (w 0x232c229837302fe 0x177c38086f70c5a 0x16443db82b5026a 0xc341bf48c581e2) (w 0x1142542c0630006 0x2abe2ef87ad0af2 0x1302559c5350add 0xb3c25e4ab58342))))) (q (q (q (q (w 0x3d41248a14956f 0x1cb43da814f0f6e 0x2ae60c081a70ed6 0x28242608abb94ba) (w 0x1f2c3e682cf0982 0x85c2a34a098596 0x147c55fc527157b 0x273c07b8a3e9583)) (q (w 0x69c396876b073e 0x283e1248a0e939f 0x1ed43db83f10516 0x10dc396840914ce) (w 0xbac21187bd073e 0x28243e682cb0f96 0x10de14589888847 0x287a4c4c58f0af5))) (q (q (w 0x282620b80f70312 0x1b2251fc53114c5 0x2b0e107852f0cda 0x2aee0d08abb0e95) (w 0x18bc562c6bd0405 0x2a6e54d81cc8c5f 0xfbc563c4e50af5 0x2b2e03189249593)) (q (w 0x2b361f98081114d 0x100c32780d31249 0x117422f8067159f 0x24ba569c3ab15a3) (w 0x9243da4ad5867a 0x23244924ad78f6e 0x282222dc45b1406 0x1cb43b58a098112)))) (q (q (q (w 0x15343e44ad9834e 0x4bc55c84c295b7 0x24f44924ab988be 0x2adc1ea8ab895bb) (w 0xb3c17584230f7e 0xb3e16587cb0f9a 0x108e4b881071249 0x256a462c4731189)) (q (w 0x11cc3c5497186a2 0x2b7e15f816c8f17 0x2ada570c39f0f79 0x2ade16782eb086a) (w 0x17bc29c82691519 0x16b40fb85d30bd6 0x16b454985ea95c7 0x2b96097845e9527))) (q (q (w 0x100a560c33d1581 0x4d45574ae7872e 0x11cc2284aaf88e6 0x15343d14ae98266) (w 0x1e8e3dd8ab706be 0x1cb2575c2710be1 0x67c0cd870d1412 0x2bb613885b89413)) (q (w 0x1e8e26287a30979 0x113a577c6d90d35 0x3340764a05940a 0x101a076c17302de) (w 0x13d42b44af1805a 0x1a6c4438af38b86 0x16443c587b695eb 0x101a57bc4990e96)))))) (q (q (q (q (q (w 0x15a428f84e9118a 0x154c3e287c90f8e 0xe7c3de85570a9a 0x12643a58af7072e) (w 0x1eec261835f06b2 0x1f3416587cb156e 0x17ac57685f0918b 0x1f3c46c8ab695db)) (q (w 0x1d2a462c7bf118a 0xd6428f48d9857e 0x11b446c85f095ef 0x14f43df88d988ca) (w 0x2bee265864695f3 0x14f457ec2bf0be1 0x2bfe236874b08ca 0x169c580c2bf0bdd))) (q (q (w 0xae45464b0385d6 0x15bc27f8219160b 0x2c1e29e85ed0ad2 0x15a21d3c97f074d) (w 0xdac2594b0989fe 0x238c35383ef1617 0xfba586c69b121e 0xdc42598b0f91ea)) (q (w 0x2c36586844f06d2 0x16cc1618b091519 0x2c4e0f182029623 0x15ba58ac2410add) (w 0x2a32381c3890e06 0x2c3258bc21913c2 0x14c446c4b19873e 0x15342a987c90f8e)))) (q (q (q (w 0x127424f82ea91b3 0x1d2c15f85f11637 0x12da58ec76b030e 0x14c458e4b1f8e06) (w 0x114c1b9817a9643 0x232c357862d1132 0x2c8458f876b0d4a 0x154c3e487c70a62)) (q (w 0x1efc3dd88d90a9a 0x2c86195844e963f 0x19a426583970a3e 0x1f3c58f87c09647) (w 0x26de1ee89b6963f 0x2bb2592c2391519 0x23dc2ed4b27936e 0x236646c87ce9653))) (q (q (w 0x10141ff80d70789 0x14ba596c2fb1657 0x2cbe2ed85df041e 0xcbe0bd8017065d) (w 0x13aa598c6c70a5d 0x25ea599c2fb09fa 0x2cd62e185db09ea 0x2c7c596c2e71659)) (q (w 0x102422584ad06ce 0x155c3e285751266 0x15a427e8b1e966f 0x2b5e56b857c963f) (w 0x1dac176817706ed 0x27f4227839707fe 0x73435b866d065a 0x1a0c3dc87c315ae))))) (q (q (q (q (w 0x176c37b894114b6 0x295c2b741778a52 0x5dc1bbc76b065b 0x14a41bb41778b22) (w 0x5dc37f83778bb6 0xcbc4f441778b22 0x1dac197c7b7027a 0x18b446587890f86)) (q (w 0x5dc25b86af0d4a 0xcba0bbc5570aa6 0x1c0437b862d1196 0x1834363876b165e) (w 0x1ee43e184b10706 0x16440bb85530f12 0x10242a687c9166e 0x1f344998419083a))) (q (q (w 0xcbe01781da82ef 0x1f3c29884ad163d 0x15343e4844b06ce 0x154c3e385570f8a) (w 0x78c3198ac48963 0x113c2e185c7073a 0x1bdc37e88cb110e 0x18341ce844e8d07)) (q (w 0x2cbc29486c715ea 0xe141c186830bb6 0x16442a9855706d2 0x80c16e8b2e8d07) (w 0x96c30186c30d96 0x170c2e3820f03c6 0x23dc44385db0bbe 0x295e25986a70d52)))) (q (q (q (w 0x1f0c25885910d06 0x1f243e687890f72 0x5dc2a985570a9a 0x12c60e6857c82ef) (w 0x2bb42f58b110be1 0x154c3e287c70a62 0x11b43e7874b0aae 0x1f240bb846508d6)) (q (w 0x13aa0bbc5750a9a 0x132c599468385f6 0x43c57ac647158b 0x2c462a987c70f96) (w 0x81a58fc31f0ad1 0xcec3a44b338422 0x2434265851f14c6 0x1f1c58885570f8a))) (q (q (w 0x24cc22583670aa6 0x1d2656d81770f96 0x22aa59bcac5021d 0x9042b848ab860e) (w 0x2b259dc4f51673 0x13cc386802b004a 0x12d418383890302 0xd7435389250966)) (q (w 0x2c8c28f890f0676 0xbac2ab87c50996 0x2c4433483ad0776 0x1f240bb87cb0e92) (w 0x1f243e58af50a9a 0x2bd654381770a9a 0x191c588c4cb1495 0x1f2c298810f05ce))))))))) (q (q (q (q (q (q (q (q (w 0xe5c2a687c902ee 0x1d2457a87bd161a 0x2bec5314b3d950e 0x112c1b3866905ca) (w 0x2a1c58683970f96 0x5dc57a87bd167a 0x132c28f41778e92 0x5dc23588d88e93)) (q (w 0x172412e84f882ef 0x169c1d6858489f3 0x13e627c85c291b3 0x2bca57ac58f1601) (w 0x2bee3e685eb0b1e 0x222a580c2b90bdd 0x13f45458b111152 0xea2454c2e505ce))) (q (q (w 0x30e1f783f30186 0x2c3608784fd1115 0x222a59eca5905a5 0x2a3417584ff163e) (w 0x84c13885a70672 0x17c42f5890d0e92 0xd0c2304b3f8a62 0xef44928b418286)) (q (w 0x2c3417382ff1496 0x1f1c59f84cb021e 0x25fc0614b438aa6 0x19a2061c36b070a) (w 0x24924bfc2eb0762 0x292c44583bd05fe 0xce44bf82e709fa 0x2d0c486874900d2)))) (q (q (q (w 0x2cfc3e7847d0e96 0x154c3e384650996 0x1c0c51484b8968b 0x1f0c30686a108fe) (w 0x8642b5447f8f72 0x7d418d8a8d09ea 0x3c40928127006a 0x294439682ef07e6)) (q (w 0xd61c284b90302 0x11fc1a98b1d0971 0x1bbc47486ab006a 0xf9c17386e50dda) (w 0x2bb457d827107be 0x1f3c29885f10bd6 0xd649987bd08ca 0xc6e2e18b130b8d))) (q (q (w 0xc6c372894115ad 0x19b435e86b7039a 0x157c3dc87c30c66 0x154c2c8847908ff) (w 0xfcc53387bc8bd7 0x1bb649987bd0d43 0xaac0c082831679 0x1b942ee84b90b8e)) (q (w 0x238c47488f70d52 0xe1417786ed0d1e 0x24cc3de85290bd6 0xd43e687cb0b22) (w 0x154c3e387bf168a 0x17ae0bb85570f8a 0x11fe2c8855308fd 0x1ef423f82ef0d41))))) (q (q (q (q (w 0x1f343e584791266 0x1f1c3df8b45006a 0x5dc2ab87c50aa6 0x18cc35e831a85df) (w 0x23a43728af288ff 0xd42c885eb05de 0x24cc3e68b450f96 0x154c3e385570f8a)) (q (w 0x2bb201ac1770f7e 0x11d43e78531167e 0x154c3e38035078e 0x5dc3df85570f8a) (w 0xb04546403588ca 0x17ae0a0892485df 0xe9201ac03515b5 0x3262be857b0192))) (q (q (w 0x164423f86e51282 0x19a21d2c8fb0d0e 0x732350c3b7158a 0xe9633683a50d6e) (w 0xd0c19c888d159d 0x147a35ec45d08be 0x131c376c5330672 0xe5c1d5857b05d6)) (q (w 0x12e4528872d0d7a 0x1b9437789410d56 0xc1c4c884f08e07 0x117c1a18141124a) (w 0x8442b6499188ba 0x14942308065040e 0xeac17585330672 0x1c0c2e184f51322)))) (q (q (q (w 0x1d2c1d2830f070a 0x1f0c23e84790b22 0x1f2c1f584650f72 0x1f242a987c70d42) (w 0x1efc2ab87c50a9a 0x2bb41ef8ad2874b 0xe922b6c53112d6 0x1a842b687cf08ea)) (q (w 0x154c3e287c90f8e 0x1efc3e685570a9a 0xe9601a846502ee 0x11841dc81431249) (w 0xadc005470388ba 0x2a961c48aa49323 0x2772567c35d0159 0x26fa4eeca11020e))) (q (q (w 0xd0c175892505f6 0x22ac3814a118672 0x1af456983b91422 0x155c2a987c50f8e) (w 0x11943df847d0e96 0x1af6210872d0812 0x154c3e4856d0f8d 0x1af43e787038a9a)) (q (w 0x1efc01a84650aea 0x1af63e683a502ee 0x1f2a455c3b715a1 0xe9420488ab0d7a) (w 0x5dc3df8465006a 0x1b9c47b8b2e806b 0x1644306847f0d8e 0xc6c33e86c6874b)))))) (q (q (q (q (q (w 0x23dc372867d965e 0xe6c1f7868f11d2 0xdac1c28383074a 0x295c2c885530aae) (w 0xe962a985570b22 0x1c3435ec4ff1649 0x12cc1c488b70ade 0x2bb42d986ef0d56)) (q (w 0x1f3c298896b15f6 0x154c3e287c7074a 0x1e243dc87c30aae 0x28462ba87c90f9a) (w 0x1ef252bc24105a5 0x284601a854d1422 0x23c4568c4fd116d 0x1f143e387cf15a7))) (q (q (w 0x1f0c2ab8553074a 0x1efc3e687890f72 0x15343e487bd02ee 0x1d2a1d2ca11006a) (w 0x23ac0614a119452 0xe0c1c2855708fe 0x78c30186c291d7 0x171c18d820f04b6)) (q (w 0x1b942ed85df0b86 0xfbc34788e911ee 0x23ac1e38b11072e 0x23ae1c2836b0aae) (w 0x15bc0348239040d 0x284256bc90d0e92 0x154c3e38ad71686 0x5dc3df85570f8a)))) (q (q (q (w 0x30c47186a9096a 0xe2438688eb0b32 0x1e243dc87c30706 0x2cfc3e787bd0f9a) (w 0x15343e485530f8e 0x1f141d287cb006a 0x30e0bb87bf0aae 0x96c0f1830f0c5d)) (q (w 0x170c2e38a75041e 0x1e243e185db0bbe 0x25fa2ccc7c50f9a 0x2c3427e87490672) (w 0xe5c558462f9116 0x23dc44383ef0b32 0x1a9435386a911d2 0x2cfc06187cf0966))) (q (q (w 0xbb426587bd06ce 0x1f142a987c70c5e 0x1f241d287cb0aae 0x5dc3df80350a9a) (w 0x184056870c8187 0x24941c4818100b6 0xc8417f84b3096a 0x149c471810f0d52)) (q (w 0xef422b83ef0e92 0x166617684cb072e 0x2c443348531163d 0x18bc06189c10b32) (w 0x154c3e287c70996 0x15343e487bd0aae 0x1efc1d287cb006a 0x2cec2e140c382ee))))) (q (q (q (q (w 0x23dc443867c874b 0x16662c886a70d52 0xe9437388f706ed 0xe243868599096a) (w 0x16443e483850706 0x2cbc17080c886ef 0x1a2c33186c7039a 0x96c0df85fd0c62)) (q (w 0x170c2e3820f03c6 0x23dc44385df0bb6 0x1a9435386a91282 0x1f0c2c883770966) (w 0x1a843e583eb0f12 0x155c3e285530f8e 0x1c0a0f1c7bf0f92 0x1a840f187cf15a6))) (q (q (w 0x155c2a987c50f8e 0x78e3e487bf0f9a 0xb864c681430955 0x15a21bbc53d1639) (w 0x15340f143838bc6 0x30e0bb80c3006a 0x78e2ef88c10969 0xe1658882e70cd1)) (q (w 0xbec445832307fd 0x9244ae45998cd2 0x50c3a587b7056a 0xd0c3da8463025e) (w 0x1024529864f124a 0x1b54064467d8b22 0x1b2434381cd165e 0x32633688fb0d6e)))) (q (q (q (w 0x13c40ed80410651 0xbac17d84fd137e 0x19f41d580c90696 0x10243dc87c30a22) (w 0x1efc20c8411083a 0x16442af84210e5a 0x1063e58a8709b6 0x32633686c9165d)) (q (w 0xb82020c0410c8d 0x19a41a182e505ce 0x249454382e1876e 0xedc4558a530c9e) (w 0xd425685d70082 0x5dc3df89330812 0x76a01ac7cd0186 0x26fc278804183ce))) (q (q (w 0x123417d84fd0ade 0x15b6298856d11e2 0x19f62f88213040d 0x23c458f84230801) (w 0x115c57644018cfa 0xce41a184010756 0x15b4267851f0a42 0x24cc2048a870a62)) (q (w 0x1f3406184210e5a 0xd43e781770f7e 0x108e17d86468803 0xedc45583ff11e2) (w 0x102401a87cf0802 0x30c0bb87bf1266 0x18e40eb403595b6 0x85c17285468187))))))) (q (q (q (q (q (q (w 0x132c3a48527021e 0x1006133825282ef 0x15b6279831f09d9 0x17b233eca410969) (w 0xd6453146878572 0x1012345c4cb0e92 0x2c7c1ff46a1860e 0x22ae46381788e07)) (q (w 0x1c0c460c323116d 0x160c2f647038a62 0x41c082892491d7 0x23ae4758a6292bb) (w 0x284623080db0785 0xba424183391476 0x1f0455c87cc9477 0x53c2624a41806a))) (q (q (w 0x40c18d827d0812 0x1adc33185ff0d76 0xa941d081cd00a2 0x9242bf857d0546) (w 0x221c2ab854d0f6a 0x1bf41f6860b1282 0xad42ef87010dee 0x1ee423284870e96)) (q (w 0x1f342c887bd0f12 0x14618780350f82 0x130c0d48ad90e19 0xd43e087bd0f9a) (w 0xb3c0288a41072e 0x1f2c01a87c11476 0x1daa028c5110f9e 0xe7c26181039412)))) (q (q (q (w 0xd43e087bd0f7e 0x16443c5874b0f9a 0x1ef43df839f0f9e 0x764498414f8f9a) (w 0x12643df839f0b22 0x1e2c3a5814f08ca 0xd9c02887bf073e 0x16443de80350f82)) (q (w 0x2a1c3e687cf0f96 0x4bc31f40518f6e 0x76a0a7c45f0b12 0x18bc2b682ff1252) (w 0x2a1c16586470996 0x2b6c01a87c100a2 0x15a42948a96859f 0xb2c26184bd0646))) (q (q (w 0xc7408184c485ff 0xe1427e888b072e 0x191c16587bd0f9a 0x1ef43e782ff0952) (w 0xb3c3df82e50f6e 0xd43e082cb05ce 0x14656d8a8700a2 0x55c054821100f5)) (q (w 0x14942b7851f0992 0xce4299846106ca 0x2a64ce84bc80f7 0x131203dc4c300f6) (w 0x55e46281038852 0xb3e17284fd1515 0x2a1a17fc0f115cd 0xd43e0805100f6))))) (q (q (q (q (w 0x23dc4438b3480f7 0x18be55d87be8743 0x1f343e584c300f6 0x55a03dc0350f82) (w 0x1e8c03d84830976 0x1f040288367156e 0x24a4197407b806a 0x13f417d84f1080a)) (q (w 0x1ec21485570f8a 0x2b6c01a87c100a2 0x55e0e6857a80f7 0x14403d81030595) (w 0x2ba225dc0350f82 0x12f235dc627121e 0x1e2e16587898852 0x12a41db842307fd))) (q (q (w 0x10a425d81a10f16 0x1ec16582e505ce 0x14601a87c100a2 0x2b6c03dc8c10989) (w 0xd43e085530f8e 0x14426188dd00a2 0x24ba211c0350f82 0x14457685370a7a)) (q (w 0x14f457644bb85d2 0x1f0425d8ab68f17 0xd1c23044bb806a 0x27641e1800901b6) (w 0xd1c2988ada868f 0xb94028836715da 0x1efa1a3c4bb05ce 0x1f043de8347139e)))) (q (q (q (w 0x108c3e687cb006a 0xd43e084bb0f12 0xd1c242862e868f 0xd43e080510846) (w 0xfc21a3c7cd0f96 0x108e204843d148e 0x154c3e28ad10f8d 0x32c07744bb8aae)) (q (w 0x142065c12b025a 0x1f041a382cb0976 0x1f2201acadb006a 0x1142028c54d0976) (w 0x122c17542ff85fe 0xd7c55e4347891e 0xbaa25dc51f0a4e 0xcc0ed462f885e))) (q (q (w 0x2a923d1c4ed09d6 0x26ec4d448c589f6 0xcc49283b90766 0x26a2498c4eb09da) (w 0x276627d84e307b2 0x24c4504c51b0ad1 0x13ec22f84610686 0x290652187a29263)) (q (w 0x109422e833905d5 0x29044dd831d07ee 0xce27584ed0066 0xcc4ec8a0908b9) (w 0x9042b54a4789f6 0x14cc2b44a758a36 0xf5431783c2952f 0x2a5c53a845d01b6)))))) (q (q (q (q (q (w 0x291c20486cd0e1a 0x13ec498812f0066 0x155c2a687c50f92 0xce3e0803506ce) (w 0xbaa317c5330a3d 0x291e4d489318a0a 0x29d6217842505d5 0xce3df80330ed5)) (q (w 0x13aa552c065040d 0x14043414ab18a02 0x11d420584b28d07 0x13ac18e88b09573) (w 0x110421c82ea9163 0xe5c57282f09577 0x23164628034957b 0x13ec27183e31351))) (q (q (w 0x163c1c985d095a3 0x119429485350bb6 0x12cc35388f70ad2 0x13ec4628ad10812) (w 0x231601a84650f9e 0x2b4e17385051351 0x26a2462c8c50c8d 0x231456d4ad78a02)) (q (w 0x2a32019c0330f82 0x16bc2ea821903de 0x25ac27d85f10ad6 0x284422e42198a62) (w 0x15ac2d78b16918b 0x14c44b584fb0be2 0x1752508c03515b6 0x28443234ad98536)))) (q (q (q (w 0x8dc5464a118066 0x1444784ae583de 0xce3df80331422 0x117a028c4fb1481) (w 0xcc5434a118282 0x282e19c8a0a8067 0x279e0c580f713cd 0x191a579c4bd0065)) (q (w 0x12042418ab715ae 0xd401987bf15e6 0x2bce24284bc95af 0x2b5e3df803315ae) (w 0x1efc4d18a3b150d 0xcc01a8ad70856 0x2b5e27d89a88067 0x2a3457dc1ef0ae1))) (q (q (w 0x16c4586c5690a6a 0x13ec27189a90baa 0x155c2a687c50f92 0xbfc0bc4b13806a) (w 0x2c5e13885ba85ff 0x2a345028211142d 0x163c2d781ef098e 0x15ac23285d51482)) (q (w 0x14c410c84fb09c6 0xb0c2f84219873e 0x2622592c539142f 0x16bc5724989839a) (w 0x13ec271856b0baa 0xbba572c0350a62 0x2b6a177c5ef03ee 0x1752572cb1315ca))))) (q (q (q (q (w 0x16bc5464b138532 0x2b965728646966b 0x2cf617382e9156d 0x24662ab854d1231) (w 0xd259fc4e90a3d 0x22dc56d4b439232 0xb0c5464b459686 0x2b945434b478582)) (q (w 0x154c54b87c695cb 0x29d42a687c909f6 0x11ac2048b190f7a 0x2b9401a87cb0066) (w 0x11b4592874a8067 0x2d143e74b4988ca 0xce3e08a870066 0x12d25a2c5331629))) (q (q (w 0xcc3234b4b94a2 0x268c54b8ada8067 0x2d0c57280350066 0xfdc3344033950e) (w 0x222c265831d1162 0xcb619684b495b7 0x1d2a572c4cb1481 0x119423685ef168e)) (q (w 0x2d3e2a08a8c969b 0x2d4613482bd1519 0x191a5a9c0f502f1 0x2a1c48c836715b6) (w 0x176a543c033006a 0x25ee23586f712f6 0x2d0c2a98ae50f8d 0x191c54380350066)))) (q (q (q (w 0xd64d785da8067 0x17b2323c0750155 0xe4c5a889af8a7e 0x28c65188584950f) (w 0x2a2a341c4cb0d05 0xcac37d4adb961a 0x148c10889388df7 0x133c43e85330ade)) (q (w 0x2d0e19a88d706fa 0x1eda557c2b5155d 0x2043b58b55915e 0x1eec5a18a7496af) (w 0x1bec2274b598066 0x1bee47488cb07de 0x147c293853b1271 0xfa41bd837d09d2))) (q (q (w 0x1cb421c82eb066a 0x1bec35284b514a2 0xe7c3dd83230812 0x1f2c0198b590f7a) (w 0x2aa6554876a8a77 0x2b0425d82e91189 0xdec27d84e90977 0x2d64560c33d07d2)) (q (w 0xcc3dd853b0f7e 0x13ec3e2453b8646 0x2d6e3e38551125e 0x2d6a5aec48f144d) (w 0x174229dc7c10a76 0x158c2ed829b0b1e 0x10e41758a970f92 0x12cc528872d0882)))))))) (q (q (q (q (q (q (q (w 0x1bec35286f7096a 0x1ef41cf87bb0812 0x2d7e3e5803316b2 0xe5c231812f14f5) (w 0x18b44748a7b87de 0x20425a86af0d4a 0xbac5ae88c496c3 0x294439684390ed6)) (q (w 0xdf4176831d16c2 0x102401987bb06f6 0xcf45ac8b5d8f7a 0xcc3dd8b5f0f7e) (w 0x2d7e18084ea96b3 0x15a454585410725 0x23a44bd858f0ba2 0x2d8e3e7839f07de))) (q (q (w 0x15a4545835b16b9 0x10241768b630f7e 0x1eec5af87bd0f96 0x1f1426884eb0066) (w 0x2d6449787c70aa2 0x14ee3e0853b0f9e 0x2d661bd831d07d1 0x2d6a5b1c3d51135)) (q (w 0x29d401987bb1686 0xcc5a187ba96cb 0x2d9c480892e96cf 0x240629d8a7516ca) (w 0x14941be893b1271 0xbac29b83350bda 0x12d4528872d0872 0x2d6c20486fb0d4a)))) (q (q (q (w 0x2c7249dc3230b96 0x10e458ec2eb0a6e 0x2d96528872d0882 0x15a4396853d1575) (w 0x12d45b2892f14a2 0x24ec20486fb0d4a 0x1eec48087bd073e 0x14ec3e587c10066)) (q (w 0x18b4554837e9203 0x29441fb84b50d5e 0x237c396845d025e 0x29d4219848d0666) (w 0x24ee20480330f76 0xcc3dd833d16b9 0x2d9619988c496bb 0x110421c88f105d6))) (q (q (w 0x13ac1768a2e96cf 0x13445ad85510f8a 0x23a43de8b5d0f8e 0x102452884b50d4a) (w 0x1efc49d8b670e5a 0x1f0401987bb1202 0xcd4175453b8a76 0x24ee22084391203)) (q (w 0x256c33b82dd05e5 0x7402980bf0c02 0xfc41f7844f08a2 0xbb40408a7a817f) (w 0x1daa16ec37b06fa 0x28be1be8081115e 0x232c517832b0dd5 0x12d435786a50c5a))))) (q (q (q (q (w 0x81a375c0330f76 0x147c0308a2f842e 0xdf446b84cf0a4e 0x1bae37587b694f7) (w 0x2a345aec5b10ba5 0x2d6a5b3c2370726 0x29ee01987bb14f6 0xebc014895d0211)) (q (w 0xc04175840506fe 0x10125b4c69d165a 0x1eda5b5c303113e 0x1dac4ee8b6d93d6) (w 0x24941d7840301e2 0x21f456982eb16d6 0x29ec195834116d2 0xcc3dd8b5b1686))) (q (q (w 0x2b6c43e4a7b8896 0x16c41ec82e90d3a 0x29ec2e785d51352 0x26c253dc0330f76) (w 0x14dc29882eb0b5a 0x235c17a84cf0a3e 0x127457149b186f6 0x14825b7c2eb15b7)) (q (w 0x21f4298856f1666 0x26c41a08b69099e 0x2d7c3e249b19686 0x1f1c2688b5b0aa2) (w 0x1eec53d89b116d3 0x2a1a4d8c44b0066 0x13ca53dc5d303ee 0x2d7c2818405065e)))) (q (q (q (w 0x25c4924a878602 0x26c43e04b718132 0x19ec19849b18a76 0x5d43b5467b91f6) (w 0x2dce1bd82ed07ea 0x2dd62c7829b0ba5 0x9642ce4b778bb6 0x2dda2cec57b0b02)) (q (w 0x14c396867b06a2 0x1144207840b0826 0x232c37d88f7089e 0x1ee43e186a50d4e) (w 0xfd25bcc39f0f76 0x2dee1bd82ed14ce 0x2dda5bacb750af5 0x2df627d87c90a56))) (q (q (w 0x2df431a852b0069 0x73435b866b0cda 0x232c36c86f716ea 0x136c3dc87c30d36) (w 0x104c396840f1572 0x2df456c40358966 0x2dcc33d868f11ee 0x113c228832b00a6)) (q (w 0x103c209872d006a 0x1f0c55c84b70966 0x2de41cf87bb0f72 0x14ae2098b4a806b) (w 0xe3c30685950da5 0x19e431a81cd0ac6 0x14c198867f0ce2 0x1f0c2278451069a)))))) (q (q (q (q (q (w 0x158c5bb46718f72 0x138c33589888cf3 0x19e426d87c90c6a 0x1a6c46586d90dee) (w 0xd4295872d0ce2 0x14441cf803316f2 0xd2c5b7403589b6 0xdec33d874b05ee)) (q (w 0x19c6195805314ba 0x113c228840f0816 0x1ee43e188cb0df6 0x114233cc5110f76) (w 0x1ee43e1844f0ce2 0x17b2338c5110f76 0xe4c5a8867f8a72 0xcd417585ad0ba6))) (q (q (w 0x290c5208b7b0a02 0x238c36c8b75098e 0x102c39686710d36 0x12dc2598a51081e) (w 0xe7c33c86a50f76 0x12d417b8b1c8da7 0xcac1e3840b06f6 0x19c63dd844f0ce2)) (q (w 0x1b7c35b81cd0b39 0x2a222cec2e30cda 0x238c36c859d0816 0xe2c1c786710d36) (w 0x1f2433c86a50da6 0x1f0c01a87cf0432 0xe7c2df80330f72 0x1ef43e584db0a22)))) (q (q (q (w 0xd63e0853b1362 0x7dc5b38ab30725 0x1394502858f0ba6 0x113c34d88e307de) (w 0x9ec3da4219873e 0x163c2bb85d30506 0x15bc2838b6689cb 0x13942ed85290ad2)) (q (w 0x104c3968b7509ce 0xfb436c86f70432 0xbac34f869b1196 0xfa41958335089e) (w 0xcc3dd87cf15a6 0x1f1443e87cb073e 0xd0410342198f7a 0x147c2b7821109cb))) (q (q (w 0x1eec10c85310a42 0xd443e84cf0066 0xd63e0853b1362 0x2d6c2a88a410f89) (w 0x14ec01a87c709a2 0xcc4e287ba806b 0x8642688a868433 0xcc3dd87bd0602)) (q (w 0x23c457188c489cf 0xf8c1ec889a8aef 0x2b042e789a90ce3 0xcf41bd82f70aee) (w 0x139c1f580330f76 0x139e29d80350f7e 0x2dc22bbcb5b1481 0xdf4462845d0766))))) (q (q (q (q (w 0x1b4e54982ea8cf3 0x23c436982e916c9 0x1344520850109f6 0x139c26885768dbf) (w 0x24e41be44e78a76 0x147c29382170aef 0x1ef45b48939867a 0x26263df80330f76)) (q (w 0x23142e785e31351 0xfa41bd82e7063e 0x26a6267833d0a3e 0x26c61758b670add) (w 0x26241f589a913e5 0x1efc27387c5099e 0x14ec01987bb006a 0x2dac565837e806b))) (q (q (w 0x19ea273c30111ae 0x5f43b5405380a6 0x12ee19e84ba8a77 0x14ea4c4c34708c1) (w 0xe5c203853b81e2 0x18b446589a9889e 0x294425a86af0d4a 0xcd4040888d0e5a)) (q (w 0xc0446b837f0656 0x2a1e20480330f76 0x1a54533862d1179 0xbb404083ef0ed6) (w 0x102445ec37b06fa 0x741794a898f7a 0x238c549c3f107de 0x2ae6195844f0d36)))) (q (q (q (w 0x164c31986731512 0xe3c1c585650b86 0x1bec35286e50966 0x102454387bd073e) (w 0x1f343e087b90f86 0x1f2c01987bb006a 0x35c2024a8989b6 0x139e34e830109ce)) (q (w 0x18cc3398ab91179 0xe2c2b285c30b26 0x1a9437284b3071e 0x1ef4499839f0df6) (w 0x1ee43e18a8909ce 0x1eec01a87cd0f82 0xe2e26d87cb0066 0x16442e185610bb5))) (q (q (w 0x14ee040853a9513 0x2ae6175853715d9 0x1efa05fc39f017d 0x10121c5c7c90716) (w 0xe2c43e4ac193ba 0x176c1a88b2e8717 0x15ec50286d90dfa 0x18d4362866b039a)) (q (w 0x25ac3e785910aba 0x2cac1cb83d707b2 0x136c1808a870d3a 0x1efc01987bb0a22) (w 0x25ea2aec55f0f96 0xe84354497b94e6 0x281625a83a18d4e 0x2d0c446872d14a2))))))) (q (q (q (q (q (w 0x2a1e3e585910812 0x1f3c29888c11331 0xcc3dd87cd150e 0xb9c17a8b2a950f) (w 0x2c7652f852695c7 0x27743754b4b8682 0x24941d7840314a6 0x14c417587cf1696)) (q (w 0x1f345b589990a66 0x2a1c26780330f76 0x1f342ae8a8715c6 0xebe3df80330f76) (w 0x2b222aec6e512f5 0x16442ae88e91282 0x19ac0ab46eb873e 0x1bac2ae86351282))) (q (q (w 0x55e1cf855f0b22 0x1a9431ac32d0ed5 0x55c3e785310df6 0xebc3de8933073e) (w 0x1f343e087bf0716 0x1eec28887cb006a 0x235c43e41578066 0x1eec18082188717)) (q (w 0xebe43e82198066 0xdea335c3dd16c5 0xd1c513497b85ee 0x1a3438686790ed6) (w 0xdf417682f716c2 0x1ef401987bb06f6 0x1eec19e893313bb 0x21f43e080350066)))) (q (q (q (w 0x235a1d7c157075e 0xcf42bb4a27867a 0x133c28f85270a6a 0x1eec0ab833d0432) (w 0x277210cc3af0066 0x15de01987bb067a 0x12d434683a50e19 0x1bfc37e86ab110e)) (q (w 0x14c43e785910bb6 0x15dc267851f0a52 0xcf41d782191266 0xd43e687c102ae) (w 0x55e01987bb0f96 0x1dac02280f102f9 0x10144ae872c8433 0x18ba1d2c4090842))) (q (q (w 0x2dac49243af866a 0x36c22d45779696 0xcf444d846108b7 0x294e01581da8c5f) (w 0x2b260f68a8786fe 0x2d465af830109e6 0x1eec0ab8b6189a2 0xc045434b638066)) (q (w 0xd2c3194a8783da 0x19cc2e183490b26 0xdfc17984f500c6 0xbb4188801d09d6) (w 0x1a6c47183ef07e2 0x1b9426d832b089e 0x12cc45e839f0df6 0x1ee43e186fb0d4a))))) (q (q (w 0x1efc1cf80330f76 0x22f60f68a528b27 0x13443de89dd0b25 0x2b2427549dd8f96) (w 0xcc3dd8ac989e6 0x176c294863496cf 0xe842e186e711ee 0x1f3c545859109ea)) (q (w 0x1abc3168a788c6b 0x1d2c3b58187096a 0x23c422f812f0282 0x249417583b30c6a) (w 0x24bc5b3830505ee 0x1eec4ee8333067e 0x13443de85930066 0x5938f96)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(16,60452784991338113027678348),(25,647214),(26,1121529363155353646),(32,11879637126),(34,1040449725517127830),(40,1121528813870399704),(41,2150183031385254387290908018622491),(61,9335137998014946812064),(84,123709823836364),(95,3858494444733548274697426573460796666391576610),(97,14905428604010761609222),(100,517249969260297448407461202620828462153794),(101,534854176828936409132123234440),(118,544757697290793403921059741836),(129,123709488177312),(135,1094505017351143470),(163,14631010459),(164,3383607),(167,777500098112323837167787278395),(171,1090000317473062958),(178,121508719665298),(187,76171292834334579537559598),(213,80273610948643),(215,10994736874783114616842),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(230,194620672491619),(235,10847144907794660253702),(236,50031738863643),(237,11275657350),(241,37783211944482009621430304),(251,136905573990569),(256,94905289007684416478355482),(257,13282160193960348811304),(259,11544125578),(268,708171525870366083496534081550),(294,11289668611578937106450),(295,11289920815357093109778),(297,12081062034),(298,16241811602),(357,133605763907630),(359,1135039612953878729),(366,6937292252347669008230174387716128),(368,5111768930011970680768722793226286),(369,14794739153262386675778),(375,626472924513675448412164825134),(376,10551929453568162258970),(377,12027736546106405347334),(383,7018421889855875977725857430233114),(389,8486475169637500305608),(397,931039717331005828323848421448),(406,871582634144839597474963636255),(407,11275657367),(408,12175328513094859710474),(419,121510733349021),(443,76473450344616704587710497),(448,968389382498762887),(449,1139545412074275037),(450,76171477315286115515252782),(453,131955825434826),(457,136901614207022),(464,106696595474651034331873368),(466,64987068336502782663794734),(467,2312442308819152052944432278290450),(468,12470512453668838203410),(471,1085496717980852429),(500,1035945575932575944),(502,3547447),(512,16443138194),(529,846818996955345630271384174623),(539,36574286084332234618626073),(557,986404330763673646),(575,511804786775564539325184919369362346410050),(585,1292583676697788442),(594,16980385945),(595,12987016787981636993041),(600,111838699131638170830815282),(605,623994928667413969166757707983),(612,1090000867430719627),(614,15705358563),(615,16242229475),(616,16242262243),(625,1121530463808970968),(626,1058459725510049963),(627,1040450275608485934),(636,931043344219167655751412547668),(661,12986944727638753001497),(663,13429734148749316948012),(669,1288112516152803360),(686,1020135434764016145685138858072),(694,127008761258150),(699,71032730803576511636062254),(713,4908922549845451634761157529239598),(716,8966176092743297286190),(717,13724918087124272185396),(718,4125806661722910743014263376529046391998709826),(719,1621353595046060072),(755,136355885326525),(757,8080381054647694049326),(762,14351864145614343323654),(763,113809588076679),(764,14499438098204019736582),(765,14647012050793696149510),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(771,3481903),(772,3514655),(773,3547451),(774,14647165200672710262850),(777,3252501),(780,3514649),(781,3547417),(784,3416349),(785,3514653),(786,15101264025),(789,1121530462063755417),(790,3547423),(791,1058466873409658926),(792,14647165183078376472610),(793,14499591248083033849922),(795,1139547611231617208),(797,3350827),(798,1364621477110235174),(799,1414228693312036890),(800,3547439),(801,3186995),(802,11326598117525976858630),(803,53199119357155448965939336),(805,113812742209670),(807,118761685926023),(808,11548112178695171801122),(810,3383611),(811,3416379),(815,13872496542762679066649),(816,80273610948638),(817,3187043),(818,2028448957264014187361744988487686),(819,3187015),(820,1094503916161794094),(821,1058466323519676623),(822,14942313105852063088706),(823,15052993570294320398402),(824,1103511116020621519),(826,113812742398087),(828,599229478014840646073836511278),(829,2150183031385254387290908018622474),(830,29319845722928921511723030),(831,1139544861915447469),(833,9187573052624927908041),(835,139104597409973),(837,73450951463264434129682638),(838,53329401225233),(840,79171347136545),(841,3514711),(843,136905372827879),(844,9150666051479267770566),(846,1040450275608510671),(848,1040450275608019079),(849,1035908187906162790),(853,3514721),(854,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,1116972981198831736),(861,10588994098295986184221),(862,72846377854950238275641390),(863,1053922586415644778),(870,3579064710499651502097),(871,3579060201952221806617),(872,123709555318987),(873,76473745650166570851860680),(874,3121523),(875,3416435),(876,3449203),(879,5132066197012082939999040422199503),(881,13872496536165005246489),(884,10551929440373821358105),(885,4888370236064123175643592113455191),(886,1085496717980950733),(889,7637861867658526375982),(890,132503030816906),(892,70126220951341723301773511),(893,124829228241638177446223954),(897,9335137998014275797193),(901,15101264049),(917,684627416971264024),(932,1094504467595583690),(948,1121530462130823314),(964,123709823836361),(965,76473708765689470978261197),(967,80273610948662),(969,80273610948666),(971,927821796849270862),(973,963869287847886934),(975,981864992377716826),(976,1008886590141939808),(977,127558852821160),(979,623996742093045890855978238152),(981,16175169697),(982,11585118278274758623261),(984,1099011915446534354),(985,1135006073687965820),(1084,1094495120471548102),(1085,15436726385),(1086,1966310),(1087,3383583),(1088,9150621011629736509529),(1089,9150666047626010296409),(1090,94017909022854),(1091,3449209),(1092,1008859099196284955),(1093,1094503917638443206),(1094,119311441690777),(1095,1544788004676763680),(1096,3088737),(1097,1035947767907999771),(1098,2892063),(1099,3088695),(1100,50030866325531),(1101,1058466873409683663),(1102,127008761307271),(1103,113812742267015),(1104,954876934080757899),(1105,15435915310),(1106,8855419025868775497821),(1107,13892698183),(1108,6937208081191038135869858051194967),(1109,29319845686869884500394006),(1110,16108011627),(1111,10551947470165694996494),(1112,8560329705974532849870),(1113,10551974489564368805902),(1114,12416606354),(1115,139104396075240),(1116,1121523864993988761),(1117,1139547611231568050),(1118,15637733519),(1119,103914385932346),(1120,1139543212648243401),(1121,3088699),(1122,8929215044004330766538),(1123,1292586425543950368),(1124,13893189767),(1125,3383643),(1126,29319845736440270149648410),(1127,2842939),(1128,2580767),(1129,299616249518986732073845473305),(1130,1134987379708313724),(1131,127008023109834),(1132,1139544311555875029),(1133,15705358382),(1134,139103322218696),(1135,1139531116141191322),(1136,2810167),(1137,3449175),(1138,2810143),(1139,26599578080260235488083990),(1140,3383639),(1141,5132051339918259620950751416254652),(1142,2547999),(1143,1292563332980850710),(1144,139103053766856),(1145,1117015867252219958),(1146,2892119),(1147,3416445),(1148,9187451414198067822728),(1149,14315123807345938333762),(1150,16107814942),(1151,118211795427475),(1152,1058462474557808840),(1153,1589788262728417294),(1154,1400652473420890154),(1155,18136064257745605194104854),(1156,1139547611231699122),(1157,1139547611231781084),(1158,1094504467595583658),(1159,3416411),(1160,2842967),(1161,1544785255830536218),(1162,9187528005075795230806),(1163,139104395829424),(1164,136904834670638),(1165,8301989710103513186464),(1166,26599578080260235488051214),(1167,64680778291616898558902286),(1168,990912328639307915),(1169,15705161758),(1170,80273610948654),(1171,8892371093803075444872),(1172,16174620839),(1173,16108044391),(1174,132505715417264),(1175,1966314),(1176,1121528814004502732),(1177,1117010361842343982),(1178,15705309280),(1179,9298167939323382202461),(1180,129207784661199),(1181,9187537013930693583001),(1182,127007485706375),(1183,3039547),(1184,3383667),(1185,2842935),(1186,37783396497499936804012088),(1187,1135043461982617789),(1188,2028404384168011861222355525255174),(1189,1693481561117065272),(1190,13872496542212319518776),(1191,3121467),(1192,1135043453391888414),(1193,3088755),(1194,977373487780929670),(1195,13651153631026661179442),(1196,36573843362457421347078166),(1197,262466865186225991416331452422),(1198,968358042658750510),(1199,1058466322848465038),(1200,129207784038539),(1201,1139543212648317098),(1202,111834973429807369564209202),(1203,139104060407925),(1204,139102985822269),(1205,1139544862318485724),(1206,13651108582383788974135),(1207,1117027414004408500),(1208,269902967976462551764787347462),(1209,139104060407989),(1210,11585073225236054728730),(1211,6235720152578331345032),(1212,132506990731465),(1213,127007486197961),(1214,1139545411738575036),(1215,8966176086145489240110),(1216,9298086821201158496334),(1217,1058466323049865370),(1218,1396207697464320022),(1219,127007486189710),(1220,986399382491603098),(1221,972895730905194646),(1222,1094495120404332698),(1223,1013431426891808968),(1224,851274898848587915),(1225,121510599164104),(1226,118211393175753),(1227,986404880519880904),(1228,1117025214578606280),(1229,134704738697353),(1230,123709622509772),(1231,968389382498336903),(1232,8080646800015419990166),(1233,136904298930380),(1234,119311240364231),(1235,121510196510920),(1236,57494912119218317996226124435429785614),(1237,123709890977992),(1238,13872496542762007986201),(1239,1139544862318100653),(1240,616566986052587250781569482798),(1241,29319845686869884500393998),(1242,9150598488137598763160),(1243,139104060383445),(1244,15975290228387871080479),(1245,977398780709625990),(1246,1094495120471548054),(1247,968386083359498375),(1248,133605831188693),(1249,1094498968963555482),(1250,129207314800838),(1251,118211594494102),(1252,1292586425544015904),(1253,29319845722898681519357974),(1254,120410617782426),(1255,68008017749913408490889262),(1256,2842911),(1257,15101296785),(1258,2332704912893443004169322554933270),(1259,1099011915513651410),(1260,76171514204273961841918163),(1261,16926990841650492131688462),(1263,1135037413930541228),(1264,132506990739625),(1265,109412682498185),(1266,136905372786864),(1267,29319698144468883111927833),(1268,10551947470165694996502),(1269,27808651491856696322809878),(1270,123709622419609),(1271,1135039612953886941),(1272,29319698112917294823981078),(1273,15704317998),(1274,10551803340134145040406),(1275,139104597278881),(1276,64987548258139110620332170),(1277,5756068777307792465944),(1278,12765709902292852490266),(1279,113812742398096),(1280,113813010735243),(1281,13892804747),(1282,596724882332050786390062596128),(1283,900821639964467334),(1284,1085496718383669451),(1285,1139539913509396685),(1286,130307229155533),(1287,12654984380961251581974),(1288,990912328638898323),(1289,1292563883072307222),(1290,16926990841650492131721238),(1291,1139540462862180509),(1292,47832447172631),(1293,810746350761476242),(1294,55616491349509745386070151),(1295,26599578134303431016497166),(1296,26599578080272879938953242),(1297,1085494518957285542),(1298,12986944725439193096224),(1299,1058472920723677391),(1300,53329401225245),(1301,544740166390489287274101219359),(1302,11437373169657520209951),(1303,15906201738),(1304,9003105606939157643476),(1305,132505983885488),(1306,8671005660219421860040),(1307,136904298954967),(1308,557121681185826130681420693533),(1309,8929282601297611768013),(1310,2515308503280075497729613917339700),(1311,76473450479738995181469900),(1312,1121523866068074712),(1313,1121523315976634537),(1314,1711502556964683868),(1315,76171514204273960835252428),(1316,12765561280205473407007),(1317,9298276039463033012434),(1318,1589837196700745816),(1319,136355281420488),(1320,53329401225241),(1321,11275657359),(1322,6107283483),(1323,1085470876638642321),(1324,1085464823485284385),(1325,3514715),(1326,50030866309147),(1327,113813010866315),(1328,1062978718568890507),(1329,8707921672962785788108),(1330,1139544312227045589),(1331,5838848023),(1332,15101239456),(1333,103915862712458),(1334,74961702828338959242297505),(1335,8486488679886425268424),(1336,86441553801710807428620317),(1337,1693481561117065304),(1338,136903762043084),(1339,133605831123122),(1340,10551929448620359933978),(1341,9335174031760841965614),(1342,1053962173263995023),(1343,1053962173465329862),(1344,623994626214580122776128577740),(1345,4612172457219889520669),(1346,8486466158039729242251),(1347,1049465721200435367),(1348,940948073496163801277559177304),(1349,1135039612953886924),(1350,98967590600750),(1351,15101296829),(1352,120410416455822),(1353,846849518089030855946956030024),(1354,12685041810),(1355,132506923630797),(1356,8523328116587884527662),(1357,262474119589653374185372729350),(1358,123709823361169),(1359,123708816728209),(1360,15101296797),(1361,134156727500883),(1362,11544125595),(1363,134156726722611),(1364,1288108111596617754),(1365,15101296793),(1366,16175136929),(1367,940939013525403965817992208413),(1368,1121523315976511686),(1369,132506923172013),(1370,123709823844509),(1371,123708749971502),(1372,76473708765686172443377864),(1373,136903761952921),(1374,708168201471382084932696539167),(1375,76171182140359338062610634),(1376,65289927250930269572939809),(1377,2271899778577775247328590166507581),(1378,8966203116541158547657),(1379,13651113095330674655303),(1380,127008761307334),(1381,914310998302703662),(1382,12618505239924549271567),(1383,7564079388915934544008),(1384,76171514204273961841959128),(1385,9298280542513911234761),(1386,131956093870283),(1387,76171514204273961841918164),(1388,136904768684185),(1389,76473745627638676640210990),(1390,8523328087450557956142),(1391,9335043381186522202260),(1392,963833548283469870),(1393,8929206035155875651785),(1394,9187573052624995147992),(1395,118761685434451),(1396,12765709898993713274909),(1397,1139545411738632373),(1398,9335169527061367455956),(1399,3039579),(1400,968389378673074311),(1401,139103322202328),(1402,139102986150005),(1403,1062978719844114637),(1404,76473450403166248522981422),(1405,132506721919145),(1406,139104060407965),(1407,76473450344560079470813230),(1408,139104597278901),(1409,9335146996966455050397),(1410,1139514621117661230),(1411,9335151512112766492718),(1412,132506990731433),(1413,12986944727638820380743),(1414,8892389116996201381934),(1415,1589819052812550214),(1416,76171477315286115515269330),(1417,136904768684201),(1418,16175169681),(1419,1135041812513849533),(1420,34760196396652087829258319),(1421,139103053611165),(1422,1058470171139195019),(1423,132506990485703),(1424,1558357077675171922),(1425,7018315433057865028918585976381486),(1426,1139539913106366621),(1427,9335169527061367455961),(1428,1878069771875745884),(1429,8929206035155875692742),(1430,8929264583050610270409),(1431,940944446718682437742161002572),(1432,14610325769466728251436),(1433,11879669898),(1434,9335174032305966874670),(1435,73451135939714570174259246),(1436,16175136913),(1437,16174424169),(1438,15101239342),(1439,8707921676811948867783),(1440,1058466873409249419),(1441,1090000316870025421),(1442,132506923409553),(1443,1139514620849135662),(1444,76473228839516006880337966),(1445,129207784562827),(1446,76473560858391335515414574),(1447,8892398109351713505326),(1448,127008761372879),(1449,10551785325735635533849),(1450,10551947463018869415950),(1451,1288108114616631328),(1452,1035947225669820618),(1453,136904903041070),(1454,1121515068766748853),(1455,1044962122311327951),(1456,1089999768188018895),(1457,8929264586349077037102),(1458,73148129640483477639520461),(1461,118761685901447),(1462,27808651491849549497229334),(1464,932325396946477102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164a31ac5910bbd 0x1f343e08b631266 0x12d201ac157006a 0x29642b845939122) (w 0xcfc4468ac09123 0x2944396837b0666 0x18ce319867293bb 0xd60ab803511b5)) (q (w 0x128a0abc2bd1609 0x4040be4a5985ce 0x2c161cf86fa9583 0x16025b1c1570bdd) (w 0xcac1be45198a32 0x2da617a866896cf 0x19a45b7c3b505d5 0x2dce18282f7124a))) (q (q (w 0x2dd633686e10b35 0x43c17583350e91 0x1a0e265868311b2 0x28c25bbc3591325) (w 0x5da5bcc5db0b1e 0x2dee4978177867a 0xb9c17085eb0955 0x226c1c0846305ca)) (q (w 0xb861db833d0cd2 0x15da1c0c3bd16e1 0x222c34c83bb0646 0x15de18084cb0b32) (w 0x2dcc08783350a3d 0x132c5a58ac905ee 0x166649780330f76 0xcf4505897b12fd)))) (q (q (q (w 0x124450845eb8996 0xef43b581870e96 0x36422f497f96e2 0x17ae2f5892e96fb) (w 0x166643e85990069 0xf2e12f83cb16e9 0x24945bfc34106f9 0xf2c2ed4b8196e2)) (q (w 0x2da41ff43cb8bc2 0xdfc17c8b8096d3 0x2dc41be42f996e2 0xcd41be4b83867a) (w 0xbe617c8b7105d6 0x13ec46b835b0ad1 0x19a41fb837a970b 0x1f144f98b87866a))) (q (q (w 0x1eec53a842f170a 0x26142784b898066 0xfcc2e882ed0506 0x1cb422280f90b46) (w 0xf5433449858f7a 0xebc17b82eb1717 0x1ed25c6c4cb1116 0x23a435783ed130a)) (q (w 0x2b043da49858d4a 0xdf43b58081171f 0x10e4175856906b6 0x12d4357862d130a) (w 0x2e243de80330f76 0x166401a84fb0f82 0x1eec5c682cf1122 0x13ec3e080350066))))) (q (q (q (q (w 0x14a45bc49858b32 0x2d642b4833d0a36 0xdea5bcc2e70a0a 0xbac1768b91866a) (w 0x19a41cb83d507de 0x1a9c47488f716f2 0x2d625bcc7bd0d4a 0x2de4295872d1276)) (q (w 0xcc3dd89f30f7a 0x1f044c287c51712 0x14ae3e78599006a 0x138c34e858316bd) (w 0x1414545493b89f6 0x2dac379498585d6 0x2da41dd810f0a4a 0x113c19589950de7))) (q (q (w 0x1a3425a86a51196 0xeb41dd82f90e1a 0xb845b487bf072e 0x24ec3e289f30f82) (w 0xcc3dd8599006a 0x13ec57242f98a56 0x28d61728a3495cb 0x173c2ea85a51619)) (q (w 0x141c08789b0961b 0x2b9451a8b0d0a0a 0x2d3a4d8c0330f76 0x15c454585a503de) (w 0x13ec27185d50ad2 0x26c43e388a303df 0xd429582f909c7 0xd0437942f98b32)))) (q (q (q (w 0x2dac58689250a0a 0x228a295cb690776 0x102429587c71276 0x138c01987bb0f9a) (w 0xd417c87cd0812 0x17b217cc5990f9a 0x29d429e856f0592 0x29bc2668a3089c7)) (q (w 0xb941748b07146a 0x23044db82ea8a57 0xb342e8493b8a62 0x17424d8c505125a) (w 0x133454684fb15f6 0x16242c2853f04c6 0xf741ea89b70bde 0x138c295893b05d6))) (q (q (w 0x1eec2d089b10b42 0x168453d44e38066 0xd43e682f909c6 0xac27942f98b32) (w 0x29f41bf44e3924a 0x12d24d8c30111ae 0x1dac38686a7031a 0xeec2278b71121e)) (q (w 0x25743df8045072e 0xdfc19583370666 0x228c204830111ae 0xba45c384490f8e) (w 0x1eec01a87c105ca 0x257617c85bf0066 0x2cdc5628b230f7d 0xedc10c4a7b85c2)))))) (q (q (q (q (q (w 0xdfc0408a7b1362 0xeb433442198602 0xcac4d44a7b85d6 0xc741bf837b0102) (w 0x294417087bf14f6 0x27cc3e0888d0e5a 0x18b446582190f8a 0x294425a86af0d4a)) (q (w 0x1f044ae888d0e5a 0xcc3dd8599006a 0xba422142198812 0x4044f442e185ca) (w 0x1eec2258a8092bb 0x2aa456e49a98066 0x248422f812f01b2 0x16241c289a90f7e))) (q (q (w 0xf7c1ee83d50b0a 0x26a62df80330f76 0xd44d488a90885 0x86417087bd0b32) (w 0x1abc31682f90b7e 0x1f0425a86a511d2 0x282452548a98812 0xe5c33482e70646)) (q (w 0x1eec19e87bf0df6 0x2d644f984090066 0x12d435288a90f8a 0x1eec2cc80350f82) (w 0x8643de84090066 0x110a454c2f90b7e 0xe145c683d50646 0x29fc5be8b70870b)))) (q (q (q (w 0x16242c284e906fe 0x26a61ef83dd07aa 0x1c344d482cf0885 0x1f041c28a8b0d1a) (w 0x2e2c221438585c2 0x29f619188909353 0x26a41ef83d50f61 0x22a41c28a7d0886)) (q (w 0xd43e080330f76 0x86417c85bf0b32 0x1dac53389e88433 0x4bc53c876a870b) (w 0xe143df444388be 0x29fa1c2c7b70886 0x29ea221c2e505ea 0xdea379c6f3066a))) (q (q (w 0xbd45b5837f1596 0x27cc5b483bb0de6 0xcc3dd84e70f8a 0x1e9e1ad87a68de7) (w 0x2dcc1da84e306fd 0x132c1d78b4b05d6 0x43c271c9990cd2 0x1ec62df80330f76)) (q (w 0x1abc3168b8f0ed5 0xcc3dd837f0102 0x13a44f748a9896a 0xe842c78585070a) (w 0x12d4357862d0f9e 0x265c16e43859152 0xe5c37d87bf0762 0x1a9431688e9070a))))) (q (q (q (q (w 0xcc3dd84b50d5e 0x5041108a2a870b 0x38c53f8545068e 0x61c2b7874b06b6) (w 0xdec5b8876b0482 0x28641f948a986fe 0x26a617686a511d2 0x1a3c2c288f71489)) (q (w 0xcb41f984e90a52 0xbb43b58a671672 0x1a3438687cf1352 0xaac16949a98f6a) (w 0x14a42e485e10506 0x2ce4120832d09ea 0x23dc35486e50ed6 0xfbc34788e311d2))) (q (q (w 0x22a417689a9072e 0x1a34528870d0e5a 0xcc3dd83850302 0x1ec42df89330f7a) (w 0x1e9c4cc432d8f9e 0x1eec19683e9070b 0xcb63d885bf0066 0x1d2c1cb834708bd)) (q (w 0x27d41f8812f0f7e 0x299c17887b712ba 0x1abc31687b50ed6 0x5f23d3c6a511d2) (w 0x1ec63b58a67159a 0xcf40bd88990f7d 0x22661bf837b0102 0x18b401987b10f75)))) (q (q (q (w 0x12d435288e90d5e 0x1bcc2df89330f7a 0x114c4e8817e9153 0x299c3db89a9827a) (w 0xcac19e876b0f7e 0x28661bf837b0102 0x224650c831f1121 0x292c1bf838114fd)) (q (w 0x224454584cd063e 0x1c34396803f124e 0xb9c172868d14a2 0x1bcc3de832d1152) (w 0x166401a87c10432 0xbe42df80330f76 0xedc5ab87be8433 0x1abc316853b080e))) (q (q (w 0xdec03183a5096a 0xcb601987bb06fe 0x14f426688d905d5 0xc044cc810f0703) (w 0x16fc01987bb065a 0x138e29884e2865b 0x12d2379c49d0bdd 0xcb43de89330f4e)) (q (w 0x414203432d8b7e 0x1e9e1bf8b710776 0x1e9c18083811331 0xddc53f438189c6) (w 0x1af21bbc37f12fe 0x15a42b789990b52 0x1bca295c53d0a56 0x28a4546874b04c6))))))) (q (q (q (q (q (q (w 0x15a42b8853f047e 0x169c2c4858509d2 0xdf44878b208d7b 0xfbc5b887bf0d1e) (w 0x1bce1cb83b50762 0x1bcc2c286bd0999 0xbb429582eb0b4e 0xe043de893306ee)) (q (w 0x1a34396870d09c6 0x1eec2df832d14a2 0xedc53f432d8066 0x14ec20289c71276) (w 0xe9425a86af0c5a 0xbd41bf837b00c6 0xcc3dd832d05ca 0x16a4128858886ef))) (q (q (w 0x24a40158a8d124a 0x13f42b484f10a7e 0xe9647487b08703 0x12d435786a50c5a) (w 0x16fc1bb87bd1266 0x15ba1bbc0330f76 0x29fc12084e38a62 0x14ae172837f12fe)) (q (w 0x1c34295831f1671 0x86419683770d1a 0xcc3dd859905f2 0x269a01ac0350f82) (w 0x232c05f421986b2 0xbe625a86a511d2 0x2a2a196c66d0dc1 0xfac48f80811522)))) (q (q (q (w 0x14ae232862e86ef 0x1f0401a846b0f7e 0x24bc29dc0330f76 0x24ba35ec7cf0b33) (w 0x14ac01a46f38c5e 0x13ca295c0330f76 0x228a3d3cb5f150e 0x1eec3de87c716a2)) (q (w 0x10e45b247b18066 0xddc07b872d1576 0x13ec2758a4105da 0x11fa1bbc3eb09a2) (w 0x1b9425c85c3062a 0xecc22f447f8d4a 0xbac0bd8925025e 0x13cc27e80810056))) (q (q (w 0x2842448c4eb06fe 0xc141f78925072e 0xcfc199889105da 0x11f43a5846505ba) (w 0xcc3dd846b0f7e 0x164423f88e910fe 0x11d423c855f09b6 0x1f0c3dc87c1006a)) (q (w 0x1efc23283770f9a 0x1eec3e0803508d6 0x14ec26887b10066 0x228c3e586bd0f9e) (w 0xb763e7853b0f8e 0x228a1bbc4fb0f45 0xb74204893300a2 0x1f1c26887b107d6))))) (q (q (q (q (w 0x1f3c3e086bd0a76 0x227c4cf40518ed6 0x117c0a089250606 0x1d2c23283b71242) (w 0x14401987bb08fa 0xd43e7846b0f7e 0xef450842dd8f82 0x13f433a84f08a77)) (q (w 0xec449282eb060a 0x118422f833f0666 0x163c2ec814e8ceb 0x195c27d87cd08fe) (w 0xac313887f09e2 0x1f0c1bf845b1552 0x4bc2af84db0f72 0x50c49283050f6e))) (q (q (w 0x11e4295892f0cea 0x1d2c028853b08ea 0x1f3c23587bf08fa 0x1eec01a84650f82) (w 0x14ac4f9414f8066 0x1efc0a787c50d7b 0xd43e087cf08d6 0xcc5bd87ba829f)) (q (w 0x1ec457281ee8f63 0x1f043e7846b0f7e 0x18bc3e341ef806a 0x24cc0f787c50aa2) (w 0x14416e814f0812 0x1eec3e7846b0f7e 0xd423287c10066 0x53e1ea83c480a3)))) (q (q (q (w 0x1eec1808b5706fd 0x35c34e41ef8066 0x7ba16ec301080a 0x1efc3de86af0c5a) (w 0x221c2b286e283df 0x1f343968b550c52 0x2043b58a75111a 0x235c273837f066a)) (q (w 0xc043e481ef0972 0x1efc01987bb0f7a 0x13c20f7c92f0f82 0x2d1c27f856b03ce) (w 0x7bc5b085310be2 0x11b43a5805108ca 0xc043e080350f7e 0x7be3de80330f76))) (q (q (w 0x1b8e06d80d30089 0x2d2428f84e50a41 0x1ec64f984e58a62 0x7bc3e284cf10fa) (w 0xd402887c10f7e 0x139a0f7c0330f76 0x139443e48918812 0x2244454c4cf113f)) (q (w 0x1eec01a87c10f7e 0x7b419748918066 0xc0427984eb080a 0x1f1c26888a30812) (w 0x1eec3de81ef1122 0x2d320f7c0510066 0x2bf2197c5030b96 0xcbc27588918a36)))))) (q (q (q (q (q (w 0xcbe236874b08ca 0xca454681eb09e1 0xbbc17585af0a02 0x11945a4832f15b6) (w 0x1a620f5c46d0e96 0x170a177c4eb0646 0x23a42c7832f8dca 0x13d40f68a93169a)) (q (w 0x23ec27984eb0cce 0x2ae4576830f0a36 0x11a423287b90f86 0x136c3e5839f08ce) (w 0x224434c49278f9a 0x1d2c232892705ce 0x7bc3e0803508da 0x7ac02880330f7e))) (q (q (w 0xcc3dd837b066a 0x1f0401a80510f7e 0x13dc52684b883d7 0x199c54944f7871e) (w 0x2bd42e1489191f6 0x12e41c785650b3a 0x23a436b86a90dca 0xbb41f7868f11c6)) (q (w 0x11943dc87c303d6 0x1d2c23384690bae 0xe7c3e0803508da 0x14443df87cb03de) (w 0x7ae3e484db00a2 0x2bf21c7c6930db5 0x11940f5859d8a62 0x1f0401a846d0e96)))) (q (q (q (w 0x1eec45480510f7e 0x1f0401a80510066 0x1042b841eb8f7e 0x13ec27584ed060a) (w 0x1e2e174878a9153 0xfbc4748af508fd 0x1f0c3c58a7f05da 0x11b43a584650f72)) (q (w 0x24bc45487cd0abe 0xd4234846709b6 0x1efc1cf81eb09a2 0x1f0402881ef0f96) (w 0x2a32493c0330f76 0xbac2f885b30a7e 0x13fc27e8b47169a 0x25fe236874b08ca))) (q (q (w 0x7ac3e389271145 0x140c14e85d483d7 0x2d2459a8b4c924f 0x290427d892e934f) (w 0xd449389a709a2 0x227c3dd49278f82 0xd43e080510066 0x249c3e284cf13e6)) (q (w 0x102449984130e5a 0x1efc0f783eb03d6 0x1e9a0f5c0510f82 0x7ac180852b09a2) (w 0x7aa0f7c0330f76 0xbdc558452b8a56 0x1e9c45486d28f4f 0x227e295892e8da7))))) (q (q (q (q (w 0x22f627588bd09e5 0x1eec1bf852b09a2 0x21fc1d249278066 0x11fc2c78b62874b) (w 0x136c3dc87c3074a 0x1f2c0f787bd0736 0x134419986d30f9a 0x117444f855f0a56)) (q (w 0x24940a0874b08f6 0x117c4908927060a 0xcc3dd8465072e 0xd43e081eb00a2) (w 0x1b4e49484ec874b 0x227c1d2892189fe 0xa8a1d2c52b09a2 0xaac3db82490a32))) (q (q (w 0x11fc2c785ef0f6a 0x1f343c582eb078e 0x24bc2a483531152 0x182c36b86a90972) (w 0x1a5434788e311d2 0x249c17682f707de 0x11943e087b90f86 0x1eec26d8051006a)) (q (w 0x13440f787bd0066 0xe943e5852b0f8e 0x102436f8932874b 0x1f040f7852b074a) (w 0xcc3dd81eb00a2 0x1f1429589f283d7 0x1a0c2bb41eb83d6 0x13ac0f68a8c83df)))) (q (q (q (w 0x161417b856d04ce 0xe9626586690b1a 0x132c48587a7021d 0x13e42b284b8878f) (w 0x23a437086a90dca 0x11fe448866d11c6 0xc3c27b810f12cd 0xe5c1e387cd08fe)) (q (w 0x1f240f787bd074a 0x1f0c26d84cb09ca 0x119401987bb0f72 0x119c23485750bae) (w 0x1f043df80351692 0x22da087c05103d6 0x160c5a386690a12 0x1394298896b0be2))) (q (q (w 0x7be236874b08ca 0x1efc0f7810f10f9 0x1f0401a805103d6 0x2c0a087c0330f76) (w 0xcc3dd8a7f05ee 0x2bfc236874b08ca 0x1efc0f5810f125e 0xf1e3e0803500a2)) (q (w 0xbac29e890b1331 0x133446c844308ff 0x2a1417483488887 0xd2622183e908fe) (w 0x43c3e383c71145 0x16840fb8b4c821f 0xf1c2738932878f 0x1440f587bf0812)))))))) (q (q (q (q (q (q (q (w 0x1eec3e0810f006a 0x7bc221447f8066 0xf1c499847f10fa 0x14423280330f76) (w 0x1f0401a87bf03d6 0x1172087c10f0812 0xf1e19988df08b6 0x43c0f585eb00a1)) (q (w 0x2a52221c0330f76 0x11fe22f858901b2 0x11fc1de845b0ce9 0x160c1c0445b8bde) (w 0xdec1bf84eb067e 0xf1c17582f709fa 0x110c1c0c45b0b4e 0x43c028803508ca))) (q (q (w 0x1460f580330f76 0x1443e286bd021d 0x43e18089dc80a3 0x7ae17583b31421) (w 0x19e419f8333124a 0x2b2434683050e1a 0xb3c31784d1021e 0x1d2c232862f0b32)) (q (w 0x11ac3df805108fa 0x1eec3e080350f9e 0x119431788db0066 0xd43e7846b0f7e) (w 0x43e01987bb0f82 0xdf41bf833f1531 0x116e5b886908887 0x1d2c087853b0886)))) (q (q (q (w 0x1f3c23587bf08fa 0x1f04028803508ca 0x27ca23fc0330f76 0x144346870d1706) (w 0x119423e874b0a76 0x1f3c23587bf021e 0xcc3dd87c1006a 0xfc2087c47f0f8a)) (q (w 0x2b8422a447f873e 0xdf41bf832b0602 0xc145c0892e89cb 0x1f04028845b06fe) (w 0x139222dc0330f76 0xfbc347890f14aa 0xbb418087bd073e 0xa444b744e786fe))) (q (q (w 0x27c09281231576 0x38c0b6817301a6 0x17c42f7872d0a6e 0x139c3b582bf0316) (w 0xcc3dd845b125e 0x144257818108ca 0x1efc236874b021e 0x1a443e587c1006a)) (q (w 0x2d1a22dc7c100a2 0x7c605880ad03e2 0x139e501806d02de 0x17c227bc39f07dd) (w 0xbac1ad835d03e2 0xbd4181892511fe 0xbb427384f70f7a 0x21f20f8c37d06fe))))) (q (q (q (q (w 0xcd45b9445b88b6 0xdf41bf84e7125e 0x119408780510302 0x139e01987bb006a) (w 0xd8c11083a50a85 0x17c40b6817301b6 0x139c5b880e3057e 0x1440c08a510e5a)) (q (w 0x43c3e0846d0e96 0xcc3dd803508ca 0x14422d869110fa 0x13921d2c7c10f7e) (w 0x133c3d841d983b2 0x1a3c48781d90f8a 0x1cb4257818103e2 0xe943db87cb14a2))) (q (q (w 0x43c3df846d0e96 0xcc3dd803508ca 0x4920ecc7c100a2 0x34c14d829112de) (w 0x5cc0b682d3013e 0x38c15f82410bde 0xcc3dd81d916e2 0x11b43a5818108ca)) (q (w 0x294439680350f7e 0x1f041d28051021e 0xc7c4bf834883b3 0x7bc57c8a7f1672) (w 0xe94346870d03b2 0x119401987bb0f7e 0x43c3e0803500a2 0xbdc0f5844283b3)))) (q (q (q (w 0x38c56f41eb86fe 0x228a0f7cb710282 0x1eec31787c703d6 0x6040f741eb8066) (w 0x28a43a58a510e5a 0xcc3dd83c703d6 0x43c0ec8a290e96 0x1f0401a846500a2)) (q (w 0xd602887c10d22 0x1ef43b580f716d9 0x1b9437b8a8880a3 0x1f2401987bb160a) (w 0x766445887c821f 0x29fc59c810f0f96 0xc743e687bd0f7e 0x267423284870646))) (q (q (w 0x130c2048ab71346 0xcc3dd84c5153e 0x43e01a819f0f9e 0x7ae17a83bb07fd) (w 0x7be07b839f143d 0xdec07b82ed123d 0x268c21583330f7a 0xd20f8c76b0812)) (q (w 0xadc0b443499542 0x1efc2328050874b 0x121c4ce89ed0e5a 0x131418e837b0656) (w 0xd41a48499156e 0x1daa221c0330f76 0x27b439684430312 0x1264087870d098a)))))) (q (q (q (q (q (w 0xd40d080350692 0xdf419a892e821f 0xdec19a84d08693 0x293a221c2e50d32) (w 0x1eec01a842b0602 0x2abc3db445b8066 0x1a54347860b121e 0xe7c37d84f70dee)) (q (w 0xd7c176845b0f7a 0x102425482e51236 0xd459e84c50986 0x1efc23980330f76) (w 0x1396087874b0f9e 0x1eec43e83010885 0x2944ff44438066 0xe14268856f09e6))) (q (q (w 0xdfc1bd833506b6 0x1f1429989f2870b 0x110c1c2830108b6 0xd42158429133a) (w 0x13942ba80330f76 0x116e51c87bc870b 0x1efc2398035070a 0x1394087874b0f9e)) (q (w 0x12a41ac838a870b 0x2cf41c284bd021e 0xe2e01987bb006a 0xcc3dd85751685) (w 0xe2c2b4899916b6 0xd6450682e511ae 0xe1425e810f0952 0xd401987bb167a)))) (q (q (q (w 0x1efc23984e508b6 0x1f3c087874b006a 0x133c37689f2870b 0xccc46b84430f8a) (w 0x1eec01a842b133a 0xdea1c5c5750066 0x2adc18e844395aa 0x1eec01a848308b7)) (q (w 0x7c2272c3850066 0xccc396837d0102 0x1eec01a89a3087e 0x29b20f8c1810066) (w 0x116c01a8b3d05ca 0xd427284c303e2 0xe141c580330f76 0xc744e28a8a83e3))) (q (q (w 0x2d9222dcab70646 0xe2c0f8845b0906 0xcc3dd8035167a 0xffa0f8c3850aea) (w 0x1eec17a837b08ae 0xd42418ab70066 0x133c25d892e8717 0x1eec25e838b0aea)) (q (w 0xe140f880350066 0x12ec17b84428977 0x7c425e8483156e 0xd41c280330f76) (w 0x1f1c16788a28977 0x149c052888489cb 0xbdc18f84cf0ae2 0xcf4464837b06fa))))) (q (q (q (q (w 0x2adc25d84e50aea 0x7c426284bd0906 0xcc3dd8035070a 0xdec195805083e3) (w 0x10f418e81810e5a 0x11cc25e84c30852 0x1eec59e87bf0952 0x43c3a587cf0066)) (q (w 0x7c43e582cb05ca 0x116c2214051806a 0xb9401987bb063a 0xd40f887cb0596) (w 0xe2c028410f80a2 0xe1601a810f097a 0x1eec028817710f9 0x24bc0f887cb0066))) (q (q (w 0x1414586898482ef 0x3dc48f438b85ca 0x69c396876b082e 0xbb404087bd0302) (w 0x292a221c37b06fa 0xcf422b82cf099a 0x5dc1c587cd0886 0x1f2c02882cb070a)) (q (w 0x43c25e84c503e2 0xd401987bb167a 0x43e17a83fe80a3 0xd2404081ef0ed5) (w 0x130c0c087bd0e5a 0xcc3dd805111ba 0x268c215843f006a 0x5de20480350876)))) (q (q (q (w 0x130a0f8c8dd1571 0x1ef40bb87cd139e 0x1daa1a4c0350852 0x113c34d88e30846) (w 0xe7c195834908ca 0x10a418e87bd06f6 0xcc3dd8b3d03e2 0x1f2c0bb803500a2)) (q (w 0x7c618e8a7e82ef 0x5de3df8177125d 0x7cc2e581570be5 0x237429e856f0ad2) (w 0xd4028843b1346 0x2adc46e878a82af 0x55e0ab803500a2 0xb9418e88c114fd))) (q (q (w 0x1eec0bb81570693 0xd20abc0510066 0x1efc57187bd1472 0x1f2c46e8465098a) (w 0x55c25e849b0e96 0x14401a80330f76 0x1eec0ec8a7e82af 0xc7419182e50066)) (q (w 0x5de01a81570596 0x1dac22989d11131 0xbdc1bd8a5d0656 0x6040ab82cb0f7e) (w 0x126c3a58465098a 0xcc3dd8177097a 0x24bc43e8051006a 0x76629887aa82ef))))))) (q (q (q (q (q (q (w 0xb2c0bb8349098a 0xd401987bb02ae 0x178c518438580a2 0xbd417b8b1f099a) (w 0xd2425e838514fe 0x55c16582e502ee 0x14401987bb167a 0x12143794157806a)) (q (w 0x1eec01a805102ae 0x13bc45141778066 0x18bc3e384d113fe 0xc741bf80a50646) (w 0x5dc1e38ab7125a 0x55c24284c3097a 0xd401987bb00a2 0x15441c087c4814b))) (q (q (w 0x29431787c7125e 0xd40288157090a 0x1742019c0330f76 0x3d44ed403587be) (w 0x2962d485ee80a3 0x55e175835f0ad1 0x16ea0bbc53f0725 0xe062e882cb87be)) (q (w 0xe1619181f30a1d 0x11421c5c35d00f9 0x132c34c4393826a 0xbc06b81b4878f) (w 0x1f6419e87e08847 0x10fe2c487e48877 0x1f52221c4cb0a4d 0xad42f0445b86fe)))) (q (q (q (w 0x163c2c8843e8977 0x4dc09c8600887f 0x126424a82ea89cb 0x34005878e892b) (w 0x11c4237863289cf 0x232c47480bf1526 0x156c3da40bf873e 0x1f842aa87b488df)) (q (w 0x1f8c2a787b48a33 0x10601580408a57 0x13c402085710a55 0x11bc3ea837f0fbe) (w 0x1ed22bbc31d0646 0x15de2bb85998ab2 0x28122ccc5990fbd 0x139a2f5c59108d6))) (q (q (w 0x2bdc4b544e7800e 0x24ec27d85cb099e 0x16622f9c8b70a62 0x18ce2b4862f89f6) (w 0x12d4334c18b0ed9 0x2c643ea8b050d4a 0x1f6c39787d708d6 0x14cc4d18abb14ea)) (q (w 0x10242f987e90c66 0x2fa33ac7e50a32 0x157423586eb1632 0x2ce438740bf8b22) (w 0x1f5c446872f032a 0x170c27a8315017e 0x176c25986fd110e 0x1f4c23585eb0742))))) (q (q (q (q (w 0x164420487dd0f1a 0x113c1b887d4817f 0x23a44658b0509ee 0xe861cf85db0dee) (w 0x7bc040808908b5 0x1d340cf870f0eda 0x1f5c0c083a108e6 0x27b44ce84c30e5e)) (q (w 0xf742c880bf0fb6 0x14cc29882eb0fd2 0x14442bb84090a52 0x1db21d0c7e50a32) (w 0xcac2ff84550276 0x734060851f0d6e 0x15ec2bf801d098e 0x1f4c1cf84f707e2))) (q (q (w 0x1d3200ec5110f1a 0x11ac23987db1542 0x38408940c188ca 0x3c4557828d006e) (w 0x101c064824d0c62 0xe5c1d1839d04ae 0x184c0e6857b0afa 0x1b1436386630c86)) (q (w 0x10b41a5872f165e 0x1f743c687d3133a 0x177c2ed820f0812 0x90438740378b22) (w 0xe7406483910227 0x1b1433181cd0af6 0x1f6c2598355165e 0x1f5c06085db006e)))) (q (q (q (w 0x250447b86ab003a 0x186c30588e91196 0x1bc437286e70dde 0x1f743e985910b86) (w 0x157c28c85110812 0x15bc2b484f50fca 0x1f9c1d0899909b6 0x1f5200ec5770cea)) (q (w 0xd641bd803788de 0x743f4893b0f16 0xda00ec5190cea 0x146400e87d9138a) (w 0xf7c1ea8584803b 0xbac1d780368183 0x742cc84cb0182 0x7629585190aee))) (q (q (w 0x1b32064c1ef0e5d 0x164453941ef827a 0x95e26580c0849b 0x1f821d0c3d50781) (w 0x10e406443a396fe 0x16440b587e70302 0x1b5c574857b0e9a 0x13dc1cf868f121e)) (q (w 0xf741f0866b0fb2 0x14c43f282eb0fd2 0x149426384cb0a66 0xd0417685771696) (w 0x15c02f80810fc2 0xc043eb83a30eda 0x153c3f1801d0fbe 0x10243da85550ab2)))))) (q (q (q (q (q (w 0x24ec2f9878a8193 0xbe4232846b0fd2 0x10243c687d30fca 0x297c06443a38fc2) (w 0x1ed42aa87e10682 0x116e0c6876c8193 0x2a82237c46b0965 0x13a42b444b387ba)) (q (w 0x244a2aec3af0a66 0x14aa2bdc4f7073e 0x157600e85990aba 0x268c3f3824d0ad1) (w 0xcac59f424d8812 0x1f6c235844f0ad2 0x1ed42a787e3049a 0x1b94347890f073e))) (q (q (w 0x19ac3ec84f711d2 0x1fa400e82ed0812 0x15dc2ae82eb136e 0x1f8c3198998849b) (w 0x15dc12687df0a96 0x62c1d1424d8fca 0x10d421c87db0e5e 0x2fc25987da8747)) (q (w 0x166426d83a30fce 0x934294851106ce 0x243c1cf8ae90e9a 0x10243eb84f70d1e) (w 0x1f6400e82ed0fca 0x15dc2ae82eb0cd6 0x3fc027895a817f 0x5e40bd80b708e2)))) (q (q (q (w 0x6043c7857b08aa 0x5c40b98305025e 0x152c110821f0fbe 0x1d3405f87e30a8e) (w 0xd9c3c685d715d2 0xf841ee85110192 0x243c34a862d073e 0x19ac3ec84f70d1e)) (q (w 0x10242bb855d05d6 0x93400e82ed0fca 0xafc3f440bf8fae 0x27b4374872e8193) (w 0x4cc2bd846d0fb6 0x1fa42f780c90e9a 0x13dc34a862d017e 0x7417684090fae))) (q (q (w 0x19ac3ec83df07ba 0x1f942bb855d05d6 0x2fc1808598817f 0x166200ec76d003a) (w 0x1574175801d04ae 0xf744c7401d8aee 0x118406d845c817f 0x93607b891c8193)) (q (w 0x268a00ec01d0a31 0x7401b43a3952e 0x115448883ee803b 0xcb619684f8886b) (w 0x139a21cca9f13d9 0x5ca238c2bb056e 0x82066c16f019a 0x8605a81f9064e))))) (q (q (q (q (w 0x12ce04c80970f1d 0x13e63a484cb157d 0x22c42aec32305d5 0x139a2bbc4cb04ae) (w 0x5ea2ebc291052e 0xbdc17545eb8266 0x184e0e582068be7 0xdf20c9c1930e8d)) (q (w 0x2641bf46338136 0xf7422f46758606 0xcfc1bd467985d6 0x1a36124857c8d07) (w 0x1a461ff84230809 0x13cc27a81cf12b1 0xcfc23046bd89d6 0x6e606a81b88d8b))) (q (q (w 0x10062c684010b09 0x1632363c3b70b19 0x99e1db858504ce 0xedc13382530b19) (w 0x19e64e6867884cf 0x13ac27981ed03b5 0x267c1ea840489d7 0x28bc28f43038606)) (q (w 0xc8c27846df8a4e 0x100c4e386788dd3 0x1bae18084f28cf3 0x13aa379c2fb05d5) (w 0xd7c25146fb8602 0x15fa37ec5ef0bda 0x9242bf470d927e 0x1e9e124827a8e97)))) (q (q (q (w 0x25223d8c30106fd 0x13ca269c2db09a6 0x1012015c02b005a 0xf5c1e147b785f6) (w 0x1eee27d84ec8787 0x1e8c52081e90069 0xbdc374403589da 0x1ba617b88dc83d3)) (q (w 0xc323dfc31f0619 0x14142b447c1863a 0x22d42ae85d08f87 0x3042c3858501ba) (w 0x14841ad85268abb 0x13ac1fb83088f8b 0x142c10380031696 0x72c0e482e50a66))) (q (q (w 0x1f1e06e87c504a6 0x1f1c28f833b040d 0x94c45a81cb0ba2 0x161406e855d0f8a) (w 0x24c384455d8b0e 0x21c389408b8116 0xfc2045c08b0ee6 0x1dc05a47c78202)) (q (w 0x1dcc09887528f93 0x14d429047cd8fda 0x221608089da8f9f 0x161406e855d0ed1) (w 0x1c356455d8b0e 0x1c3c947698016 0xf123c9c00d0016 0x1982448c45907ae))))))))) (q (q (q (q (q (q (q (q (w 0x226600680070016 0x13ca2c9c5930b8d 0x132c276489f8996 0x16dc4be85b89147) (w 0x11ac23687648b6f 0x22c6298856a9153 0x211246dc4990985 0x22a6454875708fa)) (q (w 0x17b246fc981103d 0x223c23f491b8b42 0x247626384f2911f 0x12a248fc58f1545) (w 0x24da492c2e505ce 0x193c08448a99152 0xe1c25b49278806 0x3044e084bc9267))) (q (q (w 0x1b4e28486d2926f 0x68c4acc03f0249 0x14c4575896a92cf 0x25be2838b1292d7) (w 0x141c14c83830ba1 0x25f629885ec8707 0x16bc4bfc2930ba5 0x2c024c0c96f1132)) (q (w 0x14f434349858b96 0x22644c283dd05d6 0x260428385050b96 0x16bc14985d08d0f) (w 0x26041c188989303 0xa642e843838d0e 0x261611e85709303 0x2c02343c6871132)))) (q (q (q (w 0xe0e1c186870b5e 0x222a343c46b0eed 0x1daa4c7c323063a 0x1b7a4d3c7810a9e) (w 0x273e12989b78012 0x132c2c2858d0b4a 0xbac1d789a693bb 0x27ce17b84cb04ae)) (q (w 0x132c2d28a431131 0x19842658b4a940b 0x27cc502858701ba 0x2dba06ec3050996) (w 0x8143a48661066a 0xbdc18280dd042e 0xbac1da866081bb 0x37429387c50682))) (q (q (w 0x37617b83050996 0x168c175833513b9 0xbdc26580dd0b0a 0x103420a805281bb) (w 0x232c1f7844f08a2 0x11cc2ed86f711d2 0x36c3bb81710e8e 0x1dd43bd8771077a)) (q (w 0x2d2c3304053872e 0x16f41388052840b 0xef40688a310b1e 0x14dc3c38a4b040a) (w 0x1d24294835f06c6 0x1444174834b066a 0x14e3c283670996 0x12d43a3818102d5))))) (q (q (q (q (w 0x23a430586a50f5a 0x11ac20883ef0d2a 0x8163c384bd0ef2 0x14c41f7c54f0f01) (w 0x16c3b7876b040a 0xd043a4852700ca 0xf6c1da87770cc2 0x27043ba83970762)) (q (w 0x132c53b824304ae 0xed626589ce840b 0x13d43d688c30b85 0x8540b887a30e8e) (w 0x90c1038a6b038e 0x248444c440d8ede 0x1de4208840d0f9e 0x1d1a206c341097a))) (q (q (w 0x2a0c110821f02e2 0x5c63c385290a8e 0x10560e3850f0f45 0x10340b8890d040e) (w 0xd0433080d90ede 0x1ddc3c383b50656 0x163c2d583e70b4e 0x29dc10285851136)) (q (w 0x14c17589c104ae 0xbdc3ba80dd0f0a 0xbb42658301060a 0x376034820680a7) (w 0x5c618480050781 0x1daa102c00904a5 0x14c184c7730ab6 0xed60f387a280a7)))) (q (q (q (w 0xbaa1f3c417086d 0x10de299840d89fa 0x14c265800309d5 0x184a461ca2f0ef7) (w 0x1427546138ef6 0x15bc1f7477b84a6 0x184c44c82110ed6 0x132c27981ed1186)) (q (w 0x269a1f7c0531116 0x132c1f785210a62 0x132c029877a8c27 0x143c17385bd0b0e) (w 0x14c44584f303da 0x184c3e285470396 0x184e26583ef0a42 0x140417585a30ab9))) (q (q (w 0xfbc3e280531116 0x1af2309c6130996 0x1ca4208828b01f2 0x9425e81290ef2) (w 0x1db427984eb005e 0x9942c283ad0eea 0x95c53b85ab04c2 0x10dc3c288991382)) (q (w 0x7b430984fb0f9e 0x1484029888b09e6 0x52a029c4cb07de 0xcf41be412980ce) (w 0x1f9c20b872e87df 0x104420b87388c27 0x1d0c209884e8ef7 0x108439a477b8ef6)))))) (q (q (q (q (q (w 0x230e3bd8833104e 0x248639984131021 0x21324e7c6d50bb9 0x22624eec7410826) (w 0x1f24f9c2bb056e 0x5cc2f8805906c6 0x27b42624a0582da 0x226250cc2e51423)) (q (w 0x1e0a514c23d046e 0x141c2b84a2b80a6 0x28e60c18b52945f 0x1a02522c8f30969) (w 0x904295463b8c76 0x293e2a787e2949b 0x8dc2734a518482 0x15643ef4a55847a))) (q (q (w 0x29b61808b9094bb 0x742ea862f149d 0x139a317c7b5059a 0x130a527c2350476) (w 0x29542954a79890e 0x29ee4ce84c494ab 0x29f6168801d0989 0x4b2540c0230085)) (q (w 0xdf43ea4a8581ce 0x204049832b150f 0x18b4465817b08a6 0xdf2544c6af0d4a) (w 0x24c20187d50432 0x5e40bd80f10102 0x2040498a869517 0x1f8a543c76d0f6a)))) (q (q (q (w 0x12dc49983890226 0x44c2aa867a8227 0x193c08281c5008e 0x114c1cb834d0806) (w 0x2a2c313890f08a2 0x23cc20e84190e5e 0x2a2425a84b70842 0x1f9c3da87dd0fa6)) (q (w 0x1f6c232876d14aa 0x9d233dc62f14fa 0x177c06f82430b1e 0x195c47b8153054a) (w 0x2912310c2b50c42 0x188431386a71516 0xd1c478874d0fd2 0xb24166867b0fb2))) (q (q (w 0x1db452a87d10f6a 0x18bc53e87db08ca 0x12d454389028cf7 0x1db433d840916ee) (w 0x19ee53e87db08ca 0x101432580d70965 0xbd45b5837f07fe 0x44c20488f30faa)) (q (w 0x29f43ed8465096a 0x3dc39749038c5e 0xc7419087d70256 0x24c3ea837f05ea) (w 0x5e40bd80f10102 0x19ec48186af0c5a 0xb443b687b5059a 0x240e17b89c48cf7))))) (q (q (q (q (w 0x156c3ef87e10faa 0xd1c499c5590aaa 0x4f409887d90e9a 0x1db43e887b50cf6) (w 0x634528870e8cf7 0x1ed453e87db0cf6 0x2934540467b8eda 0x7240738a85024e)) (q (w 0x18ce4648632948b 0x33407589970251 0x280c319838b02e6 0x1db438786cd0faa) (w 0x4bc26187db0396 0x10843da812994a2 0xb2452a8a450e5e 0x19ec26187db059a))) (q (q (w 0xe2e31787e705a2 0x1c3c3ec81ef0fa9 0x1dc03984610c66 0x5bc07582eb06ba) (w 0x1cbc210838b02da 0x1f4416482cd148a 0x1f6c3b68a550fce 0x18bc168867b0986)) (q (w 0xf84073844883df 0xe2c094816c8717 0x1ed416481ef0812 0xb4433d84c314aa) (w 0xbfc21d41298c5e 0x1f5420488f30402 0x12d432a88cb150e 0x1a9c30f817b0226)))) (q (q (q (w 0xad431081530c4e 0x9cc2f787e908fa 0x1ed416482cd01be 0x1f44098862f14aa) (w 0x130c3ed876d030e 0x1cba06fc2d10cf6 0x3c42048421024e 0x189c3538179096a)) (q (w 0x61c098847d0c42 0x2ae42aa87e08227 0x1fa42f785a90b66 0x4a43a680df0226) (w 0x1f443da82c9059a 0x1f6c3b68a550fce 0x18bc168867b0986 0x1f8c4b587e08253))) (q (q (w 0x44c3f4854f0aaa 0x1f443da82c9059a 0x1f6c3b68a550fce 0x18bc168867b0986) (w 0xbd436787d68227 0x1f20f7c37f05da 0x5b40b98059149a 0x72c16481130e9a)) (q (w 0xb94168867b14aa 0xe1c25c41138252 0x21fc12086a50fc6 0x24c366817b0e1e) (w 0xbfe49987d88403 0x21fc35284b508d6 0x1f540f7808102f6 0x1fa409487b50402))))))) (q (q (q (q (q (q (w 0x108416482730bde 0x1cbc0c5862f0fce 0x295406f874d01ce 0x19ec26187db0226) (w 0xbfa06fc76d05a2 0x1ed409480df027a 0xbaa06fc76d0fa2 0xa5454241138b66)) (q (w 0x10a405f41299576 0xc8c193812c83df 0x36c44842018a1a 0xa562ad891884e7) (w 0x134a17fc00d1435 0xb641d341b38366 0xe2e26c8b74870f 0x29ba1d3c41313cd))) (q (q (w 0x183c04a43e185ca 0x61c3b240958bf6 0x16f42c3443b90a2 0xa4578444994ee) (w 0x222c26586f889a7 0xbb419584348b67 0x15b4287443586fa 0x37428f460f89da)) (q (w 0x1a459940dd8a42 0x18d230fc90d0e92 0x1f142a3462f856a 0x3435a45478a42) (w 0x20d2319c0070016 0x100a33dc8310b22 0x16dc4d746a787b2 0x12644ce46cd8a7e)))) (q (q (q (w 0x23542c887688df3 0x1c005800d0d6a 0x2c00681ba8d6b 0x340da4891800e) (w 0xf661ec85ba921b 0x19822ddc3b70b09 0xc744c9491980be 0x174a499c403080e)) (q (w 0x15fa4cbc5ad07ba 0xa448c438f871e 0x279e36a86349233 0x247e228891f0bbd) (w 0x1dfa50dc33d07d1 0x29163c1805380a6 0x15f2526c24904f9 0xa4c44849cf939e))) (q (q (w 0x26924c0c5d11302 0xd627d8a41006a 0x1c005800d0e55 0xe5c38682a88e57) (w 0x1c36230845d025e 0x3400580070d7d 0x3400381b69483 0x2c003879694a3)) (q (w 0x17942b54a55801a 0x8f451745e58ba2 0x16b448b82ea94df 0x14f44cb82ea8b5b) (w 0x14142d685ed0bde 0x159c2e845ad8ae2 0x155442d49978bda 0x4c43ab4a7d8ab2))))) (q (q (q (q (w 0x265e4cb85ac9503 0x8dc543c5551519 0x1c0db89631482 0x16bc448800d0016) (w 0x16b411b8a6f132e 0x258c5438a408b5b 0x2c0038891036e 0x16b415c82bd001a)) (q (w 0x265e36c86288b5f 0x1792537c13d1501 0x16b42d7823d0a0e 0x29042aa81770b5b) (w 0xa6414985310a7e 0x156435141778b5a 0x16b414c8293000e 0x16b414982990016))) (q (q (w 0x16b414c8293001a 0xa4c14c889106ee 0xa641498a8d0b5a 0x17344d745af8b5a) (w 0xaf411b85ad0ad6 0x1f5a0bbc1770b5e 0x1cd22d6c73500a2 0x1e822d7c10101ea)) (q (w 0x1736005800d000e 0x5cc0b6805900f9 0x4d409e87468bcb 0x2a06099874e935f) (w 0x16bc39780f70fad 0x6240c587188b5f 0x2a26005800e950f 0x2c00680070d45)))) (q (q (q (w 0x1da600687689517 0x27ba33cc3b70cf1 0x4c451c49ef9412 0x28e60dc84029413) (w 0x9fa546c3df0b69 0x195c30282a70456 0x1282548c6270c52 0x2a660b6816900ee)) (q (w 0x10363d183af0819 0xdea3a5c39f0e95 0x15a428d8533134a 0x16c427d83770baa) (w 0x16d22d8c26d0392 0x13a45c849a5916e 0x14c44bc82eb075e 0x10324d2c5b5134a))) (q (q (w 0x7242d889a50996 0x15fc22685de881b 0x195c36b88f7054a 0x156c2aa881a889b) (w 0x1d5424c89ec9547 0x8145354aa9885a 0x2ac606a840294d7 0x2ade110821d0161)) (q (w 0x2ae609e808702f5 0x1c2a55fc1a10989 0xbac18f8571063a 0x21c3ba4acb86f6) (w 0x11e423a866e959b 0x289620e8a2495ab 0x2b6e14482850c05 0x1a36418867b0d19)))))) (q (q (q (q (q (w 0x32249ec0991279 0x24fc1514add867a 0xcfc211493f8afa 0x2b7e19e88c88847) (w 0x75441584cb1445 0x4e42fa41d5839e 0x2b8627d85d09447 0x27f2318c6311661)) (q (w 0xcac19e8825027a 0x14cc19a852495c7 0x14cc19c852495d3 0xe5c4c1882495d7) (w 0xa942bf812f027a 0x1312576c6551282 0x29dc1e044398872 0x243c48f4af18b1a))) (q (q (w 0x23440bf491f91ee 0x25fa57cc2a715eb 0x8c085497f8b4a 0x9941308127150a) (w 0x3f42fa426184a2 0x49401f834695f7 0x94c06a80cf0a76 0xc4c33240cf84c2)) (q (w 0x1241e980b9002e 0x12d425b85df06ae 0x5540a9817b02f2 0x188c30486ab0dee) (w 0x11f4152865d0caa 0x22aa00bc2b50262 0x22c205cc13d08d6 0x86c0b448b189fe)))) (q (q (q (w 0x1b940f085c48437 0x2bf6236839283c3 0x3ec07e80490be9 0x12609889f502f6) (w 0x1e6a57fc5a10bdd 0xc4c47d4b01857a 0x12dc1e6804906ae 0x1aac0a98155096a)) (q (w 0x12609886230c12 0x132c44583af0069 0x13ac49b85f2806b 0xbaa0a9c4cb075e) (w 0x5562b7892d06be 0x11f415380490cb9 0x103422440498262 0xd5e2658a770b0e))) (q (q (w 0x20c21e6c90504f5 0x1036121824906ae 0x153c41787d7079a 0x15644158555105a) (w 0x276a2f9c55b1022 0x6642d7840d881a 0x20140c080490eaa 0x20d43eb87991052)) (q (w 0x2b542f04623904e 0x3ec29480470c02 0x9f43a486df083a 0x181437b8ae30b92) (w 0x196432a8a5b110e 0x90c27a82a30cba 0x2014265835709da 0x1fbc3eb87991052))))) (q (q (q (q (w 0x20b42a7882f106a 0x20442ac882b0aaa 0x241641987bd0ab6 0x196427688871295) (w 0x92449f82a3098e 0x1f5c48288310cf6 0x156441588270fde 0x167a482c8330f7a)) (q (w 0x74c482494b883a 0x1fbc3eb85f3039e 0x18b445745f38f7a 0x2b8c19e869f104a) (w 0x2b8c4a1827a920b 0x20d41ab84430486 0x4bc1cb89829287 0x25d42bf88251607))) (q (q (w 0x192432b86d7089a 0x20c433d82490f4e 0x8ac41988351286 0x1fbc3eb85f303f6) (w 0x20b42a7882f104e 0x20442ac882b0aaa 0x1d52226c7bd0ab6 0x20140c081990092)) (q (w 0x12641387991052 0x1c5402d82410161 0x20404384430dbe 0x181c52d823115c6) (w 0x90c151865b0cba 0x1fbc41a84cb06ae 0x1554416854f105e 0x156c40885591056)))) (q (q (q (w 0x3ec2ff457f8f7a 0x8c4140808d0122 0x196435b86070c0a 0x24fc15181cd0cb6) (w 0x15fc418867b0492 0x1fbc3eb8799100a 0x20cc3de85590aaa 0x90449680ce811b)) (q (w 0x1a3438a834706ae 0x2b8c0e6818d08c2 0x20943aa86b902fa 0x13943048a5b0db2) (w 0x1964097813d0262 0x9e41518af90cba 0x2340e9822f04ee 0x20d43cc88050092))) (q (q (w 0x153c41788270fde 0x15644158555105a 0x1cd43de855b1022 0x20cc3ba844d0516) (w 0x26e4412408d8fae 0x90c571833d0d3e 0x33e41a83570886 0x14bc37b84790bbd)) (q (w 0x1a3412489cf1282 0x73406788310cf6 0x7f456d86b90d96 0x20a4226808d03f6) (w 0x1dd43f787d70f32 0x153c4178835104e 0x15644158555105a 0x20cc3de855b1022)))))))) (q (q (q (q (q (w 0xa2c043840c811b 0x67439a85af0e2a 0x20bc3eb81810332 0x20ac2aa882d0a9e) (w 0x20cc2ad88110ab2 0x103631e823084ef 0x1e6c0b982150f9d 0x276a10ac26101d2)) (q (w 0x85439a85af0316 0x15b417582571382 0x1f5c20681cf03aa 0x132c1d788270eea) (w 0x153c41785591056 0x1554416855b1022 0x16c10341d58486 0x904058856f156e))) (q (q (w 0x21c11787151286 0x1f5c1ab81d50102 0x20b42a7882f104e 0x20442ac882b0aaa) (w 0x1d5413b82ab0ab6 0x1dd441a808d056a 0x17120eac7ef0f7a 0x250437285c71296)) (q (w 0x1ae436181cd0d1a 0x15543cc88290c06 0x20d415782b30ab2 0x2cec2e242158cf6) (w 0x52404386e50e2a 0x8540e8827b081a 0x754418867b0492 0x209c3ba87d70fde)))) (q (q (q (w 0x20cc3de854f105e 0x159c3d141d5811a 0x5f2130c4cb0c3e 0x1904316823104f2) (w 0x634130868d0dba 0x8f40e68715010e 0x2b6c16986b90482 0x1e6441481d50506)) (q (w 0x153c41788270fae 0x15644158555105a 0x9dc15982ab1066 0x20d404682b50eaa) (w 0x7563f787bd0eea 0x63416982410e29 0x110c4a189050506 0x3f454d4231906a))) (q (q (w 0x1b5c0bf868d01f6 0x201432686490c12 0xa244a442618f32 0xa043d380fb01fa) (w 0xa7c118883104c2 0x8b411581ff0542 0x1d5413b81d503f6 0xaac15a82b3055e)) (q (w 0x1e644148805011a 0x1dd441a87d70fde 0x20b42a7882f104e 0x20442ac882b0aaa) (w 0x23641987bd0ab6 0x188c0eac2b50ea9 0x153c417883504ee 0x15644158555105a))))) (q (q (q (q (w 0x26da118c55b1022 0xb4c52d88b515c6 0xf3413d82ab0c9a 0x1f5c11883570486) (w 0x20bc41387ef106a 0x132c2ad88110a9e 0x15644158555105a 0x75402442318f7a)) (q (w 0x12641a87d704ee 0xaac1318a6b019d 0x1cd4024835705a6 0x1fbc11882830516) (w 0x153c41788270fae 0x15644158555105a 0x20cc3de855b1022 0x5240f08214819f))) (q (q (w 0x89c11287a7079a 0x75641882490cf6 0x177435c820d15b5 0x2bb449f86f7039a) (w 0x1cd402482d30556 0x9240ea82830516 0x89c06788310cf6 0x23411982250452)) (q (w 0x1f5c3cc88291066 0x20d441387750fde 0x20442aa882d0ab2 0x2b82024c7bd0ab6) (w 0x15f439a858f0536 0x182436c84c71166 0x8bc32e865909da 0x20bc1e682a3039e)))) (q (q (q (w 0x1564415854f122a 0x16c4165408d8492 0xa6c56c8ae1019f 0x33c2ea41d5806a) (w 0x20c4046828315c2 0x1554416882b006a 0x20442ac89150fae 0x1ef42a7882f0ab6)) (q (w 0x1ae42c784b0811b 0x189c3018ae10dae 0x16b445982870506 0xacc15781d50e6a) (w 0x1c540c687bd010e 0x20c412488271672 0x1f5c416882b006a 0x33e4148799106a))) (q (q (w 0x131c4e7858f1301 0x149429385290a6a 0x2414067808d03f6 0x2ce438a8087031a) (w 0x245401a88310492 0x20b441588110092 0x15542ac855b105e 0x1ef43eb87ef0a9e)) (q (w 0x12641a88270eea 0x23614481d104f5 0x54a067c1371445 0x29ca0a9c4cb113a) (w 0x14a425e85690812 0x1bdc31a85dd08ca 0xa8c32c8655110e 0x3ab))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,20771215915279992755492794126762762269),(14,1777718),(16,8596975459854200217740),(21,127008760782983),(25,46),(26,75264598474127207351247055),(27,1687606),(32,11879637135),(34,1040449725517127830),(36,138553499238486),(40,16926990841650492131713038),(41,133606165790750),(61,9335137998014946812064),(69,113259361722383),(70,11437526291494759424041),(74,1582191371073917348503010435743750),(82,1139544311153000629),(84,123709823836364),(92,309514329630138465305336471574),(95,1013431426891849928),(96,133605831155925),(97,14905428604010761609222),(100,120960977551507),(101,534854176828936409132123234440),(102,8117414157133615882380),(103,117570471193471488694116358),(110,129758144512172),(111,1450038),(118,544757697290793403921059741836),(129,123709488177312),(135,972895731106570441),(137,1139545409590984885),(148,75263159357832243644145800),(163,14631010459),(164,3383607),(167,1089990971155439762),(169,8966203116541158629583),(170,1085489020795519152),(171,1085495068377907400),(178,121508719665298),(184,65894353330339971014918343),(187,16980582641),(201,702614870398582801),(213,80273610948643),(215,10994736874783114616842),(217,29922832695026112912244742),(218,91819019944070),(219,94018043199622),(220,98416425255046),(221,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(230,194620672491619),(234,40047557224702996404623559126872899626),(235,10847144907794660253702),(236,139104396075169),(237,11275657350),(241,37783211944482009621430304),(244,1040450824827379878),(245,8966090515553747280019),(247,1013431426891849943),(248,8634058130525741744329),(251,136905573990569),(256,614088687900872197106937569428),(257,13282160193960348811304),(258,12081062027),(259,11544125578),(268,121510196502728),(269,56826044448500371395133588),(294,26599578080260235488075790),(295,11289920815357093109778),(297,12081062034),(298,16241811602),(299,1094503917571219669),(304,232740850064943766027384199000342769935652890895040522),(307,1094498968963571858),(313,133055739748507),(330,16712015951),(359,1135039612953878729),(366,1040450275608486035),(368,1117015867454570701),(369,14794739153262386675778),(375,9150666051479267909830),(376,10551929453568162258970),(377,12027736546106405347334),(380,1282437145588709876344517400990511179273355296),(383,98968060395688),(385,968391031765778567),(388,1687582),(389,8486475169637500305608),(397,931039717331005828323848421448),(406,511805285337479959051515661745160391819330),(407,1855549574715605080),(408,12175328513094859710474),(419,121510733349021),(420,9335137988668561154249),(443,1121528813870399656),(448,76171514204269013099806900),(449,1139547611097038878),(450,1117024664621359281),(451,282280555275775397087943393298),(453,297140974714950986839901093940),(455,1544798451580682290),(457,12765561280206010277917),(464,981904030141407378),(465,9187564045425740357849),(466,6678442016945235722380),(467,3579060207452397232153),(468,12470512453668838203410),(471,1085496717980852429),(474,1044962122311016615),(481,1089992620221554834),(483,74962367014719950362837190),(485,517249969341432039186687935647780430217282),(492,1135041812513841332),(496,1035948325181448397),(499,4464634531228745654297),(500,1035945575932575944),(502,3547447),(503,129207314800782),(512,133605831098514),(522,9150666051479267770541),(529,8080624277619236724887),(538,512567325562958454493633200154),(539,8892398125847945208020),(540,1013397887625928849),(541,9298167905236373741599),(543,7748434220419281494070),(545,1094503917571096746),(548,9298276039463032750258),(557,53329938096145),(567,12987070831177367224400),(568,103915124400182),(575,12618090910408166268950),(585,1292583676697788442),(586,123709890822301),(594,16980385945),(595,12987016787981636993041),(600,111838699131638170830815282),(601,932325396946477110),(605,14020088505352482938909),(612,1090000867430719627),(614,15705358563),(615,16242229475),(616,16242262243),(617,118211594018951),(625,139104396075184),(626,123615100291544634567647238),(627,98967590600758),(629,127008761233542),(635,12618090910408166268998),(636,76171292834334579537576138),(652,1916982),(661,1966134),(663,13429734148749316948012),(669,1094495670428213395),(675,9298240006267967209642),(686,1121530463943221474),(694,127008761258150),(699,73450914551754191149842636),(701,34760011924706101771681818),(713,36574286124867380446691360),(716,1884214),(717,13724918087124272185396),(718,1139543212648267933),(719,1621353595046060072),(727,117657944973335),(729,73450914556265487358607560),(731,9150688575525389566132),(733,1099011914909573335),(742,1008905284121591904),(747,101716369547318),(754,544755279439118145865691332752),(755,136355885326525),(757,10551947455322220896270),(762,14351864145614343323654),(763,113809588076679),(764,14499438098204019736582),(765,14647012050793696149510),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(772,3514655),(773,3547451),(774,14647165200672710262850),(775,9150666051479267508390),(777,1116976276444995638),(780,3514649),(781,3547417),(783,1094504467595583665),(784,69289822828910869351608530264234631194),(786,15101264025),(789,1121530462063755417),(790,3547423),(791,114852565094406981989916701),(792,2271899778577775211286597128749090),(793,1116991675178483832),(794,14020088512500852293692),(795,1139547611231617208),(797,2711851),(799,1414228693312036890),(801,3186995),(802,11326598117525976858630),(803,53199119357155448965939336),(805,113812742209670),(807,118761685926023),(808,11548112178695171801122),(810,3383611),(811,3416379),(815,13872496542762679066649),(816,80273610948638),(817,3187043),(818,2028448957264014187361744988487686),(819,3187015),(820,53329938096153),(821,1058466323519676623),(822,14942313105852063088706),(823,15052993570294320398402),(824,1103511116020621519),(826,118211392708743),(828,1094495120403939478),(829,9298249001915302977622),(830,29319845722928921511723030),(831,1139544861915447469),(833,120410416398475),(835,981853444753825822),(837,73450951463264434129682638),(838,7505115548278825726657081645686839),(840,972895730300936330),(841,3514711),(843,136905372827879),(844,9150666051479267770566),(846,1040450275608510671),(848,1040450275608019079),(849,1035908187906162790),(851,1103500670391722134),(853,3514721),(854,1089951383434608754),(856,1080944184179867760),(857,702641815480746012),(858,76171477310752275358351477),(861,10588994098295986184221),(862,571996609764109550677930729494),(863,1053922586415644778),(866,990912328437547147),(867,1094498968963571890),(870,76473708765689468830515373),(871,3579060201952221806617),(872,123709555318987),(873,1085494518957547689),(874,3121523),(875,3416435),(876,3449203),(879,129207784521866),(881,1040449725315375251),(884,9335092956520846581959),(885,1040455773166624934),(886,1085496717980950733),(889,1040449725651321031),(890,132503030816906),(892,1013431426757615773),(893,1040455773166624902),(894,76473561110659443088392348),(897,9335137998014275797193),(901,15101264049),(902,544759813427198308464242081834),(917,810742502202212376),(932,1094504467595583690),(933,111829918476942290041921591),(948,1089970077414260850),(957,1117015863091470423),(964,123709823836361),(965,9335169527061703000269),(967,80273610948662),(969,98967590600762),(971,927821796849270862),(975,981864992377716826),(976,1008886590141939808),(977,127558852821160),(979,11437499272096421175334),(981,16175169697),(982,11585118278274758623261),(984,127008023109774),(985,1135006073687965820),(987,1040450275608436886),(989,1121528813870399654),(991,1049465171377447046),(992,1035947225669755014),(993,136905372827849),(994,129207784546474),(995,12617969311018801094687),(996,7563957791726800871560),(998,113260167282715),(1084,1094495120471548102),(1085,15436726385),(1086,1966310),(1087,3383583),(1088,9150621011629736509529),(1089,9150666047626010296409),(1090,26296202859679909463449614),(1091,3449209),(1092,1008859099196284955),(1093,1094503917638443206),(1094,119311441690777),(1095,284755528881373903497283764246),(1096,124806650757288),(1097,1035947767907999771),(1098,2892063),(1099,3088695),(1100,98967590600734),(1101,1058466873409683663),(1103,1094503917571063974),(1104,954876934080757899),(1105,1094503917638443174),(1106,8855419025868775497821),(1107,13892698183),(1108,1135030266030686301),(1109,29319845686869884500394006),(1110,16108011627),(1111,10551947470165694996494),(1112,9335137998015349260457),(1113,10551974489564368805902),(1114,12416606354),(1115,139104396075240),(1116,1121523864993988761),(1117,1139547611231568050),(1118,127008761233551),(1119,103914385932346),(1120,1139543212648243401),(1121,1117015867252736089),(1122,8929215044004330766538),(1123,1292586425543950368),(1124,13893189767),(1125,3383643),(1126,29319845736440270149648410),(1127,2842939),(1128,2580767),(1129,299616249518986732073845473305),(1130,1134987379708313724),(1131,127008023109834),(1132,1139544311555875029),(1133,123708816752797),(1134,139103322218696),(1135,9298248997517256466510),(1136,2810167),(1137,3449175),(1138,2810143),(1139,26599578080260235488083990),(1140,3383639),(1141,5132051339918259620950751416254652),(1142,2547999),(1143,1292563332980850710),(1144,139103053766856),(1145,1117015867252219958),(1146,2892119),(1147,3416445),(1148,9187451414198067822728),(1149,14315123807345938333762),(1150,16107814942),(1151,118211795427475),(1152,1058462474557808840),(1153,1058472920723611849),(1155,18136064257745605194104854),(1156,1139547611231699122),(1157,1139547611231781084),(1158,6641602578041531351174),(1159,3416411),(1160,2842967),(1161,1544785255830536218),(1162,9187528005075795230806),(1163,139104395829424),(1164,698140965169389598),(1165,1139547611231781052),(1166,127006881923171),(1167,1032515441575152628765896966170),(1168,7896134288640320413774),(1169,15705161758),(1170,1135028616763613340),(1171,972895731106119826),(1172,16174620839),(1173,16108044391),(1175,1966314),(1176,1121528814004502732),(1177,995413729243398294),(1178,15705309280),(1179,133605831221461),(1180,129207784661199),(1181,1139543212648243404),(1182,127007485730951),(1184,3383667),(1186,37783396497499936804012088),(1187,1135043461982617789),(1190,13872496542212319518776),(1191,3121467),(1192,1135043453391888414),(1193,3088755),(1194,977373487780929670),(1195,13651153631026661179442),(1196,65289410570967669760229521),(1197,262466865186225991416331452422),(1198,86441553801713007995387935),(1199,1058466322848465038),(1200,129207784038539),(1201,1139543212648317098),(1202,111834973429807369564209202),(1203,7969898747490334834833),(1204,139102985822269),(1205,1139543212648267957),(1206,13651108582383788974135),(1207,136905372663977),(1208,269902967976462551764787347462),(1209,139104060407989),(1210,11585073225236054728730),(1211,6235720152578331345032),(1212,132506990731465),(1213,127007486197961),(1214,1139544862318485692),(1215,136905506881717),(1217,1058466323049865370),(1218,16175136937),(1219,127007486189710),(1220,986399382491603098),(1221,972895730905194646),(1222,1094495120404332698),(1223,1094503917571219657),(1224,851274898848587915),(1225,121510599164104),(1226,118211393175753),(1227,3039519),(1228,1117025214578606280),(1229,134704738697353),(1230,123709622509772),(1231,968389382498336903),(1232,8080646800015419990166),(1233,136904298930380),(1234,614092315121309640780655788239),(1235,1966110),(1236,27808651491856696255627278),(1237,123709890977992),(1238,13872496542762007986201),(1239,85768014356507),(1240,8634116677871190270156),(1241,29319845686869884500393998),(1242,9150598488137598763160),(1245,977398780709625990),(1246,1094495120471548054),(1247,968386083359498375),(1248,133605831188693),(1249,1094498968963555482),(1250,129207314800838),(1251,118211594494102),(1252,1292586425544015904),(1253,29319845722898681519357974),(1254,120410617782426),(1255,37783212025555599678210098),(1256,2842911),(1257,15101296785),(1258,2332704912893443004169322554933270),(1259,1099011915513651410),(1260,76171514204273961841918163),(1261,16926990841650492131688462),(1262,8929233021562488823895),(1263,1135037413930541228),(1264,132506990739625),(1265,109412682498185),(1266,136905372786864),(1267,13688047119174080364604),(1268,10551947470165694996502),(1269,27808651491856696322809878),(1270,123709622419609),(1271,9298244508218394648779),(1272,29319698112917294823981078),(1273,103915124400158),(1274,10551803340134145040406),(1275,139104597278881),(1276,64987548258139110620332170),(1277,5756068777307792465944),(1278,12765709902292852490266),(1279,113812742398096),(1280,113813010735243),(1281,13892804747),(1282,626464157735231702525732356240),(1283,900821639964467334),(1284,10551803352778528759833),(1285,1139539913509396685),(1286,130307229155533),(1287,12654984380961251581974),(1288,123708749643929),(1289,1292563883072307222),(1290,16926990841650492131721238),(1291,1139540462862180509),(1292,123708548317337),(1293,8671005662968670707912),(1294,55616491349509745386070151),(1295,26599578134303431016497166),(1296,26599578080272879938953242),(1298,12987052816778052313120),(1299,1058472920723677391),(1300,132503232192542),(1301,129208119345182),(1302,11437373169657520209951),(1303,136905372336297),(1304,9003105606939157643476),(1305,132505983885488),(1306,1058472370632253645),(1307,136904298954967),(1308,7969961829223145488518),(1309,8929282601297611768013),(1310,2515308503280075497729613917339700),(1311,76473450479738995181469900),(1312,1053941280395296874),(1313,1121523315976634537),(1314,127001244287006),(1315,76171514204273960835252428),(1316,12765561280205473407007),(1317,9298276039463033012434),(1318,11437499272096421175318),(1319,98967925956662),(1320,810742502403670154),(1321,11275657359),(1322,927840490828922958),(1323,1085470876638642321),(1324,8265136760399987286172),(1325,3514715),(1326,15435481135),(1327,113813010866315),(1328,1062978718568890507),(1329,8707921672962785788108),(1330,1139544312227045589),(1331,5838848023),(1332,15101239456),(1334,1058472920455176397),(1335,981870484633411611),(1336,86441553801710807428620317),(1338,136903762043084),(1339,133605831123122),(1340,123709756276893),(1341,123709488201888),(1342,15705358383),(1343,1053962173465329862),(1344,702611573541429275),(1345,4612172457219889520669),(1346,65288783476248604570755208),(1347,1008885483583037465),(1348,54408008319304680359378960),(1349,1035926881885814886),(1350,1135043461982863577),(1351,15101296829),(1352,710595718614070529746301829142),(1353,846849518089030855946956030024),(1354,12685041810),(1355,132506923630797),(1356,41875225666782005104206695762565955729),(1358,123709823361169),(1359,123708816728209),(1360,15101296797),(1361,15705161775),(1362,11544125595),(1363,134156726722611),(1364,8302030247994227081244),(1365,15101296793),(1366,16175136929),(1367,940939013525403965817992208413),(1368,972895731106341011),(1369,132506923172013),(1370,123709823844509),(1372,86441553675605619815735313),(1373,136903761952921),(1374,708168201471382084932696539167),(1375,15101264029),(1376,10551929453568162258958),(1377,2271899778577775247328590166507581),(1378,8966203116541158547657),(1379,13651113095330674655303),(1380,127008761307334),(1381,8892344070006287990986),(1382,963817602411536399),(1383,7564079388915934544008),(1384,76171514204273961841959128),(1385,9298280542513911234761),(1386,123315045737123898500644930),(1387,76171514204273961841918164),(1388,136904768684185),(1389,123617129618052973334986786),(1390,1058466873409659027),(1391,129207314800775),(1394,9187573055923731357912),(1395,118761685434451),(1396,1085496716705767594),(1397,1085496717511073962),(1399,3039579),(1400,8966135553199758000274),(1401,139103322202328),(1402,1418650926796947470),(1403,1062978719844114637),(1404,18136064199188363872485390),(1405,963137299869344482792256454666),(1406,12765583798204147130397),(1407,1139547611231649980),(1408,9335016375533220200534),(1409,1058466322847522843),(1410,124829228345221518832894039),(1412,132506990731433),(1413,12986944727638820380743),(1415,1589819052812550214),(1416,76171477315286115515269330),(1418,16175169681),(1419,1135041812513849533),(1421,139103053611165),(1422,1058470171139195019),(1423,132506990485703),(1426,1139539913106366621),(1427,9335169527061367455961),(1428,1878069771875745884),(1429,8929206035155875692742),(1430,8929264583050610270409),(1436,16175136913),(1440,1058466873409249419),(1442,132506923409553),(1445,129207784562827),(1448,127008761372879),(1452,1035947225669820618),(1454,1121515068766748853),(1455,1044962122311327951),(1459,13892698187),(1461,118761685901447),(1464,932325396946477102),(1467,121510599155912),(1471,129206508961931),(1474,9187564043225576104141),(1480,129206509478086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc4f789ff09dd 0x111c565824109fa 0x130c554849902aa 0x1d540d08a69098a) (w 0x156c40885591056 0x7863de854f105e 0x1a3414282890365 0x1b643d380fb01fa)) (q (w 0x7f432c8261120e 0x25d4116822b03fe 0x78415a813103aa 0x1dd441a88330cf6) (w 0x153c41785590aaa 0x6ce41882490f7a 0x279416683a30ba9 0x54c0d9891503ab))) (q (q (w 0x20bc416882b1022 0x153c2aa85590ab6 0x2bea0a9c7bd0fae 0x54c02441b381f6) (w 0x268c26240498fde 0x130c0f0c49902a7 0x73633181cc83fb 0x187c2b741ff8bfa)) (q (w 0x1554417882d0a62 0x83602487bd0a9e 0x269210ac2b91601 0x8542f885ed07c6) (w 0x20b440885311612 0x15542ad820d105e 0x20ac02487bd0a9e 0x20ba106c7bd0ab2)))) (q (q (q (w 0x1ef410681770a9e 0x16bc3ba40498092 0x5561ee8154841b 0x18fc235813d123d) (w 0x8742924215827a 0x1504498421d8422 0x17b2112c56f0ae2 0x15c2113c26d04d2)) (q (w 0x121c54e422989fa 0x8ce04988ae8463 0x5ca130c1a50985 0x272455c426380ea) (w 0x24ac42d426d88d6 0x19141274277915a 0x21dc235884284f3 0xa7e2ac82f2850f))) (q (q (w 0x4fa150c4ff0ae1 0xfd209fc5fb0c3a 0x9e2165c2d505b2 0xbc2062c1b1018a) (w 0x177a0d8c1011426 0x156c40a427988d6 0x10444e48a7085ab 0x20721abc86f0ebe)) (q (w 0x10a1d1c5530a92 0x156440c43cd864e 0x4cc4e5440d8ab6 0xf741918444889b) (w 0x21f2222c5d30ba2 0x1ca2277c5070a06 0x140e1f585af01f2 0x294201ac4fb0069))))) (q (q (q (q (w 0x11b44e4457f8016 0xbb427b45ad94e2 0x1f8c23683568b63 0x11b422643578ebe) (w 0x17164728ac0889b 0x17ce2ad854f1039 0x20fa2fdc6870f0d 0x19ba303c75f0266)) (q (w 0x17aa23bc47b08ee 0x8ac154447b8c5a 0x1df230fc2810c3b 0x4d43a94623948a) (w 0x13542e1463d9026 0x13ec2ea44d589b2 0x209408087d889b3 0x177c1aa8ac28c7f))) (q (q (w 0x1d40b743558bb6 0x191601e80aa8c83 0x196e003800d1511 0x198e43e84cb125d) (w 0x5aa33dc13d0fa1 0xb0c320468780ee 0x1ade1f1816c8d1b 0x5b2361c0e70245)) (q (w 0x1e5a160c0e70582 0xa82365c1430282 0xf4091423f847e 0xf741f281248e6b) (w 0x1c00686b28f33 0x34358479b8016 0x16023d3c00b000e 0x20f23dec249073e)))) (q (q (q (w 0xa3a3e7c86b08d6 0x16942e846518ca2 0x11fc0ba84508ba3 0x8442bf47d7873e) (w 0x61c3a741f383e6 0x1dcc0c387528423 0x11ee23d869e9023 0x224240cc2371121)) (q (w 0x1c1a412c2bd0572 0x183a413c187031a 0x10ec3c3482983b6 0x209c0c987088877) (w 0x1fb4049876e8327 0x20ae0c389f4904f 0x187a419c1850eb1 0x189c31486570c0a))) (q (q (w 0x16b60c385ac913b 0x1e7a136c18d04d9 0x1e7e006800b000e 0x1c9e0c581870e4d) (w 0x1c9c39481910e8d 0x1c9e2988b088323 0x241639984211041 0x2456421813d0ffd)) (q (w 0x24ae39884210ffd 0x24b62ac82f307e5 0x1e9a498c4130e51 0x1ca249fc2350482) (w 0x1c120cac18d032a 0x6560ca87090316 0x250e0ce823505a5 0x1b7a4a4c2b70ed1)))))) (q (q (q (q (q (w 0xadc3cf494b867a 0xbfc48449818576 0x269629880dc9213 0x26de23f88e513d1) (w 0x250a4dcc32b13d5 0xd6c2b749438576 0x272e12089b111ae 0x1c424f7c2ef0809)) (q (w 0x5e40438717027a 0xaec4c849ff82fa 0x21dc00b87629323 0x1ffc40787af10b2) (w 0x203e18089ee8f5f 0x1a74596842311ad 0x183c18082ef0d32 0x183e18084048847))) (q (q (w 0x1a6600580071219 0x24c413813d1025 0x19fa413c17d02f2 0x14e42db867f857a) (w 0x6740b64539857a 0xa8611e82a0833b 0x16de01883fb1375 0x24360cc899105a5)) (q (w 0x26ee3a781330fe1 0x27be4fa89e90ead 0x20ba509c1b70a4d 0x1fba511c73f0826) (w 0x24fa522c7310826 0x72c29c493f8476 0x1b360e586cc8a73 0x10e226bc4d70c61)))) (q (q (q (w 0x61c00b4439832e 0x18c62ad892c802f 0x2462196c4d50659 0x8e4112491981a6) (w 0x11360c3844c8473 0x44a10bc2170afd 0x24b647885ef0f16 0x1c12528c20b0545)) (q (w 0x111a382c723082e 0x1cda223c4c514d2 0x1c5e3bb87170312 0x1ca2383c1890e0d) (w 0x60c3b249fb93f6 0x60c3af47658f0e 0xadc2e64a698f02 0x29c615b82d294d7))) (q (q (w 0x1c1e4fd81830e0d 0x26d426281f1088d 0xb2e165880483e3 0x111e41684170e79) (w 0x1fca4dac4850985 0x20723f7c7ef0822 0x21ee43d885d0aae 0x64c38c88330ef1)) (q (w 0x214420888349067 0x29ce043871c906b 0x1d62534ca690e7d 0x1ebc4274a898306) (w 0xa9455383928f5f 0x108a32ac6551196 0x2d7c375880f03da 0x188631086268847))))) (q (q (q (q (w 0xa92407c3b708b9 0x2b9a54dc2b50262 0x11cc3174a9d8812 0x1c4404385ea8c5f) (w 0x1c222f5c7f10e9e 0x1c1c4fd8747031e 0x1c1e0fd82a2831f 0x21bc41784111095)) (q (w 0x27ee3f787fe8e13 0x129a2f5c5eb0edd 0x8ec16944a7831a 0x151e0db85469553) (w 0x57e059815f015d 0x19f255bc1431311 0x118c230839708ca 0x2ae604b8b7e8cfb))) (q (q (w 0x2b0e07181970245 0x1622565c03d0015 0x65c0b44ae1875a 0x2bb6248845e95c7) (w 0x255609389550245 0x1b3252fc06914bd 0x1b364d289630426 0xdec172835b1331)) (q (w 0x16440f14afb94fe 0x36406d858c83c7 0x12864e084a09603 0x257c36f8305099d) (w 0x267a182c003067a 0xc0e0028303078a 0xdfa4afc5a715c1 0xd6c462499f80c6)))) (q (q (q (w 0x6ec3754ae185d2 0xb7618082dd0d22 0x2672583c3331339 0x14cc4ce4b0d866a) (w 0x10a458688d71332 0x1eac2614b0d897a 0x836281820c9627 0xca4494802503b5)) (q (w 0x15fa012c4fd09e2 0xd644d84329846e 0x225c526450391ae 0x26c620b8732912f) (w 0x151e0dd81c30a8d 0xdea58cc6f310f1 0x79c5174b218a36 0x79e1bb84fb09da))) (q (q (w 0x494095826b01dd 0xe8c2a6886481df 0x2cbe145873c9647 0xb601680290809) (w 0x2744598c13d08a1 0x2a1c3bc4b3393d2 0x1af20cac1950e72 0x270425446bd8516)) (q (w 0x2a1e34584cb06be 0x1eaa59acaa30065 0xf5c26284a9141a 0x249459a8a870616) (w 0xd7c2504a0d957e 0x20ea250c68b0996 0x26622abc8130aae 0x8745194b3786be))))))) (q (q (q (q (q (q (w 0x10340194b3b86b2 0x2cfe59a84a1167b 0x2c8c40d4a0d941a 0x2c8e50683a38746) (w 0x2a1a5a1c3bb04a5 0x2c8c506887b157e 0x2d1c250887a968f 0x22d2250ca0d1646)) (q (w 0x195c10a4a0d81aa 0x2c8e1b08020842b 0x16142c382931685 0x6840fe4b438ba6) (w 0xcc5438aa283fb 0xd7c4cc887a950f 0x1be44ce8a87168f 0x1286250842b0852))) (q (q (w 0x2a1e40a85531091 0x1de2250c4a1167d 0x21aa119c8370466 0x26fa59fc8230aa6) (w 0x3542c649bf85fa 0x4925a4c4030802 0x128a5a6c0e3020a 0x1a2c265835f11b2)) (q (w 0x29661728a58969f 0xc2c59b83d70945 0x76403d4b5391ba 0x1ee298868b16a6) (w 0x1a2c03d8a5916a5 0x6a4262407b8a62 0xcc03d85f28353 0xbaa03dc4a1166a)))) (q (q (q (w 0x17cc29888eb0e06 0x1ec24f849d057e 0x1ee2508b350066 0xffa0ecc9af0549) (w 0x140427482eb07ae 0x19fc48d84cd06be 0x2d0c1498891104a 0x168431b85cf03ee)) (q (w 0x237203dc4a100f6 0x2d3c59b467f8852 0x19fc54348eb94b2 0x23aa48dc4a100f6) (w 0x212a475c93b093e 0x19fc40a88eb0a9a 0x19fe250807b1236 0x128a475c54d0ebd))) (q (q (w 0x12845a78a59168e 0x19fc256807b07ba 0x263c43d44a3966a 0x128c24f893b1636) (w 0x128e03d84a1166a 0xe8a33fc1350ca9 0x246e25184a102ee 0x18f631e86550ea5)) (q (w 0x243c0ec8aa71661 0x60c11986270cae 0x1d6440a80330ef2 0x23aa0ecc5a10e72) (w 0x12d2119c63d0cfe 0x76411986a50322 0x1684215840902ee 0x1bf42ab82ab0866))))) (q (q (q (q (w 0x10ac1ee8465169e 0x1ec25184a10b42 0x128c2178b1b1236 0x17aa03dc4a100f6) (w 0x20043a7876f0d76 0x2ac449341d98fe2 0x12862ad80328467 0x1ee03d84a38fda)) (q (w 0x1fdc2abc5590065 0x18f62ad87ec8bd7 0x1956398818b0edd 0xca233fc11902d1) (w 0x22444844329847a 0x1bf646f88208d77 0x18be317894f0f59 0x1be624a86f91659))) (q (q (w 0x1eb6152894f0c69 0xdce1b983691365 0x1a940bd836f096d 0x114c34f88cb0c5a) (w 0x1ebc3c2437386e6 0x237e1498b5c8f5f 0x141c14c838112dd 0x149214cc1770392)) (q (w 0x16e19d836500b6 0x8362d7820d0ed9 0x15ba112c2370449 0xfd210ec535043a) (w 0xad43fb436591ca 0x27a454043818eb6 0x11cc4dc450782f2 0x1c5656687148b5f)))) (q (q (q (w 0x1be23fbc08902f9 0x25c1bf46f9890e 0x23ae098817a91cb 0x24261e480c70cc9) (w 0xf461e880bb0cc9 0x5e2332c3b90089 0x2ee07981110176 0xadc0ae89770ed1)) (q (w 0x8ec3b440f38576 0x46407380ab1286 0x153c4364117822e 0x46c486491b8482) (w 0x1f2c48d80ab007a 0x1c843a0806d00be 0x249e14887689237 0x217a4a7c54d103d))) (q (q (w 0x4b41c284f10a96 0x21b43b482910252 0x1dc03a82410476 0x249a094c76102b2) (w 0x4a41698385852e 0xc407980ad00ea 0x1ab4014802f0046 0x1c843a080d31236)) (q (w 0xf405940238ec2 0xe1416982b70ed2 0xdfc4a7402f80ea 0x6741ee82eb063a) (w 0x1da407382b7150a 0x90411d80a710da 0x1d403b8385005e 0x8ec322402f8ec2)))))) (q (q (q (q (q (w 0x5a415d82b70ed2 0xbe3b0802f022e 0xdc4176837b103d 0xcac31488e307e6) (w 0x11ac09e89a902fe 0x102422f88311082 0x1ab409680d7020a 0x2d402b816102ce)) (q (w 0xafc3b48875007a 0x3c416987fd056e 0xc61c280290102 0x8ec3b480e70749) (w 0x250a018c0310142 0xc403a82bb0cfe 0x1c843b08023005e 0x62c0c681870e82))) (q (q (w 0x2d2011c1810f06 0xc60b4802f823a 0x8d403a82bb1286 0x8ec01e80b48143) (w 0x2840738769015b 0x5a401e894881e7 0x2841c280f30246 0x584554876881e7)) (q (w 0x1da208bc38501ce 0x48c01e80a714e2 0x2841c280f3022e 0x6340c387210ec2) (w 0x28601181810f06 0x56416980a70245 0x153c3e540f382ba 0xbb41f9411790da)))) (q (q (q (w 0x18a419588e306f6 0x17c0bf89a9013a 0x104409780b10102 0x100c42088310202) (w 0xe401f8121068e 0x5cc2328273016a 0x250c14d8873005e 0x1f9411a80750576)) (q (w 0x1cd43b441298ffa 0x56e1c282b702b6 0x28c5bb837d129d 0x48c0938173007e) (w 0x8ec436876901ce 0x3cc0ad82d30482 0x1c843b08129070a 0x8c0c0818d030e))) (q (q (w 0x1e0a011c7830142 0x8e01187410316 0x904050c1550985 0x4a6097817e81e7) (w 0x60426280f3022d 0x1e0a079c023109a 0x1d0407987210312 0x1c840c2878281e7)) (q (w 0x12543b081550482 0x60450c84c50986 0x8e0798023109a 0x6a2079c49b0985) (w 0x8c08b415b887a 0xe1655e87c68047 0x143a1d2c62d02f9 0xc744e2450f8392))))) (q (q (q (q (w 0x19fe2c889ac8c8b 0x6c2356c36502fd 0xfca390c2490262 0xe7c22a473591c2) (w 0xe0e1c187848f97 0x293248dc9d108a9 0x1ba453f48ed91da 0xbac34b8a348dd3)) (q (w 0x9243fd47c38f86 0x83c10582a6924f 0xa9e24b878a841f 0x23724a4c2490501) (w 0x253e25e85e312f2 0x285a282c5050ae1 0x246c45749778a7e 0xe7c228491b827a))) (q (q (w 0x27bc28387f0935b 0x2cec10985f08a0f 0x6ba4b1c53f12c6 0x1541a783310c76) (w 0xa9459884550412 0x1b6c3058a5b0552 0x15609e85810dba 0x6be1d184cb10f5)) (q (w 0x82650c84950985 0x4921a7c46b0969 0x2d405981590052 0xa4c2e843a38072) (w 0x18ee55d86368ba3 0x26ce130815b11b9 0x8224f7c46d08a5 0x36c1e042098336)))) (q (q (q (w 0x1d2a22cc3d708b2 0x4043e38a4d0b82 0x1b64471869f07da 0x19ba2e0c39f0d36) (w 0x27ba50bc40b081e 0xe4447d4135826a 0xc745bb438d871a 0x2be218ec37d06fe)) (q (w 0x11cc3ae43918556 0x18fc3bb49ef90d6 0x1f9231fc4f707e6 0x274a51ac7831442) (w 0x10f6262843d16ee 0x1314130815b017d 0x29662168b58817f 0x1d242bd80231441))) (q (q (w 0x743c08607107e 0xdec176854f125e 0xd7c024803314b2 0x1194204842d13da) (w 0x10e44e98241098a 0x1fea05fc43d017e 0x277a21ec83f027a 0x2a6a2bdc21f0bd2)) (q (w 0x92450489df91a2 0x283e50783f294b3 0x29c654d813115e9 0xdfc180855710bd) (w 0x13642ac885e94ff 0x14a45414a818536 0x15bc3b088410656 0xb4456889ab07d2)))))))) (q (q (q (q (q (q (q (w 0x277426284bd03fa 0x2b4c2ad881f1502 0x10241f5817710ea 0x189442649dd8066) (w 0x21cc20b84110e82 0xfca4eec40913ba 0x14cc3e1437586ea 0x4f41f788408f87)) (q (w 0x1040f44a818f06 0x130c0aa8495063a 0x5ea020c1a1098a 0xb2404087690c42) (w 0xc74166823d046e 0x1314261815508ca 0x7a63c181310046 0x282407a828b1521))) (q (q (w 0x69c4f2874110e6 0xad409881e905a2 0x21b442f80410ec2 0x1f943c1854f0ab2) (w 0x1ff4250881f0066 0x15bc49d870a8083 0x219c0bb8531054e 0x21d42a7855510da)) (q (w 0x219a020c0330082 0x277451a8a810aaa 0x29fc1bf883105da 0x207c01980230102) (w 0x7a608b87fd0942 0x217c19e897b1311 0x1d842aa855910ce 0x4bc09e81311082)))) (q (q (q (w 0x277451042c98f06 0x235c17682d19062 0x1f943c1802306f6 0xbb418082d08c43) (w 0xb463f287830046 0x21d4232859d0ec1 0xcac4fe8a49026a 0x219c313890f0c42)) (q (w 0x5ec2ac885f0aaa 0x1e0c250881f0592 0x2102011c0330046 0x217c1688023138a) (w 0xb242aa855910ce 0x104426811703d2 0x1ff401984a1103e 0x10602b807e8047))) (q (q (w 0x256208bc33d1639 0xc944c94135832e 0x2d20f4c123024e 0xd9456042c98346) (w 0xe3c1f842d18202 0x211c0c5873a864b 0x288c425438f8efa 0x17ee2fd87788c43)) (q (w 0x3e620980f907e5 0x212a209c3e30955 0x277c4fa44ab8a9e 0x21c38287148e17) (w 0x1c56015809a8e0b 0x26d4261834911b9 0x104425a4741898a 0x1da6472864a8ec3))))) (q (q (q (q (w 0x68c11d829705a5 0x1236246878a8347 0x26fa3c5c35f15c1 0x69405f47e585ca) (w 0x1ff61728b36817f 0x1da21d1c1970745 0xb6448447698006 0x18fe1f5863e903f)) (q (w 0x20c614b8291000d 0x15ba420c28b0b25 0xae405245418a82 0x1e141cf8956814b) (w 0x28342c4484d8eee 0x644544873890bf 0x11444e8817a90cf 0x15bc0f9856890db))) (q (q (w 0x5ca0f9c7c50a66 0x1660a5814700b2 0x1dcc409813d0fd9 0x8161028206828f) (w 0x28fa439c05f0295 0xf7c2de487583e6 0x2bfc10f890a91cb 0x25660828ac29213)) (q (w 0x5b24c9c46b1045 0x264c409405980b2 0x11841e184629327 0x147c10b85268787) (w 0x147e19f8ab6842f 0x2c4057819713c5 0x149e3c48998815f 0xfd614088e107e9)))) (q (q (q (w 0x2b620eac4fb03a9 0xf740ab47899576 0x132c521821682af 0x26fe2d2855c91c3) (w 0x6e406981bb0b19 0x193c1a1840308be 0x85a1a1c80f076e 0x267c4ca464f937e)) (q (w 0x14f42f8499f85ea 0x191a4e8cb1b05d6 0x2a7c53d49dd8072 0x278e2ac877c93bf) (w 0x55c5684a098066 0x15543b54a0d89f6 0x235c1df405380a6 0x8664d583d70432))) (q (q (w 0x25d21dfc42b0d39 0xad44d78393119e 0xefc3ba839f0ede 0x92431743bf8e8e) (w 0x1dae3c2876f0c5f 0x1ddc2328219077e 0x1db424a87471356 0x23743c380530f06)) (q (w 0x14a44a2421991fa 0xefe2b8856f09ea 0x1daa3bac39f07cd 0x14c3c18219141a) (w 0x1e1c4d587770eda 0x282424a874711ba 0x86653e803280a7 0x21f446e831f116e)))))) (q (q (q (q (q (w 0x4cc23d84528ed7 0x155c41d875b0efa 0xcac04087410302 0x119459e837b06fe) (w 0x21f43b584850936 0x11ee14882d28267 0x1d723b5ca6f1375 0x2ca3c1c71d030a)) (q (w 0x124c0bc40418082 0x7de2d081f68927 0x195c4ba89690e95 0x19ec3ec48cf8dae) (w 0xdfc03182dc8cf7 0xe4a031cb6b11ae 0xe4e1cf847f1222 0x1f0a47ec57515a5))) (q (q (w 0x141417547c385d2 0x7dc13486ba8a0b 0x2c020fbcaff0c6e 0x109c20142698996) (w 0x1a442b646bb875a 0x1a4626582fb131e 0xeb453b80c11471 0x206615088188183)) (q (w 0x1916335864505d5 0x134a335c31707a1 0x56c4d54945876e 0x7de48481f682b7) (w 0x24262988af7147d 0x18ec31b89a30889 0x7e41e644458b42 0xe7c2e08b30879b)))) (q (q (q (w 0x17062c8874a8b43 0x95e12b898f05d5 0x49231dc13d08a9 0xc8c262496987aa) (w 0xcd436f43238a1a 0x17de01485f69347 0x5ba4d7c55910c5 0x88e03c822306be)) (q (w 0x29824b4c3db12d1 0xd7c2b949bb8682 0x1bc52f806a8ae7 0x1ae04b8a03066e) (w 0xb42037c5350a49 0x162251ac2ed0102 0x1eea2f3ca950bce 0x2dda3ddc6991122))) (q (q (w 0xdec0318503131e 0x174a281c07b0602 0xeb42d1840310be 0xd044ca82eb10bf) (w 0x874103498f94ea 0x3251ccae9066a 0x2d2251fc2b70576 0x101a52fc3ff09d2)) (q (w 0x16142c484e901aa 0x101c2e58a5e880f 0x5e404280ce880f 0x25ac1434a5f82fa) (w 0x67c4ef4a6188ca 0x29be4d584c293bf 0x54e261848302a5 0x552050c0a10989))))) (q (q (q (q (w 0x69413084c5017e 0x69619589fc817f 0x234654d88d111d5 0xfca53fc31d0989) (w 0x229e31488e3114e 0x1cfa508c1a71421 0x235c39d4a818a9a 0x1cf42a985510e66)) (q (w 0x15462b48a9706b6 0x1cf4541c5550065 0x2a261808b91150f 0x2a2454bc4a10e65) (w 0x23dc2ed85291332 0x154427a85c30dce 0x267421484090b7e 0x1ccc536873a8aa3))) (q (q (w 0x15242a6854b0e7a 0x15364ce85510e7e 0x1cfa2a8c7fd1619 0x235c39d85510a96) (w 0x10ac3998a87066a 0x152c39d4551933a 0x1ff429985268dcf 0x267421586e70e7e)) (q (w 0x26742998b128a4f 0x8c2c8854c8dcf 0x23744d587450a06 0x1d0c21486e708ca) (w 0x154454085270856 0x15442a9873c8a4f 0x155c39d45278a4e 0xf8c1eb85888a9b)))) (q (q (q (w 0x18e18080628aa3 0x149e293854d152e 0x1cfc2a6c54f0065 0x132c37685768aa7) (w 0x1b9e44f80228aef 0x227e233846911f5 0x1cca536c55b0e65 0x15642ad873b144e)) (q (w 0x155439e4a818e5a 0x1cb63968a81150f 0xd0a363c6c70045 0x854011434384ae) (w 0x1c8c0c6884e842b 0xa4c13a47238f0a 0x1ba624286e89503 0x2a2607a85270419))) (q (q (w 0x1342242c48508bd 0x2a5e27d81e70ba2 0x2bea2c6c58d0045 0xa9254dc50d063e) (w 0x8a123c2ad048e 0x132c06e42ad8d16 0x2a7e23288ce8d17 0x4f43de899702fd)) (q (w 0x133c06e4aa78202 0x291a554c1cb12fe 0x237e0bb897f11be 0x8a523cae515ad) (w 0x295c0ca48bb9176 0x1ec4854a578302 0x125e24b86e89217 0x18b447483751581))))))) (q (q (q (q (q (q (w 0xdd608086af0d4a 0x1f543f68a590ea5 0x1ba63b988230e66 0x296658885ab13ad) (w 0xe261c488c70fed 0x164a3fbc4cb137d 0x8a463c6fd1326 0x94401143b7876e)) (q (w 0x16962d2802284a3 0x8a2d5c5ab0045 0x161c01145a98b52 0x16162c280228b0f) (w 0x8a2c4c5890045 0x132c011458b8b16 0x16d62ba85b48997 0x13422dcc5750b71))) (q (q (w 0x160c01144d18aea 0xf162ba83c48b07 0x8a2d3c5a70045 0xec401143ad875a) (w 0xef61de80228763 0x9521ddc3bb0045 0x168c01142558aea 0x13262ba84c88b47)) (q (w 0x133a4c6c98d0045 0x270c01144cf8aea 0x292e52580229387 0x8a532ca650045) (w 0x15d45954ab19622 0x236646c8022956f 0x8a55ecac50045 0x2704011488b9116)))) (q (q (q (w 0x29de53b80229383 0x8a562c57515a1 0x1d240114acd95ca 0x2b462ba8b2c8e93) (w 0x231243cc8790045 0x28c401148c58aea 0x28ee2ba8a3a9463 0x8a569c575164d)) (q (w 0x7ac01143c7878e 0x14ee29d802283d7 0x8a133c2670045 0x13e4011455d8aba) (w 0x2b5e2ba8b1689f3 0x8a139c57504e5 0x11240114937926e 0x16ce2d980228893))) (q (q (w 0x1ad22ddc5bb0045 0x100401146b58aea 0x19e633c80228803 0x8a570caff0045) (w 0x2bc401146378c6e 0x247e48f802295cb 0x8a01ac0350045 0x198c01144438886)) (q (w 0x108e2ba84228cc7 0x8a29cc5750a71 0x15d449649d793ae 0x257e4af8022925b) (w 0x1e2a366c5750d99 0x15d4246478b8aea 0xc0e2ba8302891b 0x8a182c5750609))))) (q (q (q (q (w 0x1ec0114af19602 0x2bde5a4802280f7 0x8a407c80f0045 0x15d437e4af99632) (w 0xa662ba82988dfb 0xa9a4ecc57513b1 0x25fc01142a78aea 0xf662ba83d892ff)) (q (w 0x8a451c8a30045 0x15d454645d18ba2 0x53e2ba814e951b 0x8a1e1c5750785) (w 0x29401148e191c2 0x26fe4df8022814b 0x8a327c64f0045 0x1a4401145038a06))) (q (q (w 0x111622280228d23 0x8a506c5751419 0x95c011426984d2 0x179e2f3802284af) (w 0x8a4c7c98f0045 0x217c01141f783ee 0x306060802290bf 0x8a4dec9bd0045)) (q (w 0x101c01146bb8d76 0x25164a28022880f 0x8a37cc5750df1 0x15dc01145518aa2) (w 0xd0e1a180228aef 0x8a345c68b0045 0x6bc011490b9216 0x296652c8022835f)))) (q (q (q (w 0x231a011c7f70045 0x56c13045758aea 0x17bc29e811282b7 0x104442141138be2) (w 0x23d427b4261906e 0x3340a5816e8a7b 0x1f842a487e28fef 0x23be477817e918f)) (q (w 0x1dfa47ac1a71511 0x175a57dc75d030e 0x1db2131c2bf04c6 0x26cc3874aff830e) (w 0x2c3606f82d29603 0x1752588c03d0591 0x1d34238801d09de 0xa6c169876d030e))) (q (q (w 0x2adc03d44ef8302 0x1d340c1876c8bab 0x19a43ed849b0307 0x2c043ed4b138e5e) (w 0x2c063b68187030a 0x116c3ed4b179626 0x2c5c3a6849b08b7 0x293c03a82c88937)) (q (w 0xafc58682910bae 0x2c6c24d870f007e 0x6045898b170e9a 0x191c2598aa28937) (w 0x293c08e80e3164a 0x1ed414882630bae 0x126c0c082bf161a 0x98c580874c84c7)))))) (q (q (q (q (q (w 0x98c0c1872e84c7 0x62c07987da8307 0x98c39781830eda 0x236c4f640f38302) (w 0x63439787db0982 0x126c0c0876d0312 0x1db20c1c0f30e1e 0x1c3c0c1874d030a)) (q (w 0x2bfc3ed40f381e6 0x740c084c50e9a 0x6040b082d28307 0x7409642638306) (w 0x98c05a449b8302 0x39c527849b0302 0x2d2131c1830936 0x126e0c08291149e))) (q (q (w 0x126a259c0d90b11 0x98c0c185d700ea 0x1e3c030822284c7 0x5a407480e305d6) (w 0x60c23881830302 0x39c15b8ae28447 0x88e0c1822309ce 0x1f5c2c483e30b79)) (q (w 0x171c37288e91196 0x100c21f804911e6 0xa0c090829108ca 0x11c416981730fb2) (w 0x34c06d814101b2 0x17c3b6878f01c6 0x1fa40c087e70446 0xe401f818301e6)))) (q (q (q (w 0x98c04f80a3007a 0x98c05187db09de 0x60a111c1830872 0x10fe131803d08e2) (w 0x10fc0c0811b1619 0x8d4058411b84c6 0x88c00e81270bae 0x7a2111c1810236)) (q (w 0x88c03b80750bae 0x46e08d81830302 0x39c08e8a4f05a5 0xb4a111c1830302) (w 0x5cc03a80a70bae 0x98c21f82230236 0x1f6a08dc1830302 0x1c3c3b6818d1556))) (q (q (w 0x126450842238236 0x1c3c0c1822308b6 0x604262411b8236 0x19a43ed4183803a) (w 0x46e08d872f0306 0x29ea0c1c19f0989 0x88e550819f8932 0x183c10642638342)) (q (w 0x7455f443f81e2 0x1f7c2a587e288b7 0x12665a589a288e3 0x15ba24dc2bf15c1) (w 0x1dba273c53f046e 0x1fc43f987ef0b5a 0x1722277c0490e9e 0x14b42f0453f89ea))))) (q (q (q (q (w 0x152e04e80b28a5b 0x2ce428483271536 0x90427189d10452 0xafc0bb8009000a) (w 0xa4414b800c864f 0x5a4069850983d2 0xc9c0ca807d01c6 0x124424f82bf09ce)) (q (w 0xc9e0048181093a 0x904175803f0591 0x183e2d085888baf 0x41406b87550e9e) (w 0x1d8c00480050372 0x394284466982ee 0xf8c24487570cd2 0x24232807f0bae))) (q (q (w 0x1c3e12089168cd3 0x414024860f09dd 0x20dc42785090372 0x3941eb83e30912) (w 0x219c33485d7030e 0x1c3c03f800508ca 0x139c00481811066 0x183e19380f302ee)) (q (w 0x13bc20883930b11 0x3c40dc81050092 0xf8c24485090eee 0x6442eb80e507ae) (w 0x183c1c187790e8e 0x3cc273870f00fe 0x1400483271066 0x4b2079c4650302)))) (q (q (q (w 0x2a193c8310072 0x2b2a1c1c291052e 0xe0c169812d0572 0xf741f283270cc2) (w 0x175c01f80408727 0x1de40c8839305d6 0x20cc387824101e6 0x4b2020c4e70302)) (q (w 0x15ac00581f983f2 0x17a40b282b902aa 0x1aca0aac38305a6 0x2ca0b2c7a1030e) (w 0xe42eb87990052 0x219c0aa807f02ca 0x90438784e70082 0x10607981811066))) (q (q (w 0xcc41885550d7d 0x1fe12084e305a6 0x3e3d0818d001d 0x20c4003823d05a5) (w 0x1f40b480e7001e 0x3cc0c0814b00fe 0x10415f849f0922 0xc8455b407f89ce)) (q (w 0x22344cf812d00f6 0x2c07381e90216 0xe0c0aa82eb047a 0x3cc0c0807f0006) (w 0x10424f8491093a 0x8a453e407f89ce 0xcc24f849d05d6 0x1040ca824109c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e8203fc07f0297 0x192c2ea4165820e 0x7a401d83210216 0x28a40738291150a) (w 0x19821c9c2eb0482 0x5560aa82d31062 0xe4c46083491245 0xafc0a584e702aa)) (q (w 0x3cc0c0807f05d6 0x10424f8491093a 0x1fe2a6884a8083 0x1de2079c54f0e7d) (w 0x17cc019414b8322 0xe7c489847e82ab 0xe4e0c3807e8693 0xe4c1eec54d0ebd))) (q (q (w 0x19e21f2c9a70727 0x99c3638af101aa 0xf9e2c883e684cf 0x204c41086fd0ee9) (w 0x2c2c27b44898ab6 0x1a6c46588e30d4a 0xdc429e846e893b 0xe7c24e844f06d2)) (q (w 0xdc64f385c086d3 0x20521b4c46b06d1 0x1564545444f9242 0x3c4094891888df) (w 0x22841bd41298102 0xd04351449d933e 0x29ca284c55914fa 0x21da29ec0331506)))) (q (q (q (w 0x17dc085456b906a 0x2dc22eac0d70b83 0x18c1bf837b0a12 0xff41fc80d70cea) (w 0x132c27545098baa 0x41c284864a8baf 0x4221fec5d507fa 0xfe406b83fd16d6)) (q (w 0x6640b543f98baa 0xff604089a882d7 0x14263bb818b0e6d 0x175617483330781) (w 0x29f2087c3f9021d 0x5a22f4c4cf12c2 0x263c074816b0bce 0x2bdc2668ae905d6))) (q (q (w 0x18402f80570bd2 0xcc1be869d0332 0xfe434e887c80af 0x21f22f3c0030216) (w 0xfe4087869d00ae 0x15e001810b0212 0xe0c00581f913c1 0x5ac15b82bb0af6)) (q (w 0x267c17580e902d2 0x19c19b805d0bce 0x4240cc80570682 0x127202bc0030216) (w 0x42c02b83fb084e 0x55402bc0030212 0x12442da827480bb 0x1ea087c87904aa))))) (q (q (q (q (w 0x13fc20641f9878a 0x1ea19bc033130a 0x5a40b984c90286 0x10c4286807309d6) (w 0x2a142db8433111a 0x39c00183cd0ace 0x55c03981728683 0xc0218a85111a)) (q (w 0x43c0fc407381ce 0x1794096832107fe 0x1cc17282e70862 0x2c07383411172) (w 0x6644868241046e 0x1bc551400b9322 0x1c40b4806700ca 0x264400581190706))) (q (q (w 0x15c02e8033066e 0xc08581090332 0x41c25087968017 0x14d455140578016) (w 0x15c08588310ade 0x11ba02bc2cd0066 0x1a64448810b0dd6 0x70a02ec291000e)) (q (w 0xcc02e85c1020e 0x150202bc00b00ae 0xda43ea405d846e 0x12243ed87e90fb2) (w 0x2312032c03314da 0x192033c2e90672 0x2aa419440659186 0xd6451987fd0a4a)))) (q (q (q (w 0xa6c076406f8a66 0x15fc15d807905a6 0x14cc1748aa90652 0x11bc15b87f680e3) (w 0xd7419d82250066 0x25bc0388aeb0a4a 0x2664037853305d2 0x2952037c53305ca)) (q (w 0x224429183350942 0x1742998b090afe 0xd743fb407180de 0x14cc1038aeb0a4a) (w 0xadc0e5853300b6 0x2adc032804880b7 0x16c03840659722 0x196174806480b7))) (q (q (w 0x1942748aa50a45 0x72c148826b02d2 0x39c4aa4073856e 0x19400180090016) (w 0x37429284e9040e 0x123c1b0835900e6 0x1a2c2b4805b093e 0x1c40e5856f0482)) (q (w 0x14cc0378b09157e 0x16c0bb8a4680b7 0x45202dc2e900de 0x1961a981110cd6) (w 0xcc54185590c45 0x1c61fb87c080df 0x235c2b7835b1119 0x18c402407380c6)))))) (q (q (q (q (q (w 0x3b653a806280f3 0x5040b64109970a 0xebc12b410f868e 0xb6c4b641f98996) (w 0x2444165422585b2 0x201409e810108aa 0x7e449c8063100e 0x202c26582d905ae)) (q (w 0x156c401426b9506 0x2692135c7b904d6 0xb5c31d42cb89ce 0x40403c42d785b2) (w 0x8b4574817f0c8a 0x18b412482a903f6 0x156c40186dd0c16 0x296c16b88070f72))) (q (q (w 0x202c13582250db6 0x25ec1a340799506 0x4bc09884610ea2 0xb5c403833d00f2) (w 0x1b6c52d855b1006 0x2a0c405826b044a 0xf8c1a140798f72 0x2af437685bb05d6)) (q (w 0x1e43f542258996 0x13fc49488a280f3 0x14c4265844905fe 0x2e14569426b8a6a) (w 0xb5e03185311276 0xd1a03cc0790ee1 0xedc19e889b132a 0x514069893285b3)))) (q (q (q (w 0x260c44d8a031472 0x1ee216cc3b705b2 0x1e603c88090ab2 0x2d4216dc4cb1271) (w 0x153c3dc42ff8996 0x267203cc079101a 0x7e42bb43299722 0x27e422f4337959a)) (q (w 0x26ac25e43418672 0x1e603c87d28687 0xd6626580050801 0x1eaa1adc4cb126d) (w 0x1a441e384c3086e 0xd6c1e087b100f6 0x132c015888b06b2 0xbaa015c003000a))) (q (q (w 0x193c2d185cb0da2 0x132c015855d0a02 0x175c373888b03da 0x241e084008057) (w 0xbac17b82fb068a 0xac26587c50886 0x1f1412b84bc83db 0x7b626581ed1382)) (q (w 0x28c217dc4cb0801 0x12f44e085e300f6 0x23742d389f6868b 0xd1417b84c505d6) (w 0xac29b82570996 0x5c61fb8170868b 0x17c21acc2f71201 0x1d241ac82ad151e))))) (q (q (q (q (w 0xd16015834514ca 0x2ac451b85cb0b65 0xac26581710b0a 0xb940b8c4bd068a) (w 0x132c1ac8a63055a 0x132c49b87490056 0x132c0e487a2855b 0xd7c0b8435984a6)) (q (w 0x5c61ad82ad05d6 0xc7c27c83b50ae1 0xac26582e50ada 0x7b4156851d068a) (w 0x132c24c82ea8057 0xae1ad802b02e2 0x23e047813b02f5 0x5120b8c487097d))) (q (q (w 0x26320a2c4610192 0x119c51e41ed867a 0x1c92156c07908d2 0x62c0c4885113be) (w 0x218a1a2c7870eca 0x1564411886b006a 0x95a1adc55b1506 0xd7626589bd1416)) (q (w 0xd8617582570f6d 0xf1c299805d0d15 0x1742e5855c80bb 0xc1c34882571116) (w 0x17626580030d42 0x37417289630829 0x14dc3a483351216 0x132c46c835d06c2)))) (q (q (q (w 0xeec0608ab0860f 0xd62060c4cb0012 0x20a21acc2530a1e 0xb941ac84490392) (w 0x132c20083ad06c2 0x100a172c05d0182 0xd6612b8361075a 0x1d241ac853305c9)) (q (w 0x17406081b700d2 0x1a626583590f8a 0x10041fb89bf11c1 0x174004833b09d6) (w 0xc1c03484cb06b2 0x76c0e382048183 0x101c2c688a304a2 0x1a406081b70776))) (q (q (w 0x132c1ac87c500ba 0x166c1aa405d860e 0x12dc1a783130816 0x189c43f88f70d4a) (w 0xc2a034c07908d6 0x2b5c17383ab07be 0x6de484896a8183 0x76e52c85a913ad)) (q (w 0x81623281f70f9d 0x78a172c58f0b0d 0x21d2183c47d056a 0xc0417741b7836e) (w 0x2d340fa812685df 0x7d6071842d0336 0x614425815b0e3d 0x1d7c3c08a69030e))))))) (q (q (q (q (q (q (w 0x21f4134892e82b7 0x40444e82f08617 0x19943f1882f0492 0x34c09780330be6) (w 0xc2c43e87fb0f02 0x164a185c14102b6 0x21bc425828b0316 0x1194204842f03de)) (q (w 0x62c243884a8677 0x21ea1acc78102b6 0xbac19d81eb15f2 0x1cfc2c4858f07c6) (w 0x19e408280d50f02 0xef4185845f139a 0x20744c1892e83d7 0x288c25a878106ea))) (q (q (w 0xef4185845f08ca 0xcee3f181eb105e 0xd7603c8a5f0719 0xa6c22284130ba5) (w 0xfc47c43619576 0xd1c071819706d3 0x273455d845f06c2 0xe360f583bd0616)) (q (w 0xd841a385010f11 0xe2440e898304ee 0x1e04080838d0e3e 0x11944e6884b0676) (w 0x20bc1de830b08be 0x177a19dc7e303d6 0x90c47b85890b1e 0x4044fa870b0c4e)))) (q (q (q (w 0x21c43c08361856a 0xcec24384850ebe 0xef4185845f08ca 0x1f8c0f5882f0ff6) (w 0x6341b4871e8677 0x1cfc4258abb01c6 0x56c1ac8347090e 0x273419d81810f02)) (q (w 0xcee1de830b08be 0x292a1acc8e50b11 0x117c576848b0cc6 0x1d821b4c3bd0616) (w 0x56c4fa8389912a 0x119442583690ebe 0x1fec1de830b08be 0x20bc3c0810110de))) (q (q (w 0xd84438436983d6 0x121c242875f02b6 0xda43c087fb08ca 0x20bc1de830b08be) (w 0x56e3f1833b03d6 0x149415a860b0e0d 0x1d7c3c588710dba 0x262417588f10b02)) (q (w 0x244a58903098e 0xecc1cb815b0ff6 0x260c46b830b08ae 0xc2c4978add067a) (w 0x7ae0ad87fb0492 0xc2e1f78a351389 0x244a581eb099d 0x56e49787e302b6))))) (q (q (q (q (w 0x117c03383b305d5 0x17141f941eb868e 0x1e9a19dc36b06de 0x5521b0c2970522) (w 0xac43e436982b6 0xcd413b436b925e 0xdaa13bc37d0f62 0x145c4ad433586d2)) (q (w 0x1f2c04280890106 0x1fec21e87bd02fe 0x1b5c080883f0f52 0x1a54347862d121e) (w 0x20bc1a5839f0f8e 0x2dc204842d13da 0x1f8c3c08369107e 0x21621c871f066a))) (q (q (w 0x11942d081e110dd 0x1f8c41f83350336 0x13041b487810ff6 0x10a044c0850336) (w 0x4145a681f50206 0x10e40428089105e 0x2072021c0050336 0x2ccc3fd40858942)) (q (w 0x6243f18a8908ca 0x1e04021873f0e3e 0xcd4111882f073e 0x2262618369107e) (w 0x40e3c083690879 0x40c1a484650985 0x1f8c3c08a890812 0xda441f83350086)))) (q (q (q (w 0x20ba021c0890306 0x684044804313be 0x22620484bc8087 0x26b423f810388ca) (w 0x238c313890f107e 0x10c30381790c52 0xca20c1c78106d2 0x17cc0cdc0630602)) (q (w 0x20bc019887d125e 0xd2441741838306 0x11cc2628409085a 0x61438f89b310e2) (w 0x20fc0c1818114d2 0x1e0402186070ebe 0xb7443e404386d2 0x24544842d010a))) (q (q (w 0x1e040218101105e 0x10e19a87e3000a 0x1f1c12183971175 0xaac20487fb054a) (w 0x11ac4388ae103ee 0x189c32b883f08ca 0x18da042c62911c6 0x6f403441838536)) (q (w 0x144c36486e10a5e 0x27f41a683cb0cda 0x103c205818310e2 0x12d445584090c42) (w 0x243c47b86a5010a 0x215c178862710fe 0x20bc080884b107e 0x1e9a034c0790b7e)))))) (q (q (q (q (q (w 0xa6c096897f007a 0x9442d28a80810b 0x2c420c1ca3f0f4e 0x2aec03b81830476) (w 0xa6c4a180e3010a 0x61c39f871f0ebe 0x1a40c0818b031a 0x1f8c021884b06d2)) (q (w 0x3541ac40858f02 0xafc561812d01ae 0x66407181a3007a 0xafc50241838392) (w 0x12d41a7846510e2 0x634178887f0d4a 0x6f62d6875f0e3e 0x2b0c09382e11335))) (q (q (w 0x16a42d58a9901a6 0x28fc3d3825104ea 0x66407181bd0306 0x21438485ad0ebe) (w 0xda441f80431096 0x6f63c0882f0fc6 0x255416980d30435 0x6f40e389430576)) (q (w 0x1d7c0cc80e3000a 0x212c04287090b5a 0x1f8c1b4883f0086 0xab2002c781105e) (w 0x171c25a834f04b2 0x21fc18888870d4a 0x28844f881b10c52 0x16f20dec10105e2)))) (q (q (q (w 0xfc0e3c3e31636 0x36406d80b50b12 0x8d403a817302d2 0x28fc0de818d0e3e) (w 0xa0c14b829106c2 0x21bc42b8199000a 0x1c242d6875f01c6 0x20fc021884b010a)) (q (w 0x1e0441787e306d2 0x62c14581bc800b 0x21bc38480050e7e 0x20fc42b882f010a) (w 0x10c425878106d2 0xc5415640058fc6 0x172425a834f04b2 0x21fc44386a50b8e))) (q (q (w 0x5e44f88a150c52 0x97c15287fa810b 0xc542c482ad0486 0x171c2e484b90b1e) (w 0x21fc32b88870d4a 0xeec42b86270c52 0x212c235886f000a 0x6f61b4883f0086)) (q (w 0x1a1404780830729 0x119c44f860d0366 0x9dc40e408380f2 0x1ea425c8083144a) (w 0x2041a5883f10ae 0x6bc3d8885c8107 0x1614121827b09c2 0x171c2e4858f0b12))))) (q (q (q (q (w 0x1abc35483ed110e 0x6f40bd80810106 0xeec0788403111a 0x21bc04280f50e7e) (w 0xda441f80431096 0x143f1878110ae 0x1a041a583308107 0x1cfc300888d115a)) (q (w 0x3f40278403008a 0x5ec22980f101ea 0x18b4465881d02f2 0x12d435786a506e6) (w 0x1e0441f87a9016e 0x1e41b480431096 0x1fdc1b1888c811f 0x1cfc08281990806))) (q (q (w 0x21c414582bf0be2 0x1194452846b0106 0xda441f8009011e 0xeec3f180431096) (w 0x21f2041c86f000a 0xda4066807b008a 0x22340c6871f00ee 0x141dd81050806)) (q (w 0x61c3af818b0e7e 0x604021884b0f02 0xd840c1408f8106 0x1d7c04782bb147e) (w 0x6340c3873f0e3e 0x212c3c080830316 0x41420140838086 0x20c2048883011f)))) (q (q (q (w 0x20e00283bb0086 0xe1c487834d08a5 0x5e424988ab0c4e 0x62c20d841f08d6) (w 0x41445d873f10e2 0x102420180f101aa 0x1e0441f8857016e 0xeec1f580431096)) (q (w 0x2de0418369000a 0xd3c232849b10e1 0x21fc3af86a5096a 0x62c07a8179089a) (w 0x1cfc219808e8307 0xeec04180b70306 0xda441f87e3000a 0x16021884b0f02))) (q (q (w 0x17fa000c0790001 0x1e4300404380f2 0x23e03c82e28107 0x23ea05bc0790cd9) (w 0x1e4337418380f2 0x6ce03c85f4835f 0xe2a0dec0790bf1 0x1e417c41e180f2)) (q (w 0x7de03c84e483eb 0x2b5210dc0790659 0x1e400b422380f2 0x33e03c80ce802f) (w 0x4fa128c07908ed 0x1e41aa413f80f2 0x31603c80c484bf 0x285a13bc07907a1)))))))) (q (q (q (q (q (q (q (w 0x1e404a427b80f2 0xa9603c889e812b 0x2a032c07900c9 0x219c0a5400b8012) (w 0x52e40c84cc80f3 0x53e031814f0089 0x1a0a156c2f70ed1 0xd9417842dd8602)) (q (w 0x281c09342e38202 0xbe61ea83db12d2 0x2342194c33f06f9 0x1dfc3ae82490a7a) (w 0x2a0c43587e10ff2 0x21f411b8570865b 0x6040ca812b0706 0xc843e087bf0216))) (q (q (w 0x25c001830d0012 0x3bc0c743318652 0x5c419840ef8302 0x1f04173832101de) (w 0x42c0c08097061a 0x1a0c19480030012 0x2aac2418a1081df 0xab615689aa82e3)) (q (w 0x147a173c33f08c2 0x3bc173883312f6 0x25e1948097067e 0x133c077c93914f9) (w 0x25c4c6803305ba 0x1c41bd4097867e 0x278c168847080e3 0x1a0c17683970092)))) (q (q (q (w 0xca40408097055a 0xc7c55686c50066 0xcfc03884c50d06 0xc36282ad1356) (w 0x26ac4ca833f08c6 0x29f2038c33f0d8a 0x263446b84cf022e 0x1f82156c033067e)) (q (w 0xbb4541806f05a2 0x25c194808106f6 0xab400483c30092 0xb4619f8463072e) (w 0x1f9c4798b0f0ec1 0xc2c17687bf0b9e 0x1914037804906f6 0x110c08b858306be))) (q (q (w 0x119416880610a4a 0xf0c231839708c2 0x25c03882ad0012 0x186001833f0652) (w 0x1bc030830b0fb5 0x118c1e1839705a2 0x25c03882ad0092 0xcfc500833f0012)) (q (w 0x1c6077803280c3 0x6ec0308add1425 0x117a04bc0c900c2 0xa2c03240c9876e) (w 0x45e0d9818281df 0x92e13e894d0496 0x235421681410875 0x1d1402f84d30806))))) (q (q (q (q (w 0xab61db8679068a 0x203c46a8039159d 0x6341a381410e4a 0x223421688510876) (w 0xab433c89bd138e 0x1d143c38181076e 0x20c436142ad868a 0x2ac11d82350f66)) (q (w 0x634392803900ee 0x1e1c0c088510876 0xb4621684c48157 0x23543f282eb0156) (w 0xd143a286bb0302 0x5ac4a384b28157 0x1ea0b5c0e302e6 0x1dc0b582e7863a))) (q (q (w 0x214421d818d0e4a 0x100c175842d0866 0x60405583bb138e 0xd143a286bb0f0e) (w 0x155c43140ab855a 0x1dc0b5807b008a 0x214421d818d0e4a 0x100c175842d0866)) (q (w 0x1e1c0c083bb138e 0x5ae1a287450d76 0x264019855b1045 0x10b4428818d0e4a) (w 0x2ac0b588d5005a 0x1e1c1a28745055a 0x2d142a788708157 0x1e1c428818d0e4a)))) (q (q (q (w 0xd14168874482d7 0x5ae0c0816b055b 0xca156c1810559 0x604058416b82d6) (w 0x21440c6872500ee 0x2cfa18ec43b0f0e 0x1534438416b82d6 0x9cc20143218482)) (q (w 0x33416981690242 0xf446a80e3147e 0xc8418e80b50132 0x10ec03b80ab0302) (w 0x634392818b0e8a 0x5ac3c382ad10a2 0xbac17e88d48157 0x2352068c0e901a2))) (q (q (w 0x494175802711fe 0x101420180d1026a 0x2ac44681810876 0xd143a280ab1422) (w 0x6345088850804f 0xd143a280270e4a 0x28e2013c7870156 0x1ac2055c5331376)) (q (w 0x49c09580e30072 0x83c2f040d1832e 0x4c09f416b8566 0x2ee02581150176) (w 0xc5c009846904ed 0x45408884b50972 0x12c32686190d56 0x62c028827d142a)))))) (q (q (q (q (q (w 0x4ec032405181ea 0x22cc25a84b90026 0x1824355811502f2 0x4e07a818b0c32) (w 0x4ec23485791199 0x190c0d9808f049e 0xf4c07086110c2a 0x44418c8015017a)) (q (w 0x19612c818b022a 0x11a418a824b0189 0x12d425c813b0032 0x21fc35781791166) (w 0x96403286170c36 0x193432f85c904fe 0x3d402880130dde 0x1cca009c4210316))) (q (q (w 0x25a028c8210516 0x17ea032cadf067a 0x24f41df81c5021e 0x1e1403680eb0516) (w 0x27cc44c89510f0e 0x27940108535086e 0x8fc08d822909c6 0xe3c59c82410ade)) (q (w 0x1e43bf87730f02 0x4340c0806f032a 0x15642a7855b1506 0x86256818b0066) (w 0x25e38f818d0f01 0x9d406986b70b69 0xfe40dc800f03b6 0x39c14889550016)))) (q (q (q (w 0x3e0ca8181056e 0x2f614882970cb5 0xa441668ab31131 0x316541877f032a) (w 0x2ba4069807d02d1 0x255400582070cc2 0xb4c11b8a2901ce 0x1dcc0ca8181018a)) (q (w 0x2a0c3bf80330ab6 0x17dc0f4407d93e6 0x39c57480c58bca 0xb4c11b8a29040e) (w 0xb3455940038006 0x27cc03e80031062 0x156c3b981950302 0xe0198a830efe))) (q (q (w 0x24e45af884d0091 0x273c37b84c71282 0x14a416982ab0bba 0xa5c14c878712a2) (w 0x8f427f88b11612 0x1df43b782490006 0x6043b9806f0efe 0x156c0ca8a830236)) (q (w 0x1c6a001c0330ab2 0x1f601985590542 0x38615d82b70cb5 0x13a43258b910189) (w 0x3a062c56701ba 0x14cc28d87891192 0x3143d188b70ad2 0xb4c11b865b01ce))))) (q (q (q (q (w 0x3e07081950302 0x3c1668ab30179 0x1c7438d871300fa 0x156404b8003031a) (w 0x2a0c0ca855b0a9e 0xca001c4ad0066 0x1f6151800f8456 0x5ca001c0030325)) (q (w 0x4b204bc0750586 0x85a05ec29d1576 0x11ac44740c59122 0x38657a82a881bb) (w 0x1f8a075c8970b8d 0x17c42fd413b924e 0x3d450a413f88ca 0x65e12481938516))) (q (q (w 0x13c1ce841d022d 0x2bf425a84b7069a 0x296c355817b1492 0x1cc2027c46d0c12) (w 0x45e3ff892b1082 0x1dba0b2c10502c9 0x109442f41b38422 0x153c559873e840f)) (q (w 0x8d401985550e7a 0xa4c15b8a56841f 0x83c2a982990e56 0x8c543420f832a) (w 0x25fc52b842f0a16 0x72414982b70ba2 0x12b40108191041e 0x28bc39f42118066)))) (q (q (q (w 0x844395823b0a9a 0x8462568021032a 0xcc103823901e5 0x12b40ca820f0422) (w 0x1cea079c0210322 0x2a0c2ac873d05fe 0x1284399820f8066 0x85e52b85528423)) (q (w 0x1eb2108c0210421 0x1d1409e824908d6 0x8e615582bf0e62 0x1ca411c84ad042d) (w 0xefa0c8c11b0322 0x138c3a2846b0b22 0x90401985550e7a 0xa0c0ca854d0e7e))) (q (q (w 0x3cc3a182110322 0x84256872d0e6e 0x646293873881e7 0x2ddc11e88d70645) (w 0x284214842b02ae 0x1bea108c4c50986 0x19d42b783011642 0x156440a884b108e)) (q (w 0x24d4019855b0a9e 0xb4c4a18a6a842f 0x8f607982168473 0x8f20dcc00b0371) (w 0x277c255423d93be 0xcc079823d0482 0x8f626587a281e7 0x90453d8b230ae5))))))) (q (q (q (q (q (w 0x1e44e9854d14d2 0x67a03cc18101e6 0x1e40ca818f0302 0x60403c81950986) (w 0x3ce0c082d100f3 0x63e083800b0381 0x4ac01e87c91119 0xf414b8959031e)) (q (w 0x63e0c080790476 0x33408e88730c8d 0x1e4c11080970d1a 0x22fc16982910be2) (w 0x11943f8846b1002 0x16408e80b2832b 0x25c006419f85a6 0xbd404e409781c6))) (q (q (w 0x5bc03b806d05d6 0x4640168873080a 0x1640cf80e9023e 0xafc1698291012e) (w 0xa4403a87b2812f 0x1eca04ec2d302de 0x9a0e0c2b70576 0x9e439805f020a)) (q (w 0x9c03a80cd033d 0xb4c04e82910f66 0x1e40c780970382 0x17c0cf40278302) (w 0x1d40b787f7019a 0xb4c148879f013b 0xaec04e424b9302 0x11ac11c82910b9a)))) (q (q (q (w 0x1e407980270496 0x9e232818f0302 0x70c0b9811f0059 0xbc0b9402d80ea) (w 0x3c44768128813b 0x27c0ac888d024a 0x1e4c133809d00ee 0xa44141802d1122)) (q (w 0x2760a1814105a6 0x2bac36f888d1341 0x155435886bf00ae 0x20c42bf80330a9e) (w 0x50403c82911122 0x27740e1409f8286 0x5040a1809d013e 0x9c232818f0236))) (q (q (w 0x27603c818105a6 0xbac20282f50a95 0x47c08e81191062 0x1dc03a806d01d2) (w 0xb4c04e816f033a 0x276232818100f2 0x14542b0820b09ad 0x170c2ee82850512)) (q (w 0x1b9437b82a30b8e 0x255c36e89410c16 0x18ac12486330d6a 0x2b5a04fc39707b2) (w 0x18ac35f86cb0ce2 0x10cc56c8a83052a 0x13b45454119857e 0x170c2be84f509ba))))) (q (q (q (w 0x1b6408c86330d6a 0x4bc4ba8659110e 0x12bc163809f08be 0x11e413382490356) (w 0x1e4c00386990b9a 0x264451f81c11122 0xaac15f82b70576 0x46c2328027013a)) (q (w 0x9e0c780f300f2 0xfb4305807d0501 0x18d43d6870102ea 0x27608d824900fb) (w 0x19c42a387bb0181 0x18ac2aa8ad70d7e 0x27e003829b0066 0x92404f807d0c65))) (q (q (w 0x704448879304ce 0xaec4f98991147e 0x1e415582bf056e 0x1f6013818f0236) (w 0x1afc49c855b14a9 0xcc00388910aaa 0xb4c148818f0706 0x27e03c818100fa)) (q (w 0x1f9432383470059 0xc2016c1c30072 0x27c03a802d0286 0x60403e82d300f2) (w 0x5b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,9664471073),(2,1080944732324888602),(3,98967590600839),(5,10537328779),(6,98967590600851),(7,352295),(9,164713282907300581937537245383196120678425),(11,309515236545769524621889232925),(14,1777718),(16,6509830169),(17,1121525515335147634),(18,1085494518286459078),(19,7932892671550918729761),(21,1058472921126355058),(22,66196621516572498301427745),(23,55919313131750608111542412),(25,46),(26,9187564045425673101426),(27,1687606),(32,1139543211910078497),(33,1823976541990764550),(34,1040449725517127830),(36,1753174),(39,321026965525019457111936381779941646952060755439140870),(40,9150512885651294593079),(41,123709890822174),(42,19109802617489906538005272892369387551),(43,72844606683779739640062098),(44,66498963705985443386523794),(45,8892389108201450373277),(46,1058472920454709362),(48,14698537099),(49,127008090284239),(50,129207382008015),(51,8670960626972396986483),(52,338961118836927814842548535442753462722586),(53,113813211979915),(55,933918),(56,126459005591759),(57,8892371093253319426201),(60,14429650977),(61,995415378846400626),(62,66196621575129739555905569),(63,16107962464),(65,1841990940500246534),(66,1349350269887736214376938461898709597021224982),(68,15101296729),(69,113259361722383),(70,11437526291494759424041),(71,1805998431794724936),(74,193132550029904561722414415878),(75,42041298036617611233316859505435418769),(78,309521584070553912365539401759),(80,132506252083360),(82,139102986346610),(84,123709823836364),(85,132506923425997),(86,761196308224680076),(87,60150553536432805996773516),(91,1824012830304206920),(92,309514329630138465305336471574),(93,214036185039945389884543622185169514101459907418177551),(94,75263159303789047847223432),(95,1085491219147202705),(97,14905428604010761609222),(98,1058456975187476648),(100,990912328974418034),(101,534854176828936409132123234440),(102,8117414157133615882380),(103,14351832620417824284678),(104,4868313150589752855071399657685104),(110,309519770017737215563647942678),(111,1450038),(112,17833500702891379806879758),(117,299616552598978336931411582998),(118,1121523315238363340),(119,209531928449054416897175884165599798392596960473333766),(121,15101255713),(124,12618009843414642122777),(129,15100256345),(132,1121528813870309583),(135,66196068168295132548989075),(137,9335137989766931775669),(139,614064202946775497104503005216),(141,442401),(153,139103657795805),(154,65289410557456870878118033),(157,131949113770035),(159,8707872128966824009758),(162,990912328102019210),(163,119860592492571),(164,3383607),(165,1085496168291926193),(167,69823509831548701609443443),(169,136904298946720),(170,1966286),(171,1085495068377948360),(173,1080984320984899696),(175,6973661979718022447240),(178,8265109703064537874528),(181,114859537981668596111482906),(184,15101288601),(187,16980582641),(193,1747451636638908488),(199,968366839154483233),(200,118207701319704),(201,36572035410388216220696601),(202,36225033005225416256262484250849943610),(203,299616248301339463385859964953),(205,1058472921126330575),(207,36558191914897435980038394555239899278),(209,103365435662481),(210,12766061198457352970266),(212,15101264017),(215,1837523629186318408),(216,26296202859679909463449626),(217,85768417001505),(218,91819019944070),(219,9335137998015014060238),(220,98416828014726),(221,124804368777350),(222,1769933346462318598),(223,14905419600110310195234),(224,1135011021221765244),(225,95117554827398),(226,99515601338502),(227,9150688563978101489821),(230,213862125977699),(234,1121528814138876129),(235,10847144907794660253702),(236,623987672013033370266770989088),(237,9150643533480057020530),(240,36272091640008665385730100),(241,309521584070576447957808676896),(243,136905372786914),(244,66800678634040638034854036),(245,581898015048859899945064489075),(246,8670956121173276180594),(247,1013431426891849943),(248,614088989948012807706387939480),(249,1085496717980836020),(250,156547503123621811077211596800599508926496),(251,15089702383366206349318),(252,8892389116448593272946),(254,16711950493),(255,262474119626695491017844785186),(256,614088687900872197106937569428),(257,13282160193960348811304),(258,616564869768320089042637824093),(259,136903627808882),(260,15100780697),(262,14362542103),(263,968387729539612696),(264,1085491219684516000),(266,1032479775902164654429017956383),(267,1008924525843325024),(268,1917158),(269,7626493056676983223126425174900808),(270,132506923385005),(273,15053106169082507141192),(274,8892389116448727556210),(275,139104060121269),(276,132506654941360),(280,123709756252305),(281,972895731106341016),(286,1058473471284412530),(287,132506654679185),(291,11585073224685896048666),(294,26599578080260235488075790),(296,15052993577442286829597),(297,12081062034),(298,12013682803),(299,1058472920589369458),(303,63140865388219903370051416335550390344),(304,9150593986729276547159),(305,15101255837),(307,124259512541298),(308,1058472916428152946),(309,74962293214232856642355314),(310,309514329630174494103362068497),(316,14020088509750865256508),(317,15052993577442018517068),(323,9298276025712023183453),(332,136905372278899),(335,12027628456416746266630),(336,16175128745),(338,14315123814493904920648),(339,9335169526510873321587),(352,76472675473257231524511897),(356,792717656788664456),(357,139104396075234),(359,1135039612953878729),(362,123159127523375),(363,626470506330044367624853905523),(364,8892389109851389288562),(365,1058472920723611762),(366,1040451924875927691),(368,1117015867454570701),(369,26297162157928485549760538),(370,124256760275058),(371,8154442784609829765234),(375,74962256293718162717466831),(376,10551929453568162258970),(377,12027736546106405347334),(380,527426234951974958342899630214),(381,1058472920119132274),(383,1058472920455176306),(385,8043748803866770071667),(386,8670956116770867437683),(387,309521584070576445756839034909),(388,1687582),(389,581898014790096534916907139103),(397,931039717331005828323848421448),(402,35063091916325800731099158),(403,65288340659811394471993479),(406,9298212941233990295584),(407,1855549574715605080),(411,75264524660127114853007474),(413,217903744039531901117022855190),(416,4766911016672049768654339180806282),(417,123709756735688),(419,121510733349021),(420,34760011924706101771321366),(423,12987070831177367224352),(427,5030631840076710720213116124397599),(429,9298280541956302848047),(430,389299645075102643614248539636182877913105),(437,131956496613490),(440,2535600816705977789725482202652727),(442,106690950599804599530684447),(443,1121528813870399656),(448,1035913684591624253),(450,6937292252650342671580691286982687),(452,10588976087196683132960),(455,1035951069798907937),(456,57123921881760154756759566),(457,1080987066340483103),(464,981904030141407378),(465,65288488220254285113467015),(466,1950076232918024206),(467,3579060207452397232153),(468,12470512453668838203410),(470,118211795902578),(471,1085496717980852429),(472,120410819158130),(475,120410953375858),(482,981901281160478835),(492,1135041810433212531),(494,16107405340),(496,1035948325181448397),(498,131956428996641),(499,37783396492984790827851801),(500,1035945575932575944),(502,3547447),(503,129207314800782),(506,26297162157928486757777430),(508,14161666199),(510,43222492662000807533862934),(512,124258907996274),(518,15436726319),(529,74962256293718162583183475),(538,512567325562958454493633200154),(539,8892398125847945208020),(541,1135030261869674529),(542,1080983764852793371),(543,1040450275071164439),(547,8634040080387332194393),(548,9298276030114096889970),(550,3579078226246335963158),(551,8265105228602035347534),(556,121510397894811),(557,15100780598),(573,846776247560437913),(575,12618090910408166268950),(582,9335169526510470668403),(585,27808651527870649867649046),(586,123709890822301),(587,9335106470618532126927),(592,79),(593,1687610),(594,16980385945),(595,12987016787981636984849),(600,111838699131638170830815282),(605,14020088505352482938909),(613,129208120270962),(615,15436898419),(616,15705333875),(618,206716307021912),(619,277331515939561726010775109666),(620,1121528813870317752),(625,139104396075184),(627,16980517037),(629,127008761233542),(631,67707889642691461432950839),(635,12618090910408166268998),(641,1040453024588947570),(642,1121528812595151024),(643,10552519480644684996630),(644,981868288160776225),(652,1916982),(661,1966134),(662,14020088496555383291949),(668,1139547060938580083),(669,990912325082046578),(670,128652524380175),(671,1693481561116835896),(678,113),(680,121510330515570),(683,103),(693,9298276029016866521177),(698,343045836346250665029640582780883600605216),(708,134154512908402),(709,1099002567986659442),(710,124258908258418),(716,1884214),(718,1139543212648267933),(719,1621353595046060072),(720,299616249518986732075724759071),(727,502641438239300500158173913110),(728,12618469225971206258775),(732,1117027411990839411),(742,1008905284121591904),(746,7896156836882275721362),(757,1884218),(761,16107814959),(763,13892771975),(765,1135030266030170142),(766,14315123789751604543522),(769,15089887040847405711394),(770,3449143),(772,3514655),(773,3547451),(777,1116976276444995638),(781,3547417),(782,11584821018158558404634),(783,777520038599202472565867233302),(786,15101264025),(789,1121530462063755417),(790,3547423),(791,37783396492986988307603485),(792,846849517572517510034774736902),(793,1116991675178483832),(794,14020088512500852293692),(795,1139547609419415666),(798,13824901167),(799,12618554794363924963398),(800,66497856833787026402918545),(802,1058466323519627468),(808,297135834677144667480610062360),(810,83569393745953),(811,3416379),(815,13872496542762679066649),(817,16107987058),(819,3187015),(829,119850391560219),(830,542278793642921171429886263318),(831,113643639274792352479641625),(835,66498483964537087903039633),(841,3514711),(843,136905372827879),(844,98967590600871),(848,1040450275608019079),(849,1035908187906162790),(851,1103500670391722134),(853,3514721),(854,26297162157915291007500302),(856,1080944184179867760),(861,968391028141899890),(862,571996609764109550677863374870),(863,1053922586415644778),(870,9335169526511544582259),(871,3579060201952221806617),(873,1085494518957547689),(874,3121523),(875,3416435),(879,129207784521866),(881,1040449725315375251),(884,9298086840444960792654),(885,1040455773166624934),(886,1085496717980950733),(889,1040449725651321031),(890,132503030816906),(892,8523409193480435769459),(893,1040455773166624902),(894,9298276019114752237646),(897,9335137998014275797193),(898,614082942625356764696279244815),(900,9150666047630171045977),(901,37781108803955435071840278),(902,544759813427198308464242081834),(906,1040455768401371274),(907,981868291314892833),(912,284752505349182113926925770781),(913,1117015862554853409),(915,1139543212648358057),(922,1400667868462891030),(928,1139543211977072800),(933,111829918476942290041921591),(944,12987052816778924843040),(949,119857236664347),(954,36574286205931623916429337),(957,1117015863091470423),(961,8633778867209890963487),(964,136904768585881),(969,98967590600762),(971,927821796849270862),(973,810742502202245148),(975,981883686357368922),(977,127558852821160),(979,1080962878159519856),(983,76171477229674284435521568),(984,127008023109774),(990,111829881506892948957519927),(991,1049465171377447046),(993,9187564045424532250829),(995,12617969311018801094687),(996,7563957791726800871560),(998,113260167282715),(999,9298212975316300472413),(1031,990912328974811250),(1032,927827291655487521),(1039,2028471242300489109506482273075206),(1042,139103456174248),(1043,86446239810629487265308694),(1045,10551974491763392094230),(1049,123155772473377),(1062,916150590515340939752727003166),(1078,27808651527870649867649038),(1081,119857170497679),(1086,1966310),(1087,3383583),(1088,9150621011629736509529),(1090,26296202859679909463449614),(1091,3449209),(1092,1008859099196284955),(1093,1058473471284658290),(1094,119311441690777),(1095,284755528881373903497283764246),(1096,124806650757288),(1097,1035947767907999771),(1098,2892063),(1099,13909362977973501091862),(1100,98967590600734),(1101,1058466873409683663),(1102,86742604520875811462660118),(1105,1058473471284396146),(1107,10589363421503380185110),(1108,1135030266030686301),(1111,10551947470165694996494),(1113,10551974489564368805902),(1114,12416606354),(1115,139104396075240),(1118,127008761233551),(1120,1139543212648243401),(1123,16108044342),(1125,3383643),(1126,29319845736440270149648410),(1127,8458391268877788209022059355234330),(1129,299616249518986732073845473305),(1131,127008023109834),(1134,139103322218696),(1135,1121528812863586485),(1137,3449175),(1138,1135043461982658740),(1139,26599578080260235488083990),(1140,3383639),(1141,10551803340134145040398),(1143,16624574865262352122691598),(1144,139103053766856),(1145,1117015867252219958),(1146,1013398430535639063),(1147,3416445),(1150,9298280541962477576307),(1151,118211795427475),(1154,9150512885652569923662),(1155,18136064257745605194104854),(1159,3416411),(1162,1117012562408628251),(1163,139104395829424),(1165,27506087995559712257204238),(1166,127006881923171),(1167,1032495794575179479632694444058),(1170,1135028616763613340),(1174,626472622171535567917967384691),(1175,1966314),(1176,684600475647664158),(1178,15705309280),(1180,129207784661199),(1181,1139543212648243404),(1183,98967925956720),(1184,3383667),(1186,986406525491798130),(1188,11437499272096353927190),(1191,9335156015712394027224),(1192,1135043453391888414),(1193,3088755),(1195,13651153631026661179442),(1196,64986551913254707258335368),(1198,86441553801713007995387935),(1199,1139528917520367730),(1200,129207784038539),(1202,111834973429807369564209202),(1203,7969898747490334834833),(1204,7859263322892843270280),(1205,1139543212648267957),(1207,136905372663977),(1208,269902967976462551764787347462),(1209,139104060407989),(1210,11585073225236054728730),(1211,1139543211641249949),(1212,132506990731465),(1213,127007486197961),(1214,1139544862318485692),(1216,981888633891168346),(1217,1058466323049865370),(1219,127007486189710),(1220,986399382491603098),(1221,972895730905194646),(1224,103915124400267),(1225,9298140911124588765262),(1227,3039519),(1228,1117025214578606280),(1230,123709622509772),(1233,1058470171139219594),(1234,1139543212648317100),(1235,1966110),(1236,27808651491856696255627278),(1237,123709890977992),(1238,12765664863547799822362),(1239,138553901154351),(1240,7600743172038122463310),(1242,139103322202272),(1243,284753715345052498618726211606),(1244,61356379956211997005307926),(1248,124259646742642),(1249,1017933926604423282),(1250,129207314800838),(1252,1292586425544015904),(1253,72846414748459278966317201),(1258,2332704912893443004169322554933270),(1260,76171514199764863649734771),(1261,16926990841650492131688462),(1266,136905372786864),(1268,10551947470165694996502),(1269,27808651491856696322809878),(1271,9298212941231439978587),(1272,29319698112917294823981078),(1273,103915124400158),(1274,10551803340134145040406),(1277,1117015867252219962),(1278,12765709902292852490266),(1279,86446239531406310368337942),(1281,13892804747),(1284,1884190),(1286,76171514199764863985188979),(1287,284752808613717738307371589654),(1288,15101165721),(1290,16926990841650492131721238),(1292,123708548317337),(1293,8671005662968670707912),(1294,55616491349509745386070151),(1295,26599578134303431016497166),(1296,26599578080272879938953242),(1299,1058472920723677391),(1301,129208119345182),(1302,11437373169657520209951),(1309,8670983144970533838963),(1311,103915124400275),(1312,1053941280395296874),(1313,1121523315976634537),(1314,963853889651286074),(1318,11437499272096421175318),(1320,11585046203638290464813),(1321,11275657359),(1322,927840490828922958),(1325,3514715),(1326,15435481135),(1328,614091105937131996633853861981),(1329,8707921672962785788108),(1331,5838848023),(1335,123709756604576),(1336,37781108803954885181751310),(1338,136903762043084),(1339,124259109585010),(1340,123709756276893),(1342,15705358383),(1343,1013431426086076558),(1345,107),(1347,128653061382168),(1348,1013393482733314071),(1349,1035926881885814886),(1350,1135043461982658675),(1352,710595718614070529746301829142),(1353,846849518089030855946956030024),(1354,12685041810),(1355,1121528814071767221),(1356,41875225666782005104206695762565955729),(1358,118207567044691),(1359,8458391237142673787398800298926106),(1360,15101296797),(1361,15705161775),(1363,284755831075917288663582760974),(1365,15101296793),(1367,940939013525403965817992208413),(1369,132506923172013),(1370,123709823844509),(1372,129206508986507),(1373,136903761952921),(1376,10551929453568162258958),(1378,76171514199764863985320051),(1379,13651113095330674655303),(1380,127008761307334),(1384,8523377665534265466995),(1388,136904768684185),(1389,123617129618052973334986786),(1391,129207314800775),(1392,1139547609687883890),(1393,56825306493165181198278796),(1394,8338910223695174844530),(1395,118761685434451),(1397,1085496717511073962),(1399,3039579),(1401,139103322202328),(1404,69823546729544850863652978),(1405,1053928081825996833),(1409,1058466322847522843),(1410,124829228345221518832894039),(1411,8302021240799134081227),(1418,16175169681),(1421,139103053611165),(1423,132506990485703),(1428,1878069771875745884),(1431,8633760840166997958711),(1432,12765561280206010277919),(1433,27808651527885493341773846),(1434,1917134),(1436,16175136913),(1438,1884366),(1440,1058466873409249419),(1442,132506923409553),(1448,127008761372879),(1452,1035947225669820618),(1459,13892698187),(1467,121510599155912),(1480,129206509478086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c087843112cd 0x1e403e802d020a 0x484201402d8302 0x1d457180b501b6) (w 0x3608280e3001a 0x1dc54c8873015d 0x4d41eb82eb1636 0xc602c8403080a)) (q (w 0xc444681210f91 0x1f60b180b48063 0x112443986411121 0xf1403e8097033e) (w 0x3a408f811d0806 0x3445a829b0062 0x1e9a018c2d30522 0x2c02b81c30a9a))) (q (q (w 0xa440068031020e 0x60403c80f305a6 0xca006c02d031e 0x18240bf8031845e) (w 0x25d4124865d120e 0xfe43cb4057827a 0xcc0bf80930802 0x3c402b891f0c4e)) (q (w 0x1e4c09e80071122 0x25d41728278800f 0x1a7c465860b0dee 0x1e4c09e88911662) (w 0x18cc04e858a80af 0xe5c201843311ca 0x1e4c2e6800700ae 0x260454a81c11122)))) (q (q (q (w 0xaec4f98991147e 0x3415582bf056e 0x1e408d8027005a 0x2872003c18f01e6) (w 0x2a34173400d820e 0x5a424f80d904ea 0x10cc446810f019a 0x49c01f80a3014e)) (q (w 0x9e073810512b2 0x9d2016ca0300f5 0x2c6c0168255151a 0x5cc21984310286) (w 0x2c036812702d2 0x39c0068027038a 0x153c49f40278522 0x60403c8027005b))) (q (q (w 0x1632013c0070066 0xadc016403f872e 0x1e0038033004e 0x1e6c44c81870b99) (w 0x61c11a8216804f 0x3cc00381a3004e 0x2acc57d402d80f2 0xcc2a785550ebe)) (q (w 0x9c11a802d0eb2 0x3cc00380790346 0x1dfc5598780805b 0x8d40198a830a9e) (w 0x1e40d18027005a 0xb1c016c00701e6 0x18d436a857c80af 0xffa036c78512a2))))) (q (q (q (q (w 0x2b6431584e907b2 0x131c267806d0866 0xcc2aa877f0a42 0x6cc23e806f0492) (w 0xaf4109821f0876 0xb415580790236 0x1c3a380f30ef2 0x39454a405780ae)) (q (w 0x1b6065812d12be 0x1ee4d28727099d 0x1bc2aa877f134e 0x15c44c82c50066) (w 0xe4c02bc02d000e 0x212203ec0f3000e 0xb1403d855515f6 0x1c013807d0066))) (q (q (w 0x2052049c02d01e6 0x8d42b740978942 0x24e0168093043e 0x15c003818707b9) (w 0x3cc049807f0126 0xb410f856e80af 0x1b203fc07d0482 0xf414b8917111a)) (q (w 0x90403f8027058a 0x604016805700fa 0x9e079800700f2 0x80403984371545) (w 0xcc315856f0ae2 0xb4c0e4827104de 0x60403c82910482 0x204410b402d804e)))) (q (q (q (w 0xcc2a28ab90ab6 0xba447f81c50ade 0xae4137800d005a 0x1c0c0824105a6) (w 0x9c14881cb01e6 0x3cc00383e500f2 0x2340ff857c800f 0x9e5c8888c801b)) (q (w 0x24d440a80630602 0xcc2ac88470ab6 0x1c001807901e6 0x1c940c68786800f) (w 0x2bbc4ab402d90a2 0x8416a405788a2 0x1b60ef86508043 0x100c17580db0d0d))) (q (q (w 0x1ce08280e311fe 0x290203cc0290215 0x60415d82b7015a 0x20f43e7837080fb) (w 0x57a03fc45f0b12 0x290411d800700f2 0x1fa03cc2bb056e 0x239403c80d501ae)) (q (w 0x4b409180bd10d2 0x59c0b0815d00ee 0x290414b803d00fa 0xadc15d87f910d6) (w 0x1240c082ab057e 0x206a03bc7e1000e 0x904497407986fe 0x2904148807d85a6)))))) (q (q (q (q (q (w 0x1dc0d1818100ea 0x1dc0c0807c80eb 0x23609082c880ff 0x2c41d1805f0d7d) (w 0x1d40c08ae3011a 0x1fc1488a41046a 0x8d401780770346 0x60403f82911482)) (q (w 0xbe03a80770346 0x2342c48135038d 0xa444ea8a41046a 0x68c3f082830536) (w 0x2b8c097845908ca 0x1dfc41e810100fa 0x1fe40a080d901a6 0xbc07180cd15c6))) (q (q (w 0x1240c0807700ea 0x1dfa017c7e1000e 0xbe017873d0316 0xbc38e818d0efd) (w 0xa6c26c402f95f6 0x20b4208886900bf 0x10245518a7d00c6 0xcc5a88aa280eb)) (q (w 0x155c42d407789a2 0x294520407780ee 0x4140dd407d89ce 0x1ec402282dd128a) (w 0x99c1db80331546 0xcc136886a80ff 0x102438e82a100fa 0x20f43bf80631396)))) (q (q (q (w 0x2cd410c80770a06 0x86403b807f125e 0x159418d40778ff2 0x17bc434858f0436) (w 0x2dc15f86c115c2 0xf2423287cf08d2 0xc441f884b5069e 0x288444388e30d4a)) (q (w 0x4f4314887f13e2 0x11343ae87f912ba 0x20b4080802f10aa 0x20f43bf87e100ee) (w 0x189c2b18b2880ff 0x1fe4080895d0172 0x18dc2c7886510d6 0xa6c2e9820509b2))) (q (q (w 0x1fc204841110d2 0x1dfc3f0802f09b6 0x86441e8077105a 0x119446787ce80ff) (w 0x257409e8b330c4e 0x20f403f839f0ff2 0x1dc4168101005e 0xa0203fc77f0fc2)) (q (w 0x1814007c2a9001e 0xbc431386290cae 0x1dc4168101005e 0x1f843fc82490efe) (w 0x16e40bb8542811b 0x17bc074822106c6 0xb040b6816f0be2 0x4c43ae8199057e))))) (q (q (q (q (w 0x1fe43bf808d025e 0x1d84158806c811b 0x1a944ba82470502 0x18a443f86570c0a) (w 0x4c441587210c4e 0x23423284910eba 0x43401788550f4a 0x1dfc03b882d0202)) (q (w 0x1f843fc824900fe 0x1d84157806c811b 0x1a944ba816b0502 0x21fc32b88f70c0a) (w 0xbc40d886270c52 0x23a036c2490202 0x194432982b30a5a 0x9742ef408f851e))) (q (q (w 0x103c047c08f04b6 0x1d8425a81df0816 0x18143528a4d0502 0x189c314887f11ee) (w 0x102c19240938492 0xa0204ec39b0b2a 0x1abc1f680318062 0x404017840f096a)) (q (w 0x1dfc3f08077105a 0xdbc1ae8094813f 0xa0425b822f0032 0x1c0437f83ed0d56) (w 0x24bc1bb80708147 0x1aac25b836f1036 0x7740ef82810c9a 0x134403f8869011e)))) (q (q (q (w 0x24c56080a3013e 0x43403681370272 0x924046886b013a 0x1dc41681010ff2) (w 0x215401787e10efe 0x64021408f8f4a 0xacc1f681bf0502 0xa2414286350d5e)) (q (w 0x2b04051808f0ec2 0x1b409b81390126 0x234435809d021a 0x20b408087f90492) (w 0xbc3f0877f00ee 0x1c2036c7a510aa 0xdbc40d892f03ce 0x1aac3b084b710d2))) (q (q (w 0x2b040368a2d0c9a 0xbc42a87a50126 0x21ac268807f021a 0x4043fc8249011a) (w 0x1dc416877f0fc2 0x7dc048803280db 0x20b442a87a504f6 0x207a038c77f00ee)) (q (w 0x23e25c83110036 0x12c0808a0f0f8e 0x1aac34981b1110a 0x1c41248a2d0c9a) (w 0x21543d288850362 0x1f843fc8249005e 0x11e403b882d0efe 0x246046886b00da))))))) (q (q (q (q (q (q (w 0x1f84017807105e1 0x1c603b882d0efe 0x1c431486050061 0x1f8408087f90492) (w 0x11e403b882d0efe 0x1c6046886b00da 0x12e4176836d00f1 0x21fc47186a507e6)) (q (w 0x1e6040802f0c52 0xfca018c64d0061 0x1a4c35587c7011e 0x1e417881390062) (w 0x20b4080802f00e2 0x21543d2877f00ee 0x11e43f087f90492 0xc6046886b00da))) (q (q (w 0x9ec1f983110971 0xca038c4790446 0x180a047c7e103a6 0x7dc4ba82b3055e) (w 0xa040ef8071011e 0x195c30288e30d4a 0x2b04313862910fe 0x21ac03680910062)) (q (w 0x1e943fc8249011a 0x20b4080802f10aa 0xc63bf87e100ee 0x7dc333829f05c5) (w 0x4418782230306 0xcfc2ea86bf05d6 0x117c230881b072e 0x3a407180330ab6)))) (q (q (q (w 0xbc42a87a502da 0x1dfc3f08077105a 0x1fe40cc847508f2 0x1fc232847d0eba) (w 0x287c03c82f080db 0x4ac111840903ee 0xbac008803b061e 0xfe419f85d50d7e)) (q (w 0x118440d83970762 0xcc2ad853b08be 0x40401788550f4a 0x11f43ae8465105a) (w 0xaec15b8a41052e 0x1dc3bf87e100da 0x11f43ae87f90332 0xbca01dc07f0062))) (q (q (w 0x288418881830cce 0x156c2ac807513e2 0x1afc0088033125e 0xec09781430282) (w 0x11f423c84750eba 0x20b4080802f10aa 0x1fc3bf87e100ee 0x29f4150807c8023)) (q (w 0x21ac2328031125e 0x24ba008c0330022 0xca01dc03300ea 0x1a241d482df0c62) (w 0x31c0de80010ce6 0xfc41f9804b0036 0x18b44748ac105e2 0x1e9425a86af0d4a))))) (q (q (q (q (w 0x1dc4168101005e 0xc4225877f0fc2 0x601d801100fe 0x79c54b814b13c9) (w 0xcc4978a7d0023 0x2dc360859e8063 0xc5c1a983cf03ca 0x12e425a865f0b92)) (q (w 0x185c35286e5022a 0x1dfa01dc4210516 0x52413f822f1166 0xbc42a803b10fe) (w 0xc4434828b0066 0xee3f080010e7a 0x1f8401d80f50efd 0x222a000c0010e7a))) (q (q (w 0x18a417688870a7e 0x3dc09e89e911ce 0x12e26581b68077 0x13bc3b7814d0025) (w 0x4e3e887910fea 0x1b042b284df0405 0xe6423480b70436 0xc441f884b5069e)) (q (w 0x27c444388e30d4a 0x4f4314887f0d9e 0x1f643e8876d13d2 0x1b6145828d0fba) (w 0x1f7c44384df0b91 0x4f401d86290d9e 0x1f643e8876d13d2 0x221c26a403b80da)))) (q (q (q (w 0x27a409e8629010a 0xec036801300de 0x5407740138092 0x1a9408a827f096a) (w 0x23a409c861b07da 0x3e451083a70d2a 0x2ec0a884b4802b 0x18b430d86a50222)) (q (w 0x93400a869511d2 0x5614580f91442 0x1bc423f867f1089 0x2b1c27b403b8d2a) (w 0x11ac1cf859103ea 0xd3c352894111d2 0x1fc406e880080db 0xe7c2358b3280e3))) (q (q (w 0x75c021863880eb 0x1de44488368087 0x4f442c82a50925 0x10442078101073e) (w 0x1e602488f304c2 0x1d203fc1011291 0x10442b587850202 0x4044db408d91e6)) (q (w 0x1f4427787fe811f 0x24e1c4895c8123 0x224204ec4d510b1 0x12204fc97712e6) (w 0x176078810100ba 0x49c01c80d70215 0x2ddc46b40a3825a 0x29603182d71182)))))) (q (q (q (q (q (w 0xdea053c08106fd 0x18a419588e30b62 0x2b61cf88af1236 0x23a057c43506fd) (w 0x9c3a240b18822 0x2ee0da86ea816b 0x27e298809f0d99 0x27ea05ec4650b41)) (q (w 0x1e2060c40900c6 0xe7c0478055039a 0x1f9c124884f0092 0x1e6177806280ab) (w 0x2622035c06b1345 0x192063cb410682 0x9a417d40cb91e2 0x33626589c30762))) (q (q (w 0x192069c97b1355 0x35e19e897b068e 0x1d841588adb04a1 0xc4432b86a512ea) (w 0x28844f8862710fe 0x104409887211056 0xbdc01240d98202 0x1b8c2fb81ba804b)) (q (w 0x120c0f78af881b7 0x8c43ae40dd8902 0x374583880e81c7 0x20e42fe40dd80c6) (w 0x25c2067c13d019e 0x27f42ed80fd009a 0x1bdc0bc817b0552 0x2504316860b14b6)))) (q (q (q (w 0x13623586dd0db6 0x12dc25a831304bd 0x22dc18f899881cb 0x1c0c4cc40ef8a62) (w 0x119403240f38a62 0x2a741a740f78ec2 0x21fc48786a508a2 0xbaa07cc46b0c4e)) (q (w 0x42e35d888d1316 0x19f2086c32b07d1 0x27aa087c179025e 0x1a62088c46b16ce) (w 0x95c5318a430a6a 0x8c26588a303e6 0x7dc0d7402389f6 0x28342178ac4822b))) (q (q (w 0x4bc06387cc8233 0x47621788fc818f 0x10a08fc8f50989 0x29e2021c1df035a) (w 0xacc06741218342 0x10141d586f2819f 0xa02091c88d0806 0x92452681370086)) (q (w 0x2ee0dd80ba8087 0x1c12092c895021d 0x10240d484c5034e 0x1abc04083a48253) (w 0x32423284b50f62 0x18c204806101b6 0x1161db804501e2 0x19dc18783971525))))) (q (q (q (q (w 0x7dc3a689891306 0x5ec47580ff025e 0x1a9431688e902fa 0x146419e80f70d5e) (w 0x1e34024836709b6 0x32625688f30fce 0x32404083ef0a31 0xd4c05b80c28193)) (q (w 0x12d41cd8311003e 0x287c04e83f30972 0x2765418000803f 0x131c1548b030b01) (w 0x2de01989390456 0x1b5c302807f013a 0x2b0431386290cae 0x30e06482490092))) (q (q (w 0x30c04083ef0139 0x2bcc16783428187 0x226a064c01d118e 0xe5c064833d01a6) (w 0x27d431488e307e2 0x116c21f86130e9a 0x32600e87db0c4a 0x13ca06dcb2f10d1)) (q (w 0x26ac04440ff89a2 0x3fc17682f707e6 0x1814471807f039e 0x3240808ac10c52) (w 0x22606189350092 0x27d454180e30a79 0x24d4064810101c7 0x73c17680fe8257)))) (q (q (q (w 0x1814471807f07e6 0x324080812b0c52 0x3fe04480c30092 0x22407f81290065) (w 0x1fa044c0c3126a 0x195c36b8605016e 0x92456086270c52 0x2dc04083ee816f)) (q (w 0x12406180c90112 0x13c406d853e8113 0xdfc1998a531422 0x1f841f982ed06f6) (w 0x212449782a110d2 0x2de47188870002 0x21242048625088d 0x38c56040c38002))) (q (q (w 0x40406180b70c52 0x1f8400088691092 0x12404482db1506 0x2de54187f88113) (w 0xcf407b84110249 0x191455a81448187 0x30c3f98a3b01a6 0x40403080b7067a)) (q (w 0x1fe2064c0490fa2 0x1ffc0648a8305b6 0x13445a840898112 0x22418089c50112) (w 0x132c02289348193 0x224064826701ba 0xd4c08a82a8808b 0x1d8411581d30622)))))))) (q (q (q (q (q (q (q (w 0x1a9403f83f30972 0xe6c32b860511c6 0x287c313862910fe 0x104412481011582) (w 0x182434983848113 0x8a414083470c9a 0x224045822f0482 0x40412484110ea6)) (q (w 0x1e543ea882101b2 0x3262ad85f3102e 0x1a9403f81df003d 0x21fc443860511c6) (w 0x40456089db0c52 0x1aac253401f8492 0x4e402180950c9a 0x1cd41404043826e))) (q (q (w 0xca00cc0190036 0x6e02480450192 0xdd4080833b0971 0x6c3f687d113f6) (w 0x6e0248045095a 0x1ccc0cb81210f99 0x156c410881502e2 0x3264d88820812b)) (q (w 0x128c01b80950065 0x8f200dc0450036 0xbac04ac4fd0da6 0x36626580cd0dda) (w 0x36e0aa80331546 0x23dc1598a510bb9 0x276c3138adb0cae 0x41c3cb40dd82fa)))) (q (q (q (w 0x1140aa40e38016 0xce40fd870c81ff 0x1d4c2478b3515d6 0x123437e8823060e) (w 0x3c407a87330246 0x4563ea82491042 0x189c35c86d70961 0x376124817d01ba)) (q (w 0x2234091807301c5 0x8a41a38199168a 0x31c0bc40738482 0x8a432683470c12) (w 0x22c11782410502 0x208c183875301ba 0x1e5440b84db0dfa 0x4543ea82491042))) (q (q (w 0x2a0c06d801b01fe 0x31e02280331546 0x295441289791259 0x139c29886cd0e4e) (w 0xcc55180c701c7 0x31e02280ff01b6 0x6bc3cb80470105 0x1a84201834b0772)) (q (w 0x3c407d80fd0246 0x22a023c795102e 0x5c06e875300e6 0x205c26d86fd1046) (w 0x1f5412488210f2a 0xcc5418aa301c6 0x107420c804701fe 0x31c20489051042))))) (q (q (q (q (w 0x11406d801b0faa 0x11e02284a10fda 0x1f34039c6f91541 0x20540b88191032e) (w 0x6c02387d51042 0x128c250804501b6 0x299c4db401b808a 0x23cc3f187d90a9e)) (q (w 0x2c44374045895a 0x10c1784047907e 0x20400c879d114e 0x4041b3801f011e) (w 0x104402a40198492 0x15242a7801904c2 0x12b40248045008e 0x9c39f401986ce))) (q (q (w 0x18c21e886f032e 0x7e21184d10602 0x9e08281070175 0x18c00e854d003d) (w 0x6600d84db0032 0x6600c854d0ff5 0x1cfc4b080d10e29 0x229c14183f90742)) (q (w 0xbc404282fb0026 0x21bc00288570e12 0x153c21e883f06ae 0x12b4019892f0cc6) (w 0x95a00fc0490202 0x22a44e4404385c2 0x1af2022c4ad0a0e 0x20e439b801505da)))) (q (q (q (w 0x40448a813d0f3a 0x6c00f852a802b 0x198c03c401f8032 0x2ba00cc019003e) (w 0x19ec1cf80ad0102 0x12b43e888f30fb2 0xbb431f401f8092 0xa04326869306fe)) (q (w 0x210c0448081045e 0x404047879d1072 0x298444840478492 0x2ccc27386cd0e4e) (w 0x984208839f011a 0xcc5418001008e 0x6400f8101095a 0x44a023c0490036))) (q (q (w 0xa841bf879305ee 0x139c50f84650102 0x1c41cf888f057e 0x11c3f880c10122) (w 0x6c024801f0202 0x2c5200fc019095a 0x1bec04d837b0a36 0x1ec40a783030012)) (q (w 0x225c32f40098602 0x2114023c5910516 0x2d202ac8430e6e 0x2854143846b0516) (w 0xcac02a813d13d6 0x11400588d7004e 0x1024180800901e2 0x74124809d014a)))))) (q (q (q (q (q (w 0x7c00c801b00c6 0x45c005802680ab 0x3c42c8846b008a 0x405280091002) (w 0x7420480191506 0x1fc43ff801f00c6 0x9aa00fc01b00aa 0x23342b7839703b6)) (q (w 0xb2c06f87e908d6 0x6454180010996 0x1f6425688f3003e 0x5b202ac01b0cf6) (w 0x1e616388b504d2 0x20e1fc80d505f5 0x6640748079024d 0x1e626589c114ee))) (q (q (w 0x288445382ed1179 0x11403c801505e2 0x20c16581010036 0x941d782eb14ee) (w 0x4265801903f2 0x1eba00ac01f1506 0x54208877b00f2 0xbac53b82430106)) (q (w 0x132c16583af004a 0x12b4541800103f2 0x12402a801f0032 0x1e40418a76802b) (w 0x9439882eb008b 0x132c0218013075e 0x24406087f10ffe 0x1f4408080b7095a)))) (q (q (q (w 0x6400d8049002a 0xbfc0004013803e 0x7c00980159506 0xacc1f6800c8027) (w 0x78c02682850d5e 0x1bf44118575096a 0x20843ca88171326 0x7a2006c2491026)) (q (w 0x27c11380e7093e 0x139c298872714aa 0x136c07880fb001a 0x1ccc0cc8aa31506) (w 0x1f5400d8147032e 0x156c2f987ed1042 0x209a00cc0130066 0x156c0a387ed113a))) (q (q (w 0x209436d8964803f 0x1c9c0db804f098e 0x6400687530a62 0x205c5518a8309b6) (w 0x51c40988210f2a 0x7c07e80fb0be6 0x1f5400d87ed0492 0x3600980330ab6)) (q (w 0x1e5c02c803d1321 0x3a417c896907ae 0x66402d82eb11fe 0x8b415440198806) (w 0x13c436865d007b 0xe5c00c875308da 0x102456886a10806 0x3c407d80fd001a))))) (q (q (q (q (w 0x65c0248733003e 0x204c0a382490162 0x1fb43ca87d51042 0x156c2f98aa3102e) (w 0x36009801b0066 0x264c121803f0925 0x132c02e804b003e 0x2a8c3ea8813028e)) (q (w 0x34019855b0be6 0x2aaa006c01b0026 0x66c39f8049017a 0x20fc3fd886f032e) (w 0x212c49787e3087a 0xcc2a7800d0036 0x69c469872e8027 0x12f4262804908ca))) (q (q (w 0x1f6c3ec867b00c6 0xcb200cc01d0fce 0x2a1c2528209017e 0x20f4124813d0326) (w 0xcc49a87f910d2 0x29fc261403f9506 0x3743ab80810342 0x211441b85910e16)) (q (w 0x9243ce88391086 0x1d2c2ec88508097 0x195c36b84bd12ea 0x2ccc204862708ca) (w 0x4f41cf808f12ba 0x27fa025c1010096 0x163c120857d132e 0x131c41285ed09c6)))) (q (q (q (w 0x12c29887270d9a 0x2a0c01984db0202 0x4c00c8249007e 0x592025c01b001a) (w 0x18bc39c87590016 0x1dc4278851032e 0x294004819b106e 0x6401f804b0092)) (q (w 0x12e00d800d0026 0x1cc410480bf03b1 0x1fc41cf880107ce 0x25e446e896a809b) (w 0x13427385310f26 0x1fcc0cd82a10092 0x6401f804b0ffe 0xcc006801b0026))) (q (q (w 0x153c1b5884a8027 0xac3f040198066 0x6840f8403f8fb6 0xa2426b404b8412) (w 0x5ac1228a9106a2 0x1c2c15a84bb13d6 0x4f43d2886b13de 0x1d7431388f70cae)) (q (w 0xa8424b807c809b 0x404026895c809f 0x21a43fc80490096 0xcac4d4404b907a) (w 0x235c05389ef11ea 0x12c18082630422 0x24d43fc883d009e 0xfc00c80330a9e))))))) (q (q (q (q (q (q (w 0x6c0068a830026 0x1814121861e8097 0x189c3148a770cae 0xebc4f4802505d6) (w 0x7e441b80770fe6 0x12c265802b00ba 0x2a0c0098019007e 0x4e006801b0066)) (q (w 0xa2c52683ed0075 0x1d5c1048737082e 0x40412488450e16 0x10b454440258e82) (w 0x3404b403b823e 0x4c01b403f8026 0x40400f8032806f 0xdc12480130036))) (q (q (w 0xcc01d801e8097 0xdc124804b0092 0x128c009801b007e 0xac59a40378026) (w 0x340098037012e 0x2b7c0dd400d8036 0x24bc2a7893902b6 0x4e0aa80610066)) (q (w 0x189c5998a9f10e1 0x4044ae839f00ea 0xc045c880ec8037 0x20fc3fd801b0092) (w 0x153c42587e3087a 0x4c0068033125e 0x23c0818b328037 0x66c0248101073e)))) (q (q (q (w 0x153c3f1883f0ff6 0x6c0098033125e 0x276444d401382aa 0x25ec3e18a0d0c8a) (w 0x79a00dc33d144e 0x1d43f4403789a2 0xa8a01dc7db0fb2 0x21142cb82a9019e)) (q (w 0x6b411581d303a2 0x92403f87bd0afa 0x195c36b86050076 0x8344ff86270c52) (w 0x5dc02487c30f12 0x834038403b9672 0xec3c487f3148a 0x131c08480490f86))) (q (q (w 0x75400d80330f46 0xa6427d8177006e 0x19a01bc00d0026 0x2b6455d844102ae) (w 0xfe28d86968077 0x25d42be85d90969 0x21fc32b86d70d4a 0x19f4087812f0c4e)) (q (w 0x131c40a844f007e 0x40412481771046 0x6840a9404b8faa 0x1c2c3a9803b0096) (w 0x13ec3d180490202 0x5dc4118aa30532 0x1f54124800d0026 0xdc019855b0fda))))) (q (q (q (q (w 0x279437a8aea8077 0x1d4c1d58b4105d6 0x205401f801708ba 0x9244118795102e) (w 0x47408c87ed0faa 0x1cc374401782ee 0x2a8c01d801702e2 0x5dc01987a30ab6)) (q (w 0x34009829909f6 0x10cc56c4017806e 0x40407a80490e66 0x1fb43ea8249003e) (w 0xdc00b80330ab6 0x4e006801309f6 0x5e3318939125d 0x543f1843d00d1))) (q (q (w 0xcc1b580190a9e 0x5540068013002e 0x4c01a8030802b 0xcda00fc00d002a) (w 0xcc5518023044a 0x340098015003e 0x28ec32284c4801b 0xc12009c0070302)) (q (w 0x212c35880030132 0x184009854f02b6 0x564978033001a 0x404356822f07e9) (w 0x8bc1f6807e803f 0x131c3de8aa70dba 0xe7c00f82ed1592 0x1fec09d843d107e)))) (q (q (q (w 0x46c00380490a9e 0x5600a8033001a 0x61439882090e9d 0x1daa018c7110312) (w 0x542f9403583fa 0xbc49a40158066 0x13a44e2402f9506 0x8ac47740379672)) (q (w 0x1644386812f010e 0xb41a389890e32 0xdc41980030e46 0x24e44bd80cb0036) (w 0x1c0248101067a 0xbc019811b0492 0xc9a016c015001a 0x5b43cb83d50576))) (q (q (w 0x1c0c081eb08be 0x5fa01dc0e91682 0x19243048657007a 0xe44169403d8c9a) (w 0x1fc141822b045e 0x4bc01fc03d149a 0xd1c03382eb0076 0x61c12087530452)) (q (w 0x8440a87330006 0x1240808181005a 0x156c08d8249000e 0x3400a802f0066) (w 0x260423d8508805b 0x60409e80770f3e 0x4040c0803e8077 0x46c12480070092)))))) (q (q (q (q (q (w 0xfc01d876a807f 0x8fc120856f0a6a 0x3400a802f0066 0x73c48e403b805a) (w 0x7c03f8aa705da 0x1c641cf803d010e 0x404001883700ee 0x46c12480070092)) (q (w 0xec0168033001a 0x102402f89fa803f 0x2c142c8832e805b 0x13d43f887ff1002) (w 0x35c4f284e3032a 0x156c3f6823f1672 0xcc120802d005e 0x6cc32a818d0e22))) (q (q (w 0x1240c0801f0fe6 0x7e00a800d000e 0x26d400982cf14dd 0x32407540138302) (w 0x5c441086fd00a2 0x60400989b502a6 0x4e08d80070092 0x1d5a016c13d0691)) (q (w 0x211438b8a710412 0x119453f8081005a 0x28426184090482 0x4040c084c50e82) (w 0x46c12480070092 0x8ac11780e0805b 0x40401e807f0077 0xb40a380330492)))) (q (q (q (w 0x46c08084a10026 0x5400680070092 0x9040504013803e 0x4c016c1810062) (w 0x4e0068015003e 0xde42754015802e 0x132c02240178132 0x1b7c00b8986803f)) (q (w 0x5e0358ab905d6 0xbec45a82650145 0x1412b8ae504a6 0xc39f843d00d6) (w 0x24bc00c854f0316 0x1c0c080330cc6 0x55400a8013001a 0x562658094800b))) (q (q (w 0x132c06686ed05d5 0x1dac00f85088033 0x7e400c813d00ee 0x5426583af05d6) (w 0x14009800d005e 0xf401d82808063 0xbac53b82430062 0x12408d8101075e)) (q (w 0x542658033000e 0x4c002800d005e 0x14d419381b88063 0x298c53b80e900f2) (w 0x1ccc3a98b4505d6 0x8402181870006 0x640188023012e 0xbc2ad84cb002a))))) (q (q (q (q (w 0x3400381810066 0x3200ac0050026 0x153c3fd4019805e 0x5a010c033002a) (w 0x18f426581f9003e 0x4c01980190042 0x6cc32a818d0e22 0x5600a800d0fe6)) (q (w 0x90424a8a830f05 0x1d0405084c3059e 0x340198aa30302 0xaa006c015000a) (w 0x4c002800d01b2 0x44244005802a 0x36002887c8003 0x224a000ca830001))) (q (q (w 0xcc20685591272 0x1a9c3154013899e 0x1cec53a82eb0536 0x4742068559075e) (w 0x40402480f501e2 0x1401984cf0596 0x15a00ac00d0002 0x2184235888d15ce)) (q (w 0xebc41d873b10c6 0x5420685591272 0x3c408080f50092 0x133c16582490066) (w 0x140008013001a 0xa0432b861c802b 0x540bc803d0c4e 0xcc00082490026)))) (q (q (q (w 0x42c1074013800a 0x3d4024840d0156 0xcc00280f10202 0x15640f68892802b) (w 0x5e0978005081a 0x224c4c183970615 0x5c024840d0ab2 0x4c0028033025e)) (q (w 0x8dc54540178002 0x141453a88df12de 0x2c3514019840e 0xa44408381020a) (w 0x3e41a78111042a 0x5e443f86a50c4e 0x2ac00c82d91076 0x5400b840d0ab2))) (q (q (w 0x3400080130066 0x3bc202401f800a 0x841fc80f28043 0x6400f88631276) (w 0xcc20680ab0ab2 0x4c0068001000a 0x25bc10e80c48033 0xcf4322886111be)) (q (w 0xabc0f0401f8186 0x102c207834d01ca 0x27f423580b9042a 0x16fc0bb835b069e) (w 0x189c47b890f0abe 0x860bc887f0d4a 0x11ac3ad859d10c5 0x2184049846508da))))))))) (q (q (q (q (q (w 0x12400f883b0042 0x156405588530032 0x4c00a8017081a 0x4288800d000a) (w 0x140198a5d0066 0x562ab88468027 0xbc009c0050026 0x271418f8a1a802f)) (q (w 0x10342ac8b391126 0x5c01980070006 0x66002800d0026 0x2cc18f80390619) (w 0x1c6c1208b3906fe 0x7e0038181071e 0xdec48781a51075 0x5fc3df8627138a))) (q (q (w 0x138c040809910c6 0x15641208b39003e 0xcc00c8003081a 0x34002818d002e) (w 0x46c00380490202 0x4e00280150026 0x4c00ac0050bd5 0x4c131876a8027)) (q (w 0x19140d4809a802f 0x2b7c1f780650906 0x1459e401980c2 0x660098019003f) (w 0x28440028a890b31 0x9402440218026 0xd400b88430342 0x4c09e876b0cf6)))) (q (q (q (w 0x3e124800e802f 0x4cc3a68aaf0fd1 0x26b2011c2630152 0x7402484bd08ca) (w 0x181400787d90046 0x18a432b890f11ee 0x4c01081790c4e 0x6400a8017000a)) (q (w 0x1426783af001a 0x8cc2a8400f801a 0x267409984a9075a 0x5e50882630152) (w 0x20ec5ac84651371 0x6842ab84c50986 0x16bc4d7401d9512 0x8625e893b16b2))) (q (q (w 0x4cc492810d13d5 0x20ec3ad802108ca 0x5c00e80330ab2 0x2ac50880151512) (w 0x640098005001e 0x7c0028599001a 0x13141f08644801f 0xcac1fe8716802b)) (q (w 0x2844120846514fe 0x28401684c316b2 0x5400680ab098a 0x4040c08013000a) (w 0x3c08d80070092 0x1410c400d803e 0x131c49c4005801a 0x3e00289a6801b))))) (q (q (q (q (w 0x32c2988b1f1389 0x24e2009c001001e 0x342be4015899e 0x254407b86a51282) (w 0x289c00d80490f0a 0x3c3b78249002a 0x4002806f000a 0x3600980050ef2)) (q (w 0x7d2009c1770d99 0x2094024813f0822 0x133c26d8727014a 0x1de43b383670026) (w 0x1e1429885110eee 0x3c037800502ee 0x9c3944013800a 0x24078800b008e))) (q (q (w 0x263bb862f0e8e 0x24024841100d9 0x1ddc3b7876706ce 0x24c2004c511000a) (w 0x1243e181f50f12 0x243c2810909f6 0x1d9c1b38a0909b6 0x269c3c385110eee)) (q (w 0x4c2fd806f000a 0x40028779001a 0xc22000c0050eda 0x2822000c001000a) (w 0x1c0244009800a 0x2e01b8938800f 0x1ec02089731131 0x14e42a687810a62)))) (q (q (q (w 0x140048a2b0002 0x21344a985c2801b 0x1dcc59c800b09ea 0x153c2ad80030f02) (w 0x1044006878712a2 0xcc00080070f0a 0x28ac3b782490ef2 0x2ce2003c0050012)) (q (w 0x153c001878109f6 0xcc0048001000e 0x401780050ef2 0x192000c0050eda) (w 0xe000833d01a6 0xae449d894f12f9 0x243938899054e 0x3c000800509ce))) (q (q (w 0x14c50c8728800f 0x1ddc02484c30eea 0x400280030336 0xc22005c0050612) (w 0x1d1c31787770006 0x2544004800b0342 0x1dbc00080070f0e 0x1dfa001c0050f0a)) (q (w 0x22003c0051506 0x1400380031456 0x240ea80108007 0x1db4000800f0006) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h95 h96 h97 h104 h114
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4064 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R Z2218 u111 111),Z3327⟩,⟨Z300,(R (R Z1367 u31 31) u59 59),Z2356,Z3670⟩,⟨Z531,Z1789,Z2681,Z3879⟩,⟨Z777,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2242,Z3452⟩,⟨Z382,Z1455,Z2376,Z3745⟩,⟨Z611,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u96 Z819 96),Z2080,Z2992,Z4000⟩⟩,⟨⟨⟨Z187,Z4130,Z187,Z187⟩,(R u96 Z1228 96),Z2269,Z3543⟩,⟨(R u1 Z420 1),Z1545,(R (R Z2484 u111 111) u128 128),Z3799⟩,⟨Z651,Z1894,Z2795,Z3937⟩,⟨(R u82 Z901 82),(R Z2112 u97 97),Z3087,(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨(R Z484 u2 2),(R u34 Z1723 34),(R u55 Z2601 55),Z3848⟩,⟨Z714,(R u98 Z1949 98),(R u55 Z2860 55),Z3958⟩,⟨(R u18 Z983 18),(R u98 Z2158 98),(R (R Z3201 u61 61) u64 64),(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),Z2223,Z3337⟩,⟨Z309,Z1403,Z2361,Z3703⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1794 u97 97),Z2692,(R Z3897 u79 79)⟩,⟨Z782,Z2020,(R (R Z2961 u123 123) u125 125),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u55 Z1139 55),Z2254,Z3463⟩,⟨Z393,(R (R Z1473 u31 31) u61 61),Z2380,Z3760⟩,⟨Z615,(R Z1850 u104 104),Z2753,(R Z3919 u79 79)⟩,⟨(R u96 Z823 96),Z2089,Z2998,Z4009⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4136,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1248,Z2275,Z3574⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1634 95) 96),Z2511,Z3816⟩,⟨(R (R Z668 u79 79) u93 93),(R Z1903 u97 97),(R u63 (R u55 Z2808 55) 63),Z3942⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64),(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1325 82),Z2331,Z3635⟩,⟨Z498,(R u98 Z1739 98),Z2623,Z3860⟩,⟨Z718,(R u55 Z1961 55),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3962 u79 79)⟩,⟨(R u82 Z998 82),Z2166,Z3223,(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4103,Z88,Z88⟩,(R u82 Z1103 82),Z2229,Z3412⟩,⟨Z317,(R u96 Z1432 96),Z2365,Z3719⟩,⟨Z588,(R u34 Z1800 34),Z2700,(R Z3902 u93 93)⟩,⟨Z790,Z2029,Z2966,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1150 u31 31),Z2258,Z3489⟩,⟨(R Z403 u104 104),Z1508,Z2453,Z3765⟩,⟨Z621,Z1875,Z2781,(R Z3924 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2096,Z3007,Z4014⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1271,(R (R Z2299 u47 47) u61 61),Z3582⟩,⟨(R u65 Z441 65),(R u96 (R u95 Z1640 95) 96),(R (R Z2539 u97 97) u114 114),Z3823⟩,⟨Z678,(R u34 Z1911 34),(R u63 (R u55 Z2817 55) 63),Z3947⟩,⟨Z922,(R u34 Z2135 34),(R (R Z3119 u123 123) u128 128),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨Z281,Z4164,Z281,Z281⟩,(R u82 Z1332 82),Z2337,Z3642⟩,⟨Z512,Z1763,(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z722,(R u55 Z1970 55),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R u82 Z1008 82),(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z2235,Z3437⟩,⟨Z333,(R u96 Z1438 96),Z2370,Z3735⟩,⟨Z594,(R u34 Z1815 34),(R u55 Z2713 55),Z3909⟩,⟨(R u96 Z815 96),Z2065,Z2977,Z3995⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,Z1224,Z2265,Z3505⟩,⟨(R u1 Z408 1),(R u96 Z1539 96),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z632,Z1886,Z2788,Z3931⟩,⟨(R u82 (R u65 Z864 65) 82),Z2103,(R Z3015 u114 114),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4149,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1297 18),Z2309,Z3593⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z702,(R u98 Z1936 98),(R u63 (R u55 Z2824 55) 63),Z3952⟩,⟨Z953,(R u98 Z2151 98),Z3196,(R Z4040 u91 91)⟩⟩,⟨⟨Z293,Z1349,Z2343,Z3656⟩,⟨Z522,Z1779,Z2670,Z3874⟩,⟨(R (R Z747 u31 31) u47 47),Z1997,Z2922,(R Z3972 u79 79)⟩,⟨(R u82 Z1012 82),Z2200,Z3319,(R Z4060 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨Z302,Z1394,Z2357,Z3686⟩,⟨Z532,Z1790,Z2682,Z3881⟩,⟨Z778,Z2013,Z2946,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4113,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,Z2250,Z3456⟩,⟨Z385,(R (R Z1469 u31 31) u61 61),Z2377,Z3756⟩,⟨Z612,(R u98 Z1839 98),(R Z2749 u119 119),Z3916⟩,⟨(R u96 Z820 96),Z2083,Z2994,Z4006⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,Z2270,Z3553⟩,⟨(R u1 Z421 1),Z1546,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3800⟩,⟨Z653,Z1898,(R Z2802 u114 114),Z3938⟩,⟨(R u82 Z902 82),(R Z2114 u97 97),(R (R Z3092 u59 59) u64 64),(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),Z2604,Z3854⟩,⟨Z715,(R u98 Z1950 98),(R u55 Z2862 55),Z3959⟩,⟨(R u18 Z985 18),(R u98 Z2160 98),Z3220,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2224,Z3339⟩,⟨Z310,Z1404,Z2362,Z3704⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1795 u97 97),(R Z2696 u114 114),Z3899⟩,⟨Z784,Z2025,(R Z2963 u125 125),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u55 Z1142 55),Z2255,Z3465⟩,⟨Z400,Z1500,Z2381,Z3762⟩,⟨Z616,Z1852,Z2767,Z3921⟩,⟨Z830,Z2091,Z3001,Z4010⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,Z2276,Z3575⟩,⟨(R u65 Z434 65),(R u96 (R u95 Z1635 95) 96),Z2525,Z3817⟩,⟨(R (R Z670 u79 79) u93 93),Z1905,(R u63 (R u55 Z2811 55) 63),(R Z3943 u87 87)⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3111,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,(R u82 Z1328 82),Z2332,Z3637⟩,⟨Z504,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z719,(R u55 Z1964 55),(R (R Z2907 u119 119) u128 128),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u82 Z999 82),Z2170,(R (R Z3224 u125 125) u128 128),(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1107 82),Z2230,Z3415⟩,⟨Z320,(R u96 Z1433 96),Z2367,Z3722⟩,⟨Z589,(R u34 Z1810 34),(R u55 Z2703 55),Z3906⟩,⟨Z792,Z2031,Z2968,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2259,Z3491⟩,⟨(R Z404 u104 104),Z1509,(R (R Z2456 u47 47) u64 64),Z3767⟩,⟨Z622,Z1880,Z2782,Z3928⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,Z3010,Z4016⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1282 u91 91) u93 93),(R (R Z2300 u47 47) u61 61),Z3585⟩,⟨(R u65 Z443 65),(R (R u96 Z1658 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z694,(R u34 Z1916 34),(R u63 (R u55 Z2820 55) 63),Z3949⟩,⟨Z934,(R u34 Z2137 34),(R (R Z3120 u123 123) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z282,Z4165,Z282,Z282⟩,(R u82 Z1334 82),Z2339,Z3644⟩,⟨Z513,Z1769,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z723,(R u55 Z1974 55),(R (R Z2911 u104 104) u128 128),(R Z3969 u79 79)⟩,⟨(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),(R Z3229 u128 128),(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2236,Z3439⟩,⟨(R (R Z347 u79 79) u87 87),(R u96 Z1439 96),Z2371,Z3737⟩,⟨Z599,Z1824,Z2732,Z3912⟩,⟨Z816,Z2067,Z2989,Z3996⟩⟩,⟨⟨⟨Z176,Z4127,Z176,Z176⟩,(R u96 Z1225 96),Z2266,Z3525⟩,⟨(R u1 Z411 1),(R u96 Z1540 96),Z2474,Z3793⟩,⟨Z633,Z1888,Z2789,Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),Z2106,(R Z3016 u114 114),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1299 18),Z2320,Z3594⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),Z2594,Z3840⟩,⟨Z703,(R u98 Z1937 98),(R u63 (R u55 Z2826 55) 63),Z3955⟩,⟨(R (R Z964 u87 87) u91 91),(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64),(R Z4041 u91 91)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1363 u31 31) u59 59),Z2344,Z3661⟩,⟨Z524,Z1780,Z2678,Z3875⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨Z1023,Z2205,Z3321,(R Z4061 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨Z305,Z1398,Z2358,Z3691⟩,⟨Z542,Z1791,Z2690,Z3895⟩,⟨Z779,Z2016,(R (R Z2959 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1133 55),Z2252,Z3460⟩,⟨Z387,(R (R Z1470 u31 31) u61 61),Z2378,Z3758⟩,⟨Z613,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3917⟩,⟨Z821,Z2086,Z2995,Z4007⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,Z2271,Z3560⟩,⟨(R u1 Z423 1),(R Z1551 u93 93),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3810⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1900 u97 97),(R Z2804 u114 114),Z3939⟩,⟨(R u82 Z903 82),(R Z2115 u97 97),(R (R Z3093 u59 59) u64 64),(R Z4028 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),Z2329,Z3632⟩,⟨Z489,(R u98 Z1735 98),(R u55 Z2606 55),Z3858⟩,⟨Z716,(R Z1955 u104 104),(R u55 Z2865 55),Z3960⟩,⟨(R u18 Z986 18),(R u98 Z2161 98),Z3221,(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),Z2226,Z3341⟩,⟨Z314,Z1414,Z2363,Z3716⟩,⟨Z565,(R Z1796 u97 97),(R Z2697 u114 114),(R Z3900 u87 87)⟩,⟨Z786,Z2026,(R (R Z2964 u123 123) u125 125),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u55 Z1145 55),Z2256,Z3467⟩,⟨(R Z401 u104 104),Z1506,Z2435,Z3763⟩,⟨Z617,Z1854,Z2773,(R Z3922 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z3003,Z4012⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1256,Z2283,Z3578⟩,⟨(R u65 Z437 65),(R u96 (R u95 Z1637 95) 96),(R (R Z2537 u97 97) u114 114),Z3818⟩,⟨Z671,(R u34 Z1906 34),(R u63 (R u55 Z2814 55) 63),(R Z3944 u91 91)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2132 34),Z3112,(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z275,Z4162,Z275,Z275⟩,(R u82 Z1329 82),Z2333,Z3639⟩,⟨(R Z509 u66 66),Z1746,(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨Z720,Z1965,(R (R Z2908 u104 104) u119 119),(R (R Z3964 u79 79) u91 91)⟩,⟨(R u82 Z1000 82),Z2185,(R (R Z3225 u125 125) u128 128),(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4105,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1108 82),Z2231,Z3417⟩,⟨Z323,Z1436,Z2368,Z3724⟩,⟨Z590,(R u34 Z1811 34),(R u55 Z2704 55),Z3907⟩,⟨Z795,Z2034,Z2971,Z3993⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,(R u96 Z1222 96),Z2261,Z3495⟩,⟨(R Z405 u104 104),Z1510,(R (R Z2458 u47 47) u64 64),Z3769⟩,⟨Z628,Z1881,Z2783,Z3929⟩,⟨(R u82 (R u65 Z859 65) 82),Z2100,(R Z3012 u114 114),(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1287 u91 91) u93 93),(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z695,(R u34 Z1917 34),(R u63 (R u55 Z2821 55) 63),Z3950⟩,⟨Z935,(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z287,Z4166,Z287,Z287⟩,Z1337,Z2341,Z3649⟩,⟨Z518,Z1777,Z2647,Z3868⟩,⟨Z725,(R u55 Z1977 55),Z2912,(R Z3970 u79 79)⟩,⟨(R u82 Z1010 82),(R (R Z2196 u47 47) u59 59),Z3317,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2240,Z3445⟩,⟨(R (R Z352 u79 79) u87 87),Z1440,Z2374,Z3739⟩,⟨Z605,(R u98 Z1827 98),Z2736,Z3913⟩,⟨(R u96 Z817 96),Z2070,Z2990,Z3997⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,(R u96 Z1226 96),Z2267,Z3539⟩,⟨(R u1 Z414 1),(R u96 Z1541 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3794⟩,⟨Z634,Z1892,Z2793,Z3935⟩,⟨(R u18 Z894 18),Z2109,(R Z3017 u114 114),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R u65 Z452 65),(R u34 Z1719 34),(R u55 Z2595 55),Z3841⟩,⟨Z705,(R u98 Z1938 98),(R u55 Z2829 55),Z3956⟩,⟨Z970,(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64),(R Z4042 u91 91)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1364 u31 31) u59 59),Z2345,Z3663⟩,⟨Z529,Z1781,Z2679,Z3876⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨Z1025,Z2211,Z3323,(R Z4062 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1070 u87 87) u93 93),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z308,Z1402,Z2359,Z3697⟩,⟨Z547,Z1792,Z2691,Z3896⟩,⟨Z781,Z2019,(R (R Z2960 u123 123) u125 125),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u55 Z1136 55),Z2253,Z3462⟩,⟨Z391,(R (R Z1471 u31 31) u61 61),Z2379,Z3759⟩,⟨Z614,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨(R u96 Z822 96),Z2088,Z2997,Z4008⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,Z1242,Z2273,Z3572⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1633 95) 96),Z2488,Z3813⟩,⟨(R (R Z667 u79 79) u93 93),(R Z1901 u97 97),(R Z2805 u114 114),(R Z3940 u79 79)⟩,⟨(R u82 Z906 82),Z2117,(R (R Z3094 u59 59) u64 64),(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),Z2330,Z3633⟩,⟨Z497,(R u98 Z1736 98),(R u55 Z2607 55),Z3859⟩,⟨Z717,Z1958,Z2898,(R Z3961 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z2163 98),Z3222,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4099,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1094 18),Z2228,Z3385⟩,⟨Z315,(R Z1420 u32 32),Z2364,Z3718⟩,⟨Z571,Z1799,(R Z2699 u114 114),(R Z3901 u91 91)⟩,⟨Z788,Z2028,Z2965,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1148 55),Z2257,Z3488⟩,⟨(R Z402 u104 104),Z1507,Z2448,Z3764⟩,⟨Z618,Z1867,Z2776,(R Z3923 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2094,Z3004,Z4013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1260,(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨(R u65 Z440 65),(R u96 (R u95 Z1638 95) 96),(R (R Z2538 u97 97) u114 114),Z3820⟩,⟨Z674,(R u34 Z1910 34),(R u63 (R u55 Z2815 55) 63),(R Z3945 u93 93)⟩,⟨Z917,(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z277,Z4163,Z277,Z277⟩,(R u82 Z1331 82),Z2335,Z3641⟩,⟨(R Z510 u66 66),Z1751,(R Z2643 u119 119),Z3863⟩,⟨Z721,(R u55 Z1968 55),(R (R (R Z2909 u104 104) u119 119) u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 Z1007 82),(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128),(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4106,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2233,Z3432⟩,⟨Z330,(R u96 Z1437 96),Z2369,Z3733⟩,⟨Z593,(R u34 Z1812 34),(R u55 Z2712 55),Z3908⟩,⟨Z814,Z2064,Z2972,Z3994⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,(R u96 Z1223 96),Z2262,Z3496⟩,⟨Z406,(R u96 Z1538 96),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z630,Z1882,Z2787,Z3930⟩,⟨(R u82 (R u65 Z862 65) 82),Z2102,(R Z3013 u114 114),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4145,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1293 18),Z2307,Z3591⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z699,(R u34 Z1918 34),(R u63 (R u55 Z2823 55) 63),Z3951⟩,⟨Z940,(R u98 Z2148 98),Z3177,(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,Z1343,Z2342,Z3651⟩,⟨Z519,Z1778,Z2664,Z3873⟩,⟨Z726,(R Z1980 u47 47),Z2921,(R Z3971 u79 79)⟩,⟨(R u82 Z1011 82),Z2198,Z3318,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4111,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2241,Z3451⟩,⟨Z380,Z1452,Z2375,Z3741⟩,⟨Z607,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨Z818,Z2076,Z2991,Z3998⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1227,Z2268,Z3540⟩,⟨(R u1 Z417 1),(R u96 Z1542 96),(R (R Z2483 u104 104) u111 111),Z3795⟩,⟨Z643,Z1893,Z2794,Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2111 u97 97),Z3071,(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨Z459,(R u34 Z1720 34),(R u55 Z2600 55),Z3847⟩,⟨Z711,(R u98 Z1948 98),Z2859,Z3957⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64),(R Z4044 u91 91)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u31 31) u59 59),Z2354,Z3665⟩,⟨Z530,Z1782,Z2680,Z3878⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z1037,(R (R Z2217 u111 111) u123 123),Z3325,(R Z4063 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
