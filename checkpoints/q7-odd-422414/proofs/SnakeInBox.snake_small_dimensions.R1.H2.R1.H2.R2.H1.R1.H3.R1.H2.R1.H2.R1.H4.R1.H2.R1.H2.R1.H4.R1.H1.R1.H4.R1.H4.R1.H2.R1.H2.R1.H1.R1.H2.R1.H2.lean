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
private def s2259793 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 136904298930377) (lf 3547567)) (node (lf 43431850270727) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 31338296188951) (lf 50033081294923) (lf 925799) (lf 15435874334)) (node (lf 15100813469) (lf 102157552558725185994768402) (lf 2072701) (lf 16912449594))) (node (node (lf 11208302727) (lf 16174686353) (lf 120410684874907) (lf 3359063)) (node (lf 79724190736521) (lf 1548465) (lf 128108608643271) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 1053962173263995018) (lf 132506990739632) (lf 14630469667)) (node (lf 1417379) (lf 1744981) (lf 3195139) (lf 138552290541646))) (node (node (lf 900812294115631238) (lf 12148170901) (lf 123709890977997) (lf 3539297)) (node (lf 12013707411) (lf 1745101) (lf 136905372803241) (lf 126454038577176)) (node (lf 86322065875085) (lf 5302181903) (lf 68727597867123) (lf 14630469678)) (node (lf 7046897705) (lf 1540279456911376406) (lf 3522841) (lf 136354072559706))) (node (node (lf 13624369291) (lf 66524279136309) (lf 8265136760400524181660) (lf 3391859)) (node (lf 1237015) (lf 1035941177416278150) (lf 68727060930667) (lf 128653330300956)) (node (lf 1318945) (lf 15101173905) (lf 1135043461982863540) (lf 15704342582)) (node (lf 129204227498123) (lf 66526426882073) (lf 3162419) (lf 133056611369066)))) (node (node (node (lf 1204363) (lf 3288719375) (lf 8265118743802991411352) (lf 3293509)) (node (lf 25840603750411) (lf 68723570860085) (lf 133056612294818) (lf 3383707)) (node (lf 119307280507029) (lf 120410416455883) (lf 876623) (lf 16643981342)) (node (lf 15100813457) (lf 118211795902611) (lf 1711436585662906428) (lf 15435874371))) (node (node (lf 13355835527) (lf 63225878470707) (lf 120960977551514) (lf 3539287)) (node (lf 11879456905) (lf 1450145) (lf 127558852591782) (lf 136349106503696)) (node (lf 50031738724379) (lf 1679563) (lf 1666395641519816754) (lf 15704342563)) (node (lf 1482925) (lf 16443416787) (lf 3326211) (lf 126458199326806))) (node (node (lf 2885804043) (lf 16443187381) (lf 121510733455517) (lf 3342691)) (node (lf 14161207443) (lf 56630687899719) (lf 1117024664621220008) (lf 136349643374616)) (node (lf 121508719730829) (lf 13893165199) (lf 112434676557187076642734132) (lf 15704342574)) (node (lf 15637749927) (lf 119311441649815) (lf 3490079) (lf 131956428636256))) (node (node (lf 86321394720907) (lf 11511308765289616048152) (lf 9298167940976408625308) (lf 3277173)) (node (lf 30238650327059) (lf 7047028745) (lf 139104396091627) (lf 138548935098396)) (node (lf 18144022437905) (lf 16174882961) (lf 2039929) (lf 16912449590)) (node (lf 7315234859) (lf 123709622509781) (lf 3424567) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 11142049619144025096206) (lf 51133398278171) (lf 3342663)) (node (lf 113809185431691) (lf 12685058205) (lf 958565) (lf 10939924496)) (node (lf 101715094446217) (lf 120410282221707) (lf 647215) (lf 442403)) (node (lf 417827) (lf 133605361377491) (lf 139104127525053) (lf 119860592590926))) (node (node (lf 13745036271623) (lf 98968060313746) (lf 53332555817037) (lf 3490139)) (node (lf 3422724115) (lf 680003) (lf 66528037642313) (lf 10939990040)) (node (lf 50031738740763) (lf 1810637) (lf 134706483585203) (lf 16241680498)) (node (lf 30239724199943) (lf 16443482325) (lf 3514795) (lf 136353804124246))) (node (node (lf 9597722763) (lf 31339772796967) (lf 139103322218709) (lf 3178861)) (node (lf 10182981059645553156114) (lf 127008023060679) (lf 130307900334283) (lf 10469359644)) (node (lf 8117414157133615939724) (lf 13893214353) (lf 139104664576213) (lf 16912449582)) (node (lf 15637881001) (lf 118761685926038) (lf 3227941) (lf 15704342629))) (node (node (lf 112710479126669) (lf 16711622825) (lf 1585320401323098144) (lf 3424633)) (node (lf 47832447049751) (lf 13490512009) (lf 139104127639725) (lf 442398)) (node (lf 53328528777241) (lf 1080977173958426768) (lf 1693419988130136120) (lf 14630469690)) (node (lf 12684992683) (lf 136904298930391) (lf 3277113) (lf 138555109113976)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 1558296054712582170) (lf 3490127)) (node (lf 113259362508934) (lf 16980091037) (lf 7047274535) (lf 113259361976336)) (node (lf 7969714099905612644488) (lf 129206509461643) (lf 16175177961) (lf 13825064995)) (node (lf 1466531) (lf 981902380739747986) (lf 139104060407996) (lf 128656685744206))) (node (node (lf 110511187370119) (lf 4094107701) (lf 68725987057749) (lf 3408225)) (node (lf 5570256915) (lf 696397) (lf 132506789404841) (lf 113259898847256)) (node (lf 119857237680274) (lf 15906480269) (lf 134156727763122) (lf 475182)) (node (lf 92370185240710) (lf 1761367) (lf 3490065) (lf 126458467762266))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 139103322218653) (lf 3162479)) (node (lf 99516339658901) (lf 118211393151111) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 1288047087694594070) (lf 16175079631) (lf 139104933028021) (lf 14362001462)) (node (lf 32438747504683) (lf 53332287348821) (lf 3326251) (lf 133056342933606))) (node (node (lf 1171471) (lf 33539064487963) (lf 15101305049) (lf 3187075)) (node (lf 117657945956498) (lf 15638143177) (lf 1080994218401956012) (lf 14362001438)) (node (lf 10805813401) (lf 63228026200147) (lf 136905574121688) (lf 15704342586)) (node (lf 11879686285) (lf 136903762043033) (lf 3473723) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 8707709976289488486540) (lf 123709622395033) (lf 3178821)) (node (lf 25840603766799) (lf 1414162721943142426) (lf 133606435250403) (lf 3441021)) (node (lf 84628054252200188107210772) (lf 50032947060747) (lf 925775) (lf 15704342558)) (node (lf 10805780625) (lf 102158438020455122562727954) (lf 68727329235005) (lf 13825065027))) (node (node (lf 13355786375) (lf 1080961228892078224) (lf 120960977617098) (lf 3408215)) (node (lf 9731956873) (lf 1548449) (lf 127558852821190) (lf 128652524994576)) (node (lf 1269787) (lf 1679437) (lf 1990771) (lf 14631067738)) (node (lf 1482915) (lf 7852433429) (lf 3227907) (lf 119861129461846))) (node (node (lf 1138699) (lf 16443154611) (lf 139103322218715) (lf 3162467)) (node (lf 14161191059) (lf 14228750536) (lf 132506789159081) (lf 128653061865496)) (node (lf 103914386186381) (lf 1504245711217672206) (lf 66528306159669) (lf 15033172014)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3359007) (lf 138553095848026))) (node (node (lf 13624500363) (lf 31339772715033) (lf 9298167940976811344028) (lf 3424627)) (node (lf 30238650343447) (lf 1035945575462789254) (lf 68727060930637) (lf 131951865233436)) (node (lf 18144022470681) (lf 16174915729) (lf 1117027414004367540) (lf 16107044918)) (node (lf 94569476931722) (lf 66526963769429) (lf 3309875) (lf 136355146301546)))) (node (node (node (lf 1335435) (lf 3154468903) (lf 9150562459341049888920) (lf 3342661)) (node (lf 25840603750407) (lf 33539064438813) (lf 827491) (lf 83572547584016)) (node (lf 101715094462601) (lf 129206509478091) (lf 876591) (lf 16912449566)) (node (lf 1335331) (lf 133605361361107) (lf 1711436585126035516) (lf 15704342595))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 120410617757850) (lf 3359067)) (node (lf 11879587985) (lf 103366442483872) (lf 127008761233574) (lf 138548129792016)) (node (lf 32437673615379) (lf 14832738507) (lf 1666395641519685682) (lf 15704809578)) (node (lf 98967590600866) (lf 14295916693) (lf 3350935) (lf 128657222615126))) (node (node (lf 5033287691) (lf 12685058197) (lf 139103053766861) (lf 3178857)) (node (lf 12013756563) (lf 98531217785703672605851654) (lf 1925227) (lf 138548666662936)) (node (lf 6936696433977169445004) (lf 113813011087502) (lf 139104933028083) (lf 16107044910)) (node (lf 12416589993) (lf 118211661586583) (lf 3522847) (lf 133055940280416))) (node (node (lf 95118293049483) (lf 12416622745) (lf 1843297) (lf 3252619)) (node (lf 47830836371475) (lf 1646791) (lf 132507057873101) (lf 286750)) (node (lf 53328528793625) (lf 16175079569) (lf 66528305946681) (lf 548922)) (node (lf 7315267629) (lf 136903762043093) (lf 3506487) (lf 138554572243056)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 51133398212635) (lf 3162443)) (node (lf 113809185431687) (lf 16980091061) (lf 1892455) (lf 9664053264)) (node (lf 119309428007061) (lf 129206375243915) (lf 13503521123394619293742) (lf 1335350)) (node (lf 811043) (lf 120410953375891) (lf 139104597410012) (lf 123159127523406))) (node (node (lf 40133852274697) (lf 133052920774802) (lf 68725987057755) (lf 3539291)) (node (lf 1812127763) (lf 811075) (lf 108807456308923179341512744) (lf 10200924184)) (node (lf 120407060603027) (lf 1941709) (lf 133605898215603) (lf 16644333688)) (node (lf 56628540203047) (lf 14832803989) (lf 3547567) (lf 138552827412566))) (node (node (lf 10403029131) (lf 31339772796951) (lf 123709890928797) (lf 3244397)) (node (lf 86321931657363) (lf 118210990497927) (lf 130307900137643) (lf 10469425180)) (node (lf 8117414157133615890572) (lf 15101190345) (lf 139104664576181) (lf 475190)) (node (lf 15637749897) (lf 118761685827734) (lf 3309861) (lf 16643981413))) (node (node (lf 112711552966797) (lf 16711622809) (lf 193520556802080) (lf 3449251)) (node (lf 118207768879251) (lf 1777865) (lf 130307900154029) (lf 475166)) (node (lf 53328528777233) (lf 1080987069563076752) (lf 1693419987324829752) (lf 15033172026)) (node (lf 11611234445) (lf 123709622509721) (lf 3359035) (lf 11611234445)))) (node (node (node (lf 4764917767) (lf 11879653521) (lf 1558295504352788506) (lf 3162451)) (node (lf 113259295359110) (lf 139100905971869) (lf 57731273252903) (lf 117657408552976)) (node (lf 7969822190145161576596) (lf 129207314768011) (lf 132507057856689) (lf 13825761358)) (node (lf 1859747) (lf 1089988771796639890) (lf 1139544861982818492) (lf 131955220676686))) (node (node (lf 92919001391241) (lf 7852204085) (lf 68725987057741) (lf 3440993)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 136904835915977) (lf 117657945423896)) (node (lf 119857237680266) (lf 1695823) (lf 1099011914909499570) (lf 548910)) (node (lf 126455045701766) (lf 47834326425623) (lf 3522833) (lf 128657491050586))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 139103053717661) (lf 3211631)) (node (lf 117108525703317) (lf 127007486173319) (lf 129758144315562) (lf 119857237147676)) (node (lf 1288047087694594062) (lf 15101190289) (lf 136905641074869) (lf 14630469686)) (node (lf 32438747488267) (lf 53332287348809) (lf 3440943) (lf 136354877866086))) (node (node (lf 17043571204107) (lf 33539064422427) (lf 15101304993) (lf 3219847)) (node (lf 117657945956486) (lf 14564270217) (lf 1135037413930401964) (lf 14630469662)) (node (lf 123705863938201) (lf 63228026216531) (lf 136905574121656) (lf 16107044922)) (node (lf 15906250925) (lf 136904298930389) (lf 3506491) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 3288719403) (lf 136903761928345) (lf 3195205)) (node (lf 43432789811215) (lf 1548349) (lf 128658297348258) (lf 3506557)) (node (lf 84628054252200188107210760) (lf 50033081278475) (lf 925743) (lf 16107044894)) (node (lf 123705863905425) (lf 120410953392339) (lf 1711436585663037532) (lf 14362001475))) (node (node (lf 10134610055) (lf 1466419) (lf 990912328639266970) (lf 3424599)) (node (lf 97316510998665) (lf 1515697) (lf 127558852821158) (lf 131951059927056)) (node (lf 32437673631771) (lf 6241755211) (lf 64329148424243) (lf 15033720928)) (node (lf 1417385) (lf 14564368595) (lf 3260675) (lf 123159664394326))) (node (node (lf 1812045835) (lf 12685090997) (lf 123709890977949) (lf 3195235)) (node (lf 10403111059) (lf 1630279) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 103914386137229) (lf 13893198023) (lf 68727329415253) (lf 827438)) (node (lf 12416524455) (lf 119311441748167) (lf 3408159) (lf 126458870415456))) (node (node (lf 1155085) (lf 66524279136297) (lf 9298167940976811278492) (lf 3506547)) (node (lf 47830836387863) (lf 1646665) (lf 68726792233005) (lf 133051376877596)) (node (lf 18144022470673) (lf 16175079625) (lf 1135041812513849524) (lf 16241279030)) (node (lf 1417261) (lf 66526963769417) (lf 3359031) (lf 138554169589866)))) (node (node (node (lf 1335443) (lf 3154468879) (lf 9150593986187708924056) (lf 3162439)) (node (lf 43433863667727) (lf 68723570860077) (lf 860261) (lf 85771570872336)) (node (lf 119307280507017) (lf 113813212455051) (lf 843855) (lf 376867)) (node (lf 319523) (lf 120410819158163) (lf 139104664527069) (lf 16107044931))) (node (node (lf 13355901063) (lf 92487031319405306755432466) (lf 1810525) (lf 3391835)) (node (lf 6493974569610265067656) (lf 581699) (lf 1908841) (lf 85772107743256)) (node (lf 32437673615371) (lf 15906480331) (lf 1666395090623021106) (lf 16107044899)) (node (lf 1368103) (lf 14832836821) (lf 3449251) (lf 131955757547606))) (node (node (lf 5033385995) (lf 16443220149) (lf 121510733389981) (lf 3211625)) (node (lf 14161240211) (lf 118211393167559) (lf 7315742763) (lf 10469228572)) (node (lf 8117288054694580748428) (lf 15101190349) (lf 136905641320661) (lf 16241279022)) (node (lf 11879653513) (lf 118761685926086) (lf 3178789) (lf 136354475212896))) (node (node (lf 112710479093899) (lf 16711622837) (lf 53332555800609) (lf 3375481)) (node (lf 30238650327047) (lf 14564270279) (lf 132507057873069) (lf 1335326)) (node (lf 53328528793617) (lf 1080987069697327304) (lf 1693419988130267224) (lf 13825065018)) (node (lf 7315365933) (lf 119311441764505) (lf 3522871) (lf 136355683172466)))) (node (node (node (lf 1543626759) (lf 11879686289) (lf 1558296054712647754) (lf 3342667)) (node (lf 79174434898054) (lf 12684992669) (lf 7047274595) (lf 9664118800)) (node (lf 119309428007049) (lf 129207314800843) (lf 1974385) (lf 475171)) (node (lf 1368227) (lf 133605092909203) (lf 139104597409980) (lf 13825253454))) (node (node (lf 84122371432583) (lf 1482805) (lf 53332555816989) (lf 3318163)) (node (lf 5570224147) (lf 630857) (lf 136905372803303) (lf 10200989720)) (node (lf 120407060603019) (lf 1679501) (lf 134156727894226) (lf 16912769148)) (node (lf 88859811084653856798556166) (lf 16443416725) (lf 3383707) (lf 123159932829786))) (node (node (lf 11476770955) (lf 31339772698647) (lf 139103322218701) (lf 3309933)) (node (lf 117108257235091) (lf 127007083520135) (lf 129758144512202) (lf 10469457948)) (node (lf 18144022454295) (lf 16174932169) (lf 134706483601589) (lf 548918)) (node (lf 8560118009301034123400) (lf 118211594469526) (lf 3326245) (lf 128658296356966))) (node (node (lf 918828891648401546) (lf 136901614182553) (lf 193520556769312) (lf 3506553)) (node (lf 118207768879239) (lf 1908937) (lf 139104396091597) (lf 548894)) (node (lf 53328528744465) (lf 1728595) (lf 136905641238745) (lf 827450)) (node (lf 15906218155) (lf 136903762043081) (lf 3391803) (lf 15906218155)))) (node (node (node (lf 9597689991) (lf 16174686377) (lf 121510733439179) (lf 3277139)) (node (lf 10035244966473436872716) (lf 139100905906333) (lf 6913024071) (lf 119856431841296)) (node (lf 7969822186296669536392) (lf 981897982156300426) (lf 16175177905) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 1089990970819895442) (lf 3162371) (lf 133054732320846))) (node (node (lf 110511187435657) (lf 12416622771) (lf 68725987057693) (lf 3490145)) (node (lf 10134659219) (lf 1679561) (lf 136904835915945) (lf 119856968712216)) (node (lf 119857170497674) (lf 5302214727) (lf 133605831098546) (lf 13825065006)) (node (lf 3825541159) (lf 1540279456911474758) (lf 3178773) (lf 131956025983066))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 139103053652125) (lf 3285391)) (node (lf 954862087250813074) (lf 127008023044231) (lf 129207784521898) (lf 123155772080156)) (node (lf 1288047087694561294) (lf 16174932113) (lf 139104664330421) (lf 15033172022)) (node (lf 58827831894059) (lf 66526963769431) (lf 3457327) (lf 138553901154406))) (node (node (lf 43431850270731) (lf 1414163272303001642) (lf 123709823844512) (lf 3375485)) (node (lf 117657878806662) (lf 15638012041) (lf 1135039063399170220) (lf 15033171998)) (node (lf 10805813393) (lf 63227757748243) (lf 136905573990584) (lf 16241279034)) (node (lf 12684992653) (lf 123709622493337) (lf 3522875) (lf 12684992653))))) (node (node (node (node (lf 1335431) (lf 3288719399) (lf 9150593986187843240136) (lf 3260741)) (node (lf 43433863553039) (lf 33539064504349) (lf 133056343859362) (lf 3539325)) (node (lf 101715094462613) (lf 99740291179273090748661770) (lf 876647) (lf 16241279006)) (node (lf 15100813465) (lf 133605092925651) (lf 1711436585663037500) (lf 14630469699))) (node (node (lf 11208351879) (lf 63225878454323) (lf 120960977617050) (lf 3490135)) (node (lf 11879456909) (lf 1515681) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 50029859676187) (lf 7315497035) (lf 1666395641519816786) (lf 15436374118)) (node (lf 1482921) (lf 14832804051) (lf 3293443) (lf 14362124374))) (node (node (lf 1812062219) (lf 12416622741) (lf 139103053766869) (lf 3309923)) (node (lf 12013723795) (lf 47834058006599) (lf 1117020816129196200) (lf 133051108442136)) (node (lf 121508719730837) (lf 13893197967) (lf 68727329415221) (lf 15435874350)) (node (lf 11342766217) (lf 119311441748119) (lf 3440927) (lf 128657893703776))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 9298154428528259072156) (lf 3539315)) (node (lf 47832447000599) (lf 4899528713) (lf 110016382146554406048989228) (lf 136349911810076)) (node (lf 53328528793629) (lf 15101141137) (lf 1135043461982617780) (lf 16643981366)) (node (lf 4094009387) (lf 66526963769369) (lf 3408183) (lf 133057014022256)))) (node (node (node (lf 89070240874630) (lf 3154436111) (lf 1794139) (lf 3211591)) (node (lf 81605370723237347941498886) (lf 68723570860061) (lf 893029) (lf 9663922192)) (node (lf 119309428007063) (lf 129207314784459) (lf 843823) (lf 1335342)) (node (lf 352291) (lf 133604958691475) (lf 139104664527037) (lf 117661569302606))) (node (node (lf 13356032135) (lf 133602810945683) (lf 53332555817045) (lf 3440987)) (node (lf 1204243) (lf 614467) (lf 66528037642343) (lf 10200793112)) (node (lf 50029859659787) (lf 13758980237) (lf 134706483716307) (lf 16107462768)) (node (lf 30239724216359) (lf 16443449557) (lf 3482023) (lf 133055269191766))) (node (node (lf 5033517067) (lf 9002857885867424759956) (lf 139103053766813) (lf 3342697)) (node (lf 14161436819) (lf 127007486189767) (lf 7181459531) (lf 10940022812)) (node (lf 8117414157133615939732) (lf 16174932173) (lf 136905641320629) (lf 16643981358)) (node (lf 12416524425) (lf 972895731106496662) (lf 3195173) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 12416524441) (lf 193520556802136) (lf 3408249)) (node (lf 47830836371463) (lf 15638012103) (lf 139104127639757) (lf 376862)) (node (lf 18143888220177) (lf 1008919579920498832) (lf 1693419988130267192) (lf 14362001466)) (node (lf 11879686315) (lf 123709622509769) (lf 3211577) (lf 138554706460786)))) (node (node (node (lf 2617368583) (lf 16174686381) (lf 1558296054712647706) (lf 3359055)) (node (lf 113259362508938) (lf 16980091053) (lf 7047274567) (lf 9664151568)) (node (lf 6789122479188201341064) (lf 120410416439435) (lf 7584194665) (lf 1335354)) (node (lf 1400995) (lf 133605361344659) (lf 139104597278908) (lf 126457662455886))) (node (node (lf 92919001325703) (lf 7852171315) (lf 68725718605853) (lf 3375457)) (node (lf 3422773267) (lf 696393) (lf 132506789404873) (lf 10201022488)) (node (lf 85772310036618) (lf 15906611405) (lf 134156727894194) (lf 442414)) (node (lf 127004935774343) (lf 9003002018649834406036) (lf 3244303) (lf 14630559834))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 123709890863261) (lf 3342701)) (node (lf 117108525670547) (lf 127008023109831) (lf 129758144512170) (lf 113260167282716)) (node (lf 18144022454287) (lf 13893181585) (lf 139104933028053) (lf 13825065014)) (node (lf 1400875) (lf 1777753) (lf 3309863) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 33539064487979) (lf 1585320401323098144) (lf 3539321)) (node (lf 83573018345606) (lf 1646729) (lf 139104396091565) (lf 13825064990)) (node (lf 88521223381137) (lf 63227757764691) (lf 136905641238713) (lf 15435874362)) (node (lf 12685025453) (lf 119311441666201) (lf 3440955) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 121510733439131) (lf 3293523)) (node (lf 10035244966473436872712) (lf 1548473) (lf 6912794663) (lf 123154966773776)) (node (lf 7969822190145161576584) (lf 1053955576194228362) (lf 16175145137) (lf 14362632278)) (node (lf 1384611) (lf 1089990970954113170) (lf 3187075) (lf 136353267253326))) (node (node (lf 110512261243017) (lf 12685058227) (lf 123709890978005) (lf 3514795)) (node (lf 10403094675) (lf 1745097) (lf 136905372803273) (lf 123155503644696)) (node (lf 1286173) (lf 5302214671) (lf 2007157) (lf 14362001454)) (node (lf 7046832169) (lf 1540279456911474710) (lf 3277077) (lf 133055537627226))) (node (node (lf 11476885643) (lf 1515577) (lf 9298167940976811344076) (lf 3359091)) (node (lf 954862087519248530) (lf 963883583378350214) (lf 1941613) (lf 126454307012636)) (node (lf 1288046537603203086) (lf 16175079629) (lf 1135043461982863572) (lf 15435874358)) (node (lf 90068884478223274941366282) (lf 53332287348761) (lf 3522863) (lf 131957099724906))) (node (node (lf 17043571204103) (lf 1414163272303001626) (lf 1859683) (lf 3391869)) (node (lf 1253401) (lf 1663051) (lf 925803) (lf 827422)) (node (lf 123705863938193) (lf 63228026183699) (lf 136904768684216) (lf 16643981370)) (node (lf 15906349229) (lf 136903762026649) (lf 3350935) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a3f9c3910799 0xb0a3fac5010a06 0xbac1a547f785e6 0x1f5c28287468ff3) (w 0x1404287874a8ff7 0x1a242e147fb8ff6 0x176e33985da8ffb 0x1fa43e483e70d89)) (q (w 0x200602d80948fff 0x1dca401c6730ce1 0xbcc20648058262 0x202624184a2900f) (w 0x19b2405c3f70585 0x19cc31d480d8ffa 0x11d4408c671101f 0x1ee409887769027))) (q (q (w 0x205e3fe8636902b 0x1a24336481982ba 0x207634486369037 0x179240fc6890be5) (w 0xc54211481b9036 0x208e0e484c89043 0xb0a412c3290fed 0x172a413c35106ae)) (q (w 0x18fc2dc48298b66 0x1ef421a86e28b73 0x20b6162834a9057 0x1f5a417c0f507a5) (w 0x56a418c4ff0a0e 0x20941a548338262 0x1a6c16b86a0906b 0x178633c85e0906f)))) (q (q (q (w 0x20e617582f307a5 0x20ee0b580e302b9 0x54241ec23d0461 0xe94412483f8532) (w 0x10a4213847d1083 0x21161fc857e9087 0x1352423c54b0a71 0x9ac0d5484989d2)) (q (w 0x19fc34086389097 0x213e12f8120909b 0x18f2428c5b50cf9 0x18fc30c48538c7e) (w 0x16b62d685e88c33 0x3a42ac81708e5 0x18aa42bc133026a 0x216e31b88598d12))) (q (q (w 0x17d242ec5b10bf5 0x217e2e285f58d02 0x3a42ec85d0c61 0x1cd400747238e46) (w 0x1c96392800e90c3 0xb0a38bc717001d 0x1154228886386a6 0x1104431486588fa)) (q (w 0x219e1a682c290c7 0x2194434c40307fa 0x115422882c290d7 0x212e137884a90db) (w 0x21be22583090851 0x1772405c3ed1015 0x2409c45af8b5e 0x1a242f241398276))))) (q (q (q (q (w 0x17762d885ea8277 0x171c438c6730c49 0x188243ac3c110e7 0x21e633688778d12) (w 0x97243dc5ad0b8d 0x3a43ec5c90bba 0x16cc2ef47138e26 0x21fe22582c28bbf)) (q (w 0x1d743ac83dd0ecd 0x220e43b86369103 0x482442c6810cfd 0x16c42e4488784e6) (w 0x17261fc857c8b63 0x6742f7867b0b9d 0x1c7e38f81aa8bdf 0x6aa444c6030575))) (q (q (w 0x140c37b47358e6a 0x143c259488b8e0a 0x16ac2ea488d8a0a 0x18841e045ab833a) (w 0x223e2a5857c8bab 0x179a448c0cb001d 0x97413f88938bea 0x225e2a58536912b)) (q (w 0x185a44cc48309ad 0x1a0431646178d12 0x1ea244ec6231137 0x1d2a44fc7ad096a) (w 0x17a2450c747096a 0x51c06f45db8bb6 0x108a125c24b0766 0x1c3c00745e9862e)))) (q (q (q (w 0x1c6e38d800e9147 0x22961f6838907a1 0x229e29082f5098d 0x22a628385010fbd) (w 0x22ae3ef850b0e95 0x22ac28284ff0e91 0x18426d84889157 0x1cfc1ee874e915b)) (q (w 0x1d0c28587c6915f 0x1f3c21b87b49163 0x7fc26d48b38dba 0xccc27e48b583e2) (w 0xafc1608372916f 0xa3c0ee82809173 0x198e339866283bb 0x1a2432f48bb8bee))) (q (q (w 0x22fe1c283ce917b 0x197a460c6810bcd 0x204423b485190a2 0x176e2ed82569187) (w 0x1734462c6790b39 0x15ba463c19d0002 0xf9c2b848c9895a 0x23362a087089197)) (q (w 0x19b2330c6810cc1 0xbec02048cf917a 0x2336466870a91a3 0x167e2cf859d0001) (w 0x11da171c2eb05c5 0x1504295447787ce 0x96c40d857291a7 0xb8e171834a91ab)))))) (q (q (q (q (q (w 0xb0a46bc05b03c5 0x16cc2fe48d986aa 0x17f613388ca8b67 0x236e1f388cb9186) (w 0x19f2243c19b090d 0x162413f88dd903e 0x238618a834a91bf 0x238e29082f506dd)) (q (w 0x239602d805d09b9 0x14a2473c4e909ad 0x164a474c5950a7e 0xa142cb48eb8a7e) (w 0x13a42c948ed8a7e 0x23c6114852c91df 0x108c43fc44710fd 0x202c07983ce91e7))) (q (q (w 0x224e449827c91eb 0x23de2cc824d0b25 0xe6a47cc22904fd 0xec42cc48fb8752) (w 0x186e33c861a91fb 0x1e82309c6790c25 0x10fc43148ff8a82 0x240618a842a90c7)) (q (w 0x162a481c1ad04b5 0xfa416144e189c2 0x24161ea83d1059a 0x10aa483c2cd07a5) (w 0xb5c1a549098722 0x243622082c29217 0x243e015802f07a9 0xf44488c3ad0585)))) (q (q (q (w 0x245619889139072 0xb0a48bc3af0585 0xb0a48cc3af05f6 0xf5248dc3e907de) (w 0x10841e8491d85b2 0x100620082c2923f 0x18b2490c2ed0585 0x197c29348c19182)) (q (w 0xe9c16145b58b6a 0x15fc12485648cbf 0x10fc48649238af2 0x249e29f8578924b) (w 0x15e42be81d10989 0x24a60dc84a4898b 0x3a433c35310cd 0x231430146b18d62))) (q (q (w 0x159a301c2bb0002 0xe9c23e48c5849a 0x67c007492b87a2 0x24b61b282c2833f) (w 0x11f2497c33108f9 0xebc2c9493185e6 0x24d62d9827e9267 0x119249bc2ed05bd)) (q (w 0xf42231c4630582 0x202c41749398722 0x24f61d885349277 0x15f249fc38b084e) (w 0xf420e8c57903a2 0x1a524a0c3d505da 0x11c24a1c7370106 0x251e0ac8945902e))))) (q (q (q (q (w 0x2526215832b084d 0x5624a5c0cb026d 0x1a042e2494d81ca 0x105c4608258929f) (w 0x180a4a8c37b0452 0x12a2182c301060a 0x14d24a9c2f505d6 0x18418f49558906)) (q (w 0x57218fc4270846 0x6aa4abc25910f6 0x7442c9824503fe 0x5fc1b849598afa) (w 0x256e16082bf08fa 0x14824aec33709f5 0x220c23a495f843a 0x5624b1c3c112c3))) (q (q (w 0x250c0ae49658262 0x18b64a7862c92cf 0x253e098841912ca 0x100e20183fd0585) (w 0x24b2200c3fb0801 0x205c23a492d86be 0x2144b5c15b12d3 0x25be092815892db)) (q (w 0x25c616183850639 0x25ce34581650d59 0x10624bac2d707a9 0x216c23849778866) (w 0x18fc3324979882e 0x1024bdc6310a4e 0x17fc30a41cf839e 0x25f600083070b52)))) (q (q (q (w 0x13224bfc4ef09a9 0x15542a681ab09da 0x17762ee86269303 0x36c368498384b2) (w 0x26160b081670242 0x5644c3c87b04b1 0x262e27487509313 0x11c24c6c4ed0355)) (q (w 0x972312c625101e 0x18f431f85eb093e 0x21cc0ae449f81e2 0x25a40ac480f877e) (w 0x3c443a8158931f 0x264625c84a490eb 0x1fea4c9c16b0d65 0x11c4219898b9316))) (q (q (w 0x25942e186890c6e 0x17522e1c6ef0e72 0x11c431b849f0d12 0x182c15d449f81e2) (w 0x58408d86b28bab 0x11c41e0825f0202 0x19bc31c86230ae2 0x10cc2c2867f0d02)) (q (w 0xebc2a883b50ea2 0xd408b41018a7e 0x13f40db89908c17 0xbc25241b78356) (w 0x6dc0d289810946 0x120c29a85550aa2 0x5ac2e149958582 0x263426249978dde))))))) (q (q (q (q (q (q (w 0x20f42be498d83a2 0x14e41e880c71333 0x96a4cdc54d07d6 0x1a4a4cec56f0932) (w 0x25940b689850076 0x6ac4ce825f0e72 0x1acc37787fb09da 0x19bc2e285e70bfa)) (q (w 0x10cc2c2867f0d02 0x1d1c39b84df0e1e 0x3841d785550a7e 0x1fea4c2c5510ea2) (w 0x267e3a1899d86b2 0x26161d783d1130a 0x964238881d0bc9 0x10cc37780e302d6))) (q (q (w 0x8943fd84e90ea2 0xf5c1f686b304ce 0x17964c285390e6e 0xedc22d835d09f9) (w 0x6a412086930da2 0x170c118816d02ce 0x384160870f0dde 0x1022e1c3d1018e)) (q (w 0x5e409082ab0442 0x90411f83b708c6 0x13b44258231034e 0xf9c35987fb09d2) (w 0x17941e880c70b86 0x1d3c4c2853908d6 0x118e3a0870f1336 0x267a2e1c18710d5)))) (q (q (q (w 0x39c4cb446388c6 0x17961eb83ff0d66 0x131440ec5190af1 0x1cdc2a6873f0bca) (w 0xfec1ac84c48bcb 0x212c2f287429097 0x21342c245e58a9a 0x1d44219884b88de)) (q (w 0x127a4c2c53f0aa2 0x10cc377849f82da 0x13a41ae87510d26 0x1cdc11287470ff6) (w 0x261429c88af0e7e 0x17962f284df115e 0x267a4cbc1310e71 0x118e3a084630bca))) (q (q (w 0x189a2f2c50d0e8d 0x3841e046278c7e 0x2686286873c9337 0x78a231c74708c6) (w 0x162a4d1c2310012 0x1ce4147827f11ba 0x215c3688123044a 0xec43a885390e1e)) (q (w 0x10ac211842d088e 0x3a231c4df08c6 0xf4417080c70632 0xeec12e4857879a) (w 0x105439b81010936 0x179c31580c70ada 0x1a04344800f0cde 0x1cf433f867d0632))))) (q (q (q (q (w 0x1c3c219850d0b0a 0x89429f82ff09be 0x1d442a6874f0a7a 0x126e26885350aa2) (w 0x244d2c70f0461 0x126c3a1899d063a 0x1d1c2aa853d0582 0x126e26885350e82)) (q (w 0x1d0c4d3c99d1341 0x153424d88af1353 0x1cfc3a384d10a6a 0xc6c44884268937) (w 0xebc1d888570936 0x134438785350a7a 0x18042f6446388c6 0xf3401683d08937))) (q (q (w 0x26ae12f856e8bdb 0x247416c80250695 0x1bbc24f8736935b 0x10cc4c28539044a) (w 0x22bc2a6881c893f 0x26b439f849f07ae 0xd641ae87430d26 0x137c3fd850d0e7a)) (q (w 0x127e3a084630e8e 0x262a49ac1311269 0x266c080449f893e 0x19bc311856d092e) (w 0x10cc2c2867f0d02 0x1d442a6874f0a7e 0x19be3a3899f0aa2 0x14d429e85551349)))) (q (q (q (w 0x1424f867f89a2 0xc09b449f88c6 0xa3c13f4681800a 0x108c2248680930b) (w 0x19fc24f84630856 0x24a2231c463000a 0x31c118449f9302 0xebc2aa870f07a2)) (q (w 0x118c24185350a7a 0x120c0d2849e8cff 0x1a1c24d825c893f 0x10cc080858501c2) (w 0xd6439b8743115e 0x129416282df035a 0x13f40d584b90946 0x1d0433f873f093e))) (q (q (w 0x1c3c4ca82c109be 0x14f411285550a7e 0x15443a8854d0e9e 0x40623184830a6a) (w 0x24fc21180611121 0x14d429e83b10202 0x1c3c2318483132a 0x17b417083cc8203)) (q (w 0x11cc40b815a85c3 0xb0c27587fa88c7 0x131233fc101093f 0x17c0f1489187e2) (w 0x137412189a29303 0x19fc24185350a7a 0x404161832d09e6 0x216c23941018e1e)))))) (q (q (q (q (q (w 0x15f4136898c8cff 0x3c4377498b8e1e 0x1cdc3448621077e 0x11bc4c6c6370c43) (w 0x262c4cac8af0866 0xe1c1d283a90e7e 0x13a427587510586 0x1d0c08083750ff6)) (q (w 0x266e0b686ee9317 0x3c40ac49a38d26 0x1d041c5849e934b 0xb0a24fc1011316) (w 0x26be1c3898b8666 0x26824d8c0850ddd 0x269c24f49b386b2 0x21c41df449f8e8e))) (q (q (w 0x7142bf49a78c76 0x6aa4dac4bd094a 0xea42a782c309e6 0x120c4da857d136f) (w 0x26ee0f184dc9373 0xe6419684f30012 0x25642cb49bd8586 0x152c16183a5074e)) (q (w 0x140c39e495989de 0x270631b846e937f 0x271631589c38d12 0x7d426e82ff082a) (w 0x10cc4c582c109fa 0x127c241810106ea 0x260421449c78b02 0xcb419b84f309ba)))) (q (q (q (w 0x120c4c0c38b0586 0x1d4424f89c70e82 0x2566387810112b2 0x120c38783a91379) (w 0x4044d7840f093e 0x11f415389b8937b 0x33c1cc83a5074e 0x120c20789bd0a6e)) (q (w 0x1d0c4d7849f0e1e 0x1d024acc10112b2 0x40438789591302 0x20f24acc49f0906) (w 0x26e44db8537019e 0x40424f8483136a 0x25664ac83d70e1e 0x128c25282db0371))) (q (q (w 0x69c11849818992 0xbc16f49819302 0x26de25189af894a 0x14dc4df84831301) (w 0x1c3c4c5838f0752 0x1d2c24f84830202 0x208c255495992b2 0xa8c23e48238946)) (q (w 0x12d42bc49818b2e 0x26ee18e89ba9373 0xc16f81b90955 0x120c4db84b91376) (w 0xd644ca87429377 0x26ec39f84e90ea2 0xe941d487411372 0x13ac161838b070e))))) (q (q (q (q (w 0xdd4387895909da 0x1aca080c49f0202 0x1cdc133849f830e 0x265609886ee92b3) (w 0x152c2c949bb8506 0x264e4c986ee937b 0x271e387800f01e6 0x108a4e4c1670ddd)) (q (w 0x11ba4e5c30f0882 0xaea4e6c3c11106 0x90c2b346098c12 0x15b24e7c5350a7a) (w 0x10b429f846f1022 0x1bba4e8c5990b2a 0xd3c4d049d382d6 0x27563fd82c30e8e))) (q (q (w 0xf9c1e880f30d65 0x265c37749d787ae 0x88434949d992ee 0x277637789db82da) (w 0x8940eb89bb0e71 0x136c17f89d89377 0x1a242fd862b1376 0x276631e86370c7e)) (q (w 0xd74349899b08e6 0x268421981010ff6 0x18fc31849df8e8e 0x9fc42e841893c3) (w 0x1ce445a812905fe 0x8fc0e886d10356 0x10b41d6845b050a 0x153438789bd0b2a)))) (q (q (q (w 0x277c3a849e3844a 0x277e3a1810113c6 0x277c20089b30989 0x153429c82c10e8e) (w 0xeb44cc49b393aa 0x266621584230196 0x26644efc3151341 0x26cc3a087470e1e)) (q (w 0x26664ea854d0a72 0x1ce24d9c0f104b1 0x18042e589e392ca 0x10cc0b684730c82) (w 0x1fec1ae86ef0d26 0x25da2e5c3d101c2 0x265c00084e70606 0x19e4335859d0ca6))) (q (q (w 0x17342e880ef01d6 0x1bbc0f6819d139a 0x16240e08239092e 0x1a1431585710ada) (w 0x18dc31f86890cea 0x1fec28a846f0c7a 0x172c39f88af0cde 0x132c3a2870d0e76)) (q (w 0x14fc3a389990e9e 0x15443a88433075e 0x3ae3a389a113aa 0x3ac3a089df0845) (w 0x3ae4ea83b10e8e 0xdc2181c3e1093d 0x3ac4d441898312 0x276423740eb8e8e)))))))) (q (q (q (q (q (q (q (w 0x267c24bc1010866 0xf5c29c88210e82 0x4041d685930ea2 0x1d1c4d089d501d6) (w 0x16760948738893f 0x1cf22e5c0db076d 0x125a315c5e5133a 0x26643158743115e)) (q (w 0x17ca24bc0eb0a72 0x22bc2ce827f1386 0xa143a186d10e72 0x1654216845108b6) (w 0x40424b87510b26 0x14e4112899913aa 0xaa40a5449781d6 0xedc2ca835908ca))) (q (q (w 0x90411f87fb114e 0x17c02a8231034e 0x31c42b800f09b6 0x125c1e885ed05c2) (w 0xb04080870f081e 0x3ac29c899913aa 0x17c4a543b7893e 0xc5422484db0856)) (q (w 0x179439e44659042 0x4041db874108ca 0x3ae075853913aa 0x135c26a80630639) (w 0x15442288592876f 0x125e2c9875088cb 0x135224fc0f10e6d 0x10fc41045f385fe)))) (q (q (q (w 0x69426489b68c7b 0x32c00781e30bda 0x19be031831d084e 0x78c0d284c91251) (w 0x1534411866f05b6 0x14d416083af0762 0x78a337c0630a7a 0x32c118468983e2)) (q (w 0x18c387831d084e 0xb041d8866f06b2 0x14d429e82430e1e 0x215e19482c28cdf) (w 0x226424184d50cde 0x1ce2337c10101d6 0x75c49f81230506 0x12b42b64929844a))) (q (q (w 0x252e3a789b7115e 0x19c433985f71251 0x32c00785ed1296 0x14f429f870f127e) (w 0xc7429a854d075e 0x19c63a182c100c6 0x18fc318899512ed 0x18c64dd87390bf6)) (q (w 0x1d0231fc2d70799 0x1d4433883150c62 0x14d429e88990aa2 0x40424184d505fe) (w 0x19c6337874301d6 0x1d042cc86310ea1 0x19c4161830f0656 0x1a2417f866f0e86))))) (q (q (q (q (w 0x120c29e84d500c6 0x1c3c08080eb1132 0x18c62ce86d081d7 0x6e2242c19b0909) (w 0x6540dd41b9832a 0x12260cd84888377 0x8ca0f1c19703c5 0x66411842338332)) (q (w 0x19be0cc883c8463 0x77a338c1990d11 0x1234259418f831e 0xc1e157830683bf) (w 0x8b2248c4910a91 0x644115422d8322 0x8ae24784e68323 0xe021c1c2b10705))) (q (q (w 0x6340da43818562 0xb2e15682ca836b 0x22320c9c1930901 0x3cc4524481891a) (w 0x12ce0cb88d6891b 0x25f2273c45312b5 0x66c4564549855e 0xc1615783048ce7)) (q (w 0x20dbc007036d 0x16a400045a78b4e 0x16862d080008b53 0x22d1c5a30001) (w 0x17340ce40018b4a 0x17362e7819c8b4b 0x6722e7c5d10339 0x181415d419d8ba6)))) (q (q (q (w 0xaee30382ba8ba3 0x144a2e9c65b0a25 0x18042dd45138cb2 0x170630085c08b77) (w 0x1832300c6790c85 0x19e428946058cf2 0x181e33d86448a27 0x17322d0c67b0b41)) (q (w 0x19ec2e845cd8cf6 0x168e33585a28ba3 0x22e7c66b0b9d 0x197415d40018cba) (w 0x183631a861e8577 0x18222d3c6350b4d 0x17fc2ec46098c6a 0x16a62ff85a88bb3))) (q (q (w 0x3a0cac195001d 0x66c00741a38346 0x62e0c5800e8337 0x3a0cbc197001d) (w 0x68400741998332 0x17fe376800e8343 0x3a30fc727001d 0x1cbc00746358e62)) (q (w 0x1916367800e8c87 0x3a32cc733001d 0x1a44007465b8e56 0x1e00381aa801f) (w 0x6aa005c00b0355 0xacc0c9400d801a 0x17c33941938916 0x122e0b6896c8357)))))) (q (q (q (q (q (w 0x15f232ec21703c5 0xb6c411866b8cde 0xc740cb853706b2 0xe2c1c783a50752) (w 0x226419480630586 0x40424184d501d6 0x4a44c246738c56 0x19ee28387468cf3)) (q (w 0x141c3a446898e92 0xa8e15185968d23 0x662367c1810da1 0x14da376c00b000e) (w 0x2692387c399019e 0xe9c49e4727824e 0x14dc1d4853c8e57 0x1cc64d287368e5f))) (q (q (w 0x1bba399c3591155 0x14243a4483d82b6 0x1cca452c673111b 0x19ce452873d0ce6) (w 0x13e2452c23f0461 0x208a456c59703fe 0x15344dc48d7858a 0x24f61c3863e9253)) (q (w 0x228a4adc5a90c91 0x25b6005800d000e 0x56a4bec3750a71 0x49c4a6498580f2) (w 0x127e24f86ee932b 0x25343594999877e 0x14fc29a499d8dde 0x26861fd8928933f)))) (q (q (q (w 0xc124d4c8850b11 0x105c20c89bb86fe 0xa3c33e85889387 0x167420b873910b2) (w 0x1cfc31f89be93ab 0x10b44ea837b137f 0x114c1d686d10ea2 0x150421f8741074e)) (q (w 0x1d44339874d0e9e 0x1d2c31582c308a2 0x11fc26f83b68c57 0x198c33e85270b0a) (w 0x275620b862f10b2 0x56414789a90b89 0x26a637781650e72 0xdec39f83d101c2))) (q (q (w 0x1674284874913aa 0x1d442a087410da2 0xd641b586930e7a 0xeb43a7862b085a) (w 0x10fc2298451074e 0x18ae339874d0586 0xb0c1d883ad0989 0x254439c49d58c56)) (q (w 0x1acc39b80e70b3a 0x1b4412f842d04e6 0xeb44ea857d137e 0x1d0422983b1074e) (w 0x19cc3a682c3087e 0x1a424dfc74b0c56 0x10fc1ac881d076e 0x19cc4dc84870e8e))))) (q (q (q (q (w 0x26fc16183ad0762 0x9c44b6462b8c56 0x18b420b49bf84da 0x27660c0847c93ab) (w 0x277e1a582c50785 0x2796315818908f9 0x1ce407182291311 0x1bbc359873712b2)) (q (w 0x16744acc161030e 0x18ac23e86cf08fa 0x1b3e339874d0e9e 0x13744f3c1f509f9) (w 0x11f24f5c4d513d3 0x9c0ca49ed8c56 0x99c114898293df 0x127c39b8739077e))) (q (q (w 0xdec1fe86b307ae 0x1d3416183e90e7e 0x1b3e367874f0ce6 0x11fc4c1c53f0a4d) (w 0x3940b4880e93e3 0x13a41db49f387c2 0x173432681de93eb 0x256e4ad81928b9b)) (q (w 0xef44fbc49d0a4d 0x17b406288a293f3 0x109c03089fb87a2 0x27fe1c289fd8846) (w 0x22aa500c62b0586 0xc544554a039042 0x20a44a681230852 0x1bbc07283bf0c52)))) (q (q (q (w 0x280c1ba81870d66 0x280439f830313ca 0xc0e315847d02c2 0x280639c82290e6d) (w 0x1b3c3a083030e9d 0x109c09189588607 0x18ac23e86730e9a 0x1bbc04289f292b3)) (q (w 0x25641ba81870d66 0x1a4c23e83590e7a 0x1cfa4acc62b06d6 0xb0c181895913fe) (w 0x1b3c3a0874f0c56 0x2566281874a8607 0x5a44a649f38e7a 0x27ca502c6ef129b))) (q (q (w 0x20a450249f39406 0x1cdc13385710cee 0x1504091836b0d26 0x109c18f88ef0ea2) (w 0x1cfc35989f306b2 0xfa41d283fd075e 0x1b3c3a0830307ae 0x1d343a7862b0586)) (q (w 0x3d445143038ce6 0xc9c2a4467391ea 0xc0c1fd89ec8d9f 0xfec4f249ed8586) (w 0x15fa4f2c3030586 0x14343a384b5054e 0xfec4f2873d13da 0x25b24f2c3030586))))))) (q (q (q (q (q (q (w 0x164c2cb84f1048a 0x27ce2ab81d10afa 0x49c29f80e31351 0x1b442be8737086e) (w 0x61c0c082a70d66 0x1a4c3a889a98dde 0x28161fd89f306b6 0x1d041ad89a90d25)) (q (w 0xc0c1fd89e513da 0x22b42c949a98586 0x26a43a888ad8aae 0xd643a089ed140a) (w 0xb0c181862b13ca 0x26a609184268c57 0x18f41d482a70af9 0x27941ac88ab07f6))) (q (q (w 0xc0c161862b13da 0x18ae18a89ea854f 0x105a4f2c37507a1 0x125a4f5c127086e) (w 0x166224bc53f0a82 0x9342b149ed849a 0x281e331862e940b 0x3724bdc97b0829)) (q (w 0x3760a98151017e 0x1662504c02907a9 0x1b42502c593140a 0x10b421a85990532) (w 0x283624185e49417 0x13d4507c2990b31 0x284621a86d1085a 0x1544509c2990b2d)))) (q (q (q (w 0x87c1b74a158586 0xef250bc4b90a42 0x105419e846f1106 0x285c4b64883938a) (w 0x285e2ae82c1053a 0x25b250cc1c103bd 0x28760fb8a1b92be 0x282a50fc37b1105)) (q (w 0x14243a5874909d2 0x11741614a0b8a06 0xa642cc8a2188b6 0x1bbc511c1670da2) (w 0x56a513c4e9144b 0x20a44cb8419067e 0x1bbc31b88590c82 0x1d2451384731453))) (q (q (w 0x282c28185090e96 0x1052513c7410e7a 0xbfc20a4a2b86ea 0x3ac241837509aa) (w 0x15441c385ca945b 0x1d4451387428b97 0x24ce1d68932944f 0x87c10cc21912d9)) (q (w 0x28be4428584843f 0xe72505ca0b0ea1 0x28c61e983cd0192 0x12b44d54a3385a2) (w 0x26ae4ed85210556 0x16142c481ed0455 0x56c00a89c2946b 0x270e329822a802b))))) (q (q (q (q (w 0x28de16884b70945 0x289c519c2bf1465 0xf5c207846b0676 0x14343a38523115e) (w 0x28065008528944f 0x1bbc16281570685 0x25dc20a8375079a 0x64c32386090602)) (q (w 0x186439d87451402 0x55e33e88bd13c2 0x55a180c4df0b0a 0x11fc29441578a82) (w 0x1ce439b83b70452 0x1a4c3368363117a 0x1504377816d1356 0x55c2c48619850a))) (q (q (w 0x1d24207833b0602 0x137c30c41578a82 0x55c34285850b12 0x15043a4840f0676) (w 0x4c400a896482af 0x1d1400ac6ef0e72 0x18dc41488590e1a 0x14240ab84730c82)) (q (w 0x216400a41578a1a 0x11cc32086371052 0x1d14513815702c2 0xf5c281874b0e1a) (w 0x1d3c45783e307ca 0x55e01581b8802b 0x13a429089db1451 0xc0637785090e92)))) (q (q (q (w 0xc0425b8a231451 0x14243a484e90dde 0x140c3a5850d0e8e 0xc0600a846f0ea2) (w 0x195c0ef82b51469 0x70411c85ab0c9e 0x16242b6857103da 0x18ec44288030b0a)) (q (w 0x77e2a0846f0c72 0x1d3c38687450602 0x54284850d0a06 0xc060c98528802b) (w 0x164c2cc82bf142d 0x1d1c3a484e9140a 0x1d44368850d0a12 0x542168433086a))) (q (q (w 0xcec29185030e96 0xb44251401588d6 0x26ae2418a368c33 0x1d3408089db8bca) (w 0x148250bc5090e92 0x7bc0f14a2785ea 0x135419483b683df 0x14343a384831453)) (q (w 0xcec2848749142e 0x543a688af081e 0xb744174a3992b2 0x120c19484d4905f) (w 0xe1c161850d0e8e 0x543a68a1701d6 0x1d344ed85030e96 0x223400a85030e96)))))) (q (q (q (q (q (w 0x285e24189ce93b7 0x13a408082bf0bca 0x140c3a580150e9a 0x276c39f888306ea) (w 0xeda51dc88d1472 0xcec07582bd141a 0x220c1ba874d081e 0x276c39f8a3b111a)) (q (w 0x135200aca39002a 0x10cc50548838906 0xe1c29a4015802a 0x87c1b749db8aa2) (w 0x281415f82c10a42 0x14fc126856d095a 0x87e3a785990b26 0x1cda505c2930b2d))) (q (q (w 0x94e29583bf04a6 0x283608084b71011 0x202251cc9dd0555 0x25b416184b905d6) (w 0x7c41268551061e 0x16642c988991106 0xc6c2144a3b89d2 0xe5c4518a3d826a)) (q (w 0x283415f82d5139e 0x1d2451d84830202 0xe2c0754a3f8a12 0xb544514a418586) (w 0x12dc4e78809072e 0x18c1878a41057e 0x1b4451f88991106 0x120c51d8751087a)))) (q (q (q (w 0xb562848749085a 0x19d44298a2508e9 0x13a4502821f057e 0x10b4235833b0ea2) (w 0x28642b84a25915e 0x22f45004a198ada 0x191c0c98a190cda 0x1d142e886090c9a)) (q (w 0x10ec500c5150e76 0x1cfa51fc5090a82 0x1cfc521c3c1093e 0x97c51c4a45915e) (w 0x11d42b8828502c2 0x221431d866d0b0e 0x2914311887110ee 0x1cfc26f8a3f058e))) (q (q (w 0x1d3c3a68541115e 0x1d243a082d5144a 0x5428687470a12 0x15042848a009473) (w 0x28041638a429403 0x1d3421d88af0e7e 0x1d0416a8a250e9e 0x14343a385090e92)) (q (w 0x193450c42c7802a 0x277423a45d18ba2 0x19b42b684ad0a42 0xb1c43888770c76) (w 0x1d3451285411472 0x1d1c457874f05aa 0x1d0428487490a1a 0x28ec50242c7802a))))) (q (q (q (q (w 0xe8421c875109d2 0x1d1c2848749058e 0x10b400a87410a1a 0xb5609988a2858f) (w 0xe02163c2c712b1 0x2ee29485270176 0x15042e8866d117a 0x3aa1c0c8890c36)) (q (w 0x64a2e8c3911356 0xe0630483810c8e 0xc6c187880b13f5 0x1352326c423084e) (w 0x11fc4eec4eb061e 0xdd41c285270586 0x11d44e986b30c9a 0x19b433a88bd10a6))) (q (q (w 0xb7448784a893f7 0x109c18d81331146 0xd8c3494a018846 0x10a409186ef0916) (w 0x28041c282c3061e 0xb944fd856d095a 0x10ec2a086d10702 0x10b439d8745087a)) (q (w 0x1d242e8874d0772 0x1d1c281874b0a12 0x27fa1c0c7410a1a 0x13a44778a05075e) (w 0x1d4421c838093f7 0x1d2c3a485d113f6 0x143428185090e8e 0x10b400a87410e9e)))) (q (q (q (w 0x4d44514381858e 0x280621184290726 0x264a512c2910015 0x24ea4c9c9c701ea) (w 0xc6c16188a305a2 0x20bc50049c7861e 0x19344ff8393138e 0x143428487470e92)) (q (w 0x10b43a0843d0da2 0x19361f386b307ae 0x14243a589fb0e91 0x19343a8882f8a06) (w 0x1d04163842d0a46 0x19363a78381002a 0x1d324e3c39113f9 0xe041eb89c70c9a))) (q (q (w 0x543a0842d058e 0x28d415a8a18858f 0x142428681de8703 0x19d4429846e83bf) (w 0x77c3a884e9043e 0x1c343a285090e92 0x1d2c235874f0676 0x884155421f8a46)) (q (w 0xb1c281821e8c9b 0x7dc1498a1a843f 0x20403e85a893fb 0x94c033837d013a) (w 0x8d40e0864f0b56 0x14fc2b185711432 0x200c4fe89d10b2a 0x5cc2dd8877117a))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c32086370c76 0x1b44109836908de 0x113c17284b7144e 0x1d44274844710fe) (w 0x14240ef87470e92 0x1c3439d87450a1a 0x1cfc00a87410e9e 0x148c16385030e96)) (q (w 0xb942e64067843e 0x252c0f682390382 0x16142c4856d0ae2 0x1d1c3a7870d0e8a) (w 0x220c1878a4080fb 0x2064048a0d096e 0xef403e8375133d 0x18ec43b88851006))) (q (q (w 0x1d4423786370c72 0x120c39f833b1476 0x14243a48081058a 0x19c3a6850d0e8e) (w 0x1d0416385030e96 0xbac080407d802a 0x3aa0efc41d1106 0x20403e81df05d6)) (q (w 0x143428487470e92 0x19c3a685030e96 0x2ea033c0150e82 0x194c0c98a350572) (w 0x16942e7860d0c02 0x7b40e08239033a 0x16242c2856d0ae2 0x18ec45e88851006)))) (q (q (q (w 0x150423786370c72 0x1d341dc870d0e8a 0x1d1c28487490ba2 0x1f63a0874b0a1a) (w 0x12a40e181571071 0x21fc51382d1096e 0x1f43a8882f09d2 0x14243a387490ba2)) (q (w 0x1d2c3a0874f0a1a 0x242409a846880fb 0x70616883cc8103 0x19c163850300f9) (w 0x21342384067802a 0xafc075407d8b12 0x8a446f41df942e 0x4d43688739051e))) (q (q (w 0xc6c39b842b0246 0xf5c4eb85ed1146 0x214405d421f8a82 0x195430d8193146a) (w 0x2ee30488890c8e 0x1bbc1b4816d0d25 0x149c332885308e6 0xc8c1618a3708fe)) (q (w 0x87c1ba83850176 0xf9439d87450996 0x14543a083e307ba 0x1d3444684930a82) (w 0xafc04040bb8bca 0xe44075831b057a 0x275c2f688a3111a 0x160405d8391138e))))) (q (q (q (q (w 0x22bc1eb82c708d6 0x1d3c03380150e82 0x12a40e181b88103 0xb4425b8a271276) (w 0x13a44fd887f0896 0x16640f881e28177 0xbac33983ce843f 0x281210fc21f10fe)) (q (w 0xc6c10f8385083a 0x121c26a84d7061e 0xf5c44684e90176 0x19c1f386b3115e) (w 0x1d4400a87410e9e 0xb442f240bb8102 0xe444e383cd10fe 0xf5c04087510176))) (q (q (w 0x19c00a8741115e 0xaf427e401592b2 0x220c26e810103ea 0x90c11840678906) (w 0x12ac17784a48103 0x87e4d384708177 0xeda11ac2930b29 0xae624188830656)) (q (w 0xf32163c2dd07a5 0x21540ac42ef85d6 0x173617982ee86fb 0x16522e8c26704b1) (w 0x3cc451460d8a5e 0x18341db461b81ea 0x10a4066839a8c1b 0x110418789cb0ca7)))) (q (q (q (w 0x128c3a346558582 0x77c17f8a2a8ce7 0xfa423e41df80ce 0xd94181482f925a) (w 0x11fc293430386be 0xd941af82a691bf 0xafc1758a309297 0x269e07089e4933f)) (q (w 0x256400a83030e85 0xc0e0c98526802b 0x272e2e2889b13d5 0x25624e8c4f51409) (w 0x2f406f494b9296 0x105a05ec11f0242 0x112416140df934e 0xcdc4f349a7889a))) (q (q (w 0xb0a4ebc4d509ba 0x21342c549e787ea 0x213621e828f08e6 0x1294251802f0371) (w 0x27ee1eb847493d7 0x15fc4fec2730d65 0x17ce27485f2941b 0x12d44dc83a91245)) (q (w 0x109c21488411433 0x28ae4da89ea9437 0xfac211830f0585 0x28ac49b82ed078a) (w 0x28e625184a5005e 0x14840e5821906dd 0x156c21184d10433 0x15fc50c82bf0582)))))) (q (q (q (q (q (w 0x12d451c89b91246 0x134411085209477 0xe944f3839a947f 0xd8c51f8423019a) (w 0x28ec1eb848b0d26 0x12d450d81231472 0x143428187470e96 0x122e3a180150676)) (q (w 0xb0a4f3c4eb09a9 0x1bba50dc3f507d6 0x78a245c7410916 0x13742798a3980be) (w 0x12ec25144f389aa 0x186625d86189477 0x28fe21c83d908dd 0x26de25182ed136d))) (q (q (w 0x290e20283ff0585 0x26a61ba89a91349 0x12d44dc83b11245 0xeb419887f6948b) (w 0x54522ca45148f 0xafc25f89229493 0x292652485e49497 0x11244d384bb1245)) (q (w 0x2562526c1670da2 0x108a245c48b1492 0x22d42cc46538ca6 0x156450e48b589e2) (w 0x23bc25a85990a42 0x544ac8a1d89d2 0x22d451c84dc9493 0x9cc2bf4a398852)))) (q (q (q (w 0x122c52485e4949f 0x72c10b896c9493 0x16344ac8a270397 0x12ec2bc857f0ab2) (w 0x291c2f2801510fe 0x122e3a0848b1492 0x109a524c4b51455 0x7140dc4a518266)) (q (w 0xf4c253802b14a7 0x122e245888c894f 0x258a52ac30f12fd 0x248a52bc16b01ca) (w 0x122a52cc2bf05ea 0x13b44b6448b9296 0x15fc2ad821904ea 0x12d44dc8a4b1246))) (q (q (w 0x143428187470e96 0x12d44914a5b8676 0x296c3a3874b0582 0x5452dc50d0a06) (w 0x10cc50f83df0d66 0x1d0c3a6848b0ea2 0x297e429847294bb 0x137c2c28a618d0a)) (q (w 0x14fc2ad82c10432 0x26e44e989230afe 0x1d2c3598a33096a 0x14342818a5b0e8e) (w 0x1cfc3a887430676 0x1d0c3a8843314ba 0x86600a848b081e 0x159206fc0df02b1))))) (q (q (q (q (w 0xa742cc424d849a 0x260a52dc4f11247 0x15640e549838326 0x12d44dc85210afe) (w 0x8644ac801509d2 0x866138857e8397 0x17924acc55912d9 0xb0415341cb8396)) (q (w 0x140c45042a7857e 0x121c26a48a18a1a 0x298e450801494bb 0x25b20e5c94b0395) (w 0x2232532c29b053a 0x11430141cb8396 0xd0c04e803105ce 0xde41bf89b1013e))) (q (q (w 0x1cec3a28977082a 0x5d450d83230e1a 0x287c39f83f90d66 0x19042dd80150e9a) (w 0x11bc31b88590c2e 0x72c1eb848b0866 0xb9e1bc89ba808b 0xc121a1c82509a9)) (q (w 0x149c2968545016e 0x11fc1a140b785ce 0xcc1738417016e 0x11419f809f0062) (w 0x5d42dd8859117a 0x11bc34986410c6e 0x13ac29083630426 0x1c343a285090e92)))) (q (q (q (w 0x286c281874b096a 0x1cfc1fc86b307d6 0x122c21983d7143e 0xc60e580150e9a) (w 0x10b421a8a5b0da1 0x1d2c5238a1c8067 0x1d440e580150a06 0xc63a1888d0062)) (q (w 0x1792022c9d308e1 0x3aa018c94b0062 0x120c17689b7078a 0x120c515409f9012) (w 0x40443f89bc816f 0x165c53286d08397 0x25b2173c42d086a 0x8c2182c245052e))) (q (q (w 0x14e41a1c23d0196 0x38c0ac43798af6 0xcdc196842286ff 0x16ee22589bc8917) (w 0x180e1c8848b1435 0x179230bc3310585 0x2234450833b013e 0x16ea04fc031002a)) (q (w 0x27022ddca1b0c06 0x2dc3a446038866 0x540188a630a12 0x161200ac5e5013e) (w 0x1bc0564031924e 0x179627b8594813f 0x1862387c70f0a69 0x20cc39c46198906))))))) (q (q (q (q (q (q (w 0x20a441a80790dde 0x1a4c32082d702ea 0xd3c1a8846f0ff6 0x286c1fc83eb0d66) (w 0x209600a873d07ae 0x14b407382790321 0xffc2a3849d0d66 0xb0c2c2858b0596)) (q (w 0xad419386110bc6 0x15242d485a70646 0x105c00d80b3009a 0x22141de83bf082a) (w 0x18e443b8859117a 0xdec0c8c46f0c6e 0x1c3439d88250e7e 0xbe43a683d7002a))) (q (q (w 0x261437745e38996 0x48c414834b111b 0x20842148641078a 0x1acc52389d308de) (w 0x1cf418a83d707f2 0xb043294927802a 0x194a4a5c62b13ae 0x249c5238821074a)) (q (w 0x178c493c741062a 0x178e3a880150e7a 0x141c45584b50e8d 0x1d0c2f189858e92) (w 0x26c627582c28bc7 0x1cfc1bd82f30321 0x54386873b104a 0x646265874d07ae)))) (q (q (q (w 0xdd421581231079 0x18dc4148877077a 0x209603c84710c82 0x5439e8191124d) (w 0x20f616b84a28323 0xef4493c8770c05 0x26724ddc75106f6 0x1094161812307fe)) (q (w 0xdd4523834f068a 0x18dc4148877077a 0xbcc1eb84710c82 0x267600a873d058a) (w 0x1a4c1ff81750d65 0x26741a7835d0586 0xb1439f89bb0e82 0x1d1c17984a3107a))) (q (q (w 0x1d2424485071156 0x5439e85e30322 0x1d441eb874d0e86 0x178e1d288208323) (w 0x20d445a84b309b5 0xccc3fd88ab05ae 0xfac523834f0652 0x64400a873d1436)) (q (w 0x105c53286308967 0x18dc3fd8859097a 0x291c23788ef0b2e 0x18c61eb8575130a) (w 0xebc24988ef0ff5 0xc8c15a82c30596 0x19ca45ac4cb0a92 0x1d2424486738a0e))))) (q (q (q (q (w 0x2cc2d48611116a 0x105c162801b009a 0x21641de83bf082a 0x291c237863710ee) (w 0x1cfc1bd863105e6 0x54386873b0966 0x6441eb874d0e86 0x20a444688348967)) (q (w 0x274c1e284710c82 0x21bc35984230246 0xfe41f5844b0612 0xf5c00a873d1436) (w 0x22d618486528c63 0x10141ff887f0586 0x13e428c8672880b 0x7fc3a48489068a))) (q (q (w 0x24cc2cb88210846 0x102416083af074a 0x18c420282f3148e 0x5439e84b30e82) (w 0xb2a0c8c1910e86 0x16a42a48611056a 0x6c02680b38166 0xefc1de8415082e)) (q (w 0x18dc43b8859056b 0x7d40f1440588de 0x18c64cb80de8967 0x27ca339c5570989) (w 0xafc339499d88b6 0x141c41e87468ce7 0x26ee3a48489130a 0xb0a4e0c0910695)))) (q (q (q (w 0xd144bf4a1d8752 0x25fe4cf8a310586 0x12f41e981570955 0x228a50fc2d7107a) (w 0x19fa531c0930122 0xbfc18c84151326 0x26e445c8a630696 0x28c41e983a90712)) (q (w 0x1d0c31f82d706ea 0x944004993881e 0x105417f834b09b2 0x20061e683d306ea) (w 0x2006400834509a9 0x1cf4239863710b2 0x14644cd8a67802a 0x5439e835d0d26))) (q (q (w 0x18e426f8a2e94d3 0x2832517c47314ce 0x15e429f8a2f13a6 0x121c3fd835d14d2) (w 0x1d0c00a873d1326 0xa7c2be4a0d8322 0x25fc27485570b2a 0x283424387fb0ea2)) (q (w 0x64420789bb1326 0xc1a4bfc0150e7a 0x15f2309c8890c26 0x283629f899384e6) (w 0x29a63a88a678b0a 0x149c29682370921 0x184c1938a668923 0x28342934a6b8d66)))))) (q (q (q (q (q (w 0x1d2c2718a66941b 0x138c0184a67896a 0x181c3048a670ba6 0x19f450681930c8e) (w 0x1d1431788590cc6 0xf6c51f84930e76 0xc623783df0d66 0x260a022c3df0089)) (q (w 0x1d2c2e989b90c0e 0x13c42ca44e38926 0xc164df830509e3 0x19a432381930921) (w 0x2ca248c2bb0c12 0x1341de83bf0036 0x18261ef8a6a8167 0x13405983db07b2))) (q (q (w 0x21644428415082e 0x1d1431b863910ee 0xdec3a1870d0e76 0x277a334c7510926) (w 0x46c09080e10146 0xdcc139857d076a 0x21dc45e84e30a2a 0xc9c1618a690cfa)) (q (w 0xbfc02686130646 0xf7c20a84170d66 0x11bc018816107b6 0x29643348a3f08e6) (w 0x1d0c39d87450ea2 0xc63a6837b0e7a 0x12ec2bc89f11455 0x1244191899d0586)))) (q (q (q (w 0x16741ed83d90da2 0x22f420a84170166 0x1cec3a2887710b2 0x132c1bd85690e1a) (w 0x293a051c5810926 0xc8c4ce82c30976 0x1342ce86130da2 0x1cec3a28415082e)) (q (w 0x155c4c943b58996 0x11fc51582f50586 0x198c2488a0d0646 0xf6435983b50c5e) (w 0x18dc237804507b6 0x124c01885810146 0xdec2b4873b0e8a 0x544bf873f0e9a))) (q (q (w 0xc626587430322 0x1ce2022c31903c5 0x184c193858b04f2 0x1d1424e82c90a5a) (w 0xb0c1d084cb0e76 0x13439e8355069e 0xef41ed86088147 0x105420b804d0146)) (q (w 0x21dc42c88bd110a 0x1cec3a286370c72 0xb0c1d084cb06f6 0x13639e8355069e) (w 0x21643a885f30829 0x266c2398637009a 0x121c3fd835d0d26 0x1d341bd80310e8e))))) (q (q (q (q (w 0x5439e897f0e7e 0x1d1a018c7430322 0x12244c285071456 0xc60c880310e92) (w 0x1bbc0b6881908e5 0xd2c03c8a630d26 0x38400a873d062a 0x1342448a1e809b)) (q (w 0x18fc16b839307a6 0x28e00a873d0e7e 0x9e643f89f30ca5 0xb261d883a91041) (w 0x10ac09189a50ddd 0x1e441643a1862a 0x1bbc078815d0786 0xc5439b83a106ea))) (q (q (w 0x190441480150e7a 0x1bba1d0c63710ee 0x12841a543b5949a 0x22e4315857914c6) (w 0x286416083a9071a 0xed61da88210ca6 0x28c18a83b90742 0x1d043a180150e7a)) (q (w 0x294a1d0c1910062 0x12ec1a5857f004e 0x11ca248c2cf12a6 0x124413c83a1076a) (w 0xee400a873d062a 0x64401887410146 0x261451540a38e86 0xed645682c28743)))) (q (q (q (w 0x21fc1da82c11169 0x122451584bb096a 0x28c24483a08923 0xec44ff40a38322) (w 0x22dc52c881d0586 0xbd42bc43a18666 0x28e443f849d8b1a 0x135426e81f50742)) (q (w 0x1cf439f89bb062a 0x20721d0c741002a 0x296445b82c30592 0x127413c44e38666) (w 0x13740fa84e31472 0x1a44243831509aa 0x1d1c24383a10772 0x1cf401887410146))) (q (q (w 0x1bba018c191002a 0xc544a540a382ba 0x9e6091888c8323 0x28a1d0c9a70851) (w 0x6c165449d81c2 0x161200dc3bf077a 0x138e2a0856d0a2e 0x281224ec0790939)) (q (w 0xd2a2cec2c309de 0xf5426889d3093a 0xb5c41183ed0d66 0xdec15a449d874a) (w 0x24cc24e873f056b 0x200c27187510b3a 0x20a443b8859110a 0x190431b86390c76)))))))) (q (q (q (q (q (q (q (w 0xf5c1798a4708de 0x132c3a7870d0e76 0x1d2c3a680150e7a 0x125c4bd449d8926) (w 0x298c1a582ff09a2 0x22e41d3838908fe 0x28cc1ba8a311046 0x1d343a7863f05ae)) (q (w 0xdec20245f38e82 0x12742f9873f115e 0x1cf4386873b0926 0x132c0188743002a) (w 0x10163fd874d0e82 0x1d421c0c5410701 0x192c328838111de 0xebc44288030a26))) (q (q (w 0x11bc16186390c76 0xf5c1798a47069e 0x145426580150e7a 0xc9c51a449d8926) (w 0x25ec33186830b0a 0x194430381930a4e 0x1d442a085130ba6 0xdd41d383a911de)) (q (w 0xb5c24e863f1462 0x5439e84cb0926 0xc9e28a874d0e82 0x1d442a088db0e6d) (w 0xebc35988ef13a6 0x291c1a782c31016 0x5439e874f05e6 0xb34518449d8e9a)))) (q (q (q (w 0x150451745f3857e 0x1d4427488008c13 0x11cc31b88590c12 0x12741ae86931336) (w 0x1cf43a78327090e 0xc9e3a68741002a 0x180c43b88bd13f1 0xc0a24ec37b0a82)) (q (w 0x180c2e988bd0c0e 0xdec28a8541093a 0xbfc2498a5c8607 0x21644bc84150166) (w 0x1a4c31b899b10ee 0x1d44274835d08de 0x1cfc457837b0606 0x1cec3a08405064e))) (q (q (w 0xc43a787430e1a 0x5439e84cb0e9a 0x18dc23f85b48167 0x280c237882306ea) (w 0x1fec16b82f3148e 0x150400a873d07ae 0x132181c74f0e9a 0xb5c31f83d30726)) (q (w 0x1fec193c0150e7a 0xe942ce43038606 0x10161798a471042 0x20e41e680c90099) (w 0x121c51c887f059a 0xc0c3a88405064e 0x13600a873d062a 0x138a181c3ad0bc5))))) (q (q (q (q (w 0x18e431d88851006 0x10163a5874d08de 0x22e41de8a631059 0x10a42ce8375019a) (w 0x127618a887f1042 0x266403c83bb0145 0xd2c349899b104a 0x21dc24e82cf06ae)) (q (w 0x11bc32086371052 0x22bc20287510e7e 0x1d3c00a873d062a 0x1343fd87430062) (w 0x13605980310e86 0xd3c181880b100d 0x5439e8743064e 0xd744d184728147))) (q (q (w 0x15042c2868510a6 0x135426f84e90ea2 0x1d3c3a180a3090e 0x2cc18a874d0062) (w 0x28e02680150e7a 0xe043a8887f11dd 0x200c289864b0ca2 0x18e431d82c9110a)) (q (w 0xd3c1aa846f0586 0x1cf4265874d0926 0x212a193c515002a 0x137c27487510a82) (w 0x22bc193848709aa 0x2cc18a804d0146 0x1d34018874f0e86 0x22e2026c0150e7a)))) (q (q (q (w 0x18fc518838914c6 0x3840ae40a385ae 0xb0c1c486ef12ea 0x2ce03c835114c6) (w 0xf9c1e9861b0d65 0xc2c4f3432787ae 0xc5413c84288703 0xef4446882c8713)) (q (w 0x208421483750246 0x9c0dc43bb862a 0x24cc4cd8630880b 0x15b42a087510dde) (w 0x5439e883d095a 0x18ec41488591006 0x1d0c23786410c6e 0x14643a0874d0e9e))) (q (q (w 0xd3c161835d0d26 0xbd401882d71046 0x1cf40268489107a 0xc0dc449d802a) (w 0x24cc3a844e3864e 0x15b41c285410c7e 0x14641a788030586 0xbd423788230c76)) (q (w 0x12b40e484e3093a 0x1d0c16b883d0956 0x12243a680310e9e 0x127600a873d009a) (w 0x128c1a581c90809 0x105416282ff0956 0x18dc43b8859077a 0x1cf43a0837b08de)))))) (q (q (q (q (q (w 0x21fc3a84513802a 0x14642b68541092e 0x15042c44497895a 0xb1424f89cc8a2b) (w 0x22ac1aa84970946 0x144c237863b1006 0x1d0c24e873f115e 0x13424480310e9e)) (q (w 0xc600a873d0e9a 0x268a24ec2f51045 0xc4344451386ba 0xafc2304031809a) (w 0x1676078815c809b 0x16d6368844f1425 0x20222e9c1011459 0xdd407584bb059e))) (q (q (w 0xbfc18a8741082a 0x1cf43fd85e380ce 0x18dc42c8031002a 0x181e16680ea8c07) (w 0x3ac304c38f0585 0x184e16d82cf1146 0x22ac3a1860308dd 0xc2c44146038e9e)) (q (w 0x18644ed81010586 0x1cac4de46198906 0x12ec0e581010e1e 0x1cfc1de82c51012) (w 0x120c4aa83750c32 0x18dc43b87fb0a96 0xc120e5c0150e7a 0x11ba182c57d03a2)))) (q (q (q (w 0x24f416141cb8396 0x1acc1a8835707f2 0x186e4cd89d30d26 0x22aa2dac1670b69) (w 0x1d0c3a786030396 0x127440441cb8062 0x1cf424ec2d70906 0x72c2b488ab002a)) (q (w 0x27140ef46038062 0xc5403341df9156 0x1d0431cc8ab0c63 0x5439e81df0c97) (w 0x1d0c01881cb0ad2 0x127445541df8ff6 0xafc46b83bc8ca3 0x19a629a870f06ea))) (q (q (w 0x12b440482cf0ba5 0x200c334853f0ada 0x18dc31d887710b2 0x15a439f80150e7a) (w 0x22ac2378483081e 0xb3c17a88088ba7 0x22ac2418a551482 0x180c2e987410cd3)) (q (w 0x72c3a180150e7a 0x72e3fd803103be 0x18dc42c85e31155 0x77e00a873d0e9e) (w 0x95a2e9c61b08e5 0x8439b811d04be 0x228c112849b0056 0xeac1c7872f0c66))))) (q (q (q (q (w 0x3ac08082c3145a 0x202425584bb035a 0xc2c18c87410c26 0x22ac24180670c62) (w 0x174c39f83df0d66 0xf5c00a873d03be 0x153429a40678e9e 0x174e30383cc83bf)) (q (w 0x178e1ab83511481 0xc43a180670ff5 0x152c18240678396 0x72c1eb803100ce) (w 0x22ba033c8ab0e9e 0x5439e85690ca2 0x1d0c0e580670ff6 0xd3c50d40678062))) (q (q (w 0x12a20e5c0150e7a 0x15ec162825f1206 0x1024073854d0782 0x126c39b873f0d66) (w 0xc1631b88770c82 0xffc301c34f0585 0x5439e8471060a 0xc425a87430396)) (q (w 0x1cf4179851300ce 0x72e0338743002a 0xd5407583a50c05 0x1d1c00a873d0d22) (w 0x181e1a788d8860b 0x19c01881cb0609 0x18fc297883c8397 0x180a182c4b51372)))) (q (q (q (w 0x1a441aa85d3070e 0xc1618285d38e8e 0x5439e80670062 0x12d405b46038396) (w 0x18dc1ba8620816f 0x1cf41aa846f01d6 0x19ea309c73f002a 0x1d241a788d91252)) (q (w 0x1cf40e586030c26 0x19c0188743002a 0x180e1c386068397 0x1cf43a783d70609) (w 0x15344c94305802a 0x1acc1a783550586 0xf5c182873f07be 0x1cf401887430396))) (q (q (w 0x72e033874f002a 0x13a417989330585 0xb0c1c380ea860b 0x3844b286ee8c27) (w 0x174439b461b92ea 0x1214112897501c2 0xebc24d85350a72 0x184c32086b3070e)) (q (w 0xd54237880b0586 0x19c0188743069e 0xf5c0e580150e7a 0xaf416084068ba3) (w 0x188607889648c27 0x18c6377849f12c9 0x109c09187310ddd 0x194431887408ca3))))))) (q (q (q (q (w 0xe94414899b0e72 0x11bc34984070c82 0x1cfc1ae8355148e 0x19c3a183d70ba2) (w 0x72c2b480150e7a 0x180e301863e8ba3 0x174e00a873d0ba6 0x109a318c4b912bd)) (q (w 0x1d043688375134e 0x18844b783bf0246 0x1bbc24f89a50e72 0x21dc32088290e6e) (w 0x266c23786518c6e 0x5439e835d0d26 0x15a62b488af0e7e 0x15a400a83550e79))) (q (q (w 0xc43a185d10ba6 0x289a018c1cb00ce 0xcac32f406789d2 0x21dc42c82b48397) (w 0x181a15ac4710c6e 0x12d441e432b9252 0x1746409856c8ad3 0x20f425584b909c5)) (q (w 0x20a41c444e385ae 0x11d416c86410696 0x1b4421683151402 0xc42198741087a) (w 0x22ac00a873d0e86 0x121c279862a8ba7 0xb641a58025058e 0x13ce18a84291402)))) (w 0x10b42e983d71156 0x10cc3a0843d0da2 0x1cf43a180310ea2 0x5d3802a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,647214),(13,846849518089030855946956030024),(24,15033139246),(25,76473228839516006880337966),(34,1058459725510049963),(38,8265136760399987286172),(51,1139543212648112304),(62,37783211944482009621430304),(64,16443138194),(79,53199119357155448965939336),(81,40214015222794587595739329019237228590),(89,5801341139929928244068400822075424),(91,9187573055923731357912),(93,127008761258150),(94,534854176828936409132123234440),(110,544757697290793403921059741836),(111,7018421889855875977725857430233114),(117,1094503916161794094),(128,1094505017351143470),(156,14631010459),(157,3383607),(171,11275657367),(196,8855450578560132645025),(197,80273610948643),(199,10994736874783114616842),(200,623994928667413969166757707983),(201,194620672491619),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(213,1090000867430719627),(218,10847144907794660253702),(219,623993417178057513059625566343),(220,11275657350),(221,15436406918),(224,1040450275608510665),(229,121510196502728),(231,900821639964467334),(232,136905573990569),(238,94905289007684416478355482),(239,1121529913046376658),(241,11544125578),(247,11879669898),(268,136904768684201),(271,29319845722928921511723030),(277,13429734148749316948012),(278,11289920815357093109778),(280,12081062034),(281,16241811602),(282,139104597409973),(293,121508719665298),(294,1135041812513849533),(297,7505338339401081173294314707951662),(316,1288114715176058912),(337,139104597278881),(339,15101239342),(346,1282437145588709876344517400990511179273355296),(348,73450951463264434129682638),(349,14794739153262386675778),(355,1040450275608019079),(356,1103511116020621519),(357,12027736546106405347334),(362,8080381054647694049326),(368,8486475169637500305608),(369,8486466158039661658246),(371,76473560858391335515414574),(375,118761685926089),(384,111838699131638170830815282),(385,1058466323519676623),(386,1139543212648243404),(387,12175328513094859710474),(399,8634067138824709456076),(403,64987068336502782663794734),(405,9187573055923462799567),(417,12416606363),(444,9187577560622668857499),(446,3579082699059637731350),(447,10551785325735635533849),(448,1085496717980852429),(449,12470512453668838203410),(452,708172734980693671265960312864),(464,986399382491603098),(474,76473745650166570851860680),(475,8707921672962785788108),(477,56830298170850115409192732340049526816),(512,136904298930380),(513,123709622419609),(514,11275657359),(561,3579082699059637731342),(562,1139544312227045589),(571,12987052816778924392473),(576,1621353595046060072),(578,15705358563),(579,16242229475),(580,16242262243),(581,130306826453197),(582,118211795427475),(584,5132066197012082939999040422199503),(587,7626782768499973199939555717480494),(589,3547447),(590,74962367014719950362960079),(591,5838848023),(595,70126220951342823417364665),(601,15906201738),(610,9187577558973267247304),(624,14020088508102268911676),(625,4888632711090444258348184262877230),(627,8855450584058294812829),(632,1139544861915447469),(633,343044839871538668070102700535959031881774),(649,1085481316159701025),(650,14020088512500852293692),(676,262466865186225991416331452422),(692,9187564043226314367183),(718,10551929453568162258958),(719,14351864145614343323654),(720,14499438098204019736582),(721,14647012050793696149510),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481903),(728,3514655),(729,3547451),(730,76473561088074913356718111),(732,3514641),(733,9335174031209609765079),(736,3547417),(737,139103322103961),(740,1121530462063755417),(741,626471110239484295984830455961),(742,14430126281),(743,14647165183078376472610),(744,4464634540575601393696),(745,76171255940840383729483808),(746,15052993570294320398402),(748,3350827),(749,1364621477110235174),(750,2810167),(751,3547439),(752,3186995),(753,8966176086145690116142),(754,1139544862318100653),(756,990912328639307915),(758,118761685926023),(759,11548112178695171801122),(761,8929206035155875651785),(762,3416379),(766,13872496542762679066649),(767,80273610948638),(768,3187043),(769,8966203114341128659151),(770,3187015),(771,16174973135),(772,1094490721619607699),(773,55616491349509745386070151),(774,5132051339918259620950751416254652),(777,1117015867454570701),(779,14832795848),(780,626472924476849522508379578414),(781,5801341139930038956028348019884064),(783,1035908187906162790),(784,86441553801713007995387935),(786,1544788004676763680),(787,3514711),(790,2842911),(792,132506990731433),(794,1089951383434608754),(796,76171292834332379709038638),(798,8670983144970466771151),(799,1040450275608510671),(801,1080944184179867760),(802,702641815480746012),(805,76171292834332378902773806),(806,1085470876638642321),(808,13024302084348768010272),(809,8929215044004330766538),(810,8929282601297611768013),(812,1116972981198831736),(813,1053922586415644778),(814,132503030816906),(816,3416435),(817,3449203),(820,76473524289236037002715182),(821,1121530462130823314),(823,12416606354),(824,103915862712458),(825,9335174029561080512725),(828,11585118278274758623261),(829,15435915310),(831,190771777732640),(832,10470252679),(840,15704317998),(856,684627416971264024),(871,269902967976462551764787347462),(886,810746350761476242),(903,9003105606939157643476),(905,80273610948662),(907,80273610948666),(909,927821796849270862),(911,963869287847886934),(913,981864992377716826),(914,1008886590141939808),(915,86441553801710807428620317),(917,133605831188693),(919,133605831123122),(921,15705317583),(922,1135006073687965820),(1017,1094495120471548102),(1018,15436726385),(1019,14564360396),(1020,113813011112078),(1021,1966310),(1022,3383583),(1023,9150666047626010296409),(1025,3449209),(1026,1008859099196284955),(1028,1094503917638443206),(1029,119311441690777),(1030,3088671),(1031,26599578134303431016497166),(1032,3088737),(1033,207264452116512),(1034,1035947767907999771),(1035,2892063),(1037,3088695),(1039,3383611),(1040,1058466873409683663),(1041,9150666051479267770566),(1043,14228775057),(1044,3547423),(1045,8855419025868775497821),(1047,1085491220020125856),(1048,16108011627),(1049,10551947470165694996494),(1050,977397681265098894),(1051,7637848342013284106256),(1052,14430052502),(1053,10551974489564368805902),(1054,1044962122311327951),(1055,9335043381186522202252),(1056,14564352203),(1057,1013430877135569050),(1058,1121523864993988761),(1059,1139547611231568050),(1060,1139543212648317130),(1062,4612172460517417549853),(1063,7969714099905478328377),(1064,3121523),(1065,3514721),(1066,157786428899360),(1067,14228742344),(1068,3383643),(1069,2892123),(1070,2842939),(1071,2580767),(1072,1134987379708313724),(1073,123709890977999),(1074,1139534415280070816),(1075,15101231311),(1076,123709622444185),(1077,1139534414675706009),(1078,139103322218696),(1079,1139531116141191322),(1080,3449175),(1081,2810143),(1082,26599578080272879938953242),(1083,3383639),(1084,3088727),(1085,2547999),(1086,1292563332980850710),(1087,139103053766856),(1088,1117015867252219958),(1089,1094504467595583690),(1090,3416445),(1091,9187451414198067822728),(1092,14315123807345938333762),(1093,16107814942),(1094,1288108111596617754),(1095,1139547611231617208),(1096,75264635363109005894017224),(1097,1400652473420890154),(1098,18136064257745605194104854),(1099,1139547611231699122),(1100,1094504467595583658),(1101,3416411),(1102,2842967),(1103,9187528005075795230806),(1104,136904834670638),(1105,80273610948654),(1106,12685041810),(1107,9150670557827942449320),(1108,16108044391),(1109,1966314),(1111,1117010361842343982),(1112,15705309280),(1113,9298167939323382202461),(1114,73148129640483477639520461),(1115,138554573168812),(1116,131956429463696),(1117,3039547),(1118,3383667),(1119,8080646800016091431062),(1120,2842935),(1121,1697910392007360544),(1122,1135043461982617789),(1123,2028404384168011861222355525255174),(1124,1693481561117065272),(1125,299616551934913580619228512281),(1126,1135043453391888414),(1127,3088755),(1128,977373487780929670),(1129,13651153631026661179442),(1130,36573843362457421347078166),(1132,132505379922124),(1134,3121467),(1135,1666456664482406482),(1136,1058466322848465038),(1137,72846488503903778604712080),(1138,129207784038539),(1139,1139543212648317098),(1140,111834973429807369564209202),(1141,139104060407925),(1142,139102985822269),(1143,1139544862318485724),(1144,13651108582383788974135),(1145,1139531116342493384),(1146,7933045819780329840787),(1147,139104060407989),(1148,11585073225236054728730),(1149,1103514963975757970),(1150,1139545411738575036),(1151,9298086821201158496334),(1152,1058466323049865370),(1154,8302003222551797006486),(1155,972895730905194646),(1156,1094495120404332698),(1157,1040449725315760270),(1158,1013431426891808968),(1159,118211594215559),(1160,121510599164104),(1161,995413729243398294),(1162,121510464995478),(1163,134704738697416),(1164,134704738697353),(1165,123709622509772),(1166,968389382498336903),(1167,8080646800015419990166),(1168,119311240364231),(1169,1139540462862180509),(1170,123709890977992),(1171,1544803398175121496),(1172,9187573055923462799573),(1173,8302007728900605739158),(1174,16175079636),(1175,123709555318944),(1176,123709823721632),(1178,15975290228387871080479),(1179,977398780709625990),(1180,1094495120471548054),(1181,968386083359498375),(1183,1094498968963555482),(1184,118211594494102),(1185,79168461332495),(1186,1292586425544015904),(1187,29319845722898681519357974),(1188,120410617782426),(1190,10551929440373620023313),(1191,27808651491856696322809878),(1192,2332704912893443004169322554933270),(1193,15503794342),(1195,16926990841650492131688462),(1196,9335174032305966874670),(1197,262474119589653374185372729350),(1198,1135037413930541228),(1199,132506990739625),(1200,188572754444320),(1201,3579064714900315308054),(1202,10551947470165694996502),(1203,10552186158197166563350),(1204,157786428866592),(1205,3579064684661128249358),(1206,98967590600750),(1207,10551803340134145040406),(1208,64987548258139110620332170),(1209,5756068777307792465944),(1210,1040449725517127830),(1211,12765709902292852490266),(1212,29319845736440270149648410),(1213,35063091961364546388115530),(1214,134156727500883),(1216,1139544861244621016),(1219,1292563883072307222),(1220,16926990841650492131721238),(1221,15906537672),(1222,1589819052812550190),(1223,3579064684661128249366),(1224,1085494518957285542),(1226,86441553801698162977775641),(1227,50030866325531),(1229,53329401225233),(1230,76473745627638676640210990),(1231,1089990971088363721),(1232,9187573055923462873301),(1233,79171347136545),(1234,10551929453568162258970),(1235,121510733349021),(1236,708168201471382084932696539167),(1237,8966203116541158547657),(1238,968389382498762887),(1239,70126220951341723301773511),(1240,1085497818096500936),(1241,11437373169657520209951),(1242,1121523315976634537),(1243,8560329705974532849870),(1244,1121530463808970968),(1246,1139547611231781084),(1247,136901614207022),(1248,932356186828841099),(1249,14610325769466728251436),(1251,8966108532151884111918),(1252,53329401225245),(1253,10588994098295986184221),(1255,9298276039463033012434),(1256,76473708765689470978261197),(1257,53329401225241),(1258,1292583676697788442),(1259,9298240006267967611082),(1260,123709823844509),(1261,1139544311555875029),(1262,1085496717980950733),(1264,3514715),(1265,10551947463018869415958),(1266,118761685434451),(1268,76171182140359338062610634),(1269,127558852821160),(1270,1139545411738632373),(1271,91819019985034),(1273,76473745627640875865251886),(1274,76473450479738995181469900),(1275,13651113095330674655303),(1277,193528609906720),(1278,136901613174808),(1279,8117553799512282800174),(1283,3039579),(1284,968389378673074311),(1285,139104597278901),(1287,139104060407965),(1288,76473450344560079470813230),(1289,139104597278877),(1290,9335146996966455050397),(1291,76171477315286115515269330),(1292,76171514204273961841918163),(1293,136903762043084),(1294,134704336044232),(1296,139103053611165),(1297,76473265854601341083852831),(1298,851274898848587915),(1299,132506990485680),(1300,1062978719844090062),(1301,1121523866068074712),(1304,8929206035155875692742),(1305,8929264583050610270409),(1307,1085494518957662409),(1308,9335110971469044867274),(1309,1121523315976511686),(1310,1058466873409249419),(1312,8966176086145489240110),(1313,136903761952921),(1314,9298280542513911357661),(1315,1810649),(1316,1121528813870399704),(1317,9298280542513911234761),(1319,136904768684185),(1320,990912328638898323),(1322,1139539913509396685),(1323,3579064714900315299865),(1324,1135044011537137865),(1325,1139539913106366621),(1327,235851754471456),(1328,209463475404832),(1329,932325396946477102),(1330,1139514620849135662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259793,get4 s2259793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c53182db0695 0x121c06681351172 0xc540c884290ca6 0x174c45581919042) (w 0x1d0421680150e7a 0xc421e86d10866 0xeea2e9c7510e86 0x190431b882910ee)) (q (w 0xc4216874308ea 0x78a1ddc0150e7a 0x121c26a84dd09da 0x1cfc1dd88af1372) (w 0x4d41c282c90606 0xd3c1aa84290586 0x1b442168821062a 0xc42198741087a))) (q (q (w 0x18ae00a873d0e86 0x12b43a785410ba1 0x1d0c33d883d0ad2 0x1cf439f87490ea2) (w 0x138c3a7465f802a 0x1cfc32f867b0ad2 0x1d2400a873d0e86 0x290c1ff88b489c7)) (q (w 0xb144b180e50d66 0x122425a84a31456 0x18dc23a45698772 0x17a416a84268cbf) (w 0x128c12982db06ea 0x94e2b68571095a 0x94a16ac85308e9 0x10f4368842d1026)))) (q (q (q (w 0x5439e84330e82 0x150432f88bd10ee 0x15a43a787430062 0xc42198741085a) (w 0x138c00a873d0e86 0x174c3a8862b0912 0x18ac3a4867b0e9a 0x27aa129c5d30ea2)) (q (w 0x292433d4569896a 0xee412983d7115e 0x18ac3a4848909c6 0x1d443a687430ba6) (w 0x3844c742538dde 0x4cc37788a3123a 0xf5c2f484270246 0x1b4421689c70722))) (q (q (w 0x94c00a873d087a 0xc43a884330e82 0xe5c52844e38e86 0x18ae1c588d88ba7) (w 0x22ac1aa865108e9 0x1cf4271873f0776 0x1d442198741002a 0x1a42328c0310e86)) (q (w 0x18e439e46838776 0x5439e832b002a 0x1d0c3a884330e82 0xd54520432b8062) (w 0x1fec2838749069e 0xf5c457832b0e8e 0x1d0412984e30ca2 0x5439e87510866))))) (q (q (q (q (w 0xe72129c0310e86 0x265c446432b874a 0xb5c3a083190696 0xe9430d873889c7) (w 0xb5c3208829106a 0xf4c07089e28c37 0xb5c32088290c36 0x18e600a873d0e82)) (q (w 0xd1c45c839d1359 0x138c451863914c6 0x5439e86411052 0x32431f44e38dde) (w 0x25231cc2d707a6 0x18e4179861b0166 0x20a427180050012 0x5439e873f0c82))) (q (q (w 0x22ac3a184750e82 0x14840e184a88167 0x13a42cc8a650972 0xea41d7863e89c7) (w 0xd3c28c82c30b36 0x128c51b81c914ca 0x2cc27184890956 0x10d43688253085a)) (q (w 0xb5c3a180310e82 0x2ce39f80150e7a 0x135a2cdc3eb1339 0x13a401984d5008a) (w 0x121c3fd8691008b 0x1d0c3a080b30e8e 0x5439e803104a6 0x1d3c18c83268167)))) (q (q (q (w 0x138c051859b0696 0xf5c3a182d71462 0xc9e02287fa8147 0x10d436880a3090e) (w 0xc421687430e82 0x55a051c0150e7a 0x12ac25183d30392 0x122433d83d705ae)) (q (w 0x1cfc05980a30e92 0x28e12980150e7a 0x6a059c4b10ba1 0x2632258c8890c0a) (w 0x1d343a080a306f6 0xef2271c74308ea 0x19922cdc2c512c2 0x13a450745d18c4e))) (q (q (w 0x12d42cd84a28c37 0x194616089d08b37 0x12f625e82750afd 0x19ee019895905cd) (w 0x122451584b51155 0x1d0c01884bd0cf6 0x54193873c897b 0x1a44018874304a6)) (q (w 0x1acc25e8747090e 0x138c1eb88af07be 0x1d0c3a080a30772 0x27ec16340a384a6) (w 0x228c3fe80250c6e 0x10a41a580590712 0x1d0c41083150726 0x1cf416b8031085a)))))) (q (q (q (q (q (w 0x243c0dc4327802a 0x21bc13c834a8713 0xe241c282c30612 0x1641a5427985ae) (w 0xac184886f1146 0x27fc31c83d30586 0x1ff431b847507ae 0x12ac0e482f504f2)) (q (w 0xb5c1938489107a 0x28c018842d0e86 0x9e600a873d04a6 0x194c1eb89f3115d) (w 0x10b43a183150776 0x28c00a873d0062 0xc9e13c873f04a6 0x128a1c4c2cf1475))) (q (q (w 0xe241da84b5068a 0xeee19388aa876b 0x128c25b8813092d 0xed43a7874d0e86) (w 0x12241ba84230612 0xeec018842d064e 0x5439e80a304a6 0x1cf41ba8423068a)) (q (w 0xc421680a3002a 0x1d3c24b84a2876b 0x22ac162859b06aa 0x18ec43b8803077a) (w 0x28c3a184750c6e 0x9e439f80150e7a 0xed43a683270912 0xf5c24888ae876b)))) (q (q (q (w 0x1d0c13c8327076a 0x5439e80a304a6 0x10b418a8a3884f3 0x94c05180150e7a) (w 0x1a440188279090e 0x1272051c2790e8e 0x7244b642798c32 0xb3c05d82430946)) (q (w 0x120c075853d0a6a 0x26f41c48100864f 0x258425843898906 0x2cc08088ea876b) (w 0xe243a783b505ca 0x9e439f832706ea 0x124c24180450e96 0x5439e873b0e8a))) (q (q (w 0xcc2178431085a 0x28c3a187410062 0xd5407540b384a6 0x10b402288ef0a5e) (w 0x11405987fa808b 0xc412980a30e82 0x11600a873d0e86 0x22ac50883551429)) (q (w 0x28c21680150e7a 0x1d0421a86d104a6 0x11602287430062 0x22ac1c48279115d) (w 0x10b412980a3008a 0x5439e87430062 0x152c0e882e68167 0x22bc30180b281d7))))) (q (q (q (q (w 0x28c3a083d701d6 0x1d0c022803104a6 0x1fea059c0150e7a 0x1acc2e582798c0e) (w 0x1d3c45783e70166 0x10b400a873d01d6 0x10d436880a304a6 0xf5c3a180310e82)) (q (w 0x263c3774045808a 0x2ce091897501c2 0x1cdc0ac880d0bf9 0xb341ea80e10dde) (w 0x276c29a840d0a7e 0x202c35980b3090a 0x20843a783090246 0xf5c2dd8423084e))) (q (q (w 0x10b43a189c70722 0x11412980a30062 0x94a059c0150e7a 0x1cf402280a30cd2) (w 0x32c45240eb802a 0x13d431584270a72 0x181a173c5930b2e 0x10b407582e70aa2)) (q (w 0x1cf402282530062 0x1cfa075c0a3002a 0x1d1c02280b30d06 0x27f42be404581d6) (w 0xf5c45783df0a96 0x28c05980450e7e 0x13ca022c74304a6 0xb0c45581910606)))) (q (q (q (w 0x1a4c1ae835106ae 0x10b400a873d1336 0x1b442198741008a 0x1d0c0188751087a) (w 0xc4219864a8147 0x5439e80a30e86 0x1d0c02285130ea2 0x1a42059c0150e7a)) (q (w 0x1144cd86930bc6 0x1d4421987410146 0x5439e87430062 0xefa051c0b30e8e) (w 0x1a409e40b386f6 0x36c14c814f02a6 0x1bbc0b0816b0d66 0xd441ab82c3085a))) (q (q (w 0xc43a084350da2 0x1cf43a180450146 0xd1426e40eb802a 0x14b40d6847f0956) (w 0x188c24d866104ba 0x78c24f83bf0c52 0x1cfc1bd88ab0066 0x1acc39c848d0452)) (q (w 0x3ac00489d30e6e 0xd5c161874d08da 0x28c018874106a2 0x5439e8743008a) (w 0xce3a180451346 0x1fea075c37b0779 0xa7427c40338066 0x15442c985970202))))))) (q (q (q (q (q (q (w 0x1b441a883570586 0x10b40518743086a 0x268c00a873d0062 0x1d0c3a080450066) (w 0x11400a873d0a26 0x80427c40338e86 0x288c2da81530592 0x36c0b086ef0532)) (q (w 0xd5c4e986b30586 0xcc00a873d06a2 0x114018842d0146 0x1144e486d10e86) (w 0x5439e835d0e86 0xc602287431346 0xce16683950799 0x116072837b101d))) (q (q (w 0x28e1c882cd0799 0x1cf401882a710cd 0xebc2bd4015802a 0x40607189568063) (w 0x10020c8c4f7137d 0xebc2b24253869a 0x1d2173c57b054f 0x4a420b4327865e)) (q (w 0xe262418822865f 0xed601580c90329 0x20d21ddc48309b9 0x247416c83d3074a) (w 0x4ac09685a8881b 0x115c22982c28923 0x340058712892f 0x12c62a08526893b)))) (q (q (q (w 0x1cda25ec5110e6d 0x1cda271c7610a16 0x1cda279c7630a0a 0x25e2289c75f0a1e) (w 0x1c24e459b886a 0x144e25a8512893b 0x1d5a2dac16b0de1 0xe9429a45bb897a)) (q (w 0x10cc15a45e3875e 0x12c623f84b08c07 0x190441488330ea5 0xd7434a816d08ea) (w 0x120c2f146198eae 0xb0c1a784f28c57 0x12f43ab82f30606 0x19a61ac84f28c97))) (q (q (w 0x13cc1ae89430c31 0x192c3ad86690eba 0xf5c25e87570de2 0x12241bc84268c33) (w 0x138a1bcc4b50946 0xe941cc46198c32 0x19ee0b686f08c97 0x108a341c3ad1219)) (q (w 0x102a342c429019a 0xa4424e440b9262 0x2fc0a94689852a 0x7ec2cc40bf82a2) (w 0x24438941f783ee 0x120c4f441fb8126 0xbe416146919106 0x120c31589b70d27))))) (q (q (q (q (w 0x53c0fe80748da3 0x9bc24e41fd829a 0x49c0ad470d84d6 0x1ce60d481e28e63) (w 0x13820b9c1730d99 0x77614781dd11ba 0x138616183ad084d 0xf4a39ec2290a51)) (q (w 0x23523a0c3cd076a 0x128c25584ad035a 0x1d16194836e8e87 0x6623a3c32b07a5) (w 0xe9c30b4199818e 0x14d230bc42b0852 0xf4a3a4c53d0102 0xe4429e474b9082))) (q (q (w 0x14d4121853c8e9f 0x8c429e42438722 0x1382121c3910486 0x7240dc44e19292) (w 0x13523a8c4a30956 0x1382400c4dd0966 0x12aa270c3d11282 0xbac30b480785ae)) (q (w 0xb44161480d8696 0x204e16b8750901f 0x14aa40cc8bb0a55 0x8a412b481d8452) (w 0x242c3a589749047 0xf1441a474b85ae 0xb5c2544825874a 0x9c01484aa905b)))) (q (q (q (w 0x212e16883d29083 0x1f12437c3a70735 0x12d4252488d8366 0x28ac0e280309147) (w 0x219a018c4a513d6 0xbcc4d848ad88a6 0x19bc349857a915f 0x14d4067866b0d27)) (q (w 0x165245ac54b0a6e 0x22d246ac4ef114a 0x33c46a866b0bc6 0x22d62a585370a6a) (w 0x14dc29a80cf0d25 0xcb426e46938bc6 0xc4c0f148d589ae 0x8c40d4833309aa))) (q (q (w 0x14d4067869311aa 0x23434746938a6e 0x20c34c4087810e 0x1d72043c0870dee) (w 0x3c41df488d911a 0x1bdc09286d691af 0x13b426b48d98eda 0xc16f875091b7)) (q (w 0x3c44ab48eb863a 0x33c349866a9207 0x18d2335c5370a6a 0x1c5a31ac00b000e) (w 0x1a4e006800b000e 0x243620f83a70739 0x34003800b0bfd 0x148419984fa921f)))))) (q (q (q (q (q (w 0x230e461857089f7 0x129248ec4830955 0xe9c1cc49318906 0x23f647e85629267) (w 0x158249ec0390231 0x10d4374456191fa 0xf9c35e48fd8866 0x13a4290494b8f82)) (q (w 0x115c19a815292ab 0x1b6c21e87c292b3 0x23fc3ce48fd91fa 0x1aac2a086a691ff) (w 0x11f4497846692ff 0x189631280b29307 0x1de056833500ed 0x25f24c2c47f0955))) (q (q (w 0xafc233497d8a7e 0x23f4459498d857a 0xd841b382c29167 0x21b443f846091fb) (w 0x264e1d88a210662 0x130e26182eb0945 0x60c4cbc03d0231 0x7140e182aa9333)) (q (w 0x13dc10b8a26838b 0x267639782c29337 0x268e27489ed11dd 0x264e2ca89930b31) (w 0x264a4d6c4b50a41 0x266e27b899b052e 0x291c10cc4c10431 0x26de136857c9363)))) (q (q (q (w 0x26ee10c890f0ab2 0x8d24dfc5751415 0x26fc1d682c309ea 0x130425f8575121e) (w 0x9b42bd42359376 0x26c448749bf8ab2 0x15ea4d8c235137e 0xb0c2ab89bf84e2)) (q (w 0xbcc10e852109ea 0x8d611a89bb121e 0x26c411a85591415 0x15661b482c2846b) (w 0x20224d8c4330df5 0x1bba176c2f905da 0x20024ddc7050a0a 0x271e11889c58012))) (q (q (w 0x120c29a853d0a9e 0xb0c1c089ba9393 0x273616784830c56 0x120c2a789b5121d) (w 0x274e199888293a3 0x22d434849df8632 0x33c2ff831913be 0x27344e885371372)) (q (w 0x182245ac2db0906 0x78444185ff0616 0xb3c16d88b503ea 0xb0c1c785fe8c13) (w 0x182426e88d50632 0x182616782db0906 0x1534161830b1391 0xb3c24186090a6a))))) (q (q (q (q (w 0x22d618589d28c13 0x11c436681610299 0x21dc2d986370cf2 0x10cc1ee83bd0c52) (w 0x1c2c34883590dfa 0x27262828704877b 0x1bcc37783bd09d2 0x220c26e805f00aa)) (q (w 0xe3c37d85ff0632 0x1be41ba838b0756 0x120c39782250e56 0xef624189c680ab) (w 0x271e0d284c913d5 0x14d42aa83450779 0x22d4161872f00aa 0xb6c16786090e12))) (q (q (w 0x156162848305ae 0x8c21dec06303c5 0x144437746098012 0x15602a88b58dee) (w 0xb0a067c0cf0461 0x1d424e6c4eb096e 0x274602a84830006 0x274439c44b38966)) (q (w 0x274e00287508e73 0x120c02a83a90732 0x15d4161830f0e82 0x14dc39785670976) (w 0x12cc44189d1019e 0x120c25587390b02 0x8c2067c0551012 0x266c4e444b393a6)))) (q (q (q (w 0x12cc29e80cf0e16 0x72439c890f0dde 0x15440484830956 0x135c27489ba819f) (w 0x12ca2c0c483019e 0x159c29b848300aa 0x12ac0e484c9057e 0x13f40d480551012)) (q (w 0x33c26b858111aa 0x153433544b38906 0x15440484bb0586 0x12cc24180cf11aa) (w 0x99c07387428967 0x47437e86af07ba 0x23ac015802106b2 0x1be437884ab0ea2))) (q (q (w 0x90429a83870716 0x18ac3978555047a 0x236c4e68709121e 0x72425984b5096e) (w 0x235402a88090956 0x120c06784d709ba 0x33e25d82c280ab 0x12ce3b383e10d69)) (q (w 0x1afa2c0c2f50991 0x1f3239cc3dd07c2 0x1b2639c86c907be 0x1ce63d283e70d75) (w 0x1ec2475c3e70d5d 0x1e3a39cc6c90e72 0x161a4e4c6b907be 0xf7c36149cd90a2)))))))) (q (q (q (q (q (q (q (w 0xf7c3e549d18f8e 0xbdc02049d38d8e 0xa54148890e93bf 0x14c19c807493c7) (w 0x279e0a781530b32 0x27a610e8217121d 0xf4429a80c70101 0x20639785e3070e)) (q (w 0x13ec2bd83af115d 0x130427d48af8afe 0xdfe0b1837e93db 0x1022ecc5d90c29) (w 0x14143b149f185e2 0x12724fcc22113e7 0x1b4a4fdc21d042e 0x143c3af49fd82a2))) (q (q (w 0x1b4c4d3814e93ff 0x20cc09181250eb6 0x144c4f94a0182b6 0x1cdc15286190afe) (w 0x49421689fc8a27 0x56c23980650246 0x16e42d88853013a 0x85410d849c80cb)) (q (w 0x12762228842813b 0x219a2dcc9fb09e5 0x7c020484387d2 0x48408d80a913f7) (w 0x263423383b313fb 0x23f41114a038662 0x26543ac4a05925a 0x58c2d889e101be)))) (q (q (q (w 0x49413f86b50bf6 0x894147875b1406 0x93c3b4843f0da6 0xec41d9845108a6) (w 0xa841528a47140a 0x16e40d481a70ea6 0x37e21682a90de2 0x28044a1c9f91285)) (q (w 0x5ac23b86411052 0x27f435a49958e6e 0x10b415f83b3132a 0x3640904995948e) (w 0x39441c875893fb 0x2343ab4a0181c2 0x28044b3815d06ae 0x5ac23b86411052))) (q (q (w 0x11a417b89fd0d6a 0xa8415289950586 0x69c3b387530e6e 0x10b415486f10b72) (w 0x291c28980df0eba 0x113c36944778662 0x259e09881250eb6 0x384500811f0d69)) (q (w 0x27f4369499585ee 0xdf40b581670d6a 0x27ca4cac2f7132a 0x259c4ca89930a3a) (w 0xa841528a4708ee 0x1bc42dc87530e6e 0x37c3ae842d0552 0x11de2ae82c281bf))))) (q (q (q (q (w 0x1ad423e83fd1409 0x69c0b681690eba 0xaa437885b90352 0x2204301455d81be) (w 0x208431f875b0eb2 0x1d942a0852706ea 0x1d7c4f5847f0906 0x142c3b0850f0c32)) (q (w 0x166403287690cca 0xd6428f851d0eba 0x1d5434a82230aba 0x1cdc15082130e22) (w 0x69c28987670ea6 0xaa437885b90352 0x27e425e875701be 0x1cdc37889430e6e))) (q (q (w 0x165c199891680cb 0x37e1798a471326 0x243225ec3ef0d05 0x15c1934513819a) (w 0x147628888a0864f 0x172a293c00d0dd9 0xbcc4cf455d87da 0x172e1ef8a568b73)) (q (w 0x262301c1a513d9 0x3ea04bc0970006 0x157204cc0f9000a 0xfd42f940f988b6) (w 0x15760c1809881f7 0x23e2d185b7011d 0x168e3e781670dd1 0x16de39785670a6d)))) (q (q (q (w 0x26ba2f9c0251411 0x2032341c8090906 0x2ec26446ed862a 0xef426a48a1894a) (w 0x18c0f743bd89ae 0x14520f7c8991106 0x235427e490d851e 0x3432c44d789ae)) (q (w 0xb8a48bc0070016 0x1eca171c0030632 0xf424a1c7af0a82 0x15842f249678752) (w 0x115c48d456189ee 0x21842a08634932b 0x1c005800d0cb2 0x2c006819a8c6b))) (q (q (w 0x340ca4659800e 0x15961d48564933f 0x14d24d7c5410ecd 0xe442f649ed8722) (w 0x280602c85fe93f3 0x280e2ab83ad0af9 0x281617a82f30afd 0x28022e8c5d10a55)) (q (w 0x214428a4a01804a 0x105c4be858890a3 0x15602a870292fb 0x8a412c4a098e0e) (w 0x27364e685289417 0x15ec4df826d0cb1 0x28ac0188920937f 0x343584031896a)))))) (q (q (q (q (q (w 0xa0a358c0070016 0x108c09183751032 0x1c32d48198852 0x65a490c00d0016) (w 0x1c6a506c00d000e 0x283e006800b000e 0x163e2bd858f0a41 0x264a508c0df0afd)) (q (w 0x28562ab82c309ea 0x165c27a8a030585 0x284425f8a150b2a 0x143c28587d489eb) (w 0x284609286da9407 0x239c490850b12d9 0x2c0038659032e 0x13d41498297001a))) (q (q (w 0x287e33185c6942b 0x163a508c1311421 0x13d450a821d0982 0x163e436847c89eb) (w 0x2484285819109e9 0x9c413684e909ee 0x143c30f419189ea 0x13d4138826d000e)) (q (w 0x13d413682710016 0x13d4138826d001a 0x9b413886590ad2 0x9c4136896d09ea) (w 0x15dc2f2496d89ea 0xa5c10b84f50a42 0x1d620c8c19112da 0x1aea080c6bb0202)))) (q (q (q (w 0x1c9227ac0f101c6 0x15de005800d000e 0x54c0a7805300e9 0x4a409886cc8bcb) (w 0x285609386d492db 0x13d435a80e50eb1 0x5a40b5869e81cb 0x288e005800e89eb)) (q (w 0x2c00680070c3d 0x13861c884e09457 0x28b617582f30fe5 0xf42517c12506fd) (w 0x1c422f4a358332 0x207251bc14f0296 0x156c303481d86f6 0x14ac20885888ab7))) (q (q (w 0x17d4330888504fe 0x144428587988823 0x19c630486709473 0x28ee098808302b5) (w 0x28fe21d84390ba9 0x290613282610b55 0x1cf63d789430e79 0x9f2524c3150d09)) (q (w 0x264245dc5291176 0x6b40d987a90906 0x2646096859e8367 0x270a526c4b50af5) (w 0x4c44bb45cf8b9e 0x270e17f83150f46 0x2946275830b09b5 0x294e275830f09b5))))) (q (q (q (q (w 0x4c41ba89010f45 0x22f413f852b0246 0x114c47e4a57903e 0xd842018a5d88fa) (w 0x14f4397839894c7 0x26864d0892c94cb 0x25f6442889b12f9 0xa04533c85f02bd)) (q (w 0x26de2a789b694d3 0x46c4fe801f01f9 0x8f61178241047a 0x174c08c803d134d) (w 0x8f411880c70182 0x29ae52f85fa8183 0xa3c092843d04fe 0x29be219837c94db))) (q (q (w 0x12e44aa4a718262 0x7e60fc814a92ab 0x6fe33681bf0add 0x11f206fc0df08f9) (w 0x23f2539c92d07f6 0x165a53ac47d07fa 0xa5c38f4a778a96 0x20241c0803094f3)) (q (w 0x29ac14040318906 0x181a535c125087a 0x95a53dc4830e5e 0x29ec3d748939126) (w 0x224c53ec2250452 0x1eac28287ad0eb2 0x1e3c28787a90a16 0x29f44ab4a7f8a22)))) (q (q (q (w 0x1b640bc80e514fb 0x1ecc3ac816114d6 0x28fc2c54a818f4a 0x3a426f80430b52) (w 0x964441880107ca 0x16b433e89c30ae6 0x17dc40f89e11006 0x894256827d0bf6)) (q (w 0x1e142418a7b094a 0x1dbc3ac871d0f4e 0x1eac28287ad0f66 0x1e3c28787a90a16) (w 0x207e3d8873f0a22 0x17dc25288031191 0x8a445d827d08fe 0x1d6440f87af1286))) (q (q (w 0x143c3d487a50ede 0x120240fc7b10e7e 0x6c440f448187ca 0x1dbc3ac8a7f035a) (w 0x20a4419481f8e7e 0x270c18a86330f46 0x270c46082569193 0x1ecc53d83bb044a)) (q (w 0x48c1ba89009183 0x23e429587a314ff 0x179c2fa86610822 0x1ebc4a182291046) (w 0x82c3d887b31182 0x1dbc3ac881f03ae 0x1eac28287ad0f4a 0x1e3c28787a90a16))))))) (q (q (q (q (q (q (w 0x1b62208c73f0a22 0x1e940b0817914d6 0x20c1ae869a8a57 0x17e42d78211103f) (w 0x1dbc53d822504fa 0x142c3d585050f5a 0x14443c7850f0f52 0x3a42d34a6b8e7e)) (q (w 0x84412e80890116 0x17dc32385af0b5a 0x22ec13e81930bf2 0x29ac3d789430452) (w 0x1dbc3ac871d0f0a 0x1ec439f850f0a16 0x29ec17980c08113 0x10a439e869b134e))) (q (q (w 0x5744e1819302da 0x198c3d186d90c92 0x49424885b113c2 0x17ec2fb81230262) (w 0x94412a827d14d2 0x14ac04481b1041e 0x1dbc3d9871d0f0a 0x1eac28287ad0f4a)) (q (w 0x1e3c28787a90a16 0x99c35d873f0a22 0x1d643d886f90822 0x18cc49a87a28113) (w 0xeec11289c3062a 0x1622060c7b314f6 0x22f4115867d0876 0x250c39e8229139a)))) (q (q (q (w 0x195c0c980c10f5e 0x75c0ec8a410c92 0x1c743d384110112 0x1e9437c876f0eb2) (w 0x1eac28287ad0f66 0x1e3c28787a90a16 0x2263d8873f0a22 0x1a6c133808314f9)) (q (w 0x5e40be86bb01ca 0x14143d6875902c2 0x143c3d4850b0f56 0x7663d885110f1e) (w 0x236a115c5db0421 0x36c38f815303e6 0x5ac4ab423d847a 0x1cac11e86bb01ca))) (q (q (w 0x6cc05d82c30c56 0x1be43ac822b035a 0x1ea424183810f4a 0x1e3c28287ad0a1e) (w 0x89428587ab0a22 0x14143d68a7b103e 0x143c3d4850b0f56 0x76414285110f1e)) (q (w 0x1ecc044828f0db2 0x6ce3b7873f0df2 0x19b42b884810add 0x193c0c9873d117a) (w 0x1c743d385ab0c92 0xa24146850f0a16 0x8aa11ec9430f66 0x8a411e81af103e))))) (q (q (q (q (w 0x1d643b781b30f5e 0x14143d687a50df2 0x1ec439f85110f1e 0x146c4f541b38112) (w 0x5720f7c48303de 0x177c414821104aa 0x5b40f7873d0cce 0x8740c9869b0106)) (q (w 0x290415586490442 0x1c743d381b304be 0x14143d687a50eb2 0x143c3d4850b0f56) (w 0x76414682850f62 0x1ecc044828f0db2 0x6ce3b7873f0df2 0x5b415582210d35))) (q (q (w 0xeec46088c904be 0x3b44ad41ef8f66 0x19840af873d01d2 0x1e142f585e70b62) (w 0x99446342118e3a 0x97441180e901da 0x9dc0f787af0422 0x83410581db04f6)) (q (w 0x1b640ec81b303ae 0xa14147828d0512 0x1c743d387850112 0x1be43d987590ede) (w 0x1eac28287ad0f4a 0x1e3c28787a90a16 0x2263d8873f0a22 0x2a040d9c28f0db1)))) (q (q (q (w 0x14143d687b303b2 0x143c3d4850b0f56 0x27120edc5110f1e 0xaac4f0866f1386) (w 0x224c12b82850bd6 0x1d640ed8a7b044a 0x1eb43d2876f0f66 0x120c288878f0a0a)) (q (w 0x143c3d4850b0f56 0x6cc29541db8e7e 0x3020d9c7b303b2 0xaac142823f0ce2) (w 0x99c35d81b314f6 0x1d643b781db04be 0x1eac28287ad0f4a 0x1e3c28787a90a16))) (q (q (w 0x3063d8873f0a22 0x224c09d81bf0479 0x250c10382051046 0x29020dfc7af0452) (w 0x64c2c3864903d6 0xa1452b88bb0cfa 0x99c35d81b30556 0x250c11481bf04be)) (q (w 0x82410380c10f5e 0x1ec40448213040a 0x1dbc3ac871d0f4e 0x143c3d987a50df2) (w 0x14443c7850b0f56 0x9cc52640898e7e 0x20ec29486bb0a7e 0x12942d8866308fe)))))) (q (q (q (q (q (w 0x6b410785fb0bee 0x227c3d6889304fa 0x8a428787a90a0a 0x6ce2ad82a68183) (w 0xc41398a4f149a 0x29340d9857e837f 0xc43d780c104be 0x1d6428587ab0f52)) (q (w 0x14443c7850f113e 0x30639f85050f5a 0x1984324853f0601 0x97c2e285ab149a) (w 0x1aec080883b04c6 0x20c1468289037e 0xd7434d816d0e7e 0xc43d782290f4a))) (q (q (w 0x1ecc3ac87ab0f52 0x26fa080c7a70e3a 0x13b423f89cd0a7e 0x75c26d84dd09be) (w 0x5b446481010182 0x8a41ae869b0106 0x22444f80310f5e 0x1eb43d587a90f1e)) (q (w 0x1414285850f0a22 0x1be439f87590ede 0x95a044c7b30f4a 0x2642060c265035e) (w 0xd643c741018256 0x1cfc28287ad0a22 0x18040c940898112 0x29e20dfc5a50367)))) (q (q (q (w 0xec430341d98526 0x7642cc859503b7 0x1eac3c784e90c62 0x141428585110f5a) (w 0x14a2044c0890e7e 0x191c0ce81930a86 0x143c04487a88327 0x15442cb40898e7e)) (q (w 0x7ae07286f883b3 0x1374472805f1019 0x8161b1855883df 0x81e12482450b29) (w 0x54a0c2c18514e9 0x251451d420980de 0x22bc29042118866 0x20c445487d48427))) (q (q (w 0x1fc421987c08457 0x8fe28782ca847b 0x92615682b10785 0x94607889871349) (w 0x19aa12ac4330b11 0x1e4a131c5310a66 0x13fc3cd42778a22 0xbf4020427b8a12)) (q (w 0x14442878796854f 0xbf60938946855b 0x15ec1d682f90811 0x39c35742f98afa) (w 0xc21dcc3b901ca 0x2c5064031896a 0x1c9c21a89448813 0x1c1427487028823))))) (q (q (q (q (w 0xbf2240c5050a16 0x14143cd42fd886a 0x10cc34e452b8a22 0xcc41b745318d56) (w 0x150e4d8870a8a67 0x156e37181270f79 0x9742bdc20b0505 0x176e50487008b5f)) (q (w 0x5422efc4b50afd 0x3451145f980de 0x1409e4601800e 0x120c45546478006) (w 0x13b4501464f8ff6 0x19c609887528caf 0x15f234dc0710299 0x36c0a645578aae))) (q (q (w 0x36408b46bb8892 0x36414d814e8e3b 0x4d4099871a8537 0xeb41d981188e3f) (w 0xffc06d811a8e4f 0x1c006864287ff 0xdec296473d8016 0x7fc27d473f8452)) (q (w 0x10cc3dd44fb8a42 0x17bc13447598fca 0x1e3e0b386d48bdf 0x1a8a3cbc2970ac1) (w 0x1e8e3bc87031476 0x1e9614b82930cb1 0x1cc621a88550e61 0x1e9e0b3816d0d19)))) (q (q (q (w 0x1a5a3d8c1b91141 0x168c38547d582da 0x69c0d482228b47 0x1e9c0b9868e903f) (w 0x1db404686f282e7 0x224e0b3896e8f4f 0x1eea44fc1650db9 0x16b42d747a38f46)) (q (w 0x22a62e285c70bea 0x842208c1670821 0x5b4538421182da 0x2c0038722915f) (w 0x59c35648bb801a 0x5c436646ad82d6 0x18c20b8c6ad0d5e 0xf9c3cf46ad89d2))) (q (q (w 0x4c43bf48c18d72 0xf9c3bf48c78f82 0xb2c1e048c98d6e 0xf7c35742cb8a1e) (w 0x854110873c926b 0x5b40ba86ae9287 0x1a3c0b5868a82eb 0x854155417582ea)) (q (w 0xc54400468b82fa 0xa5414888ba928f 0x225e293889692b7 0xef23cbc1a90f2d) (w 0x21cc4b2498789d2 0xa5434549918166 0x1e0409887c28d17 0x1a7409886969363))))))))) (q (q (q (q (q (q (q (q (w 0x26fe0ae81590106 0x28920eec1dd0dad 0x29b437349c3852a 0x27024e2c77f0fe2) (w 0x160441e49c18632 0x282616b83d28b03 0x267e0058007133d 0x2343d381310f21)) (q (w 0x13c23d3c15d02b2 0xb5c41a4297852e 0x5f60be814e89e3 0x24de01683c9126d) (w 0x28360bc89c30555 0x288e36a81270ee1 0x28964b789650db5 0x1eb251dc19709b9))) (q (q (w 0x1eaa526c6c507be 0xf7c3b749d193a2 0x86c4a14a578d6e 0x1e5e0c887969287) (w 0x173a2b0c1a90ac1 0x5dc531448f891e 0x298e0b38a6c8b9f 0x2802165c5110595)) (q (w 0xbcc52c4a01818a 0xbf60b382fc94b3 0x1d1a398c1670e61 0x10222f9c5f30052) (w 0x4a42cd41f583ea 0x165c32884768253 0x7a413e447790fe 0x1a360b4868c8b37)))) (q (q (q (w 0x1ba23a3c9730d5d 0x1b8a4b9c70b02c6 0x15da535c70502c6 0x58c3464a6d8522) (w 0xff4496468d8e8e 0x9243c24a7588fa 0x1dbc1ee87728493 0x1f5c286879a8edf)) (q (w 0x227c37e47f58fea 0x48244fc1730d3e 0xf743d94a7993be 0x20c35147b38f9e) (w 0x29ae53586c494f7 0x1f3253ec1630db9 0x7242c049c5938a 0x108a2c0c83d100e))) (q (q (w 0x49413f4a818722 0x246c4954a83851e 0xb0a495c36111fa 0x24bc40741c18382) (w 0x10dc4864a8587a6 0x2a1e04a834a921b 0x1d1c366816f0d1d 0x14043e2416f8d1a)) (q (w 0x75c13e468d8f92 0x1eb41ee87c88d1f 0x1dbc3bf47478fd2 0x2a2e0b684749513) (w 0x187a26bc19709ad 0xe8230fc6430a02 0x10b410f4a8d826a 0x87e215842906ea))))) (q (q (q (q (w 0x2a3e0698177022d 0x52a548c03b0015 0x113c2134a9382ee 0x46c4688116952b) (w 0x239c0f8856091a3 0x150403e4561930e 0x32c066853c80fb 0x117e395845e952f)) (q (w 0x238440082db090d 0x17ca54cc003062a 0xe1c48245f3800a 0x108a482c34d10ce) (w 0xcb432943118622 0x66c4034a9b8582 0x18e616b86390e82 0x246a188c311063d))) (q (q (w 0xee40f54a9d8612 0xee640d8a0a83d7 0x1cac4e781cb13ad 0xf861f086b89037) (w 0x135e0cd81a109ad 0x180a4ebc80f0fe5 0x15a425a84a50386 0xec431f88908387)) (q (w 0x1f7a2b4c3f1074e 0xf4a301c27b0a06 0x105a014c029004a 0x259431687df8262) (w 0x2a7e229892c9123 0x5d435f84f50df9 0x13d6133874282eb 0x120c19b872b08cd)))) (q (q (q (w 0x28e400a47438572 0xe9c23d89829543 0x2634550874305c2 0xcdc22f447b953e) (w 0x5222fc2b90906 0x2a8422f8983855a 0x1e6223dc47b153f 0x9ee13d86038c06)) (q (w 0x6940ab4aa388f6 0x13f440d80bb150a 0x115c22982b90906 0x11ec3fa87430302) (w 0x117c3fa41579546 0x55e23d8aa302ae 0x206e3de85030f21 0x114c22b80cf0af1))) (q (q (w 0x1e6c0ee8798819f 0x281429784a683bb 0x772253c4bb05a2 0x10b43a1896d0a22) (w 0x7020eec01508f6 0x115c24b80cf094e 0x33e0ab81dd08a6 0x11ec067845f04f5)) (q (w 0x11ec40d847b0fea 0x11ec28187ea819f 0x33e23c80cf0f42 0x55e3c985090f8d) (w 0x24ea067c0cf153d 0x31c29e41c185a6 0x4620eec3d10e92 0x13222bc0d301e6)))))) (q (q (q (q (q (w 0xe9c230404d857a 0x117e43682e10662 0x11ee27482b906ca 0xae423d804d08bd) (w 0x2a8400a852b09d2 0x1734161404d819e 0x27f215cc4e90c1a 0x14aa22fc2310cde)) (q (w 0x117422d82990572 0x33c5508015009a 0xae61f7886c809b 0x55e067804d02ae) (w 0x1f221f7c3310609 0xae43c983ef0a06 0x55e067804d02ae 0x1341d6833108c1))) (q (q (w 0x1fd20abc15708d6 0x11741828a2105da 0x1340678aa102ae 0x33e2888014809b) (w 0x13602681578eda 0x1ddc1f7c50f0029 0x11ee288876c88c3 0x129e35b816b0de5)) (q (w 0x1e7a284c659112d 0x237433c452f91fe 0x26545194579921a 0x237428a45cd892e) (w 0xcfc231460d84fe 0x118c33f841888c7 0x19fe4e2870888c7 0x130413882e70431)))) (q (q (q (w 0x1bc210cc191034e 0xf0a072c0e503d6 0x13b424241eb90e6 0xd7c28c83b684e3) (w 0x130642e832e85cf 0x14660ac89651429 0x17ca3a1c08502b9 0xa431c45f3804a)) (q (w 0x173622285cc9037 0x15a61a9856910cd 0x15fc2be84bf1439 0x15fe092815a897f) (w 0x26b244bc39312e9 0x14443ce48dd89da 0x1f9a486c35d11ff 0x291c09049958a0a))) (q (q (w 0x14143a649c5829a 0x291c08c4a058fce 0x1d344868994942b 0x1d36383816d0d4e) (w 0x57a486c0a702a5 0xdac50249958246 0x1c1a50ec74d0f96 0x1b1c50e86a702d2)) (q (w 0x1b940b287068d8f 0x1a9c1fe847d092e 0x5841b2836b125a 0xff6363874d0f96) (w 0x281206fc45901bd 0x26a446b43fd87fa 0x1d36414815c8d8f 0x57a4d4c1a70991))))) (q (q (q (q (w 0x4941284a1d83d6 0x17741e04a858452 0x2a8e1bd841a953f 0x106a11ac2350e11) (w 0x21ec5054aa58c5a 0x2a9e114877a90f7 0x7b60f681e90501 0x48c1df887302b1)) (q (w 0xcb4245842906ea 0xcb6114825c8503 0x248a245c3650b1d 0x2a94419458f89ee) (w 0x14643b848338262 0x13a44c94519944a 0xcc40f8859890e7 0x63a0f8c4f711ce))) (q (q (w 0x13c19283070bb2 0x9fc3ef841b03ce 0x19942d989e10506 0x13e098852d0cce) (w 0x63e13d84830fe9 0x29d2093c12706fd 0x11c20f3c365092e 0x290c44743258866)) (q (w 0x6141b3886c86ff 0x79e0bd81e68bb3 0xe9c20f80cd0731 0x120c175899c91cf) (w 0x15ac40e49239012 0x126c07888d71416 0x18bc33188710c66 0xe5c4f7456b86f6)))) (q (q (q (w 0x18be30b842b12a6 0x25429c83b1104d 0x107c3a8819b0196 0x1a0220fc34b0c5e) (w 0x107c0138953134e 0x193a20fc34b0c5e 0x1643a8861706aa 0x107e1a5841f0006)) (q (w 0x18be1ec83db0ba9 0x1dea4cec28514d1 0x25724f7c7bd0262 0x49a4aec1ff0b22) (w 0x217c54141279396 0x28961148a2f1397 0x9cc2ef850f0fb1 0x28bc1ac89d2945f))) (q (q (w 0x541eb85110f3a 0x1f2c1ac88fe93a7 0x544e987ed07ba 0xd061a083c08fdb) (w 0x5428283590fcd 0x1a9a3f3c0cf0f3a 0x54383808306ba 0x1a9e50280cf0f3a)) (q (w 0x1f8418a83550741 0x4943df86e50a16 0x23fe38381230262 0x274e21483a70c0d) (w 0x29a618a8a2f9202 0xb5c3d787ed10e9 0x1d9438383fd058a 0x1fbc14c88728ecb))))))) (q (q (q (q (q (q (w 0x11cc39884330dca 0x1ff431b8607057e 0x1f841fe870702b6 0x33c3ce88ff0a16) (w 0x36c08c46e5802a 0x94340801d02f2 0x25440d89b90e72 0xd7418182c908ea)) (q (w 0x29a4470860700b2 0x1f643b286e50f7e 0x18dc285850f0fc2 0x1a9c47f815b0ffa) (w 0x1e743f387cb140a 0x1c1c1fe8015019e 0xb24477401d8efa 0xff61aa860710fe))) (q (q (w 0x265a0f7c31503dd 0x139c1b6468182ee 0x139e18a87f886db 0x45c08d82fb1221) (w 0x814303809685f7 0x2ae055890c812f 0x1a9e07881eb0b39 0x21922e8c5d1077d)) (q (w 0xea41ce46e584a6 0xcae195857d0e63 0x1bf21fdc3fb0aad 0xec423445578a86) (w 0x1ce6194834a88d3 0x25ba3b2c5050f91 0xf74238477d9396 0x1ebe1ee84748f3b)))) (q (q (q (w 0x60c10d826f0555 0x112e22586508f7f 0xc42328c3371535 0xaf40e043118bd2) (w 0xdb615f836c8383 0xb9a140c3370501 0xb041b642e786b2 0x9bc1358006866f)) (q (w 0xc278874086db 0x204c403884105ae 0x1f2e3fc898a8bd3 0xd7c1d28305063d) (w 0xdec469431f925a 0x1f8637d87090fb3 0x17602c805d0c2d 0x1f9e0b88a7d0d7d))) (q (q (w 0x18b620b862d02b5 0x54a3f6c4eb1451 0x4e609e813900a6 0x47408d81830081) (w 0x1e44098876c823b 0x18240f141838dee 0x1fbe02c813c8c13 0x159a40dc7ed13e9)) (q (w 0x7fc4de4875875e 0x3cc54741ff94ee 0x2436405845691ff 0x53a488c4330f41) (w 0x24443c841398272 0x10a4437842a9223 0x13540fa84dc90df 0x265e18b8a8c83eb))))) (q (q (q (q (w 0x177612e85dd0785 0x293a4e5c03f0179 0x26d40fa49f59486 0x153c3354a058906) (w 0x3140cd853c8a9f 0xc6c1e884270332 0xc6e54083910bda 0x2220fac54f03e9)) (q (w 0x17b61eb83dd13f2 0xcda534c035013d 0xd8448d88fd06d6 0x143c380433786b6) (w 0x142c37748fd802a 0xe9c433405580aa 0xfc61f8863e8ddf 0x25b4197885d11f1))) (q (q (w 0x1be41bd86f3051e 0x15e21f8c6cd07e2 0x1c2437985798452 0x10b437783f10df3) (w 0x125c36689250df6 0x1c2c02a87070de2 0x1be21f8c88b10da 0x15438383f1148a)) (q (w 0x1c2c49286fb0de2 0x23f424b86cd10da 0xfc6501801480ab 0x21b237cc86b02dd) (w 0x69c13784031396 0x1c1e22a845108b2 0x25b6350850d0d31 0x1c024e5c50d0dbd)))) (q (q (q (w 0x272e4e581650a1a 0x272c36b81650ded 0x1be622c86f912da 0x5624b6ca111445) (w 0x152c0e849cb93aa 0x23e4476881c83a3 0x1d6a476c6610bea 0x246c51946718ce2)) (q (w 0x2846041801493ab 0xdec059889d065d 0x288e2918a4a865f 0x181a525c3331359) (w 0xd0c2be4a7d8582 0x15341c583030a72 0xc541aa86070c2e 0x7441228508951b))) (q (q (w 0x2a5a0e8ca77111e 0xfb41e845098906 0x1d0405d4a9b870e 0x2ee24182d105da) (w 0xe1c39785e31469 0x76622d81d88e83 0x1fda51ac9dd0fd9 0xd9c49247f78606)) (q (w 0x7460ff81d09553 0xdfc447840105f1 0x74c15341ff8a96 0xdec2b587de854f) (w 0xdfe2a0881c85f3 0xbb631582ed0585 0x462200c1310835 0x1f64355454b874a)))))) (q (q (q (q (q (w 0x1f122b5c69d0d52 0x1ea63d487db0f5e 0x25ea2a5c3ab0a95 0x13b426d47d986f6) (w 0x21a6434847c92f7 0x228e4cf86591145 0x204c202802b0819 0x1ce4161440d900e)) (q (w 0xbbe17782e09557 0x1052555c2d71555 0xa54006441590b6 0x12840ee485b8522) (w 0x31c1ea41dd879a 0x128629a85390942 0x776250857503b9 0x128621689a30479))) (q (q (w 0x268e1b2892514e9 0x29ce53983651249 0x15fa53ac1ef128d 0x21a242fca8310be) (w 0x19c4394aad830e 0x21ce285801480cf 0x181a557c0cf0d71 0xe9c29c4ab1857e)) (q (w 0xd645574ab38762 0x28b65168924955f 0x13255ac5050029 0x2ad43624a2d945a) (w 0x1b42557caaf156f 0x72368c48313ba 0x10c4444491d923a 0x113c41f442f885e)))) (q (q (q (w 0x1b141ae86b8907f 0x1ace35985050a22 0x7255cc50b0d85 0xbb418d474f8e9e) (w 0x1ace35981748637 0x1c24354816d0f99 0x122c15c882e9577 0xd6418f848a8573)) (q (w 0x38c557431f8886 0x2af622184268917 0x264a29ec53d0039 0xa6406f4993944e) (w 0xa1c113827e81bf 0xa1e24183bc844f 0x57a55fc42d11d9 0x3c4098873f143e))) (q (q (w 0x211e423801c9583 0x19360b0864d02e9 0x16724dec04d1379 0x18dc41488770682) (w 0x4f21a0c0f10c82 0x2fc101815103c2 0x1db451286d69587 0x1bdc3d086b90eae)) (q (w 0x1d8c09386e2944b 0x1c143f586c50f7a 0x54c19a85e4824f 0x46a122c247048a) (w 0x27f406c82f713f6 0xb9c3414247834e 0x36c2f249fb8906 0x1d0e42a8742958b))))) (q (q (q (q (w 0x153a44cc8990039 0xa3c3854ac78906 0x14bc48888c29593 0x23ae47587089597) (w 0x721c8c3910039 0x155400e422f845e 0x154e2a9801c8aab 0x7229bc5370039)) (q (w 0x14e400e45358a6a 0x14ee29d801c8a73 0x157a241c4830039 0x148c2b1455f8a46) (w 0x122629184888ac7 0x721cec5230739 0xe1c00e45518aa2 0xe2e1c5801c870f))) (q (q (w 0xe6a1c7c38f0039 0x148c1cf439b8a46 0xe5e1cb801c873f 0x8ca1cac3950039) (w 0x153400e42338a46 0x6ae29181aa8a9b 0x23ea484c9090039 0x148c24348fb8a46)) (q (w 0x24fe49f801c890f 0x724e7c9cf0039 0x285c00e446588ca 0x28c62918a30942f) (w 0x72494c9290039 0x26ac00e49db93b6 0x2026404801c9357 0x7207cc0f90039)))) (q (q (q (w 0x1cbc00e472b8e56 0x2de05b801c8e5f 0x28ca441c8830039 0x1fcc00e4a338a46) (w 0x194e29186528fe7 0x16e252cc52314b1 0x1c3c00e45b98a46 0x195629186548e1f)) (q (w 0x721c4c3890039 0xcc00e45e38bc6 0x28e051801c8067 0x7207dc52301f5) (w 0x174c00e462b8c56 0x90e121801c8ba7 0x72335c66b0039 0x148c12646918d22))) (q (q (w 0x144e2918512849b 0x724bfc52312fd 0x1a0c00e45b78b6e 0x27e64fc801c8d07) (w 0x18d24f6c9ed0039 0x20400e46358a46 0x1d263a4801c8103 0x72270c4e10039)) (q (w 0x223c00e4a7794ee 0x2996532801c911f 0x724bec97d0039 0xeec00e40318062) (w 0x193e327801c8777 0x1e5a23bc52308ed 0x148c2b047978a46 0x194629186508ac3)))))))) (q (q (q (q (q (q (q (w 0x17ca225c5230895 0x241400e45f38a46 0x2a662918a98920b 0x7254bca970039) (w 0x2a0400e404d809a 0x275e4eb801c9503 0x14ba131c2630039 0x148c10c452f8a46)) (q (w 0x28662918a188433 0x15924dbc9b70039 0x248c00e45658a46 0x24c6498801c9247) (w 0xcaa20fc41f0039 0x268400e432b8a46 0x1cc629187309343 0x21ba0efc1df0039))) (q (q (w 0x281400e486f8a46 0x275629189d4940b 0x722a7c54f0039 0x2a3400e45ed8bda) (w 0x7d60fa801c951b 0x720ecc1d90039 0x7fc00e40bb8176 0x29162918a4483ff)) (q (w 0x72284c5090039 0x74400e42ed85da 0x1d063a0801c83a3 0x7249cc9390039) (w 0x77400e4a9b9536 0x173629185cc83bb 0x72559cab30039 0x1b4400e4a2d945a)))) (q (q (q (w 0xc6e18d801c8da3 0x72143c2870039 0x63c00e49bd937a 0x27ee4fd801c831f) (w 0x2b2a00ecac70039 0x2aa40c245238a46 0x13062608678830b 0x19e63da83dd0f81)) (q (w 0x2aa605f813d02a1 0x2b1e3b084ff0ec5 0x122a43ec87d02bd 0x59c3814acb830e) (w 0x8243864acd8dc2 0x59c37842098532 0x2b462ec8694959f 0x9cc032c0650555))) (q (q (w 0x1bc2569c16b0d6a 0x11640b1c6d302c6 0x2b5635a85b50eba 0x59c0b28ad10eb9) (w 0x2b5e56a8ad18de2 0x116433dc67b0eb9 0x1d7a56ccad70da6 0x10143b189530a02)) (q (w 0x1c3404e809f012e 0xa643df806504d6 0x288456c8695007a 0x2b5456b86d308b6) (w 0x7ec51c409782c2 0x4440698a5b013e 0x9ac104870d013a 0x58414c80650e6e))))) (q (q (q (q (w 0x2b4436941fb812e 0x58c35a41fb83f6 0x37c3ae416383f6 0x1ad40b186f102d6) (w 0x256206fc16103f6 0x11f403284030226 0x5b414c86b50eba 0x25c0b086f102d2)) (q (w 0x1bc204bc0df0d2a 0x1a5404b86d302ca 0x2b3c3ae409781be 0x140c3b140df8da6) (w 0xd6c1b581638eae 0x1b4c06f81650d2a 0xecc17d40df8de2 0x36404e41fb8582))) (q (q (w 0x5840a282aa8413 0x1864090473781be 0x29e05381610e6e 0x291c05582910139) (w 0x82406f81610242 0x37c0b080a7015a 0x209c10281628157 0x1cde06f820981b6)) (q (w 0x16406280250e25 0x1cdc4e2811712b3 0x2ac06f8161014e 0x1a2450a8152814f) (w 0x43c06f816104de 0x32c29c40ab8226 0x1c3403780aa8e6f 0x1c32055c0a701be)))) (q (q (q (w 0x296e05380df00de 0x1a2405689590295 0x584135826f013a 0x296c053810701be) (w 0x29c1048118814f 0x29e06f81610156 0x37a055c5cf01bd 0x826053803b0d12)) (q (w 0x8240b0810b00c9 0x20442b84065814e 0x97c1e8888108de 0x186428989af0236) (w 0x2b4c3b380970ed2 0x10b4055875d0de2 0x82406f814b00ca 0xd0c29c451382c2))) (q (q (w 0xd0e19882c30762 0xd0c08e81fb080d 0x58406f814b11ce 0x13454d8826823b) (w 0xec01a8513023a 0x5843ae86f115a6 0x37c4d380ab0412 0x2ae03280a7007a)) (q (w 0x1c4037870d05f5 0x19406f81610156 0x44404e82aa80cb 0x27606f816101b2) (w 0x1bc052870d0555 0x82404e806502a6 0x19606f8161014e 0x1d740f38aad02c5)))))) (q (q (q (q (q (w 0x1a5406f86f102da 0x79c33d409d80ca 0x19434a80df02c6 0x22b433d8694814b) (w 0x27403280df014a 0x1a540b486f080cb 0x58423e849706ce 0x186403286b501be)) (q (w 0x2742da875c813b 0x2972032c0650d6a 0x210c4ec409d82fe 0x282407240a5915a) (w 0x18644ec40a781c2 0x22b423e40ab915a 0x4760c0825301bf 0x1320b1c29914ed))) (q (q (w 0x85c4c9417f888a 0x104437941fb89ee 0x1b543b887730ede 0x13942c542098112) (w 0x9ac137800c84a7 0x52c062834385f6 0x8140ba807501a6 0x116c22e82991336)) (q (w 0x14e2203c00902c2 0x1b6436a84e585f2 0x140cc80f30192 0x13de0c886e70012) (w 0x1b6c27b80d50685 0x10b410283b1088e 0x224272820889ef 0x1f341a1819901e6)))) (q (q (q (w 0xe9c1d884470f6a 0x13dc102816701aa 0xd8c002842d0fce 0x266c0048161113e) (w 0x139620380970322 0x8241ee832f0a71 0x3840cc80f30112 0xec422383430df6)) (q (w 0x5c410280d5074e 0x139411a86fd0d9a 0x227c04b899b06c6 0x5840028009080e) (w 0xd409040d5885a 0x9bc005423586da 0xa4c548432f84d6 0x17fc19782ab0242))) (q (q (w 0x8141d683b3046a 0x88406a86fd02e2 0xd0e4cd8161113e 0x2c0e9c1d30241) (w 0x92c1498a470a42 0x92e19782ab0b22 0x101e39281670c89 0x814393802500ed)) (q (w 0x1f9c1258407006a 0x227c110899b0686 0x196a1a1c0d502c2 0xaac00a836d0a16) (w 0x3a272c22100ce 0xaaa007c72502da 0x3c1b68007043a 0x139403a814b01b2))))) (q (q (q (q (w 0x113c06a8161027a 0x266c1a1829908ba 0x1341788a3089cb 0x3f44058ab10242) (w 0x87400580d905f6 0xc197824b0586 0x116c06a816109ca 0x266c1a1845d089e)) (q (w 0x117422d855889cb 0x139427bc34302ea 0x144e07a872489cb 0x8844f4826b048d) (w 0xaac1b685fe8ab3 0xbcc2ac424b8496 0xa6427b899b0496 0x3540b084e50586))) (q (q (w 0x3561a1845d08b6 0x26ea0e2c1c50371 0x2ad43e4424b81aa 0x116e22c80d50687) (w 0x1f9c1b3c36702dd 0x116a272c7e710da 0x1b1222dc4e502d6 0x5406a845b0a0a)) (q (w 0x92c06ac4e508b2 0xd9c02a424b88b2 0x1bf21b3c24b01aa 0x92c1b3817182e2) (w 0x14ac00a40d581aa 0x5843cb886b0497 0x1a4a1b3c89f01aa 0x245c48788bb05f2)))) (q (q (q (w 0xaaa22cc27304d6 0x116405e8293103e 0xbdc37c89d50112 0x110c228842d06ca) (w 0x3540b0870708aa 0x227c23c8367012e 0x35204bc89f10da 0x1b8a04bc0970bb2)) (q (w 0x31c27040bd956a 0x356121874f152e 0x109c121c123131d 0xd9e30c89f88527) (w 0x1c4c06286191271 0x2a04213806106ce 0xdf437843678722 0x12143ae89010246))) (q (q (w 0x194051863f124a 0xd9c21680d50722 0x28e30c893901c2 0x354241850d0ebd) (w 0x1bc2051c0a30eae 0x1624343882912de 0x24e4070842d00ca 0x1da44d386d3051e)) (q (w 0x35424282d110fe 0x110e1b386190fe6 0x14e41128a630de1 0xe443a984430a7e) (w 0x24943ae89a70da6 0x1214168887f0ed2 0xd9c30c87f301aa 0x4d438940a38146))))))) (q (q (q (q (q (q (w 0x21441bf43678266 0xde01b811686ff 0x28aa221c9c90f25 0x265450044518a1e) (w 0x15ca22ac07901c2 0x11ca22cc3bf10f2 0x4c45524415882a 0x1a7434b89bf08b7)) (q (w 0x116e22d896488f3 0x12244a9838b0585 0x9425588e10e72 0x13de222886889cb) (w 0x14363da845b0ee5 0x156600a887314f5 0x2642c8c8631559 0x12fe13984be8b6b))) (q (q (w 0xafc1b980991486 0x9439c85b50736 0x176606480fd005a 0xafc2ec835d0989) (w 0x264521839b11f6 0x3f401680250e72 0xbd44fa45d98192 0x2642ec838b0586)) (q (w 0x3f4012802d0e72 0x1ecc3f842f58192 0xf744b083be8bb3 0x572322c7e30f8e) (w 0x1bf434f867b9422 0x190441480e10b6a 0x1c2433d86a88d13 0x21dc1df868907ba)))) (q (q (q (w 0xbd432086371052 0x19ee07083750112 0x191433d85070f51 0x2384044837501c2) (w 0x3f4012802d0b6a 0xaaa283c2f50192 0x20fc14c807503ee 0x7dc22f85b683ef)) (q (w 0x36c08381090736 0x58444f81fd01b2 0x7c00180990a0e 0x107421087390b6a) (w 0xb447084850696 0xbd406480fd004a 0x7dc1ae822a83ef 0x3f4012802d11c2))) (q (q (w 0x7f444f41f78192 0xac27281f685eb 0x7de06480fd005a 0x7dc04c89331559) (w 0xb0415f83730192 0xdce06481f70732 0xefc23983dd0479 0x171c3fe88710c6e)) (q (w 0xbd21cdc9bf0a1a 0x12fc1cd42f582c2 0x2241ba813d05ea 0xea447783ab0582) (w 0xd2c17f80150732 0x384325893306b2 0xdcc01280030132 0x32407e802d03ee))))) (q (q (q (q (w 0xdce190834a827b 0x1086012802d0006 0xb41a582ff0829 0x4f447e4415804a) (w 0xb40158421123a 0xe64160839f01fa 0x8d209ec0c903ee 0xea41d5855d052e)) (q (w 0xc1cc82c10642 0x4f4012802d0696 0x3f40fb864b0132 0x249c1df44218192) (w 0x1f6c3ee83dd08bf 0x213c22c44bf8a02 0x1f041ee84af0aba 0x22407084bf0f72))) (q (q (w 0x1d1c22f87ea88b3 0x38434684590f7a 0x247421084c50112 0xc1ba834b0642) (w 0x9400f802d0056 0xeac16082bf073e 0xd6c1ae83990752 0x2640fb813d0c96)) (q (w 0x137204cc0c901fa 0x4f60cb819b068e 0x4f447286070c9d 0x120c3a8413d870e) (w 0x3d4064813c83ef 0x181c30f413d8132 0x7dc09e834b0632 0xe1c1e580c901ea)))) (q (q (q (w 0x10cc20a413d8132 0xac48e87fa868f 0x3dc1c383cb0c0e 0x4f604c80c9027a) (w 0x1bf437d85430829 0xd1e1a38780873f 0x97c19544159066 0x1d6c3b8894b1416)) (q (w 0x16b431b8475082a 0x11e42e387fd0106 0xbfc07089bf0a1a 0xe7c1e580250696) (w 0x26406480f702ea 0x22e4477801506ea 0x28c41d380c90e62 0x2641e383cb027a))) (q (q (w 0x10560bc814c8657 0x1086459896d082d 0x116623988910ee5 0x14343b9841311f1) (w 0x23e43c044138eba 0x104c21987691362 0x5e409c828508b2 0x17d444d86370842)) (q (w 0xdd44df85c50ffa 0x28c41d383ab002a 0x1d4425887c08827 0x143c33087b91372) (w 0x5403c815d0b8a 0x1c8c3e183190696 0x22e439883750826 0x233446f44139462)))))) (q (q (q (w 0x1c0445e89b90ea2 0x22e4239850f0c6e 0x104c37e8543002a 0x104e3988a3106ea) (w 0xd2c02c80510829 0x3c2ff44218632 0x108644f8421001f 0x108420988ef1171)) (q (w 0x1cc4070832b01ea 0x28c41d383ab0192 0x2641e383cb027a 0x104e477861e8657) (w 0x218421988910e2d 0x18e439287230826 0xdd407080f50bfe 0x28c41d380c90e62))) (w 0x2641e383cb027a 0x827 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,8264798949741574537249),(10,46),(13,846849518089030855946956030024),(14,1121525515335147634),(20,118761685377159),(24,9187564045425673101426),(25,7969961827575354515570),(27,55616823422429918951276679),(34,284753715345052483775252078606),(38,995415378846400626),(39,19109802617489906538005272892369387551),(42,123709890822174),(46,120409946185867),(50,442401),(51,1139543212648005808),(59,435806883542358030672054009992),(62,309521584070576447957808676896),(64,124259244089458),(67,113259361722383),(68,1753174),(71,1582191371073917348503010435743750),(75,9335065932719696273441),(76,117661905838231),(78,123709554925713),(79,53199119357155448965939336),(81,120410952581174),(82,123709488226461),(83,1040450275071164439),(85,123708950945846),(89,12618090910408166268950),(91,9187564045425673175154),(93,8671010164368401842290),(94,16107405340),(95,8117414157133615882380),(96,11437526291494759424041),(103,79),(106,124259512541298),(110,544757697290793403921059741836),(111,1013428677307007133),(114,14362542103),(117,12618090910408166268998),(124,9335020892325443477618),(125,9187460451637516640371),(128,117570471193471488694116358),(142,136904298848413),(147,76171182054747509466464338),(148,29319808829438023770046493),(156,66498963705985443386523794),(157,3383607),(158,1058461924801568882),(171,1687610),(177,1139547609687629938),(183,85772108693537),(184,1008892088638775326),(185,85771571437601),(186,123155504037921),(190,8117414155484147122321),(191,8302030246898272804978),(193,119860592492571),(194,123709756219537),(196,8855450578560132645025),(197,80273610948643),(199,131956630732914),(200,16980582641),(201,549957784193497929607120731413282958934050),(202,91819019944070),(203,94018043199622),(204,98416425255046),(205,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(213,1062974317032202355),(217,213862125977699),(218,10847144907794660253702),(219,623993417178057513059625566343),(220,11275657350),(221,15436406918),(223,262474119626695491017844785186),(224,118210990121095),(225,9298280541963685781730),(226,103365301502086),(229,121510196502728),(231,900821639964467334),(232,1139547609688113266),(233,70427898814747242860322964),(236,1139527816330846322),(237,134706349449423),(238,75264229494198740293148786),(239,1121520566325100658),(241,11544125578),(243,132506251927705),(245,1292580927314640918),(246,1414190210337841178),(247,1058470171944542347),(248,9335137998015013953709),(250,9187537018878160076914),(251,1058472919313727602),(252,56826044448500371395133588),(253,139104395690157),(254,544755278406032920444406988938),(255,76473745564587181741637746),(258,16174973073),(259,139104060121269),(260,67707889642691461432950839),(264,309514329630174494103362068497),(265,76171514199765411257778348),(268,136905372278899),(271,542278793642921171429886263318),(275,11585073224685896048666),(277,16108044518),(278,11289920815357093109778),(279,99517816004722),(280,12081062034),(281,12013682803),(282,65288340659811394471993479),(286,9298276025712023183453),(287,12027628456416746266630),(289,5718927560394475298838),(290,66497746189357978435690640),(291,65288783476248604570755216),(292,188030850195478),(293,1966286),(294,1135041810500395123),(296,26296202859679909463449626),(297,14020088496555383291949),(298,14020088509750865256508),(305,1121525513992953970),(312,1085497817761079469),(315,123159127523375),(316,15436775631),(317,16108044494),(320,586849774873455586068528357398),(323,1062978720179257458),(329,544759813722260630405455798294),(331,139104597401773),(333,76472675473257231524511897),(337,139104597278881),(339,128102769434758),(342,15436726319),(346,1282437145588709876344517400990511179273355296),(348,1139543211977138336),(349,14794739153262386675778),(355,1040450275608019079),(356,1103511116020621519),(357,846849517572517510034774736902),(362,235851754438688),(368,8486475169637500305608),(369,8671005660219421343883),(371,8892389117548709028058),(374,1058472920589369458),(375,1035946675981140174),(378,554663636046894385549053870113),(380,299616249518986732075724759071),(381,66800678634040638034854036),(382,3579078226246335963158),(384,111838699131638170830815282),(385,1058466323519676623),(386,1139543212648243404),(387,12175328513094859710474),(392,1053963273782313099),(397,71032915289033846801662066),(399,1139543211977171104),(402,12987070831177367224352),(403,111611974123661),(405,71032657025605217029382288),(406,11437499272096353927190),(407,101716369547403),(411,123709487816849),(416,106690950599804599530684447),(417,16107962464),(419,5111679772938415842519865623003168),(435,986374640459890742),(438,101716369547399),(441,70730204160229230425260170),(444,5050924178894851949597395089244358),(446,3579082699059637731350),(447,2535600816705977789725482202652727),(448,1085496717980852429),(449,12470512453668838203410),(451,118211795902578),(452,74962256311735308865028210),(453,120410819158130),(455,117112149532786),(456,120410953375858),(458,118211661160562),(459,120410684416114),(461,2810231492345649890613525151788741709409804310),(462,981901281160478835),(463,5111721883151915598359434178592798),(464,986399382491603098),(474,116009685147786),(475,8707921672962785788108),(476,13909362977973501091862),(477,1058472919582457970),(478,129758144512172),(496,7600743172038122463310),(503,103),(504,1917158),(509,1139547610023633080),(510,1139543212648259791),(511,75263491412736369298186390),(512,12765556771658043711519),(513,123709622419609),(514,11275657359),(515,67705601940171652054917151),(516,98967590625448),(517,614086269680446730454357508248),(518,1040455773166624936),(520,29319808829440772280672285),(521,4766920919889985027316399951921184),(522,8117274542246364086412),(527,69823620530027545866322034),(535,117269494288334069109948482),(545,8265105228602035347534),(549,9335169526510470668403),(552,1035926881885814831),(554,157240565883023),(555,65289927079803932852248712),(557,27506087995559712257204246),(560,1884218),(561,29319845736435318991872026),(562,1139540463198052466),(564,9298262518218454827164),(571,626472622171535567917967384691),(573,13824901167),(576,139104126099486),(577,129208120270962),(578,15705358563),(579,15436898419),(580,15705333875),(581,1013393482733314071),(582,118211795427475),(583,277331515939561726010775109666),(584,123615100291544634567647238),(587,123709890822301),(589,3547447),(590,1013430323420307610),(591,5838848023),(592,614091105937131996633853861981),(595,83569393745953),(601,1116976276444995638),(606,1013431426891849943),(608,37782326473739374294351901),(609,1085494518957547689),(619,9298240006262598221958),(624,986406526230118514),(625,1916982),(627,1058466322848489614),(632,8523373161384681005198),(633,1966134),(634,571996609764109550677863374870),(635,8302021235297884545177),(637,9298244509318241558704),(644,1058472916428152946),(646,554663027599163558450585395222),(649,67707778687504694805348448),(650,14020088512500852293692),(652,10552519480644684996630),(654,16712015951),(657,343045836346250665029640582780883600605216),(659,98968060395688),(661,16107814959),(663,9298276019114752237646),(664,9298140877039728304144),(665,1008927826391924880),(666,134155586912370),(667,134155586650226),(668,134154512908402),(669,1099002567986659442),(670,124258908258418),(676,262466865186225991416331452422),(677,7859263322892843270280),(678,136905641074802),(679,1121525514999603314),(680,139104664330354),(681,139104664068210),(682,134704470073458),(683,1135030266030170142),(684,128652524380175),(685,8855419025868774957083),(687,1135043461982617715),(688,9335169526511544582259),(689,1117027411990839411),(690,1135041810433212531),(692,9187559536327816569039),(693,7505115550092362133623752429551632),(699,1008905284121591904),(700,37783396492986988307603485),(701,11584821018158558404634),(703,10551803340134145040398),(704,9150666051479267893455),(711,1139543211641249949),(712,123709756661913),(717,11585046203638290464813),(718,10551929453568162258958),(719,14351864145614343323654),(720,14499438098204019736582),(721,1135030261869674529),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,777520038599202472565867233302),(728,3514655),(729,3547451),(731,9298276030114096889970),(732,119861197480051),(733,1687606),(736,3547417),(737,139103322103961),(740,1121530462063755417),(741,436896997308620825),(742,8523409193480435769459),(743,123705595469969),(744,35063091916325800731099158),(745,990912325082046578),(746,15052993570294320398402),(748,9298276029016866521177),(749,62679277158430),(750,26297162157928486757777430),(751,1121528813870317752),(752,3186995),(753,124259378307186),(754,544755279439118145865691332752),(756,1040455773166665935),(758,8080281956762583310425),(759,297135834677144667480610062360),(761,981902925864427635),(762,3416379),(764,66497856833787026402918545),(766,13872496542762679066649),(767,80273610948638),(768,810742502202146832),(769,131957100494954),(770,3187015),(771,16174973135),(772,98968060395691),(773,55616491349509745386070151),(774,309521584070553912365539541018),(777,1117015867454570701),(779,120410080870554),(780,1777718),(781,1139543212648267933),(784,86441553801713007995387935),(786,284755528881373903497283764246),(787,3514711),(789,1058472920589443186),(790,27808651527870649867649038),(791,123314123386405015691821122),(792,132506990731433),(794,76171477031524700146016371),(796,8523368657784717525126),(798,8670983144970466771151),(799,1040450275608510671),(801,1080944184179867760),(803,14631002247),(806,8892339553210977157153),(807,16107987058),(808,1067473522573025395),(809,8117553798412569755763),(810,8670983144970533838963),(811,1085497817760636975),(812,124806650757288),(813,1053922586415644778),(814,132503030816906),(815,226505905602592),(816,3416435),(817,3449203),(820,15101190198),(821,1121530463406276722),(823,12416606354),(824,119850391560219),(825,9335174029561080512725),(828,9150593986729276547159),(831,76171477229674284435521568),(832,65289410557456870878118033),(833,71032952232058840738758770),(834,120960977551507),(837,101166680875153),(839,1414224295265525810),(840,76171182131349938308202610),(841,98967590600762),(845,66498483964537087903039633),(851,26297162157928485549760526),(854,1139543212648358057),(856,810742502202212376),(857,123155503128600),(861,66196547657538609962229900),(867,6937292252650342671580691286982687),(868,1117015863091470423),(871,269902967976462551764787347462),(872,596758131850837821648973447282),(882,1139547610023583904),(886,1058466322848104590),(887,123709890912463),(903,9003029041347177382002),(909,927821796849270862),(910,55617266144289887205113992),(911,8080601732130087682126),(915,8154420235271450837128),(917,124259646742642),(919,124259109585010),(920,1103501769634365555),(921,15705317583),(922,1135006073687965820),(923,1098993768202395762),(924,113813212414094),(926,1080962878159519856),(927,111829881506892948957519927),(928,8338896712343852466290),(929,29319845682366284872990737),(930,1008919579853389968),(931,9150666047630171045977),(932,124258907996274),(933,1040449725315334286),(934,1950076232918024206),(936,127008761233542),(940,9298212975316300472413),(946,131956428505135),(958,37781108803955435071840278),(967,702614872076328991),(971,139104395567219),(974,12987052816778924843040),(977,86446830160536372779540512),(978,139103456174248),(979,86446239810629487265308694),(983,1585333595798167584),(984,9150666051479267508358),(991,103365435662481),(997,1067469673812541582),(1002,648571676547883039),(1004,35063091961364546388156490),(1007,12765561280206010277919),(1008,916150590515340939752727003166),(1011,1008892088638775327),(1014,8892389113699881304269),(1015,119857170497679),(1017,986407080079966322),(1018,16108011726),(1019,1058466323519627468),(1020,113813011112078),(1021,1966310),(1022,3383583),(1023,9150666047626010296409),(1024,129207784521866),(1025,3449209),(1026,1008859099196284955),(1027,1040455773166624934),(1028,1058473471284658290),(1029,119311441690777),(1030,986402131404865678),(1031,1040449725651321031),(1033,1040455773166624902),(1034,1035947767907999771),(1035,2892063),(1036,544759813427198308464242081834),(1037,9335137998015014060238),(1038,111829918476942290041921591),(1040,1058466873409683663),(1041,11437499272096421175334),(1042,977399330801049742),(1043,14228775057),(1044,3547423),(1045,8855419025868775497821),(1046,1044962121573064870),(1047,1085491220020125856),(1048,16108011627),(1050,977397681265098894),(1051,7637848342013284106256),(1052,14430052502),(1053,10551974489564368805902),(1054,1044962122311327951),(1056,127008760782983),(1057,123709622509775),(1058,1121523864993988761),(1059,1139547609016713330),(1060,1139543212648317130),(1061,1040450275608436886),(1062,4612172460517417549853),(1065,3514721),(1066,157786428899360),(1067,14228742344),(1068,3383643),(1069,103915124400275),(1070,2842939),(1071,37781108803955435071840270),(1072,1134987379708313724),(1073,123709890977999),(1074,1139534415280070816),(1075,15101231311),(1078,139103322218696),(1079,8080637785666051260531),(1080,3449175),(1081,107),(1082,1135043461982658740),(1083,3383639),(1085,10588949044705781800982),(1086,16624574865262352122691598),(1087,139103053766856),(1088,1117015867252219958),(1089,1062978720179503218),(1090,3416445),(1091,9187451414198067822728),(1092,14315123807345938333762),(1093,16107814942),(1094,1035951066040360999),(1095,1139547609419415666),(1096,27808651527885493341773846),(1097,10551974491763392094230),(1098,18136064257745605194104854),(1099,8523382168583599734931),(1100,1062978720179241074),(1101,3416411),(1102,2842967),(1103,123155772473377),(1104,9150666051479267508390),(1105,9187564043223227007144),(1106,12685041810),(1107,9150670557827942449320),(1108,86742604520875811462660118),(1109,1966314),(1110,123709890879645),(1111,37782510941167465126871057),(1112,15705309280),(1113,1135030266030686301),(1114,1687582),(1115,138554573168812),(1116,131956429463696),(1117,981883686357368922),(1118,3383667),(1119,8080646800016091431062),(1120,9150512885652569923662),(1121,36574286124867380446691360),(1122,1135043461982617789),(1123,1117012562408628251),(1124,1116976276981882938),(1125,299616551934913580619228512281),(1126,1135043453391888414),(1127,3088755),(1128,455612715245090992391564951686),(1129,13651153631026661179442),(1130,129207784546474),(1131,12617969311018801094687),(1132,113260167282715),(1133,1085496717980573866),(1134,9187564045425672847533),(1136,1058466322848465038),(1137,72846488503903778604712080),(1139,121510397894811),(1140,111834973429807369564209202),(1141,1116976276981882910),(1142,8458391268877788209022059355234330),(1143,1139544862318485724),(1144,13651108582383788974135),(1145,1139531116342493384),(1146,7933045819780329840787),(1147,139104060407989),(1148,11585073225236054728730),(1150,1884190),(1151,64986551913254707258335368),(1152,1058466323049865370),(1153,26296202859679909463449614),(1154,1013428127551111282),(1155,972895730905194646),(1156,986406529451376754),(1157,1040449725315760270),(1158,64987289796530653948436616),(1159,98967590600734),(1160,9298140911124588765262),(1161,995413729243398294),(1162,121510464995478),(1163,1116991675178483832),(1164,134704738697353),(1165,123709622509772),(1166,1058472919313989746),(1167,8080646800015419990166),(1168,1053941280395296874),(1169,8671014676764323889266),(1172,9187564043225643262066),(1173,1013428124396994705),(1174,16175079636),(1175,123709555318944),(1176,1058473471284396146),(1177,995415378779332754),(1178,684600475647664158),(1179,119310837670039),(1180,986407080079573106),(1181,968386083359498375),(1182,65289410570967669760229511),(1183,1017933926604423282),(1184,118211594494102),(1185,98967925956720),(1186,1292586425544015904),(1187,1058470171944542346),(1188,120410617782426),(1190,10551929440373620023313),(1191,27808651491856696322809878),(1192,2332704912893443004169322554933270),(1193,15503794342),(1194,9335137998015349260457),(1195,16926990841650492131688462),(1197,981888633891168346),(1198,130307833176253),(1199,132506990739625),(1200,188572754444320),(1201,3579064714900315308054),(1202,10551947470165694996502),(1203,1103500670391722134),(1204,157786428866592),(1205,3579064684661128249358),(1206,119857236664347),(1207,10551803340134145040406),(1208,64987548258139110620332170),(1209,1134992876326101017),(1210,1040449725517127830),(1211,12765709902292852490266),(1212,29319845736440270149648410),(1213,1085496716369961130),(1214,1032495794575179479632694444058),(1215,9297807598024261525520),(1216,1139544861244621016),(1217,1884366),(1218,127006881923171),(1219,1139543212648317100),(1220,16926990841650492131721238),(1221,15906537672),(1222,1135028616763613340),(1223,3579064684661128249366),(1224,284753715345052498618726211606),(1227,986402131270672523),(1228,7969898747490334834833),(1229,16980517037),(1230,57123921881760154756759566),(1231,98967590600871),(1232,1121528813870391410),(1233,1085491219952566425),(1234,10551929453568162258970),(1235,121510733349021),(1236,1117024664621220021),(1237,8892389116448459006066),(1238,1121528814205984944),(1241,11437373169657520209951),(1242,1121523315976634537),(1243,136903694655602),(1245,1966110),(1246,76473745632143375913828466),(1247,86446239531406310368337942),(1248,1058459725174284427),(1249,103915124400267),(1250,455610297282775803939853009032),(1251,9150666051479267770541),(1253,27808651527870649867649046),(1254,37783212025555599678210098),(1255,9298276030116244635762),(1256,8634085150470546735193),(1257,8892317047858767937690),(1259,69823546729544850863652978),(1260,123709823844509),(1261,1139534964968824946),(1262,1085496717980950733),(1263,92368641532038),(1264,3514715),(1265,103915124400158),(1266,118761685434451),(1267,626464157735231702525732356240),(1268,132503232192542),(1269,127558852821160),(1270,1099002568590942322),(1271,1080983764852793371),(1272,896308694488260742),(1273,16106569775),(1274,136904768585881),(1275,13651113095330674655303),(1277,4888642616122284800380874622828658),(1278,65288783476248604570755208),(1279,15435481135),(1281,15705358383),(1282,75264303281175584350568562),(1283,3039579),(1284,1040450275608486038),(1285,11437499272096421175318),(1286,6789194545029046280331),(1287,927840490828922958),(1289,139104597278877),(1290,8154181540642708160648),(1291,76171477279255118197964914),(1292,76171514199764863649734771),(1293,136903762043084),(1294,26297162157915291007500302),(1295,3039519),(1296,139103053611165),(1297,9298280541962477576307),(1298,9298086840444960792654),(1299,132506990485680),(1300,1062978719844090062),(1301,1035926881885814886),(1302,1013431426623324274),(1303,8892389109850852376730),(1304,8043753311868605218931),(1305,8523377665534265466995),(1306,1085496717980844237),(1307,41875225666782005104206695762565955729),(1308,15705161775),(1309,8670987639219748421766),(1310,1058466873409249419),(1311,123315045737123898500644930),(1312,123617129618052973334986786),(1313,136903761952921),(1314,9298280541963484373107),(1315,1810649),(1316,1058466873409659027),(1317,1121528813870227632),(1318,8855401009271242760281),(1319,136904768684185),(1320,1085496716705767594),(1321,1085496717511073962),(1322,1139539913509396685),(1323,963853889651286074),(1324,138555176853619),(1327,235851754471456),(1328,209463475404832),(1329,4612122900030191558685),(1330,8338910223695174844530),(1331,1418650926796947470),(1332,435807185773817442327222927495),(1333,1080949682677350433),(1334,8264992619920727711840),(1335,37782510941152621719928854),(1336,37782510941167465194053654),(1337,1121528813467689120),(1338,129207784661199),(1339,1139547609687883890),(1340,534845713757813220527819587718),(1342,16174932173),(1343,1058466322847522843),(1344,990912328974811250),(1345,11585118260681968443421),(1346,284752505349182113926925770781),(1347,7637861882501799166086),(1348,1117015867252219962),(1349,1585320401054195729),(1350,9187564045424867795058),(1351,55616380669045303061651592),(1353,56825306493165181198278796),(1354,1139531116342124698),(1356,8670956116770867437683),(1357,968391028141899890),(1358,8302021240799134081227),(1359,1400667868462891030),(1360,1917134),(1361,12765664862997775466522),(1363,1080927140004159539),(1364,66498963705985443386458250),(1365,8523364152535823220878),(1366,123709823770777),(1367,15100739608),(1368,16174932169),(1369,121510330515570),(1370,113),(1371,16107372568),(1372,128653061382168),(1373,1117015862554853409),(1374,1139534415481421978),(1375,8458391237142673787398800298926106),(1376,284755831075917288663582760974),(1377,39216992786671387072716754495661645964),(1378,4462657536922256616090412386558096),(1379,16108044342),(1380,1134940645161680925),(1381,1013398430535639063),(1382,1053928081825996833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1434070845b068d 0x2ad43de434781c2 0xdd41cf83470843 0xd2c17f832b06ba) (w 0x32420980f7004a 0x164a1a3c0990796 0xe7e339880709a2 0x106c55a89ef0e09)) (q (w 0x116623a863710b2 0x1164475845b1191 0x10841a582ff01c2 0x143437e4421804a) (w 0xbfc1a3839f0842 0x3dc012835d0696 0x1cc41ba80e10826 0x4f451883a70192))) (q (q (w 0xcac04c83c70796 0xa6403b4347876a 0x9414b85970542 0x7e0b080f7003e) (w 0x3d42ff8a13080d 0xd7426b401f803e 0xcac1a3801f01ea 0xf1c1e58a31074e)) (q (w 0x32404c813d0e62 0x26ec0b58ab6803f 0x1bec0b586bc80ef 0x7c1ae8076852f) (w 0x106a03bc3470656 0xa1409888f910ba 0x1ed43f381390ee6 0xd2c17f80770dfa)))) (q (q (q (w 0x19400f80f7004a 0x3241ba834702c2 0x4f451883a70756 0x270404c83c70796) (w 0x7e04c83cb0656 0x1904414815d0901 0x113c44f876508e6 0x10b40dc81a5116e)) (q (w 0x5421484db12a6 0x16402d805d090e 0x238403c831503de 0x65c0cd84dc80bb) (w 0x94303882700ba 0xe441c288e1062a 0xf2c06480e1003e 0x204c0dd401f8132))) (q (q (w 0x26400f84890056 0x17440383f080bb 0x17600f84890132 0xe1c303801f1155) (w 0x219a00fc09900ba 0xd341b9405d870a 0xd6c04a407780ba 0xf2c03b813d804a)) (q (w 0x7a03bc01f0132 0x2ab407b413d827a 0xd2c1a981cb0192 0x2641e5813d003e) (w 0x276428281268543 0x201c26883590b26 0xa8407a80150ff6 0x219c1ac81cb0752))))) (q (q (q (q (w 0x4f4470834b06a6 0xf1c1ba83b500ee 0x1de00f80990796 0xc07b86ef1559) (w 0x7e00f80c900ee 0x1de16083090731 0x2661e483ed1069 0x49e18b81350855)) (q (w 0x1ddc35088af0fb9 0x4f638087c50f72 0x3e600a80f90a1e 0x4f20e5c7d50ee5) (w 0x121c501850f1092 0x294303835d01f2 0x3e631f8127002a 0x3f400f863f0ff5))) (q (q (w 0x29c43b441278006 0x1943ae875b0ea6 0x3e43fd413d8de2 0x3dc00f863f01c2) (w 0x257a07cc00301fa 0x2574197800b03a6 0x52c20a8291052a 0x49c55882c301b6)) (q (w 0xc64030830d00ae 0xc07b817901f2 0x1b40bc89c480af 0x3e402c809881f3) (w 0x424087810d1016 0xc07b80fd00ae 0x93a07cc24b00af 0x1fcc119844f0abe)))) (q (q (q (w 0x4361ce804c8213 0x7541c3803f0585 0x202c49181bb05de 0xfc01d836e821f) (w 0xb0c51e8a32824f 0x75406d81470376 0x202c08781270242 0xc4af84fb09d6)) (q (w 0x874155829903ce 0xab2087c17904de 0x69c118810f0972 0x4d4026410f802a) (w 0x1d440a581530356 0x202c1fb84c700da 0x146c4fe893707f2 0x49e06c8003054e))) (q (q (w 0x202c523806d02a5 0x364001804113fa 0xf34084810c80db 0xfdc2f2812105e2) (w 0x211403682bd057e 0x85c00580d9024e 0x270c0bc8a0d0442 0x17c4bd8a388017)) (q (w 0xcbc035814b00c2 0x43c4e1800b020e 0x5e402b80f9002a 0x2e00180fd01ee) (w 0x2c07a80cf0e35 0x1cc10088e280af 0x238c2768a3880c3 0x79c03081530662)))))) (q (q (q (q (q (w 0x941b68295013e 0x5e400a805701fa 0x15e152810b020e 0x196407e880708a1) (w 0x54030c007133e 0x9ac030406b842e 0x1b607a81a080c3 0xa4a07bc271114d)) (q (w 0x1f8c22485ed02da 0x122445887030d46 0x1dc207cc8730642 0x171c1bd85ad1416) (w 0x1762084c9bf0736 0x42e2b785730a82 0x19dc24d8a0b0395 0x4260848abb0216))) (q (q (w 0x42437d88cd0fb1 0x238409c813d085a 0x12a425680f9123a 0x22400a847f01ee) (w 0xd2c17f835d0e72 0x12ac32b88a681ef 0xb4012860701ee 0x7ec03680fd0056)) (q (w 0x1ac00a8061052a 0x9ac02b801f06b2 0x3840bc810704e6 0x28d2016c25f0016) (w 0xc3c32940578702 0x181c4c140618582 0x33c507406b8582 0x102432c84d90616)))) (q (q (q (w 0x182036c4eb0c62 0x6840168883058e 0x3741948ac303c2 0xcc41558203017e) (w 0x1b410b829500e6 0x13ac03586310582 0xaac1b1824480db 0x37614881a90662)) (q (w 0x27ac26d81ab03c5 0xcd4198851f02a2 0x6a427586310652 0x6a406e82870522) (w 0x1ae275806b00da 0x54439850f0bb5 0x18fc00f8a0880db 0x37207bc78501bb))) (q (q (w 0x4261a780f99436 0x42e4d38133029d 0x43e241838105d9 0x23c2093c3030c0d) (w 0x92209ec2b10566 0x4c4078841b113a 0x29d406e87870f0a 0x120c15882af021e)) (q (w 0x1e0a0a3c8730f16 0x51e39d81470a22 0x10020d5c99b130d 0x3da0ddc2b1055e) (w 0x29440af87f701e2 0x8a414181d7041a 0x1e0c33385b31052 0x6ec3c3873b0a22))))) (q (q (q (q (w 0x51c09e866513c2 0x28ba07bc8730f16 0x1e1c18a80f70246 0x278428887830376) (w 0x1e2c0a3813d0cca 0xc6a07bc73b10e6 0x27744f682c30762 0x37209ec4831356)) (q (w 0x3dc3b54127824e 0x130c1a282de81ef 0x182429387510776 0x13a424185b7036e) (w 0xc120a3c4ed09d6 0x1bd20dbc0dd069e 0x3841be40f781ee 0x143c39d41bb922a))) (q (q (w 0x29d207bc0f70f12 0x178c2f441cb8906 0x1cea0e9c48301ba 0x3de07b878d0a0a) (w 0x1b420ddc42d0375 0x109a05bc0b7021e 0x3720eac30f12e2 0xfa441a41fb948e)) (q (w 0x1d52101c2d701ba 0x143a440f781ee 0xb9c1c442458906 0x120c15f872f04c6) (w 0xd7c1c442499012 0x9241cc80bb0586 0x9160018005048a 0x12ec0fa854d10ad)))) (q (q (q (w 0x72424182450cd6 0x7d60fb891d1012 0xc7400483990e91 0xeec16182cf05a2) (w 0x7de0fa848311aa 0x7dc397826303bd 0xc6434141df8906 0x2284264802f032a)) (q (w 0xbe24184fd034a 0xd6418e800305bd 0x22641c78387005e 0xafc0fa88d50776) (w 0xbe0ef848303ee 0xbc0efc4830e91 0x241a2831c805f 0x7d446a83bb005e))) (q (q (w 0x15444c0402f8906 0xbb40fb872b005e 0x622017c48311aa 0x1c3a0c4c47d05d6) (w 0x624395858d009a 0x21b42a882a28313 0x62416788650586 0x13bc17684e90906)) (q (w 0x219c514418983ea 0x120c0c4846503ef 0x7de24181f68313 0x7dc1608345076d) (w 0x7d60fa84831106 0x1a441ac808113f5 0x62424182bf0582 0x20601781f509a6))))))) (q (q (q (q (q (q (w 0x8c424181a713d5 0x2044c581f483ef 0xaf44968690848b 0xbc0fa84d30312) (w 0x4da017c2450102 0x2422040c4290d0a 0xd7404a4189862a 0x7d6093890b0be6)) (q (w 0x5a43e783370d55 0x916385897302d6 0x1e843f280310fb9 0x92628888730a1e) (w 0x120c49c8a5505d9 0xb0c176884a84c7 0x120c3f6838884e3 0xa1c2ba866a850f))) (q (q (w 0x13c440483d50722 0x210405d862b05da 0x120c00182c705ba 0xaf40f889c68177) (w 0x220c18589bd077a 0x276c131827109de 0x1d0450b41f18906 0x98e2418009072a)) (q (w 0x7de11889a903ed 0x7dc2db81a70f61 0x1d241c38271057a 0x7de05d82630906) (w 0x9c4143c38707a1 0x13ac0fb427185da 0x65c031888304e2 0x9c446a80bb04c6)))) (q (q (q (w 0x153c50240638906 0xc4c3a88749078a 0x120c13880bb0012 0x18220fbc1f100c6) (w 0x24c411781b9034a 0x65c1ca81dd0a7a 0x235405d806303ee 0x18e0f8848304e2)) (q (w 0xafc1c283af05c1 0x14fc29b40bb849a 0x7761ef8474832f 0x7c621e828f00f9) (w 0x5943e481850d49 0x1b8c3828a6b02ce 0x1fec28488aa830b 0x3c445489a483ef))) (q (q (w 0x225c3b187ad0452 0x31409180150a56 0x7dc3fd877b0e0a 0x230a0fbc133030a) (w 0x1fa43e4826702d6 0x10b41eb83f5097a 0x5ac22287c884c7 0x1fd2138c705030a)) (q (w 0xb0c131803313ae 0x1b1429c853f0762 0x138407980c70e0a 0xe5c0fb84271292) (w 0x1e6c48088aa8067 0x293423887050682 0xe5c0fb8427085a 0x98e3b180330f5a))))) (q (q (q (q (w 0x9cc0ff84690af9 0xf444341ff9486 0x269c06981770527 0x2524521842703fe) (w 0x5de019839703ee 0x7fc4d384bb13e9 0x1d0c3cd89010456 0x1c1407881770d4a)) (q (w 0x10b44a487c904c6 0x1eb41cb81f7084e 0x16220bbc7630066 0x89444285390a7e) (w 0x3c44b7877d0b8a 0x1fac38281ff851e 0x5dc2228abd0dc6 0xe5c0fb8427085a))) (q (q (w 0x1d8c01987ad0ef6 0x5b414986a482ef 0x1b143e48a4301a6 0x61413889a7088a) (w 0x25240bb81610e0a 0x5de1cb81f7084e 0x273a115c8750a71 0x109c54a84490c9e)) (q (w 0x1e72131c39703ee 0x6144b78271902e 0x10b43e482630dc6 0x1dec1cb81f7084e) (w 0x1eb438280f10fd2 0x7fc3f542638066 0x111455e86e3030a 0x98c382877b085a)))) (q (q (q (w 0x1eb41cb81f7084e 0xce3b181770066 0x2400283570129 0xa3c2d9868e82ef) (w 0x19443f5866709b6 0xb0c43f852d0dc6 0x251c0bb847f0742 0xdd4019877b0012)) (q (w 0x7dc20e880d071a 0x22ac524890103f6 0xcc3bd822903ee 0xcc0048947090e) (w 0xb0a019c8ab0ec6 0x269c2138061071a 0x9bc135873c82ef 0x98e019824a83ef))) (q (q (w 0xa3e455802f0ff5 0x133c2a4429384c6 0x2a8c03f808500f6 0x1dec4f7873f02be) (w 0x198407887bd0e5a 0x18a431188291136 0x1eb4191837b11ae 0x2bc1eb83f30806)) (q (w 0x1d8c38282630f7a 0x1ee2e786a50526 0x5ec23e88ad0495 0x33c3cd407b80f6) (w 0x5ee48d834d00ff 0x11f406f85cd0fe9 0x1dea0bdc29302f6 0x1d8c245842d1122)))))) (q (q (q (q (q (w 0x1ec36286a502d2 0x5ec3d6837b0e0a 0xa8613187bd0526 0x219c09180d703f9) (w 0x1e6c414894d069a 0x11405980850c52 0x1eb4150847d07ae 0x24352816902f6)) (q (w 0x1b1414982630f7a 0x1d8c382807b0916 0x1c1413189ee808b 0xcfc1ad879a810b) (w 0x226c042815f1546 0x2cc31486231052 0x114382848b07ae 0x1ef4149807b0ec6))) (q (q (w 0x1ee022809d04c6 0x11403d83370f59 0xd6c54340458302 0xbfc162833d0f36) (w 0x141bd8aa30786 0x171444d87bd0012 0x156c0ac85c710e2 0x1ee3828263008a)) (q (w 0x80c48d83610129 0x543fd852b01ba 0x24002807b0f5a 0x2161ad824a80f7) (w 0x1b8c03d81650d4a 0x1fea022c705008a 0x122c1f9807f0c72 0x11407887ad0012)))) (q (q (q (w 0xa4c3b180050e0a 0x8941ba8846808b 0xf5c3bd827f11ae 0x1fac53b81d1050a) (w 0x17d43de842d0866 0xdf42e388710b8a 0x1eb407887c9134a 0x26dc01d873c80f7)) (q (w 0x290a03fc2730242 0x54295807f06a2 0x1b8c139868b01a6 0x5b40b386c50d4a) (w 0x98c03d816102d6 0x1c143b180450f92 0x324063822a80ff 0xec14c8a8f0242))) (q (q (w 0x69c0bc80d30f7e 0x1fac14c89e6812b 0x18dc2388325085a 0x1a940b689a50ffa) (w 0x246204ec4110dc6 0x314547811b0c26 0x93c2a98555146e 0x25442d873d045e)) (q (w 0x1b8c0bc80d3013a 0x1f2403f87470822 0x1d8c13187bd008a 0x7e204ec7050f5a) (w 0xa5446882ab018a 0x1404e81a50d16 0x1044371817901a6 0x1143e4807f0e8e))))) (q (q (q (q (w 0x1eb43b182630f7a 0x3c44c7409d8e0a 0xec4510856681af 0x285429c803d02f7) (w 0x52c06280cb019a 0x5b4352806f02a6 0x9ac0fb885b01ae 0x34c0bc809d04de)) (q (w 0x1fc3a384110dc6 0x98c3de80450f92 0xf638287ad0ec6 0xf4362816b01ad) (w 0x1c143d6807f0e8e 0xf63b180450f92 0x1fe02289690f91 0x12640c78aab0fad))) (q (q (w 0x14e429a822504ae 0x200c2b885730a7e 0x11d4320863b0936 0x250403f815b00f2) (w 0xe5407083d107da 0x1fa44c780e30d8a 0x1d8c38280450f92 0xc8c183407f807a)) (q (w 0x16a440588310c2a 0x12c1e889750d8a 0x106407080e301da 0x21643cd815902b6) (w 0x190431b84631052 0x1ef439680af08e2 0x98c02287c90e0a 0xce4405404b81ee)))) (q (q (q (w 0x3cc0bc83d11552 0x99c14c85990d8a 0x20ac219807f0fd6 0x1ef4004804b085a) (w 0x1d8c02287c904c6 0x12e3f4803d072a 0x2fc02689750ff5 0x5b4352807104c6)) (q (w 0xe5407983d11016 0x1b8c0b586c5007a 0x1143e4870502ce 0x25203fc04b02c2) (w 0x1fc14a885b03ee 0x59c36286a50dc6 0x1c14025816b02da 0xf42025c0450f92))) (q (q (w 0xf5c3ff807f81e6 0xf41ca80450096 0x1fac0b58a6e8097 0x31c07988470d8a) (w 0x1ef41eb83d101c2 0xe5402287c90e0a 0x2560258263007a 0xc9421681630fd5)) (q (w 0x1ff4371863708e2 0x5ac071815905fa 0x1b141fc807e813b 0xe540258095013a) (w 0x98c3de8763007a 0xf602287c90e0a 0x169a000c0f70001 0x3dc2d4404581ee)))))))) (q (q (q (q (q (q (q (w 0x1fe07b82ba8097 0x175204ac0f71111 0x3dc2cf409d81ee 0x58e07b85a0815f) (w 0x12420c7c0f70569 0x3dc51f41f781ee 0x40607b810083f3 0x23a0fec0f70c5d)) (q (w 0x3dc217408f81ee 0x22ac32784d481ef 0x2e004800a8407 0x24ca0b8c7e702e1) (w 0xd642b4410d821a 0x3c40f589a48457 0x152c0e7811a83d7 0x20320e7c3a50756))) (q (q (w 0x156442f422f862e 0x1de438186e10452 0x95e43987e50ec2 0x5d444f86bb04f1) (w 0x58411780510122 0x4741d5840a84c7 0x1114212814d13b2 0x8bc028831709ee)) (q (w 0x5ba028c26302c2 0x24413180510b22 0x218c2144051845e 0x10144a9414d862e) (w 0xbdc179811f04de 0x5340ba889f132e 0x2400180fd00a2 0x1460b0822f0122)))) (q (q (q (w 0x7ec4098a3d0911 0x29d4501414d8006 0x5444f814d090e 0x144484822f0122) (w 0x1742124091862e 0xc5c028809110c6 0x121c0f78a0280a3 0xc5c484842903f6)) (q (w 0x1a9c3b0405d802a 0x107c162887300da 0x224028822f00f2 0xdd402e800910de) (w 0xfc418b842b0852 0xc5c4e9842a80a3 0x53642a859c8123 0x16c1dd80910ff5))) (q (q (w 0x174004886f00a2 0x21f2028c317045e 0x6ec34f888d0106 0x22dc1ae889f00da) (w 0x89411880e10352 0x18f42238ab31226 0xccc0518a810722 0x136c17184870f96)) (q (w 0x5418b800903de 0x16409a805f0246 0x16e00a8a0300a2 0x4d41ae8359113d) (w 0x14140c2405d80a2 0x14409a801500ba 0x23e42408ac880bb 0x1bf2048c6670b66))))) (q (q (q (q (w 0x23cc31e870b109a 0x1f2c048852d06ea 0x7bc26d847f09be 0x5428582290e06) (w 0x1743fc805f0246 0x1b3402c83170de2 0x1b402886f3026a 0x1f2c30382028123)) (q (w 0x28e0288059062e 0x1d843f281ff0dc1 0x142c3bc41ef8a16 0x23cc188842d03de) (w 0x4d400a80a30716 0x16448580890ff2 0xc5c1dd809100ba 0x28e02d805100be))) (q (q (w 0x23cc1ba81eb09c5 0xd2c16287f90246 0x242c044809100ba 0x14402c831700b6) (w 0x22ac1ae825683df 0x28c02e813503de 0x8a43be41ef80a2 0xdf436e87730f9e)) (q (w 0x23cc410863d085a 0x48c07881eb06ea 0xd2c16287f9026a 0x224051809100ba) (w 0x17c26d87cb1216 0x14402c831703de 0xff44f9405b80b6 0x19a43ae884d0ed2)))) (q (q (q (w 0x137c02d86d30ea6 0x4d402e81ef09b6 0xc5c00a805100be 0x1445248a3a80a3) (w 0x16e34280510336 0x2a0202ec391084d 0xfcc2d189a70652 0xe4449c89411016)) (q (w 0x1c7202fc2450d96 0x86c10a873506da 0x1aac01a8071015a 0x5843e785a302da) (w 0xfcc49740918e16 0x70416180910147 0x1b2c54d816110c2 0x231439b4091848a))) (q (q (w 0x7be0698153082a 0x5b435580710662 0xfcc1fc87cf0b46 0xe544a083d10586) (w 0x2a6c38581610122 0x1f72048c2450d96 0x7bc026897507de 0x168c0b686ab00e2)) (q (w 0xb0c1f983f90f9e 0x5841ca894107a2 0x9143658a9b0e16 0x5428887a0809b) (w 0x1f3c0b686ab0126 0x134430802907e6 0x914365805f0122 0x14143f5404d8e16)))))) (q (q (q (q (q (w 0x1f3c0b686ab06c6 0x28c365405f8e16 0x540b0805f048a 0xb0c169886080bf) (w 0x2182048c0db0186 0x4641618023091a 0xf4c1e880910d02 0x17c40581610b46)) (q (w 0x91436581611256 0x115c1ce83ce8123 0x125c22982f705d6 0x1ba43e789d9088a) (w 0x244355816502da 0x17c12286cb1016 0x1363858161009a 0x162a02fc86308f9))) (q (q (w 0x17aa048c28d03da 0x5ac12c80a385aa 0x5ac16a40c381c6 0x10c4292897883db) (w 0x2bc03f822d025e 0x3442de85bf0bc2 0xba400980b10746 0x8dc0b581050206)) (q (w 0x170432084748027 0x17f42b9825b0026 0x30c0f686750bd6 0x4e1f3816b01c6) (w 0x2be3cf82670d71 0x2c637b835d0e09 0x141428880ff02ea 0x30e235816b002a)))) (q (q (q (w 0x346352816d0e09 0x40e135826f0c01 0xa0c021812305e9 0x82c0d880450e4e) (w 0x234c0c980e1016a 0x22f40608a0b1046 0x19dc336849b0b66 0x181c25680db0ade)) (q (w 0x1c2c4668521069e 0x277c03381e509da 0x9cc152890f0e12 0x5d40b0825f04d6) (w 0x1bdc37586ff0a1e 0x21cc38180150a22 0x1b403286f30452 0x1d40a540b593c6))) (q (q (w 0x78c2ff8a51018a 0x27a406c88d10016 0x58405a82ab042e 0x5428886f702ea) (w 0x1d64f188730e06 0x93c52881db0bc9 0x85c4f481e301b2 0x2082001c0030556)) (q (w 0x234c3f08375134e 0x15bc044866d117a 0x14841a784ad1276 0x13b438588cd144e) (w 0xdb415287090f2e 0x8cc001825f04e6 0x278c03a800505b6 0x144437b817502c2))))) (q (q (q (q (w 0x143c38088730e06 0x1943798229002a 0x1f84044400380da 0x11fc45e8a75107a) (w 0xa142c389cd0cfa 0x1c2c46684df0556 0x2554318826f0432 0x8a4001821d0972)) (q (w 0x1b438187010de6 0x21cc03281610dee 0x54287851102ea 0x128c2b588368007) (w 0x19f423f88bd14ea 0x8a42a08587139a 0x143c35088730d46 0x1a5c00a85110d32))) (q (q (w 0x74c0a340058d56 0xaac55d8285000a 0x18c4137821309be 0x69410e84b912aa) (w 0x5d40328161034e 0x143c35088730d46 0x1600a85110d32 0x1d614a82910c01)) (q (w 0xd3c1238a470bc9 0x85c30080b581b2 0x1d40ba81610556 0x14a4467856e820b) (w 0x11fc241822912fe 0x2aa417c872a825f 0x7cc34e85310112 0x236c53a840d03c2)))) (q (q (q (w 0x148430384ad025e 0x40c55d806709da 0x41412f8273054a 0x1a6434b800500ea) (w 0xc0b686a30d42 0x1444282850f01a2 0x58400a887302ea 0x52001c06508d6)) (q (w 0x1d613e80058416 0x54a001c00302e5 0x482068c06f053a 0x1892081c2751486) (w 0x299c14141058866 0x51e1dc8570825f 0x155a0a5caa70ec5 0x26220b9c42d0b32))) (q (q (w 0x8a40c9c26701c6 0x76e21a8a5e834b 0x1dfc46488cb0d6d 0x78e079851283c3) (w 0x28a20f2c78f0de5 0x2374276848706ba 0x142c36185050d8a 0x19320f6c215002a)) (q (w 0x864358826d0522 0x7b60ba81ed156e 0x7be23580c30d65 0x143c36181d30d81) (w 0x1afa0f9c01510e6 0xd743e441fb955e 0x5428885050f26 0xaac3458a6c83ff))))))) (q (q (q (q (q (q (w 0x7be0f781fe8407 0x1f120ccc00b0331 0x14442878793105a 0x7be19b81ee8427) (w 0x29aa10ac48313d5 0x7bc0b88ab506d6 0x125c22285b882e3 0x5bc0f7c0a502fe)) (q (w 0x14aa10bc17102ea 0x5d40528217105e 0x58400a817102de 0x125c2dc817e814b) (w 0xfcc0f7847c82df 0x1aac2bc869682e3 0x2f40b286a90d3a 0x263402a83710456))) (q (q (w 0xfcc23e8097125e 0x58403280a502e2 0x5942818698812f 0x218c0c280bd1116) (w 0x5c41f9847d012e 0x1b5a04bc161014a 0x54288869902ca 0x25c1b2835900aa)) (q (w 0x2940b883f308fa 0x69c53c405582c2 0xecc559866f0462 0x241443380f301ea) (w 0x1541f9847d145a 0x21202ac161014a 0x67a02ac05506d6 0x92a042c0f50016)))) (q (q (q (w 0x47c405836306a2 0xec13788ff010a 0xb0a042c161014a 0x41c05680711072) (w 0xaac09c80db0222 0x34c068800c812f 0xb0c166809a817b 0xf4c0a8807100d2)) (q (w 0x44c08380290fde 0x2f409c809701b6 0x2f614c82ab04d6 0x544135806f0e69) (w 0xa5439a40d18556 0x3cc02641118522 0x25a026c7ef00b2 0x1cd4026806f017e))) (q (q (w 0x44415580d104d6 0x5840528085017a 0x2fc02c8096809b 0x16603781511552) (w 0x256c155826b1176 0x15dc14a805881a3 0x344219820304d6 0x5840528055009a)) (q (w 0xa2026c42d010a 0x1bc0d081530226 0x36c413809a80b3 0x21ec22a409b82a6) (w 0x504405811901c2 0x35404d80710142 0x16432c836d0d26 0x4cc155826b04be))))) (q (q (q (q (w 0x202c48f409b826a 0x196c0168a531002 0x54282850b0c86 0x9ac32c836d0812) (w 0x28609a8133014a 0x26c0508a690341 0x2140328133026a 0x584155804d085a)) (q (w 0xbac1e9409b814a 0x36c08981070586 0x26c0a8817d00e2 0x10b40b080a50556) (w 0x145c0f4848e8137 0x161c1308265099a 0x19f413e85710ada 0x199c45e85b30cda))) (q (q (w 0x8a448b863511a6 0x2861ba85650b92 0x196c38f82c90499 0x293c439851d0b92) (w 0x28aa068c29907f2 0x14a42568495094a 0x34448b86350ada 0x23e42fb88030cc6)) (q (w 0xa7c05084270246 0x354114818b08da 0x1c4cf85770876 0x216c08886590d26) (w 0xa6414882951386 0x10b4026809b050a 0x21402a80a500ca 0x16cc03a825c809b)))) (q (q (q (w 0x183434381550936 0x19411480758a2a 0x135c45180ba8137 0x142c126865b0592) (w 0x1c13980150b92 0x28403a89168143 0x196434980d50452 0x278c4e1885b0222)) (q (w 0xa1414c8291052a 0x1340428065014a 0x29d42888a0e80eb 0x1c32c850b0cb6) (w 0x9ac042832f002a 0x2940b080750556 0x27c4d380588143 0x1660d080350382))) (q (q (w 0x4d40a88839134d 0x28403780590016 0x58403a82ab014a 0x42c1fb899880b3) (w 0x1d402c80f301a6 0xf4202cc161014a 0x2a4c50a80cd022a 0x34c006806f1552)) (q (w 0x432004c00901e6 0xf441d38075904e 0x27e09c8a470272 0x16dc3f785f90cb1) (w 0xe7403a80bd012e 0x27c06d811307a2 0x9ac004866f04e6 0x2ad439e40758556)))))) (q (q (q (q (q (w 0x3d4005802d0342 0xaac135800900ea 0x1640428161014a 0xb610780148013) (w 0x17ec44a85b102be 0x1d609888f90452 0x2343a4801f0e35 0x25f42e2801502be)) (q (w 0x1c32c80e100ea 0x95203ac6930262 0x16cc33e88f9032e 0x19643ef863310b2) (w 0x14ea046c6930262 0xfe443a89170136 0x1d4046837507a2 0x44432c86930aee))) (q (q (w 0x270c42d895b114a 0xa64148829513c6 0x13402c8009050a 0x21402a80a500ca) (w 0x13607a860a8013 0x54a02cc0a911fd 0x2c034811b148e 0x36402680590346)) (q (w 0x14144a1404d84d6 0x584052804d00b3 0x14f2026c009002a 0xa4402c406986ea) (w 0x260048015009a 0x13602a816703fd 0x1444371835d0dad 0x2402680150a0a)))) (q (q (q (w 0x141428880b08013 0x1e4a004c009002a 0x59c371404d819e 0x14a202cc7c90e0a) (w 0x1e4a03ac0c1037e 0x88c00a8511016a 0xa4415581a9034e 0x2444f816104d6)) (q (w 0x372042c0a500aa 0x212046c74b0132 0x1a042c0090006 0x1e07a836d006e) (w 0x294079800b001d 0xde02a8009113e 0x9bc08b81cd0555 0x24344f888f4812f))) (q (q (w 0x33404b800d00e6 0x14c3238037001e 0x2940b0814f02a6 0x21402a8009113e) (w 0x14e0018212801b 0x5442d8097838e 0x3414a8007054e 0x21402a8009113e)) (q (w 0x270a04cc161014a 0xa9c04c800f012e 0x3414a8007002a 0x21402a8009113e) (w 0x45a04bc161014a 0x1c01b8097053e 0x2940b0800d052a 0x21402a8009113e))))) (q (q (q (q (w 0x4d4099800e801b 0xc9c1d0400f913e 0x45c01f800f082a 0x1c01b829f11a2) (w 0x227c0528161052a 0x3404280550012 0x8c45f82c2807f 0x1cc40581190072)) (q (w 0x54c00780f5000e 0x584006803f029e 0x154004889f014a 0x3d449e4007810a) (w 0xbc41e9400d87ee 0x14c00a400f87ee 0xa9c0078041038e 0xdc02a8009014a))) (q (q (w 0x29401b8161142a 0x202c1e9400f800e 0x14cc07a82d90662 0x584003800f001a) (w 0x1e02a8009014a 0x5428886070f25 0x227c052800701b6 0x2400180550012)) (q (w 0x1aac0b6870a800f 0xc3b2400d8f9e 0x1540048007002a 0x105c50388d2800f) (w 0x3e06182768013 0x246c06f816f08f9 0xde0de85ee8047 0xf4416180cd0d35)))) (q (q (q (w 0xfe07980d3091a 0x1061e9882507a9 0x34c54780c51389 0x9601280fc80a7) (w 0x36c41382050c05 0x2b40298025022e 0x9bc10d803b000e 0x58414a82911242)) (q (w 0x1eec3ac837e804b 0xe94029c4270a72 0x22445282f30586 0x1de41428761000e) (w 0x14a02ac2990fca 0x21d402a80c70192 0x48408b81030fc6 0x5240a2814300e2))) (q (q (w 0x2484137803b004a 0xa4414a87790fca 0x2240b082850532 0x22aa012c761000e) (w 0x9ac029c2ab0442 0x1efc0b0806f1242 0x5840294055804a 0x282c29c406f804a)) (q (w 0x1c0c3bc866f01e2 0x15c429f825f0ec2 0x190431d849b1006 0x54c21688e708de) (w 0x97c02a81611526 0x22413987e307ba 0x1be012806f000e 0x36c413820504f5))))))))) (q (q (q (q (q (q (q (q (w 0x1a040bd406f80de 0x9ac4a88a470a72 0x10b43b0825f04e6 0x14c549812311ce) (w 0x31438187bb01e2 0x2a4c3bc81330196 0x15403780d3017e 0x1c0448161004a)) (q (w 0x5ac38140258ec2 0x1c0a012c0250d86 0x2b3401286a302da 0x1f8c13985de804b) (w 0x280c06e87ab07ba 0x202a029c3d71472 0xfc406e8055869e 0x263a037c8ab1542))) (q (q (w 0x943bc80718262 0x1d8403787ab01e2 0x29c2039c7bb0e06 0x223c3f2877901e2) (w 0xf5c1ee87e304e6 0x1c0c3b0802500e6 0x1ce3dd806f0f56 0x171421688ed0eb1)) (q (w 0x1de431081311122 0x943dd807306f6 0x1d8403787ab01e2 0x1412e40738e06) (w 0x171c2fa85ad0506 0x3c401289a50b8a 0x8a4381806f0f56 0x13e2002c7610ef2)))) (q (q (q (w 0x80419c85630322 0x5442cc859701b6 0x5e414c829b029e 0x1409181250dc2) (w 0xda002c7790e06 0x89c12e879d0516 0x17d42d6863711f2 0x2a142e285c70ffa)) (q (w 0x113c37081251126 0x1f443948005085a 0x1eac07880ff004a 0x8a4039870300de) (w 0xda002c7610ef2 0x24412e879d0512 0x22142d6863711f2 0x17142e387fd0bea))) (q (q (w 0x8a407889a504a2 0xa34129807e806f 0x1fe13485ef0be2 0x1fc11c823b0b11) (w 0x6f41ec83db00ff 0x282c12e879d08e2 0x1ff444285ad0c6e 0x21611485c50b8e)) (q (w 0xddc2a283d90ba1 0xb6016825c8123 0xf6c23886410936 0x1bc3d580f1004a) (w 0x17aa04bc7030ec2 0x6f412e809994be 0x1674530809700fe 0x1f9404880ff010a))))) (q (q (q (q (w 0x3c43bc8229000a 0x1d84381806f0f56 0x1fe39487d1004a 0x67412e80170089) (w 0x1454320828d0936 0x1fc3ce826504c2 0x4b4042859d14c2 0x1f9407f80370256)) (q (w 0x3c43bc8229000a 0x1d84381806f0f56 0xde39487d1004a 0x9401b80991365) (w 0x1c0c3b087790452 0x5201bc06f0f56 0x1ca40fe81f70116 0x1c0c03787ab0fa2))) (q (q (w 0x8a405189b280ff 0x94481825100fe 0x1c0c3b087790452 0xdc21d806f0f56) (w 0x2692042c0050fca 0x1c0c3b0802500fe 0xb203fc06f0f56 0x8a403f85c70b5a)) (q (w 0x1c0c3b080f10ef2 0xdc21d806f0f56 0x25a203fc0050fca 0x17ac016408b804a) (w 0x3c4012807f05aa 0x8a4381806f0f56 0x11d2016c7610ef2 0x5203fc43b03fa)))) (q (q (q (w 0x16aa048c7610362 0x7dc47c828d0512 0x9740de807f0122 0x1ff42fa85ad0c6e) (w 0xb42ce85c50b8e 0x143f28037010a 0x1f4439487790452 0x1bc3d580f1004a)) (q (w 0x7aa002c7030ec2 0x2540fb8605047e 0xb0c00882e503f2 0xdd418b80770cb6) (w 0x144421384290f32 0x53c06d80d3002a 0x1eac01287d10e52 0x10ec381876100de))) (q (q (w 0x1b843bc81790872 0xb6039842d087a 0xf5c0fb808b1349 0xe4172811f03f2) (w 0x1dc32d82c30022 0x1e641c5801f062e 0x14442e984270852 0x943e88729002a)) (q (w 0x10f4370842d0f56 0xa54148892104de 0x1bc3818761005a 0x10f4370877902f2) (w 0x263a008c073000a 0x48c00a88ab00a6 0x1eac07880250022 0x46381876100de)))))) (q (q (q (q (q (w 0x1eac0788025131d 0xb6381876100de 0x14443cc83551155 0x9400a82810586) (w 0x1664381876101e2 0x1f8c1ee81d900e6 0x1f94002829914ee 0x1bc3d5842d0022)) (q (w 0x1b84092802c806f 0xb63818779006e 0xf5c1ee81d10fc5 0x10b400887e5005a) (w 0x46002806f0f56 0xb600a80531155 0xe0c15b82cb0029 0x58c000860f0c3a))) (q (q (w 0xf0402380190172 0x21dc2ce89a5077e 0x11c432086371052 0x1eac07880250e52) (w 0x103c381876100de 0xb40088073000a 0x38c4b4815c8003 0xf5c39c80790e06)) (q (w 0x9406e82d701f2 0x280c00086c30ec2 0x20a43d14005802a 0xe9432082c506f2) (w 0x258c494854d075a 0x12241ae860703ba 0x22ac50181910386 0x11ac4e88015004a)))) (q (q (q (w 0x1b0c00287ab01ce 0x5451c87610002 0x461f3865e800b 0x96c107883b0e05) (w 0x9400887fd0276 0x143f18267002a 0x463b080010d86 0x1d8400880e30e05)) (q (w 0x206a000c0010d86 0x4fc00940118906 0x1c543ba82090de6 0x1c437840138ea6) (w 0xb6133875b0ea6 0xb4009807100d9 0x63c4fb80ea8027 0x21dc219837b0a82))) (q (q (w 0xb61928637117a 0xde3b881050f01 0xe61bd84331121 0x11e37889910ea5) (w 0x175a002c0050f8d 0x1ed2022c1b5008a 0x3dc4e54053900a 0x3c41bd81310fa6)) (q (w 0x220433c83dd07b6 0x3c4196406f8112 0x1c24078803880e3 0x1ce44083dd0bb2) (w 0x1dfa03bc0f11321 0x188203fc7530412 0x23dc32c408584e2 0x18c044408b8b1e))))) (q (q (q (q (w 0x3f2031c0e101e2 0x48408d80350192 0x2461ee8076806b 0x201a02ac0550d95) (w 0x22c2b04095832a 0x10b417c408b89d2 0xf5c06e8a88812f 0x26e03c896a8133)) (q (w 0x1dc02781b300dd 0x8a43e6808906f6 0x210c06e404f8ece 0x26e1eb809a80df) (w 0xe82046c0dd011a 0x77a04fca3d03aa 0x120c49f838b0a12 0xf74092898e8143))) (q (q (w 0xf5c12140a381e2 0x275a052c0e101ba 0x2a621f8441097a 0x3740548a9d1501) (w 0x4043db85a48153 0x12436740ad8262 0xa0c4bb858501da 0x278433e815902b6)) (q (w 0x199445e88290b66 0x181a024c4330cce 0x25aa05ac48513b6 0xa603c802907ae) (w 0xb3418282870585 0x10605a8041069e 0xb0a05ac55111dd 0x2e654d880b120e)))) (q (q (q (w 0x2ee0ac8123043d 0xedc4da84ed133d 0x120c498805705da 0x236200ec4b5003a) (w 0x288a02bc123013e 0xe9c233409f87ea 0xf4423e892f0046 0x112011c0e11596)) (q (w 0x1272022c1bd031a 0xa3405640bd8302 0xf4c1c2880e815b 0x30640580bf87a2) (w 0x282c095804504b9 0x66c04a40458452 0x30e40b80ba812b 0x31606e83eb1555))) (q (q (w 0x1d32064c18700bd 0x11c4278864100f2 0x29402e842d075a 0x25d407080dd07ae) (w 0xdd400d405d8722 0xe84480861105ca 0x3bc09181f70da6 0x21dc0ae815b0afe)) (q (w 0x1ebc32086371052 0xcec24984e3062a 0x22043b387110112 0x7c43b4401b88d6) (w 0x4dc06686d311e6 0x1bb427382db06ce 0x1e4271831511c2 0x1443b388810036))))))) (q (q (q (q (q (q (w 0x21cc000401b88d6 0xa0c53f852c814b 0x5453a820b08fe 0x16b403880a50197) (w 0x17142e385f50cc2 0x6c11480890b3a 0x16c216837c819b 0x238437682db0246)) (q (w 0x33403c80a5062a 0x6e044801b01e2 0x2082066c359158d 0xefc1ba80cd10c6) (w 0x1b4c4b785c710e2 0x32405580a70966 0x22c2053c6190eba 0x1c2055c01b0e66))) (q (q (w 0x17d433085ad0196 0x8a42ce85c50b8e 0x1b742fa8a828193 0x21fc4d385c50f9e) (w 0x48c02d89a510c6 0x238437684e705b6 0x2ac18a80c900f2 0x22400d80a70452)) (q (w 0x439987c68037 0x6e00d81cb10e6 0x30a02dc8730ef1 0x29e18a87af07ba) (w 0x218c3fb89d90101 0xc5405387730caa 0x1d4c078805100b6 0x72c3bc40ab8112)))) (q (q (q (w 0x6c3bf80ab10e6 0x20f40e4840c8037 0x2ae00d8489100e 0x25ac093806f0685) (w 0x238430b80790246 0xb5c055831505e6 0x2ae00d80dd07ae 0x2a4241805d1161)) (q (w 0x6e00d80ab01aa 0xf7402ec9690b39 0x16c431386c68153 0xda412e89a70bd6) (w 0x1b5c0548087041e 0x28c078822907ba 0x144429587570f3e 0x17ac4298a8a8147))) (q (q (w 0x4ac0968045011e 0x6454f825c808b 0x28c00a4017802e 0x11d200cc0890036) (w 0x1db43a98a890682 0x22400d846b0032 0x23e0c389a28033 0x69409180bd11b1)) (q (w 0x1e7c3c9808f0d72 0x1e7a051c5110a56 0x28c00a40ab87c2 0x6c00c81570b76) (w 0x12dc26182148033 0x2844ee82c30147 0x5451c80bd8906 0x166c2c340c38496))))) (q (q (q (q (w 0x29042fa8885051a 0x3260ae89570b8a 0x32e00580f50e35 0x2062066c01b0495) (w 0x2a84529830f03ae 0x1e840f886d7089a 0x1ae4060844b0a5e 0x8a43cf80e101c6)) (q (w 0x198418040d18eae 0x57406485c50c92 0xfc06540c98452 0x5e41b1880b0182) (w 0x56201fc369134e 0x17ac4d385b100ae 0x21c107825d06d2 0x1e840f886d70192))) (q (q (w 0x1c643ca84930a5e 0x3443ab82290f3e 0x21cc0618019019a 0x15e00d80151472) (w 0xaa44a9802b0389 0x1e9405f806708ee 0x15843568305141e 0x28e402b844b1336)) (q (w 0x3340618019002a 0x10c02540578036 0xc8c1c9809d0e36 0x3b406082c707a2) (w 0x1c643ca80e101d2 0x1b5c01f80868087 0x14bc3d08a630192 0x1e7c38c87950926)))) (q (q (q (w 0x254a01fc7570452 0x1e9407a84770372 0x158435680c1141e 0x28e401f844b1336) (w 0x10c066801510e6 0x23043cf83e507c6 0x643ab805707ae 0x33c3b6801b0186)) (q (w 0x604417403f8036 0x69446c80438b9a 0x1e7c3c9808f03f6 0x6401f824b0eae) (w 0x55c067801b0186 0x127c4c840198036 0x22043b1875b0a0a 0x2443f4401b88d6))) (q (q (w 0x1144d2403f8f7a 0x1dc00b872112d2 0x8a4078833b00ba 0x19e41ee804e802f) (w 0xfc27f8505002e 0xcec23580890036 0x69404686c4802f 0x25200dc9ef0fd2)) (q (w 0x6a01fc0f301ea 0x5c06e8619156a 0x1dea00bc0190926 0x263a00bc017156a) (w 0x5428289ef0e8e 0x6e04480f108d6 0x2512022c61305d9 0x12e23585191166)))))) (q (q (q (q (q (w 0x1af42e582c509e9 0x13e07888c70262 0x6e00c801b09e5 0x5c00d864f0b01) (w 0x1e5c14c8ac4802f 0x5e4303834f06ba 0x10b421986d30ed2 0xdec07289790252)) (q (w 0x22043ad8671008e 0x6e044846b0ea6 0x2a4041835d0d39 0x1962023c0770f82) (w 0x266c2b086ad0942 0xf741bd80731122 0x21cc00080470cf2 0x6c078846b002a))) (q (q (w 0x11e0448019002e 0x1dc404c89610165 0x22400d80f1008e 0x6e00b846b0032) (w 0x3744ba83a50c0d 0x99c1dc85fc808f 0x1af43e180578a82 0x99c02a405d8f82)) (q (w 0x253c4c4823d0866 0xfc17f805d0262 0x384025800b03ea 0x2940db83d7008e) (w 0x6406e86190452 0xfa02ac01b002e 0x10cc02581e10016 0x11c3c080e10a82)))) (q (q (q (w 0x5c4398001036e 0x6c06e861907ae 0x6402a87710efe 0x8441ae86948037) (w 0x424181ab0ed2 0x6c00b801510e6 0x643ad846b1102 0x19bc284814e80ab)) (q (w 0x31c0ef405d853e 0x17408d4073803e 0x1cac397817901b6 0x13c06b405d8906) (w 0x3c400c804b00ba 0xb0c39780730356 0x5c08783550702 0x6c43980010906))) (q (q (w 0x1b2402e867e8097 0x894039804b07ba 0xe041aa82c30e5e 0x408784830356) (w 0x6c00b846b10e6 0x1cba025c08900aa 0xb0c027c05d00e6 0x4c1c083550d6e)) (q (w 0x1dc43bf8483008a 0x16c235807f0132 0x224025875301e2 0x4e00d80170032) (w 0x5e43981d30001 0x1d2009c01b0026 0x984320828d0936 0x148c238807d0092))))) (q (q (q (q (w 0x1e54488852f0f42 0x8a43c8879f0e32 0x36422e82fa8037 0x1ab4507808b040e) (w 0x3a400d899b09d2 0x28e4439849301c2 0x60c0d286b902f2 0x1db43cf87570032)) (q (w 0x4c00a85110a56 0x1db445487a68093 0x23a2025c5110306 0x76c23f87a50cca) (w 0x1b5c27486ad1036 0x21cc24980490036 0x14ac0c187911472 0x1db4114804b01d2))) (q (q (w 0x5428887570032 0xec4e1401b8026 0x152c1d3871b0272 0xb0c24680db039e) (w 0xee1e8817900d6 0x17ec024c20d0505 0x1b5c21a81db0c5a 0xb1c1e883750076)) (q (w 0x38400d83d71466 0x69404486b90096 0x1e440c182290122 0x28e43b687570f3e) (w 0x6400a85110a56 0x1a44e5401b8026 0x440258911044a 0x1e440c1848300c6)))) (q (q (q (w 0x14442958a390eae 0x64009801b002a 0x22404b8aac8023 0x1fa40d2806f0d8a) (w 0x1d8c4f787bd0ef6 0x141400880190f92 0xd643ae4013802a 0x79c1ad82568037)) (q (w 0x4c40c98ab90b86 0x1de43f187bb0452 0xee43980151162 0x1f3a02ac3590f69) (w 0xd6447c881d0b06 0x22442e285f50cc2 0x154098837b0c42 0x287c4df405581e2))) (q (q (w 0x19c29f82210a52 0x158423f87a50b2a 0x3c402a84e90d5a 0x6c114803b002a) (w 0x15600c80110026 0x1afc36e800b03c5 0x1f343e781a50af2 0x11c03787b500a6)) (q (w 0xec02a8089036e 0x6400880130036 0x6c1ac87728037 0x1f22009c0110026) (w 0x6e00a8505051e 0xee3ae802f0ec1 0x4c00d83591161 0x16ba02ac0190022)))))))) (q (q (q (q (w 0x1cbc2fa85ad044a 0xd5416185c50b8e 0x14c3b9838112ca 0x120c01780630f6a) (w 0x4c00d803b00aa 0x4400c801510e6 0x8c1f9848a8027 0xee009824a8047)) (q (w 0x15600980110099 0x5202dc0130b75 0x4c00c80f10096 0xae2031c05b0452) (w 0x5402580231596 0x16c11480630112 0xec009801900aa 0x2a82011c01302ae))) (q (q (w 0x4c011804d005e 0x182008c0190022 0x185c19881230052 0x9c45c89530586) (w 0x1f240cd8a990126 0x141418a8a750066 0x4e02880151156 0xc54431811d0101)) (q (w 0x4400980511156 0x2afc3f540138496 0xdec01c85c51122 0x31200cc0f10c42) (w 0x22406e80fb0136 0x27bc3de877b0032 0x5428287c90ec6 0x219a00cc0130022)))) (q (q (q (w 0x1df412f87eb07f6 0x22437180f104a2 0x1dec0a5806f023a 0x54282876313de) (w 0x92c00c80130022 0x1fdc50c88208027 0x70a00cca7d148a 0x1da2011c1910912)) (q (w 0xa63ae875b0072 0x151c14180ad04f9 0x82c0d881af0f86 0x1c439f8529031a) (w 0x19842d680290452 0x26fc2e285c70bea 0x22453e89f501ca 0xda014c35d0322))) (q (w 0x27d43b98a5701ca 0x4240448a7d0052 0x6400a89eb08fe 0x12d40c8802306b2) (w 0x8e00880130432 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704342625),(1,9664471073),(2,136904902967402),(3,1761313),(4,309521584070553929409513275418),(5,10537328779),(6,1135030261064368161),(7,1008919569383039001),(8,136354944253983),(9,1080990911879708703),(10,46),(11,1040449725315039329),(12,623997044324491785664011559027),(13,131956025999456),(14,75264524660127114785833074),(15,14161666199),(17,1040445321093840927),(18,128649974784033),(22,170161290366645055612344402610657182367776),(23,1058472921126355058),(24,9187564045425673101426),(25,1080984320984899696),(26,534854782287988410825334489233),(30,1080944732324888602),(31,8523364149783419871370),(32,626470506145504862142532272242),(33,8892371098751414280307),(34,74962071826276326110314610),(35,1085494518219399318),(36,11584821018158558298127),(37,539804118837503007188605722646),(38,15034073184),(39,4766938253468571156361528965537906),(40,14698537099),(41,1008926169741123611),(43,309521584070576429813651939350),(44,1080987066341130273),(46,581901641900164266922515546226),(47,1013430327178813600),(48,8670960626972396986483),(50,442401),(54,933918),(56,93695994163116321102151711),(61,338961118836927814842548535442753462722586),(66,2454411750218125035474440857845791),(68,1753174),(71,132506252435609),(79,9298280541962410467443),(80,1058472920723660914),(81,8892389116449197203570),(83,4766908537161725260207902129643542),(85,9150512885652033036366),(87,9150512885651294593079),(88,79722109845534),(89,12618090910408166268950),(90,9335137998014611366002),(91,75264524660127114853007474),(92,7933032308978427805810),(93,5801311425435917693062990772035606),(94,1085496718316494962),(103,79),(132,1121528813870309583),(135,8892389116448593272946),(142,136904298848413),(147,8892389116448727556303),(151,17833500702891379806879758),(158,8892389116448727556210),(163,299616552598978336931411582998),(165,131949113770035),(166,29319845718407726342856718),(171,1687610),(185,8707872128966824009758),(187,581898015048859899945064489075),(193,119860592492571),(196,8670956121173276180594),(199,156547503123621811077211596800599508926496),(200,16980582641),(204,98416828014726),(213,139104396075234),(219,9335137998015349579983),(221,66801084579469207219200026),(239,1058472920119132274),(242,85768417001505),(246,616561847453505360983010582552),(249,968387729539612696),(268,136905372278899),(271,542278793642921171429886263318),(280,12081062034),(282,65288340659811394471993479),(292,9298280541956302848047),(293,1966286),(327,131956496613490),(331,981868288160776225),(342,15436726319),(374,1058472920589369458),(380,299616249518986732075724759071),(386,1139543212648243404),(399,1139543211977171104),(448,1085496717980852429),(456,120410953375858),(464,986399382491603098),(475,8707921672962785788108),(503,103),(510,1139543212648259791),(511,75263491412736369298186390),(545,8265105228602035347534),(560,1884218),(573,13824901167),(577,129208120270962),(579,15436898419),(589,3547447),(595,83569393745953),(608,37782326473739374294351901),(661,16107814959),(663,9298276019114752237646),(683,1135030266030170142),(688,9335169526511544582259),(700,37783396492986988307603485),(701,11584821018158558404634),(728,3514655),(740,1121530462063755417),(750,26297162157928486757777430),(762,3416379),(771,16174973135),(781,1139543212648267933),(801,1080944184179867760),(807,16107987058),(810,8670983144970533838963),(814,132503030816906),(816,3416435),(823,12416606354),(854,1139543212648358057),(882,1139547610023583904),(886,1058466322848104590),(909,927821796849270862),(919,124259109585010),(927,111829881506892948957519927),(930,1008919579853389968),(931,9150666047630171045977),(936,127008761233542),(958,37781108803955435071840278),(978,139103456174248),(983,1585333595798167584),(1019,1058466323519627468),(1021,1966310),(1022,3383583),(1029,119311441690777),(1034,1035947767907999771),(1036,544759813427198308464242081834),(1040,1058466873409683663),(1043,14228775057),(1050,977397681265098894),(1081,107),(1086,16624574865262352122691598),(1103,123155772473377),(1109,1966314),(1112,15705309280),(1114,1687582),(1118,3383667),(1126,1135043453391888414),(1142,8458391268877788209022059355234330),(1148,11585073225236054728730),(1150,1884190),(1178,684600475647664158),(1203,1103500670391722134),(1206,119857236664347),(1217,1884366),(1218,127006881923171),(1230,57123921881760154756759566),(1232,1121528813870391410),(1235,121510733349021),(1238,1121528814205984944),(1245,1966110),(1262,1085496717980950733),(1266,118761685434451),(1269,127558852821160),(1271,1080983764852793371),(1274,136904768585881),(1279,15435481135),(1285,11437499272096421175318),(1293,136903762043084),(1294,26297162157915291007500302),(1298,9298086840444960792654),(1308,15705161775),(1310,1058466873409249419),(1313,136903761952921),(1314,9298280541963484373107),(1315,1810649),(1317,1121528813870227632),(1319,136904768684185),(1321,1085496717511073962),(1324,138555176853619),(1329,4612122900030191558685),(1330,8338910223695174844530),(1336,37782510941167465194053654),(1337,1121528813467689120),(1338,129207784661199),(1342,16174932173),(1350,9187564045424867795058),(1356,8670956116770867437683),(1366,123709823770777),(1373,1117015862554853409),(1376,284755831075917288663582760974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2259793 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x293c5218a4700c1 0x296411087448053 0xde0c884d1135a 0x23e4294858308e1) (w 0x1ff42fa86610c6e 0x87c05d81230b8a 0x11fc3c98443006e 0x3c411481910f42)) (q (w 0x60453940398eae 0x1df436b80290072 0x12d44f5808901e2 0x6443d08a390432) (w 0x1d5c11480110026 0x8c00a85110eda 0x292c32e8a528053 0x1b5c1c28a3d0586))) (q (q (w 0x1e4c01b8a630846 0x1db43ab82290f42 0xde0c8809f148a 0xdc04780431449) (w 0x27ac2888a390052 0x86425a8191002a 0xa601180110026 0x22435c83f9149d)) (q (w 0x8a402580f101c6 0x54288876d0eae 0x4c25a80230052 0x29d445540138022) (w 0x27bc03d40238c9e 0x6c28280170ec6 0x4c0118015051e 0x1200bc24b0022)))) (q (q (q (w 0x4c43980311342 0x2da002c011002e 0x5451c801d027a 0x440098017000a) (w 0x19543fb805e800b 0x2a62008c00702c2 0x1f2432180030126 0x14400885050066)) (q (w 0x464558015000a 0x10cc31188ed0fd5 0x10b43a387c90166 0x1a940b486c48027) (w 0x10b4009835b155a 0x1fa44f787bd05f2 0x3c400885050ef6 0x14003808900ca))) (q (q (w 0x20d408f4013802a 0xac010802707fe 0x177200bc4ab0ea2 0x860788a1d041e) (w 0x199c107849b00e1 0x5c23f873f1582 0x7b41398021058a 0x1f2402c837b02d6)) (q (w 0x1dec0a589ef0f7a 0x1c04481610a0a 0x4c00a800500ca 0x10dc26040178022) (w 0x1ef437187eb06f6 0x474282877b0296 0x4c00880170dca 0x1c0448161002a))))) (q (q (q (q (w 0x4600a852b000a 0x4e43980251161 0x48c041820b10f9 0xe8434f85411032) (w 0xc55d800d134e 0xff400c835d113e 0x224078831506aa 0x540328229000e)) (q (w 0x3600880050026 0x1c6c1d282950469 0x5840bb8427029e 0x5e06d8a3d000e) (w 0x16c42fa804902bd 0xaaa012c5eb0bce 0x97c105820f133a 0x9e0128a0b00e2))) (q (q (w 0x18416180170246 0x88436b8369134e 0x1e4c35c800302ce 0x3c40b0800d001e) (w 0x19411480070112 0x4400980150a22 0x584013400d800a 0x8a4003808901e2)) (q (w 0xd74008401780ca 0xb140d68984804f 0x20c01080711582 0x14c34f837b004a) (w 0x22407880030f6a 0x140328229000e 0x5a010c00d002a 0x8411080270306)))) (q (q (q (w 0x4400a8511001a 0xd743b6400d800a 0x5b434b80150a22 0x44002800d0ee6) (w 0x2bc0558146801b 0x29cc047879f0a5e 0x2240b08359063e 0x4ba00bc065000e)) (q (w 0x1c4010c20b041e 0x5411480f1004a 0x33c00b83590306 0x1c044806501e2) (w 0x5e0068011000a 0x3400b835902ad 0x46011800d8022 0xd200bc483009d))) (q (q (w 0x8c40ef866f0482 0xd4401e82ed14ca 0x5ac00186c513de 0x193c455801b0a0a) (w 0x140038161002a 0x461258011001a 0xb0a00dc4830145 0x8e24180a113ba)) (q (w 0x14c4b68017052d 0xb0c08780230262 0x4c00d84830702 0x9e008800d000a) (w 0x9c012802104b9 0xe04161872f044a 0x1c044806501e2 0x4c00d8483002a)))))) (q (q (q (q (q (w 0x860068011000a 0x17427682350331 0xb0c1db872f01b6 0xc35c86d706c6) (w 0x134007804502ce 0x6c0118021003a 0x5400985110906 0x34002800702c2)) (q (w 0x4c00240078022 0x1c282877a801f 0x5c4134013802a 0x3c009847b021e) (w 0x5b434b800d002a 0x143b981e5094e 0xd6451c4005800e 0x1e0028011002a))) (q (q (w 0x4400380bd005d 0x1f1a002c005001a 0x6ec41040018002 0x3600287fa800f) (w 0x2052000c8730001 0x54156850f14ea 0x259c2e4400f890e 0x1b0450d82c304e6)) (q (w 0x27c156850f0702 0x3c404480e301c2 0x1400a84870356 0x22008c00d0002) (w 0x1f6c219880b13ca 0xe043dc86c10fba 0x44156850f14ea 0x38407880e30112)))) (q (q (q (w 0x121c0d58229002a 0x14000800f001a 0x9742fa857a8013 0x240ac80250b8a) (w 0x540008229001e 0x2e40f94009800a 0x38c04482ad069e 0x5400280e101e2)) (q (w 0x143c0c48814801f 0x460918005055a 0x1e4214842d0299 0x143c40a86ed062a) (w 0x48c0088089055a 0x40048005002a 0x1e1c880068023 0x143c0038a710f71))) (q (q (w 0x540078011055a 0x1400680010012 0x1041a483d2800f 0x181c0dd80b48027) (w 0x1f741828013003e 0xab41a7850f000e 0x400280150022 0x1f6a003c009001a)) (q (w 0x922008c0a7151a 0x1f72009c19114e2 0x10d421986df0c36 0x4c3ed8085085a) (w 0x1c04480110f72 0x2400782ad0a1e 0x54000800d000a 0x1e002801513fe))))) (q (q (q (q (w 0x1c004c3ef0f89 0xd741564007800a 0x3400380150006 0x1e0028009000a) (w 0x1e003800508c1 0x341ac80051305 0x11fc53a4005800e 0x2600289ba800f)) (q (w 0x29d2006c00107fa 0x1c294400f890e 0x23343d78637117a 0x49c00c80890e12) (w 0x243798229001e 0x4002806d000a 0x1e00680050dfa 0x63a006c1910ac1))) (q (q (w 0x1e94044817307ba 0x121c24986ad036e 0x1bf4375833b001a 0x1c2427484cb0df6) (w 0x2403680050322 0xfc357400d800a 0x11c070800b00ae 0x2e37d85790d9a)) (q (w 0x2c04483dd0059 0x1bec37986eb0676 0x24d2005c4cb000a 0x22453e818f13ea) (w 0x2c3848109096a 0x1bac19d88fd0926 0x26ec38584cb0df6 0x342ab806d000a)))) (q (w 0x400286fd000e 0x22d2000c0050de2 0xa000c001000a 0x428285110162) (w 0xd6400286fd002a 0x288b50012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2259793 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2266,Z3620⟩,⟨Z307,(R (R Z1471 u31 31) u61 61),Z2511,Z3875⟩,⟨Z571,Z1854,(R u63 (R u55 Z2811 55) 63),(R Z3975 u79 79)⟩,⟨(R u96 Z819 96),Z2086,Z3177,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1228 96),Z2320,Z3716⟩,⟨Z380,(R u96 (R u95 Z1634 95) 96),Z2623,Z3912⟩,⟨Z617,(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128),Z3997⟩,⟨(R u82 Z902 82),Z2117,Z3319,Z4113⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1322 82),Z2357,Z3764⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2691,Z3934⟩,⟨Z702,(R u55 Z1977 55),Z2966,(R Z4024 u87 87)⟩,⟨(R u18 Z985 18),(R (R Z2195 u47 47) u59 59),Z3439,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1398,Z2377,Z3835⟩,⟨Z512,(R Z1795 u97 97),Z2755,Z3956⟩,⟨Z777,(R u104 Z2052 104),(R Z3013 u114 114),(R Z4045 u91 91)⟩,⟨Z1059,Z2233,Z3553,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u55 Z1139 55),Z2271,Z3639⟩,⟨Z314,Z1507,(R (R Z2539 u97 97) u114 114),Z3881⟩,⟨Z595,Z1880,(R u63 (R u55 Z2820 55) 63),(R Z3979 u79 79)⟩,⟨(R u96 Z823 96),Z2094,(R (R Z3200 u61 61) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R (R Z2326 u111 111) u125 125),Z3724⟩,⟨(R u104 Z398 104),(R u96 (R u95 Z1640 95) 96),(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨Z628,(R u104 (R u98 Z1932 98) 104),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3327,Z4118⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),Z2362,Z3774⟩,⟨(R u65 Z447 65),Z1754,(R Z2699 u114 114),Z3938⟩,⟨Z717,(R u104 Z1991 104),Z2991,(R Z4029 u87 87)⟩,⟨(R u82 Z1000 82),Z2205,Z3465,Z4137⟩⟩,⟨⟨Z275,(R Z1420 u32 32),Z2381,Z3847⟩,⟨Z524,(R u34 Z1815 34),Z2781,Z3960⟩,⟨Z782,(R u104 Z2056 104),Z3071,(R Z4049 u91 91)⟩,⟨(R u18 Z1083 18),Z2250,Z3575,Z4163⟩⟩⟩,⟨⟨⟨Z88,(R Z1150 u31 31),Z2283,Z3651⟩,⟨Z330,(R u96 Z1538 96),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨Z605,Z1887,(R u63 (R u55 Z2826 55) 63),(R Z3983 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3223,Z4104⟩⟩,⟨⟨Z146,(R (R Z1282 u91 91) u93 93),Z2331,Z3739⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1668 1) 34),Z2664,Z3921⟩,⟨Z634,(R u104 (R u98 Z1942 98) 104),Z2948,Z4012⟩,⟨Z934,(R u98 Z2160 98),Z3337,Z4122⟩⟩,⟨⟨(R u65 Z221 65),Z1343,Z2367,Z3810⟩,⟨(R Z484 u2 2),Z1780,Z2732,(R Z3943 u87 87)⟩,⟨Z721,(R u104 Z2041 104),Z2997,(R Z4033 u87 87)⟩,⟨(R u82 Z1011 82),(R (R Z2219 u111 111) u123 123),Z3491,Z4143⟩⟩,⟨⟨Z288,(R u96 Z1438 96),(R (R Z2458 u47 47) u64 64),Z3860⟩,⟨Z531,(R u98 Z1829 98),Z2788,(R (R Z3964 u79 79) u91 91)⟩,⟨Z790,(R u104 Z2060 104),(R (R Z3094 u59 59) u64 64),(R Z4055 u93 93)⟩,⟨(R u82 Z1107 82),Z2255,Z3585,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,(R (R Z2300 u47 47) u61 61),Z3686⟩,⟨(R (R Z351 u79 79) u87 87),(R u96 Z1542 96),(R u55 Z2601 55),Z3906⟩,⟨Z613,Z1894,(R u104 Z2897 104),Z3993⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2112 u97 97),(R (R Z3227 u125 125) u128 128),Z4109⟩⟩,⟨⟨Z176,(R u18 Z1299 18),Z2341,Z3759⟩,⟨(R u1 Z424 1),(R u34 Z1723 34),Z2680,Z3928⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),(R (R Z4018 u87 87) u93 93)⟩,⟨(R (R Z964 u87 87) u91 91),Z2170,Z3397,Z4127⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),Z2371,Z3818⟩,⟨Z497,Z1790,(R Z2749 u119 119),Z3950⟩,⟨(R (R Z747 u31 31) u47 47),(R u104 Z2045 104),Z3004,(R Z4039 u91 91)⟩,⟨Z1025,Z2224,Z3525,Z4155⟩⟩,⟨⟨Z300,Z1453,(R u104 Z2472 104),Z3866⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z1839 98),(R Z2802 u114 114),(R Z3970 u79 79)⟩,⟨(R u96 Z815 96),Z2070,(R (R Z3118 u123 123) u128 128),(R Z4060 u93 93)⟩,⟨(R u82 Z1114 82),Z2259,Z3594,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1126,Z2267,Z3632⟩,⟨Z308,(R (R Z1473 u31 31) u61 61),Z2525,Z3876⟩,⟨Z588,Z1861,(R u63 (R u55 Z2814 55) 63),(R Z3976 u79 79)⟩,⟨(R u96 Z820 96),Z2089,Z3196,Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R Z1231 u87 87),(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨(R u104 Z386 104),(R u96 (R u95 Z1635 95) 96),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨Z618,Z1905,Z2912,Z3998⟩,⟨(R u82 Z903 82),(R u34 Z2137 34),Z3321,Z4114⟩⟩,⟨⟨Z194,(R u82 Z1323 82),Z2358,Z3765⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2692,Z3935⟩,⟨Z705,(R (R Z1980 u40 40) u47 47),Z2969,(R Z4025 u87 87)⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3460,Z4132⟩⟩,⟨⟨(R u65 Z239 65),Z1402,Z2378,Z3837⟩,⟨Z518,(R Z1796 u97 97),Z2767,Z3957⟩,⟨Z778,(R u104 Z2053 104),(R Z3015 u114 114),(R Z4046 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2235,Z3560,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u55 Z1142 55),Z2273,Z3641⟩,⟨Z317,Z1508,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨Z599,Z1881,(R u63 (R u55 Z2821 55) 63),(R Z3980 u79 79)⟩,⟨Z830,Z2096,(R (R Z3201 u61 61) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1256,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R u104 Z399 104),(R (R u96 Z1658 96) u128 128),(R (R Z2646 u119 119) u123 123),Z3917⟩,⟨Z630,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z4008⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z2152 98),Z3328,Z4119⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1331 82),Z2363,Z3793⟩,⟨(R u65 Z449 65),Z1769,Z2700,Z3939⟩,⟨Z718,(R (R Z2010 u111 111) u119 119),Z2992,(R Z4030 u87 87)⟩,⟨(R u82 Z1007 82),Z2211,Z3467,Z4138⟩⟩,⟨⟨Z281,(R u96 Z1432 96),Z2435,Z3854⟩,⟨Z525,(R u104 (R u98 Z1826 98) 104),Z2782,(R Z3961 u79 79)⟩,⟨Z784,(R u104 Z2057 104),Z3087,(R Z4051 u93 93)⟩,⟨(R u18 Z1089 18),Z2252,Z3578,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,Z2285,Z3661⟩,⟨Z333,(R u96 Z1539 96),Z2594,(R Z3900 u87 87)⟩,⟨Z607,Z1888,(R u55 Z2829 55),(R Z3984 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,(R (R Z3224 u125 125) u128 128),Z4105⟩⟩,⟨⟨Z159,(R (R Z1287 u91 91) u93 93),Z2332,Z3741⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),Z2670,(R Z3922 u87 87)⟩,⟨Z651,(R u104 (R u98 Z1943 98) 104),Z2958,Z4014⟩,⟨Z935,(R u98 Z2161 98),Z3339,Z4123⟩⟩,⟨⟨(R u65 Z225 65),Z1344,Z2368,Z3813⟩,⟨Z486,Z1781,Z2736,(R Z3944 u91 91)⟩,⟨Z723,(R u104 Z2042 104),Z2998,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),Z3495,Z4149⟩⟩,⟨⟨Z293,(R u96 Z1439 96),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3861⟩,⟨Z542,(R u104 (R u98 Z1836 98) 104),Z2789,(R (R Z3965 u79 79) u93 93)⟩,⟨Z792,(R u104 Z2063 104),(R (R Z3096 u59 59) u64 64),(R Z4056 u93 93)⟩,⟨(R u82 Z1108 82),Z2256,Z3589,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1225 96),(R (R Z2302 u47 47) u61 61),Z3697⟩,⟨(R (R Z352 u79 79) u87 87),Z1545,Z2604,Z3907⟩,⟨Z614,Z1898,Z2898,Z3994⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2114 u97 97),(R Z3229 u128 128),Z4110⟩⟩,⟨⟨Z184,(R u18 Z1303 18),Z2343,Z3760⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),Z2681,Z3929⟩,⟨(R (R Z668 u79 79) u93 93),Z1958,(R Z2963 u125 125),(R Z4020 u87 87)⟩,⟨(R (R Z969 u87 87) u91 91),Z2185,Z3399,Z4128⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),Z2374,Z3820⟩,⟨Z498,Z1791,(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R (R Z748 u31 31) u47 47),(R u104 Z2046 104),Z3007,(R Z4040 u91 91)⟩,⟨Z1037,Z2228,Z3539,Z4156⟩⟩,⟨⟨Z302,Z1455,(R u104 Z2476 104),Z3868⟩,⟨(R (R Z563 u79 79) u91 91),(R u98 Z1840 98),(R Z2804 u114 114),(R Z3971 u79 79)⟩,⟨Z816,Z2076,(R (R Z3119 u123 123) u128 128),(R Z4061 u93 93)⟩,⟨(R u82 Z1115 82),Z2261,Z3595,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1133 55),Z2269,Z3633⟩,⟨Z309,Z1500,(R (R Z2537 u97 97) u114 114),Z3878⟩,⟨Z590,Z1867,(R u63 (R u55 Z2815 55) 63),(R Z3977 u79 79)⟩,⟨Z821,Z2091,(R (R Z3198 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R Z2324 u111 111),Z3719⟩,⟨Z391,(R u96 (R u95 Z1637 95) 96),(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨Z621,(R u34 Z1910 34),Z2922,Z4000⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3323,Z4115⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1325 82),Z2359,Z3767⟩,⟨(R u65 Z443 65),Z1746,(R Z2696 u114 114),Z3936⟩,⟨Z714,(R u104 Z1985 104),Z2971,(R Z4026 u87 87)⟩,⟨(R u82 Z998 82),Z2198,Z3462,Z4135⟩⟩,⟨⟨Z247,Z1403,Z2379,Z3840⟩,⟨Z519,Z1799,Z2773,Z3958⟩,⟨Z779,(R u104 Z2054 104),(R Z3016 u114 114),(R Z4047 u91 91)⟩,⟨Z1076,Z2240,Z3572,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u55 Z1145 55),Z2275,Z3642⟩,⟨Z320,Z1509,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨Z600,Z1882,(R u63 (R u55 Z2823 55) 63),(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2097,Z3220,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1260,Z2329,Z3735⟩,⟨Z400,(R u34 (R u1 Z1663 1) 34),Z2647,Z3918⟩,⟨Z632,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z917,(R u98 Z2154 98),Z3333,Z4120⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1332 82),Z2364,Z3794⟩,⟨(R u65 Z450 65),Z1777,(R u55 Z2704 55),(R Z3940 u79 79)⟩,⟨Z719,(R u104 Z2039 104),Z2994,(R Z4031 u87 87)⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),Z3488,Z4139⟩⟩,⟨⟨Z282,(R u96 Z1433 96),Z2448,Z3858⟩,⟨Z529,(R u98 Z1827 98),Z2783,(R Z3962 u79 79)⟩,⟨Z786,(R u104 Z2058 104),(R (R Z3092 u59 59) u64 64),(R Z4053 u93 93)⟩,⟨(R u18 Z1094 18),Z2253,Z3579,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1222 96),(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨(R (R Z347 u79 79) u87 87),(R u96 Z1540 96),(R u55 Z2595 55),(R Z3901 u91 91)⟩,⟨Z611,Z1892,Z2859,(R Z3985 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,(R (R Z3225 u125 125) u128 128),Z4106⟩⟩,⟨⟨Z172,Z1288,Z2333,Z3756⟩,⟨(R u1 Z421 1),(R u34 Z1719 34),Z2678,(R Z3923 u91 91)⟩,⟨Z653,(R u104 (R u98 Z1944 98) 104),(R (R Z2959 u123 123) u125 125),Z4016⟩,⟨Z940,(R u98 Z2163 98),Z3341,Z4124⟩⟩,⟨⟨(R u65 Z226 65),Z1349,Z2369,Z3816⟩,⟨Z489,Z1782,(R (R Z2747 u119 119) u125 125),(R Z3945 u93 93)⟩,⟨Z725,(R u104 Z2043 104),Z3001,(R Z4036 u91 91)⟩,⟨Z1021,(R (R Z2222 u111 111) u123 123),Z3496,Z4153⟩⟩,⟨⟨(R Z296 u66 66),Z1440,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3863⟩,⟨Z547,(R u104 (R u98 Z1837 98) 104),Z2793,(R Z3967 u79 79)⟩,⟨Z795,Z2064,Z3111,(R Z4057 u93 93)⟩,⟨(R u82 Z1109 82),Z2257,Z3591,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1226 96),Z2307,Z3703⟩,⟨(R Z377 u40 40),Z1546,(R u55 Z2606 55),Z3908⟩,⟨Z615,(R Z1900 u97 97),(R u104 Z2901 104),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u97 97),Z3317,Z4111⟩⟩,⟨⟨Z185,(R u82 Z1316 82),Z2345,Z3762⟩,⟨(R u65 Z434 65),(R u98 Z1735 98),Z2682,Z3930⟩,⟨(R (R Z670 u79 79) u93 93),(R u55 Z1970 55),(R (R Z2964 u123 123) u125 125),(R Z4022 u87 87)⟩,⟨(R u18 Z972 18),(R (R Z2191 u47 47) u59 59),Z3412,Z4129⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),Z2375,Z3823⟩,⟨(R Z509 u66 66),Z1792,(R (R Z2752 u119 119) u125 125),Z3952⟩,⟨(R (R Z749 u31 31) u47 47),(R u104 Z2047 104),Z3010,(R Z4041 u91 91)⟩,⟨Z1038,Z2229,Z3540,Z4157⟩⟩,⟨⟨Z304,(R (R Z1469 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3873⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1841 98),(R Z2805 u114 114),(R Z3972 u79 79)⟩,⟨(R u96 Z817 96),Z2080,(R (R Z3120 u123 123) u128 128),(R Z4062 u93 93)⟩,⟨(R u82 Z1119 82),Z2262,Z3596,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u55 Z1136 55),Z2270,Z3637⟩,⟨Z310,Z1506,(R (R Z2538 u97 97) u114 114),Z3879⟩,⟨Z594,Z1875,(R u63 (R u55 Z2817 55) 63),(R Z3978 u79 79)⟩,⟨(R u96 Z822 96),Z2093,(R (R Z3199 u61 61) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z126 65),Z1242,(R (R Z2325 u111 111) u125 125),Z3722⟩,⟨(R u104 Z395 104),(R u96 (R u95 Z1638 95) 96),(R Z2644 u123 123),Z3915⟩,⟨Z622,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z4006⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3325,Z4116⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1328 82),Z2361,Z3773⟩,⟨(R u65 Z446 65),Z1751,(R Z2697 u114 114),Z3937⟩,⟨Z716,(R u104 Z1988 104),Z2972,(R Z4028 u87 87)⟩,⟨(R u82 Z999 82),Z2200,Z3463,Z4136⟩⟩,⟨⟨Z261,Z1404,Z2380,Z3841⟩,⟨Z522,(R u34 Z1803 34),Z2776,Z3959⟩,⟨Z781,(R u104 Z2055 104),(R Z3017 u114 114),(R Z4048 u91 91)⟩,⟨(R u18 Z1081 18),Z2242,Z3574,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u55 Z1148 55),Z2276,Z3644⟩,⟨Z323,Z1510,(R u34 (R u18 Z2560 18) 34),(R Z3897 u79 79)⟩,⟨Z601,Z1886,(R u63 (R u55 Z2824 55) 63),(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2100,Z3221,Z4103⟩⟩,⟨⟨(R u65 Z130 65),Z1271,Z2330,Z3737⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),Z2652,(R Z3919 u79 79)⟩,⟨Z633,(R u98 Z1938 98),Z2946,Z4010⟩,⟨Z922,(R u98 Z2157 98),Z3335,Z4121⟩⟩,⟨⟨(R u1 Z213 1),Z1337,Z2365,Z3800⟩,⟨(R u65 Z452 65),Z1778,(R u55 Z2712 55),Z3942⟩,⟨Z720,(R u104 Z2040 104),Z2995,(R Z4032 u87 87)⟩,⟨(R u82 Z1010 82),(R Z2218 u111 111),Z3489,Z4140⟩⟩,⟨⟨Z287,(R u96 Z1437 96),(R (R (R Z2456 u40 40) u47 47) u64 64),Z3859⟩,⟨Z530,(R u98 Z1828 98),Z2787,(R (R Z3963 u79 79) u87 87)⟩,⟨Z788,(R u104 Z2059 104),(R (R Z3093 u59 59) u64 64),(R Z4054 u93 93)⟩,⟨(R u82 Z1103 82),Z2254,Z3582,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1223 96),(R (R Z2299 u47 47) u61 61),Z3680⟩,⟨(R (R Z350 u79 79) u87 87),(R u96 Z1541 96),(R u55 Z2600 55),(R Z3902 u93 93)⟩,⟨Z612,Z1893,(R u55 Z2860 55),(R Z3986 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,(R (R Z3226 u125 125) u128 128),Z4108⟩⟩,⟨⟨Z175,(R u18 Z1297 18),Z2339,Z3758⟩,⟨(R u1 Z423 1),(R u34 Z1720 34),Z2679,(R Z3924 u93 93)⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),(R (R Z4017 u87 87) u91 91)⟩,⟨Z953,Z2166,Z3385,Z4125⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),Z2370,Z3817⟩,⟨Z492,Z1789,(R (R Z2748 u119 119) u125 125),Z3949⟩,⟨Z726,(R u104 Z2044 104),Z3003,(R Z4038 u91 91)⟩,⟨Z1023,Z2223,Z3505,Z4154⟩⟩,⟨⟨(R Z298 u66 66),Z1452,(R (R Z2461 u40 40) u64 64),Z3864⟩,⟨(R (R Z559 u79 79) u91 91),(R u104 (R u98 Z1838 98) 104),Z2794,(R Z3969 u79 79)⟩,⟨Z814,Z2067,Z3112,(R Z4059 u93 93)⟩,⟨(R u82 Z1113 82),Z2258,Z3593,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,Z2309,Z3704⟩,⟨(R Z378 u40 40),(R u96 (R u95 Z1633 95) 96),(R u55 Z2613 55),Z3909⟩,⟨Z616,(R Z1901 u97 97),(R u104 Z2904 104),Z3996⟩,⟨(R u82 Z901 82),(R Z2116 u97 97),Z3318,Z4112⟩⟩,⟨⟨Z187,(R u82 Z1319 82),Z2356,Z3763⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),Z2690,Z3931⟩,⟨Z671,(R u55 Z1974 55),Z2965,(R Z4023 u87 87)⟩,⟨(R u18 Z983 18),(R (R Z2193 u47 47) u59 59),Z3417,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2376,Z3833⟩,⟨(R Z510 u66 66),(R Z1794 u97 97),Z2753,Z3955⟩,⟨(R (R Z750 u31 31) u47 47),(R u104 Z2051 104),(R Z3012 u114 114),(R Z4044 u91 91)⟩,⟨Z1046,Z2230,Z3543,Z4158⟩⟩,⟨⟨Z305,(R (R Z1470 u31 31) u61 61),Z2488,Z3874⟩,⟨Z565,Z1852,(R u63 (R u55 Z2808 55) 63),(R Z3973 u79 79)⟩,⟨Z818,Z2083,(R (R Z3122 u123 123) u128 128),(R Z4063 u93 93)⟩,⟨(R u82 Z1120 82),Z2265,Z3613,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
