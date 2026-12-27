import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 136905372803303)) (node (node (lf 43432789794827) (lf 95668115193886) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 114912858300615) (lf 134156727763122)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 16443154611) (lf 14295916693) (lf 3449251)) (node (node (lf 10551681742394114621454) (lf 128657222615126) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 68723839311901) (lf 105181121517887267174711324) (lf 3293509))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 5436416009) (lf 7315742763)) (node (node (lf 113811198828687) (lf 138549069316126) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688749) (lf 62127843434513) (lf 9298276040562678857908)) (node (node (lf 48929945346069) (lf 123157785346106) (lf 48929945346069) (lf 48929945346069)) (lf 12416639143) (lf 118761685926086) (lf 3244315)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 1581239) (lf 1585320401323098192) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 12482723864) (lf 110512261177481) (lf 110512261177481)) (lf 58827831894059) (lf 50033081278475) (lf 139104127639757)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 132506252353737) (lf 1024091)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 123709622509781) (lf 3326247)) (node (node (lf 123708011454623) (lf 16913309820) (lf 123708011454623) (lf 123708011454623)) (lf 12953559225) (lf 1089999767986790562) (lf 3162467))) (node (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 15906480331) (lf 132507057660081)) (node (node (lf 14161240211) (lf 113261375242286) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 85837127537679366701088780) (lf 16912449603) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 3959840811) (lf 6107586635) (lf 3424567)) (node (lf 1384611) (lf 1679561) (lf 128108608413863) (lf 3285391)))) (node (node (node (node (lf 9518817198302440800262) (lf 3342715) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 118211393151111) (lf 136904835915945)) (node (node (lf 43433863536647) (lf 10603749406) (lf 43433863536647) (lf 43433863536647)) (lf 97318524510375) (lf 114363102478534) (lf 112434676543674628493180980)) (node (node (lf 30238650327047) (lf 15369420854) (lf 30238650327047) (lf 30238650327047)) (lf 16443220149) (lf 16443482325) (lf 3178761)) (node (node (lf 1288046537603203086) (lf 138552827412566) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 139100906021045) (lf 123709890863261) (lf 3293511))) (node (node (node (lf 10134560903) (lf 126453501706256) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 14564270279) (lf 130307900137643)) (node (node (lf 7600842271574514024582) (lf 12215148598) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446959) (lf 123709085573325) (lf 1693419988130136120)) (node (node (lf 84626873552489231146975240) (lf 128655343566906) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12282290327) (lf 1777753) (lf 3408159)) (node (node (lf 18143888220177) (lf 136354475212896) (lf 18143888220177) (lf 18143888220177)) (lf 1532079) (lf 123709890961569) (lf 3539287))) (node (node (node (lf 2885787659) (lf 14362001432) (lf 2885787659) (lf 2885787659)) (lf 129205167038635) (lf 129206375243915) (lf 132507057627309)) (node (node (lf 3422724115) (lf 15704809578) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320616) (lf 8855446076609906966728) (lf 942139)) (node (node (lf 50029859659787) (lf 136352327729216) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184567) (lf 136903762043081) (lf 3309867)) (node (node (lf 864779649745649808) (lf 136354877866086) (lf 864779649745649808) (lf 864779649745649808)) (lf 12953460897) (lf 958565) (lf 3359079))) (node (node (node (lf 42333143965709) (lf 113260167282716) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 14027432077) (lf 132506722107568)) (node (node (lf 15944596496403) (lf 11677769774) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 5973385299) (lf 139104597409980)) (node (node (lf 103914654638221) (lf 13825253454) (lf 103914654638221) (lf 103914654638221)) (lf 12685107371) (lf 1810525) (lf 3277117)) (node (lf 1482921) (lf 1876173) (lf 127558852591782) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 1035941177416278150) (lf 132506789159081)) (node (node (lf 96216999387271) (lf 123155906297886) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 1712209) (lf 139104664576213)) (node (node (lf 118209782145171) (lf 133053121708086) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 1540279456911474758) (lf 3490065)) (node (node (lf 10671546511) (lf 15435874394) (lf 10671546511) (lf 10671546511)) (lf 139101174472877) (lf 1135030266232471756) (lf 3342667))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 15638077641) (lf 129758144315562)) (node (node (lf 82209907429036952849072136) (lf 12886237248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 132505178595529) (lf 136905641238713)) (node (node (lf 17044376608787) (lf 138550948364346) (lf 17044376608787) (lf 17044376608787)) (lf 31339772813337) (lf 53332287348761) (lf 3522847)) (node (node (lf 53328528777233) (lf 15704342629) (lf 53328528777233) (lf 53328528777233)) (lf 1433759) (lf 123709823844512) (lf 3244381))) (node (node (node (lf 2885902347) (lf 1875992) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 1679437) (lf 1974385)) (node (node (lf 5570224147) (lf 16241680498) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 1728595) (lf 13946297028757492023354)) (node (node (lf 102814874558611) (lf 737347) (lf 102814874558611) (lf 102814874558611)) (lf 864792845495992488) (lf 1117015867454570708) (lf 3506479)) (node (node (lf 417827) (lf 136355146301546) (lf 417827) (lf 417827)) (lf 106115288670369) (lf 2007269) (lf 3539303))) (node (node (node (lf 918820095555379338) (lf 126454307012636) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686285) (lf 8707854109071898132620) (lf 7852679219)) (node (node (lf 10182981059645553156114) (lf 131953073193006) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 7852466261) (lf 1139544861982818492)) (node (node (lf 6936696433977169445004) (lf 131955220676686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 53332555816989) (lf 3440961)) (node (lf 1876149) (lf 56630687948871) (lf 62129454243913) (lf 3277173)))) (node (node (node (node (lf 1105927) (lf 102264245534736) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 5973286983) (lf 9150666052578913616040)) (node (node (lf 113810124955787) (lf 128653464518686) (lf 113810124955787) (lf 113810124955787)) (lf 11745419407) (lf 62127843434569) (lf 139104933028021)) (node (node (lf 819742003734659206) (lf 12482797626) (lf 819742003734659206) (lf 819742003734659206)) (lf 1396146124410372118) (lf 119311441748167) (lf 3375385)) (node (node (lf 35736342749213) (lf 16643981402) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 1135028616360984732) (lf 3457359))) (node (node (node (lf 13356032135) (lf 286744) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 8560262142083443769480) (lf 110016824868412175078228012)) (node (node (lf 6493974569610265067656) (lf 14362632278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 132505178595473) (lf 136904768684216)) (node (node (lf 32437539397651) (lf 12885639232) (lf 32437539397651) (lf 32437539397651)) (lf 31339772715033) (lf 53332287332377) (lf 3260709)) (node (node (lf 53330676293657) (lf 16241279077) (lf 53330676293657) (lf 53330676293657)) (lf 1441187618913452080) (lf 106994141370980030466244642) (lf 3473761))) (node (node (node (lf 13624254603) (lf 16241279000) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 7315628109) (lf 1657386792527724592)) (node (node (lf 10403111059) (lf 100067235512366) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 102158438020455122562727954) (lf 8389566525)) (node (node (lf 837756402579759242) (lf 15704342595) (lf 837756402579759242) (lf 837756402579759242)) (lf 1531963) (lf 6241869907) (lf 3277107)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 811075) (lf 1612345848116297766) (lf 3178861))) (node (node (node (lf 25840603766799) (lf 136349911810076) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 1504246261309063238) (lf 134706483585203)) (node (node (lf 17044108140563) (lf 102266795671606) (lf 17044108140563) (lf 17044108140563)) (lf 7852236853) (lf 7852433429) (lf 3285391)) (node (node (lf 1302559) (lf 14362034262) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 53332555767837) (lf 3547567)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 66528037642281) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (lf 88859811084653856798556166) (lf 118210990497927) (lf 132506789404873)) (node (node (lf 43433863536651) (lf 100066161770526) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417102) (lf 114912858300559) (lf 133605831098546)) (node (node (lf 47832447000599) (lf 12214550582) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 14832836821) (lf 3482023)) (node (node (lf 1288047087694594070) (lf 131955757547606) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3342661))) (node (node (node (lf 2617434119) (lf 9664413712) (lf 2617434119) (lf 2617434119)) (lf 3288670217) (lf 7047159881) (lf 7181262891)) (node (node (lf 6420178585566483398790) (lf 11677319203) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622121) (lf 62128917192781) (lf 2039929)) (node (node (lf 31338296188951) (lf 12483076154) (lf 31338296188951) (lf 31338296188951)) (lf 12282388647) (lf 118761685926038) (lf 3391773)) (node (node (lf 35736342749201) (lf 128657893703776) (lf 35736342749201) (lf 35736342749201)) (lf 1581231) (lf 1585320401323098144) (lf 3424599))) (node (node (node (lf 109960827576454) (lf 12885426200) (lf 109960827576454) (lf 109960827576454)) (lf 90068884532266470469812234) (lf 99740291233316286277107722) (lf 139104127639725)) (node (node (lf 7674638256168252833928) (lf 1876131) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 123709085524113) (lf 1024059)) (node (node (lf 32437673615379) (lf 128655746220096) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023593) (lf 136903762043093) (lf 3162411)) (node (node (lf 123705863938193) (lf 128658296356966) (lf 123705863938193) (lf 123705863938193)) (lf 12953559217) (lf 827491) (lf 3228003))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 13758980237) (lf 132506990739664)) (node (node (lf 14161436819) (lf 117659421818926) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 117661972979858) (lf 139104664395965)) (node (node (lf 85837127663781805736280084) (lf 117661569302606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3959840795) (lf 6107586587) (lf 3473719)) (node (lf 1417379) (lf 1745097) (lf 127558852821190) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 127007486173319) (lf 128108608430249)) (node (node (lf 43433863667727) (lf 113260301500446) (lf 43433863667727) (lf 43433863667727)) (lf 11879702699) (lf 114363102478478) (lf 139104933028083)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 16443416725) (lf 3211529)) (node (node (lf 88521357582479) (lf 15033172058) (lf 88521357582479) (lf 88521357582479)) (lf 139100906021037) (lf 139103322218653) (lf 3342663))) (node (node (node (lf 11208302727) (lf 128652524994576) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 15638012103) (lf 129207851638955)) (node (node (lf 44532435656719) (lf 12482723875) (lf 44532435656719) (lf 44532435656719)) (lf 62125695688721) (lf 132505178595533) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 131953878499386) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828762948696850582) (lf 53332287348821) (lf 3440927)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 1532063) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 1812062219) (lf 737304) (lf 1812062219) (lf 1812062219)) (lf 129204227498123) (lf 129206509461643) (lf 8855504637150434525356)) (node (node (lf 5570207763) (lf 16107044899) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 8265082710607389065360) (lf 876635)) (node (node (lf 50031738740763) (lf 138551351017536) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 136904298930389) (lf 3359023)) (node (node (lf 1008911880453079196) (lf 138553901154406) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557171377) (lf 1876195) (lf 3424615))) (node (node (node (lf 9887797121271134789642) (lf 10469720092) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992683) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 15369355310) (lf 29139004497941) (lf 29139004497941)) (lf 3825639475) (lf 7852433491) (lf 139104597278908)) (node (node (lf 121506840682637) (lf 15369617486) (lf 121506840682637) (lf 121506840682637)) (lf 103916399648939) (lf 53332555817045) (lf 3350935)) (node (lf 1876137) (lf 1876181) (lf 127008761233574) (lf 3506545)))) (node (node (node (node (lf 1335435) (lf 86871082516496) (lf 1335435) (lf 1335435)) (lf 8486322024707362447522) (lf 1035945575462789254) (lf 136904835670185)) (node (node (lf 113809185431687) (lf 10604027934) (lf 113809185431687) (lf 113809185431687)) (lf 11745452199) (lf 53331750412365) (lf 139104664576181)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501828646) (lf 1540279456911474710) (lf 3522833)) (node (node (lf 1318945) (lf 15704342618) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 1008927826794610844) (lf 3375437))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 15638143177) (lf 1062978719843958954)) (node (node (lf 88520417992845) (lf 548899) (lf 88520417992845) (lf 88520417992845)) (lf 62126769446929) (lf 114912858284177) (lf 136905574121688)) (node (node (lf 17044376608779) (lf 12885450816) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558569) (lf 66526426882121) (lf 3178789)) (node (node (lf 53330676293661) (lf 15705350250) (lf 53330676293661) (lf 53330676293661)) (lf 864793395251757214) (lf 123709823778976) (lf 3318163))) (node (node (node (lf 5033517067) (lf 15435874328) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 7315497035) (lf 62129454063665)) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 50033618231379) (lf 2072701)) (node (node (lf 102814874558603) (lf 15033172035) (lf 102814874558603) (lf 102814874558603)) (lf 1116998273120780468) (lf 1117012018962530504) (lf 3522863)) (node (node (lf 811043) (lf 138554169589866) (lf 811043) (lf 811043)) (lf 581699) (lf 1892455) (lf 3211625))) (node (node (node (lf 918828891648401546) (lf 128653330300956) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 1695823) (lf 7718199347)) (node (node (lf 116560313360530) (lf 133052584837166) (lf 116560313360530) (lf 116560313360530)) (lf 4094107701) (lf 5973385237) (lf 3162371)) (node (node (lf 8117288054694580748428) (lf 133054732320846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 51133398229021) (lf 3473729)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 62129454243881) (lf 3309941)))) (node (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 7047028807) (lf 1925227)) (node (node (lf 113811198697611) (lf 131951999451166) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 44535523123217) (lf 139104664330421)) (node (node (lf 963870386419851410) (lf 113262180548666) (lf 963870386419851410) (lf 963870386419851410)) (lf 12416639155) (lf 119311441748119) (lf 3424537)) (node (node (lf 53328528793629) (lf 16912449626) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401697964) (lf 1843297) (lf 3490127))) (node (node (node (lf 7305658333200028598407) (lf 1335320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 1663051) (lf 139104396091627)) (node (node (lf 7674566190327676371080) (lf 737315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 132506252353741) (lf 1121530463204868280)) (node (node (lf 50029725442067) (lf 123158187999296) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136281) (lf 66526963769417) (lf 3309861)) (node (node (lf 53330676293649) (lf 16242221170) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913452064) (lf 133606435250403) (lf 3490145))) (node (node (node (lf 10403045515) (lf 16643981336) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 100344827939109294114947084) (lf 1657386792259289136)) (node (node (lf 12013723795) (lf 102266258800686) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 133605092925651) (lf 8389369917)) (node (node (lf 837756402512576650) (lf 16107044931) (lf 837756402512576650) (lf 837756402512576650)) (lf 4094124083) (lf 6241869899) (lf 3309875)) (node (node (lf 1859747) (lf 136355683172466) (lf 1859747) (lf 1859747)) (lf 696393) (lf 1612345848116068390) (lf 3244397))) (node (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 1504246261309063182) (lf 133605898215603)) (node (node (lf 17044108140551) (lf 105565330604086) (lf 17044108140551) (lf 17044108140551)) (lf 7852171285) (lf 14564368595) (lf 3293443)) (node (node (lf 18144022454287) (lf 123159664394326) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311925) (lf 68725987057741) (lf 3178821)) (node (lf 30239724199943) (lf 118211393167559) (lf 108807456308923179341512744) (lf 3424633))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (lf 127005338443943) (lf 127007083520135) (lf 132506789404841)) (node (node (lf 25840603750407) (lf 102265185058846) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 114912858267791) (lf 2007157)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 16443449557) (lf 3514795)) (node (node (lf 1288047087694594062) (lf 133055269191766) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 106115557187741) (lf 123709890928797) (lf 3162439))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 7047028745) (lf 130307900334283)) (node (node (lf 7600842271574581174410) (lf 11678277678) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695688745) (lf 62128917192777) (lf 1693419988130267224)) (node (node (lf 48930482233367) (lf 15369453626) (lf 48930482233367) (lf 48930482233367)) (lf 12282388631) (lf 118761685827734) (lf 3522845)) (node (node (lf 53328528793617) (lf 131956428636256) (lf 53328528793617) (lf 53328528793617)) (lf 1581215) (lf 1585320401323032608) (lf 3473751))) (node (node (node (lf 109962438189190) (lf 548888) (lf 109962438189190) (lf 109962438189190)) (lf 129204361732267) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 1204243) (lf 15436374118) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 132505178546321) (lf 942187)) (node (node (lf 50029859659795) (lf 131954281152576) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023577) (lf 123709622509769) (lf 3195179)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 12953559201) (lf 860261) (lf 3309923))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 14832771277) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 11677679662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 133055135768722) (lf 139104127525053)) (node (node (lf 121506840682651) (lf 13825163342) (lf 121506840682651) (lf 121506840682651)) (lf 3959775259) (lf 6107521051) (lf 3506487)) (node (lf 1482915) (lf 1876169) (lf 127558852821158) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 127008023044231) (lf 136905372803273)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510351) (lf 114363102445710) (lf 136905641320661)) (node (node (lf 47832446984199) (lf 128655075131446) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759956) (lf 1761367) (lf 3293453)) (node (node (lf 10805829783) (lf 827482) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 139103053717661) (lf 3162443))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 13490512009) (lf 129758144512202)) (node (node (lf 44533509398537) (lf 12483584058) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446957) (lf 114912858316945) (lf 13872496542763149099064)) (node (node (lf 84628054252200188107210760) (lf 133053390143546) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 66526426882133) (lf 3473695)) (node (node (lf 53328528777241) (lf 15435874405) (lf 53328528777241) (lf 53328528777241)) (lf 1499311) (lf 123709622460577) (lf 3391835))) (node (node (node (lf 2885804043) (lf 15033171992) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 113263389532298) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 16107462768) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497287824) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 85232590957988797898440714) (lf 13825065027) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136902151184565) (lf 136904298930377) (lf 3440943)) (node (node (lf 319523) (lf 131957099724906) (lf 319523) (lf 319523)) (lf 106115557171361) (lf 1908965) (lf 3457383))) (node (node (node (lf 86321394720907) (lf 123155772080156) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 14832738445) (lf 1990771)) (node (node (lf 46731190542357) (lf 126455514972206) (lf 46731190542357) (lf 46731190542357)) (lf 4094074931) (lf 5704933397) (lf 139104060407996)) (node (node (lf 121508719763613) (lf 126457662455886) (lf 121508719763613) (lf 121508719763613)) (lf 103916399648923) (lf 53332555817037) (lf 3375425)) (node (lf 1482925) (lf 125358554317000) (lf 1908841) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 95667175669776) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1646665) (lf 8855486620552901755048)) (node (node (lf 113810124972175) (lf 15369224222) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 62127843434573) (lf 134706483601589)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828630) (lf 1540279456911376406) (lf 3277077)) (node (node (lf 18144022470681) (lf 16107044954) (lf 18144022470681) (lf 18144022470681)) (lf 139100905971869) (lf 1135030266232471708) (lf 3359055))) (node (node (node (lf 11208417415) (lf 10469212184) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 14564270217) (lf 129207784521898)) (node (node (lf 97316511015053) (lf 13825064995) (lf 97316511015053) (lf 97316511015053)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 136905574121656)) (node (node (lf 32437673631771) (lf 113262583201856) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 66526426882073) (lf 3195173)) (node (node (lf 35736342700049) (lf 16107044965) (lf 35736342700049) (lf 35736342700049)) (lf 1581121) (lf 123709555343520) (lf 3375457))) (node (node (node (lf 9597722763) (lf 15704342552) (lf 9597722763) (lf 9597722763)) (lf 8633859947400709554314) (lf 6241787981) (lf 1657386792527921232)) (node (node (lf 5570256915) (lf 16644333688) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 47834460741651) (lf 8389566573)) (node (node (lf 711654513434574986) (lf 827459) (lf 711654513434574986) (lf 711654513434574986)) (lf 1116998273120780456) (lf 1117015867454570696) (lf 3244337)) (node (node (lf 1368227) (lf 133057014022256) (lf 1368227) (lf 1368227)) (lf 614467) (lf 57731273252903) (lf 3228009))) (node (node (node (lf 918828892453707914) (lf 131951865233436) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 44535523139655) (lf 134706483716307)) (node (node (lf 116560313417877) (lf 136351119769646) (lf 116560313417877) (lf 116560313417877)) (lf 7852204085) (lf 7852499029) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 136353267253326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026781) (lf 68725718605853) (lf 3506497)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 66527500755017) (lf 3342709)))) (node (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 5973352521) (lf 7315742819)) (node (node (lf 113810124955783) (lf 133051511095326) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 62128917192783) (lf 9298276040563618513076)) (node (node (lf 963870385950048390) (lf 117660227125306) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107957927) (lf 119311441649815) (lf 3490073)) (node (node (lf 18144022437905) (lf 15033213024) (lf 18144022437905) (lf 18144022437905)) (lf 9298023808193998979228) (lf 53332555800657) (lf 3539279))) (node (node (node (lf 1122313) (lf 11677319192) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 7674638247921714299016) (lf 1335386) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 123709085556881) (lf 1024115)) (node (node (lf 32437539397643) (lf 12885729344) (lf 32437539397643) (lf 32437539397643)) (lf 35737953542169) (lf 53332287234073) (lf 3326245)) (node (node (lf 123705863954589) (lf 16643981413) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618913386528) (lf 1053968771944571042) (lf 3514795))) (node (node (node (lf 11476787339) (lf 16912449560) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 14027432139) (lf 132507057856721)) (node (node (lf 14161207443) (lf 105564793733166) (lf 14161207443) (lf 14161207443)) (lf 133602810945683) (lf 118211795902611) (lf 68727329366077)) (node (node (lf 1286173) (lf 16241279043) (lf 1286173) (lf 1286173)) (lf 4094124075) (lf 51133398212635) (lf 3326259)) (node (node (lf 434221) (lf 138554706460786) (lf 434221) (lf 434221)) (lf 696397) (lf 1612345298024710182) (lf 3309933))) (node (node (node (lf 43433863553039) (lf 10603487262) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 1504246261309030414) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 14832804051) (lf 3326211)) (node (node (lf 18144022421519) (lf 15369683030) (lf 18144022421519) (lf 18144022421519)) (lf 35738221912093) (lf 53332555702301) (lf 3227973)) (node (lf 56628540203047) (lf 127007486189767) (lf 108807751456828358694338600) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (lf 127005875314855) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 43432789794823) (lf 105563719991326) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 113813078204559) (lf 66528306159701)) (node (node (lf 47832446984211) (lf 12214640694) (lf 47832446984211) (lf 47832446984211)) (lf 16443187381) (lf 14564368533) (lf 3547567)) (node (node (lf 1288047087694561294) (lf 136353804124246) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 139101174472891) (lf 139103322218701) (lf 3211591))) (node (node (node (lf 9597689991) (lf 15369109520) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 14027399367) (lf 130307900334251)) (node (node (lf 7600842271574581174406) (lf 12214255651) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416622097) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 48932092846103) (lf 126456320278586) (lf 48932092846103) (lf 48932092846103)) (lf 100617327796375) (lf 118211594469526) (lf 3359007)) (node (node (lf 53330676293663) (lf 133055940280416) (lf 53330676293663) (lf 53330676293663)) (lf 1532087) (lf 1585320401054597152) (lf 3490135))) (node (node (node (lf 1138699) (lf 13825064984) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 113813212455051) (lf 139104396091565)) (node (node (lf 1812111379) (lf 15704342563) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 132506252353681) (lf 942171)) (node (node (lf 32437673615371) (lf 133053792796736) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 136904298930391) (lf 3244331)) (node (node (lf 123708011454609) (lf 133056342933606) (lf 123708011454609) (lf 123708011454609)) (lf 12953526449) (lf 893029) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 15906513101) (lf 132506990543024)) (node (node (lf 1220629) (lf 123156980039726) (lf 1220629) (lf 1220629)) (lf 8929043885775664726162) (lf 1744981) (lf 139104597410012)) (node (node (lf 121506572230797) (lf 123159127523406) (lf 121506572230797) (lf 121506572230797)) (lf 12685107379) (lf 12765561280206010400794) (lf 3522871)) (node (lf 1417385) (lf 1745101) (lf 1044962122311188646) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 9663873040) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 963883583378350214) (lf 136905372803241)) (node (node (lf 113809185431691) (lf 10603937822) (lf 113809185431691) (lf 113809185431691)) (lf 11879702695) (lf 113813011087502) (lf 136905641320629)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 48934106587159) (lf 3457297)) (node (node (lf 10805829775) (lf 1876058) (lf 10805829775) (lf 10805829775)) (lf 139101174472885) (lf 139103053652125) (lf 3244363))) (node (node (node (lf 10134610055) (lf 133050571571216) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 14564335817) (lf 129758144512170)) (node (node (lf 82209907429036952849072140) (lf 12885426211) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 123709085573321) (lf 136905641238745)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 66526963769431) (lf 3490079)) (node (node (lf 35736342732817) (lf 15436914790) (lf 35736342732817) (lf 35736342732817)) (lf 1499295) (lf 123709823844560) (lf 3539291))) (node (node (node (lf 5033287691) (lf 827416) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 128656552321162) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 16241279011) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 8855446076609772716176) (lf 745531)) (node (node (lf 87421711769739) (lf 14362001475) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184553) (lf 1008925627905638600) (lf 3457327)) (node (node (lf 352291) (lf 133056611369066) (lf 352291) (lf 352291)) (lf 106115557105825) (lf 1941733) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 15369207836) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 15906480269) (lf 7852679267)) (node (node (lf 10182981059645284720658) (lf 128654538260526) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3557187605) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 121508719730829) (lf 128656685744206) (lf 121508719730829) (lf 121508719730829)) (lf 12550824107) (lf 68725987057755) (lf 3408193)) (node (lf 1876141) (lf 1630279) (lf 66528037642343) (lf 3178869)))) (node (node (node (node (lf 89070240874630) (lf 100065222246416) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 5436416071) (lf 9150634525732254580904)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 11745452175) (lf 53331750412361) (lf 139104933028053)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501730326) (lf 1540278906820018198) (lf 3293461)) (node (node (lf 18144022470673) (lf 16241279066) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 1135030266232406172) (lf 3440975))) (node (node (node (lf 13355901063) (lf 10603446296) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 15638012041) (lf 1941613)) (node (node (lf 97317584773263) (lf 13825761358) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 123709085573265) (lf 136905573990584)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023607) (lf 66526963769429) (lf 3227941)) (node (node (lf 53328528744465) (lf 16108003440) (lf 53328528744465) (lf 53328528744465)) (lf 35738222010417) (lf 1859683) (lf 3440993))) (node (node (node (lf 11476770955) (lf 16107044888) (lf 11476770955) (lf 11476770955)) (lf 8633913990596238000266) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 5570453523) (lf 16912769148) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 50033618214931) (lf 8389566557)) (node (node (lf 837756402579759250) (lf 15435874371) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120764072) (lf 1117015867454554312) (lf 3162419)) (node (node (lf 1400995) (lf 136355548954736) (lf 1400995) (lf 1400995)) (lf 680003) (lf 1612345848116297798) (lf 3342697))) (node (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 44535523106831) (lf 134706483716275)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 6241820693) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 138552290541646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860061) (lf 68725987057749) (lf 3522881)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3252619)))) (node (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 7047094345) (lf 7315742795)) (node (node (lf 113811198697607) (lf 136350046027806) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622125) (lf 53331750412305) (lf 9150688575524852891828)) (node (node (lf 963870386419851398) (lf 12482986042) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107957911) (lf 118211661586583) (lf 3522841)) (node (node (lf 35736342749209) (lf 15369764960) (lf 35736342749209) (lf 35736342749209)) (lf 1581243) (lf 53332287299617) (lf 3342675))) (node (node (node (lf 9740205152083120300038) (lf 12214255640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 32438747488267) (lf 58829979639883) (lf 132507057873069)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 132505178579089) (lf 1024107)) (node (node (lf 50029725442059) (lf 15369502784) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023605) (lf 66526963769369) (lf 3211559)) (node (node (lf 123705863954577) (lf 16644874360) (lf 123705863954577) (lf 123705863954577)) (lf 1441187618644951072) (lf 1089997568963535010) (lf 3539297))) (node (node (node (lf 13624270987) (lf 86871887822876) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 14832738507) (lf 132507057856689)) (node (node (lf 12013756563) (lf 11677491246) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 133604958691475) (lf 139104664527069)) (node (node (lf 51131384569877) (lf 16643981379) (lf 51131384569877) (lf 51131384569877)) (lf 4094124059) (lf 6241869851) (lf 3359031)) (node (node (lf 10773348927599370633250) (lf 138555109113976) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 11953940565911115726914) (lf 128108608643271) (lf 3342701))) (node (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 1504245711217672206) (lf 134156727894194)) (node (node (lf 47830836387863) (lf 113261912113206) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 16443416787) (lf 3350935)) (node (node (lf 17044242358287) (lf 126458199326806) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311917) (lf 68725987057693) (lf 3260741)) (node (lf 56628540137479) (lf 113812943986823) (lf 108807751488355205353373736) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278641282ab11cd 0x23722e3c5c70c71 0x206a4f1c2ab0566 0x27964f188150552) (w 0xfb24f3c49d08f1 0x109c24549e9885e 0x279432d49eb891e 0x27be03c828293db)) (q (w 0x1c9a4f8c80d0f91 0x27ce3b68727901a 0x1ff43a649f58306 0x26a24fcc7cb13ef) (w 0x214a4fdc9a10bde 0x27fe2f789fd8a7e 0x215a500c80d0ed9 0x280e4eb89a50a7e))) (q (q (w 0x28a502c14b0305 0x12b42454a0780ba 0x1dde38387769413 0x27f44d04a0b877e) (w 0x1c143ba49fd9392 0x1fea506c72f077e 0x28463b88a0f8ffa 0x28561df8a138d4e)) (q (w 0x285e3fd87fd0fc9 0x155a50cc14b1241 0x16ec2f14a1b885e 0x287e406874a943b) (w 0x28863fd87fd0f6d 0x28963548a238b4e 0x1a92513c1a70b4d 0x1c9c3da4a298bde)))) (q (q (q (w 0x1fe2516c1871457 0x20343da4a2f901a 0x28ce4f887f89463 0x28d62f78a290bae) (w 0x1d2a51bc7030f99 0x28bc3af474b9402 0x28e629f8848945f 0x123251dc22f0c31)) (q (w 0x11744f44a3d805e 0x1f8a520c48d147f 0x12cc1f64a43901a 0x1c1c39844ad895a) (w 0x291e3fb87da948b 0x29260ef86390e6e 0xf7c31c8a470ef9 0x1c463de8710948f))) (q (q (w 0x18b2525c1fd0501 0x287c3f14a4d8cea 0x294629a884c949f 0x21d2529c2a9077d) (w 0x1cb252ac9950ae2 0x123252bc74f0fd2 0x1b3448f4a5987de 0x52c0c24a5b8d96)) (q (w 0x2906520848e94bb 0x20924f6c5ef13d9 0x5a52fc1a70346 0x2642530c1d905c6) (w 0x1232531c979080e 0x20143ab4a65896e 0x299e19b83128eaf 0x195a534c3070d41))))) (q (q (q (q (w 0x1492152c2a50bf2 0x1f222fcc427085e 0x29ae32a8a439486 0x109c20884ab07d9) (w 0x29be52b818494db 0x29c60d080fd030d 0x1ba2539c2fd05c9 0x198a53ac26b04da)) (q (w 0x18ec3184a778c76 0x29ee27d8a3e94f3 0x61a53ec68b0d01 0x24c253fc3bd13e6) (w 0x245a1c2c94b070a 0xe161c28393071a 0x2202540c4b50b69 0x1eea541c3a50746))) (q (q (w 0x2a1e3ba8a858f7a 0x2a2e1de8a898b4a 0x16d2546c7e90f31 0x1ef43cd4a8f8982) (w 0x1d82548c7510f37 0x2a5618b8a938e02 0x60454bca2b0b49 0x1eae40687aa8303)) (q (w 0x2a6648f86c11261 0x54c45ec8bd002d 0x5a54dc91f02a2 0x22c400b48d791ae) (w 0x230646080169163 0x1e0a456c8ad002d 0x2a7639e83df0dfe 0x161c2c184af07d9)))) (q (q (q (w 0x122254fc5b10b6a 0x160c1f64aa1880e 0x2a1c1de4aa38b0e 0x1d3e381874e954b) (w 0x1ba2553c773050a 0x7c42e785d10732 0x440ab4aa983de 0x12a41f6415782b2)) (q (w 0xfb4461801682b3 0x2aae406875e9187 0x1aa2556ca2f062d 0x2aac3b64aaf9422) (w 0x1d92559c3171563 0x1cbc18b8ab58e0a 0x173c2e886e6956f 0x2aee3fe87a29573))) (q (q (w 0x2afe28a8abd8e56 0x1fe4560c80d0f41 0x2b16549872a9587 0x2b1e32d87070fd9) (w 0x2b263978ab50631 0x5a565c74d0509 0x1c1c3a948a99152 0x145455d87968e0f)) (q (w 0xcdc4c34acd88fa 0x1ed2567c9371202 0x1c143974ad19582 0x221c545889095a7) (w 0x280650087a095ab 0x241449d83371351 0x1c143dd85a495af 0xa14382875095b3)))))) (q (q (q (q (q (w 0x1be43ac47058e5e 0x7ca37cc73905ae 0xf7a397c97d1172 0x174437448b98ef6) (w 0x1bfc39e4adb8b9e 0x1a2c35b46ff83be 0x172c2e8867e8e7b 0xa1450f87b495bb)) (q (w 0x24d404c88b095bf 0x2b8e126863095c3 0x18ba572c68b0cfd 0x2a9c1de4ae78b76) (w 0x2bae406879495d3 0x202c3d64aed8f6a 0x2bbe3e585da8f5b 0x1cb2578c68b0d65))) (q (q (w 0x2bd623e8af3951a 0x17a2577c70115dd 0x1e9257bc2050c0a 0x27dc3b04af9946e) (w 0x238457a81868ec3 0x17c05149f79102 0x61a57ac48d0912 0x1b3c4c94afb957e)) (q (w 0x238a57eca5b1252 0x222a57fc88115f6 0x176a566c88d159a 0x28340c34b018bde) (w 0x145423e89629607 0x1c0438187a30f32 0x2b340c3872b0e5a 0x1e6645280168e03)))) (q (q (q (w 0x19f23d1c8b7002d 0x61a45bc5cb0ba2 0x19a2566c28514ae 0x75410a4b0594da) (w 0x8a41178668842b 0x19942188616960f 0x174435a4b098cce 0x10cc3344b0b8b9a)) (q (w 0x1c0c3f34b0d885e 0x18c31885c0961f 0x238c29788f49623 0x26ac2ba898a9627) (w 0x9d4318457590da 0x119c3274b1584d6 0x285c3554b178b9e 0x102c2464b198caa))) (q (q (w 0xd540f483529637 0xd5615383be86a7 0x123258eca4f0cad 0x8c41634b1f8812) (w 0x84e11582129643 0x240c591c1fd1321 0x2c9e248848c964b 0xa1a326c5cf0c99)) (q (w 0x201437947618ec2 0x77c00487331653 0x2cb62f686a69657 0x2062343c6870d51) (w 0x2cbe48d8885012a 0xef2598c53f0d51 0x22599c2830e96 0x104a379c6f50de6))))) (q (q (q (q (w 0xdc24646f5884e 0x2a5619d8a94966b 0x2cde18b8a2f0d55 0x1bd624786f50915) (w 0x2ce619a833710b5 0x2cee46c833711b9 0x1aa259ec4b107d9 0xcec5984b3f8676)) (q (w 0x2d060fe85dc9663 0x16fe0ed85cb0b7d 0x18d25a1c7030ec5 0xa125a2c05d00be) (w 0xcdc1df4b47949e 0x2d2e2f786aa9693 0x1dca5a6c63b0c5d 0x1a1437347038e06))) (q (q (w 0x1c0e38187e6969f 0xdcc3754b51877e 0x18ec3734b538d0a 0x2d5e19a884c96ab) (w 0xc5258ecb1d0505 0x2d6e1dd8b599562 0x1b9a5a7c637169d 0x1f325aec6ed0612)) (q (w 0x1a1437447cd9686 0x12325afc6371687 0x18dc3764b618962 0x2d96301866296c7) (w 0x1bb2527ca4f0505 0x1a143544b678a12 0x1e36402878c96d3 0x1e625b5c4b50b5d)))) (q (q (q (w 0x1baa5b6c09d0142 0x1a5c3754b6f870e 0x23c4153882c96e3 0x2dd613d82a916e7) (w 0x1aca5b9c9e516e5 0x2b043f14b778bda 0x2dee19d894896f3 0xfb25bec3fd0919)) (q (w 0x149c29183fb0a82 0x2e06214841096ff 0x14925c1c5270a46 0x14925c2c54507f6) (w 0x13ec27e85af0902 0x2e1e5c28b7f07da 0x123a5c4c7fd0f95 0x2ab43534b8b880e))) (q (q (w 0xd401c8526955b 0x2e3e28183ec971b 0x2e4623285f90a46 0x1222050c0a10915) (w 0x2745704b9387f6 0x10a42914ae1926a 0x2e5e21885ae972b 0x185a53dca7b0a49)) (q (w 0x2e6633186670466 0xfb25cdc50507d9 0xe625cec5410a8a 0x10242934b9f84de) (w 0x2e8e2a683ec9743 0xd5a5d2c42907d9 0x18c44a1435783ce 0x2ea651985d8974f))))))) (q (q (q (q (q (q (w 0x1aa25d5c4fd07d9 0x79c1654bad8a6a 0x6342da42cb859a 0x2ebe0c685b0859b) (w 0x1f362ed87cd062d 0x2ec619685ed0d71 0x18525d9c2fd06a1 0x2ed635986b7046e)) (q (w 0x5625d7c4fb175d 0x293c32c4159895e 0x2ede25a8488949f 0x5a3a9cac70ea5) (w 0x2a4c18a483b9076 0x2ee63f2865a958f 0xf7c0048b290ef5 0x1b8c18486a09653))) (q (q (w 0x7860f080169777 0x19fa5dec4c107d9 0x11942d84bbf8b6e 0xf9c2a98bc18b6a) (w 0x2a740ef4bc387c2 0x16cc21785b0953b 0x2f1e28286e6978b 0x2f2646c83351079)) (q (w 0xe7637183090739 0xfb22dec5cb0b79 0x472020c1eb0082 0x2a942d14bcb81ba) (w 0x16541f38596979b 0x165e25385a68b2b 0x19f25e7c7bd0fd5 0x14c42d14bd18a12)))) (q (q (q (w 0x184c2a486b297a7 0x13f41f684e317ab 0x1acc11b86b697af 0x2e565ca8526846f) (w 0x23da5eccab1077d 0x1be40ef4bdb8dd6 0x2f7617886710df3 0x2f25efc6cf1329)) (q (w 0x1ba25f0c46508da 0x2af42894be386d2 0x28ac2d14be58306 0x60a5f4c18317cf) (w 0x12f42d94beb81fe 0x11045944bed838e 0x109c2f44bef887a 0x16ec33e4bf18862))) (q (q (w 0xc54562818697e7 0xc0c13a81f297eb 0x2fde35b82370dce 0x1a7a5fcc3810775) (w 0xeea5fdc3010cf2 0x70c2664bfd955e 0xf9c1f185af0b62 0x17b434286a497ff)) (q (w 0x19a2600c5e30cfa 0x2b442d34c038c02 0x2ca2603c515180b 0x19a2604c4d709a6) (w 0xefc355829d0bda 0x152c5d14c0b868a 0x2ef625d8bbc9747 0x614606ca2b0b4d))))) (q (q (q (q (w 0x304603d849f181f 0x1aaa609c1350305 0x288e2f7853f1446 0x305640781971069) (w 0x30c05f80270089 0x1162038526804f 0x2fe246803115e9 0x305e22286410c59)) (q (w 0x19fa5e7cbcf0f75 0x1b044724c1985be 0x2ad655a87a69837 0x60c562cac50629) (w 0x307e31d88f6983b 0xbf4610c63f03e5 0x308e35b8237176a 0x144a60fcc1f11e1))) (q (q (w 0x1e84612c1830ac6 0x1ed43bc880d0e62 0x309e08587318f7e 0x30a62898abd030d) (w 0x1952615cc0d0305 0x2afc0c14c2d893a 0x1b042f78c1e957f 0x179260fc7cf0bae)) (q (w 0x30c61038c2f8c0a 0x20f2619c4970b4d 0x16e42eb4c35836e 0x1b3c46d4c378f8a) (w 0x30ee1c688609873 0x30f62b7857111ee 0x20f25edc56f17b6 0x15a45ed4c3f81fe)))) (q (q (q (w 0x310661385a297b7 0x23da621c53f1079 0x311e3488c458d82 0x20f23c1c78307bd) (w 0x6e441e41238246 0x30fc28a4c4991ba 0x313629a883c9897 0x7cc3278209185d)) (q (w 0x313e1d38c38985f 0x30e2628c34511b9 0x31563408c5385be 0x308611b8c211769) (w 0x308262bca730d6d 0x148c06d8c5705b6 0x308634685430d02 0x17bc2eb8a330d55))) (q (q (w 0x1d7a62bc8ed11e2 0x2a0c46e475f9462 0x316631d8c449463 0x149c1f78c5b98ae) (w 0x2642474c5d8676 0x36c28e80170232 0x2294294883d18ba 0x19f42db868111b2)) (q (w 0xcec62d451d988e 0x14841f788d9107a 0x19f42db851d1886 0x23ac61088f5188e) (w 0x14764728c4f114a 0x17bc535ca6b0bad 0x124425a88f118bb 0x5c08c80990916)))))) (q (q (q (q (q (w 0x2dfc29080db07de 0x16dc28e88e7173a 0x23d4623867d0d02 0x23ac4528c4f1842) (w 0x239447683e70c6e 0x6845ed8c408a3b 0x30e2610c8811872 0x20f46108c418756)) (q (w 0x1aca627c68d0a52 0x23ac5da8c5f8cba 0x236434688e3189e 0x152c5db8bb4989f) (w 0x197418d86b498c3 0xb8400b808f099e 0x1a0463088e7189e 0xf9c47588a50d1a))) (q (q (w 0x313e2098489091e 0x169a630ca611871 0x23c40a81a5184e 0x309e248888118c2) (w 0x10c11d83a506a5 0x18fc32e866103e6 0x25400b84cf05ba 0x236410c8c270132)) (q (w 0x166c47188eb114a 0xf9c3408c531626 0x104c244848f188e 0xe7c46d4043989e) (w 0x62418a814b1676 0x236403b88810216 0x314c16788e31882 0x20f2330cc470d02)))) (q (q (q (w 0x1982613c8d90676 0x1f9c3f4872d0ec6 0x2edc47885ef0caa 0x313c47a804311ce) (w 0x104c24784890922 0x239447686370a3a 0x17bc24e8b188087 0x198662c88f08a3b)) (q (w 0x18dc46c833b0a3a 0x1a0447a8c53107a 0x2e74282854311ce 0xf9c47585210a52) (w 0x308441e4b1991da 0x313e2948bb49843 0x301a610c8eb1842 0x318641e81030372))) (q (q (w 0x2364478849d07e2 0x2a0c46e8c4f11da 0x1a344758c2102f2 0x20f2627cc5911b2) (w 0x314c6274c638a62 0x239c2a58c22989f 0x22943468681189e 0x12745354c2391d6)) (q (w 0x1ef43d34c4f8bde 0x42c28a8c1f0f4f 0xfc46278660983f 0x94453046618c6e) (w 0x2a0c59d8c5a98cb 0x311c33e85b7183e 0x23b447083f111b2 0x316e62388e4983f))))) (q (q (q (q (w 0x308c47a8c1f18aa 0x23842088b1911c6 0x23d462688e50086 0x104458c88e31846) (w 0x10e472804311c2 0x23da58cc3ab1101 0x316c33e4c1f9836 0x10e02186251847)) (q (w 0x17bc5148a170ca9 0x2fe262ac8ed11e2 0x1d9a62dc7bf0eee 0xdc29147678ef2) (w 0x12442444c678a42 0xcc2444c6987de 0x318c4714c6b8916 0x1024017848e98c7))) (q (q (w 0x45c2934c6d9742 0x313c19d83ef11b2 0x239c41e88f50a3a 0x14a45ce854311c2) (w 0xf9c4758c6718da 0xe9463088dc8a3b 0x23d2610c63b1842 0x123c1f78c2118ba)) (q (w 0x31ac24884cf0126 0x23c447683e70c6e 0x23d2627c8e70c76 0xfc4330849d1842) (w 0x23b446c8c4f11c2 0x314c473863b11e2 0x16dc28e88e30d02 0x18ec47886910cfa)))) (q (q (q (w 0x198631b88ed0086 0x1bac610c3671871 0x2c4a627c8eb1546 0x239c3308529176a) (w 0x147434088eb189e 0x23c4348867d0b6e 0x23b431b80430c76 0x10e4728c1b11ee)) (q (w 0x10c3128c470cf9 0x23ac5da404391ca 0x23c424e8c548a3b 0x19545e785a08cc3) (w 0x31763b3831898a7 0x10c611c5bb1845 0x319c20885208087 0x205404a888098c3))) (q (q (w 0xfbc294852098df 0x1224635841298e3 0x1694515818498e7 0x20540a584a7034a) (w 0x5c04c808f1102 0x22942458c6b00ee 0xe8446e4c7591b6 0x31e61a586b898ef)) (q (w 0xfb463dc6411889 0x10e475804318fb 0x94a63fc49d0cb1 0x2ed2640c05d18ca) (w 0x151c2d74c838a8e 0x321e59d86a6990b 0x2ed2021c04311c9 0xfb427d8c8989fe)))))))) (q (q (q (q (q (q (q (w 0x322e02188eb18f6 0xfc432a8b790a21 0x48c2d34c8d893a 0x1e943dc86ab0a26) (w 0x19543f387e90ffe 0x238463984910247 0x136c4718b13191a 0x23d42f78c7b07da)) (q (w 0x18dc47588f11916 0x239c476804309a2 0x13ec28e4c7b98b2 0x1a2228ec04309fe) (w 0x16e451a8c5705ea 0x12343e287f307de 0x20543c080930f66 0x129425384a307be))) (q (q (w 0x23a445188df0922 0x1b0409188f111da 0x3234470844b002e 0x147447a8b130bde) (w 0x186c33688a511e2 0x137c27384d10c6e 0x11841f684db11c6 0x3164476804311d6)) (q (w 0x60a091c8e718f6 0x48c472451d8216 0x11ac23385ae8247 0x322263dc3ed18b3) (w 0x307a644c3ed1746 0x48c6448c8b8c82 0x16ba644c8eb0086 0x2e8c27f84fd18be)))) (q (q (q (w 0x23ac644863d07da 0x20f2644c1230086 0x20143bd4c8f868a 0x16ba3bdc3df0f82) (w 0x23ac1f684fb09fa 0x324602181231916 0x1bac1d383c51675 0x1b3c47b88db153e)) (q (w 0x313447586ab0d82 0x19543f387e90ffe 0x18dc47885ef0922 0x16e4299877a989b) (w 0x11e45358511087a 0x1e5462688e107e2 0x1f8c3f4880d0f4a 0x324424886550fce))) (q (q (w 0x13fc27e88e511c6 0xfb427384db09f6 0x237c47885ef1916 0x19b447588e91146) (w 0x10c26886370c36 0x23b464488f50246 0x1dee31d8c1e8247 0x1ecc3f941238246)) (q (w 0x31361ef86890f02 0x1ae2644c5ef0bad 0x322e30485e50456 0x1792648c31b0cfd) (w 0x19fa649c609040e 0x1baa64ac68f05b2 0xfb427d84fd17ee 0x103a5fbc6410d16))))) (q (q (q (q (w 0x307a64bc44d0016 0x2294475804317ee 0x1df63be83de97ef 0x32661038c6505c9) (w 0x103a63ec8eb18f9 0x179401c80170896 0x9b430c86350bc6 0x102c1084c9b83ce)) (q (w 0x7cc2f185e505b2 0x102c64c4c9d8c32 0x7a42dd85e30bca 0x12443da85a09933) (w 0x31943d08c75101a 0x17ac1f7840b0a22 0x229464e8c99045e 0x16ec31a88f111d6))) (q (q (w 0x179401c840e98eb 0x17b4650c5e3193f 0x328e470849d18a6 0x5c104840b0bd5) (w 0x327463a8ca58896 0x23c426886371946 0x13fc33f8b1311c6 0x31f426f84db1936)) (q (w 0x48c2dd8bf70086 0x169a63ac8a511d6 0x12440b987b50326 0x122c0308057101a) (w 0x144464080170f42 0x8bc2f583ef0816 0x32942dd86351932 0x1442640c5bb193a)))) (q (q (q (w 0x1f9c1f787e90f4a 0x186411786550bd6 0x238424e8ca10bda 0x31d42b888611902) (w 0x238c589867f1936 0x136c28084ff09fa 0x23ac4528c7d09be 0x16ec02184d10c6e)) (q (w 0x14065fb88f10246 0x1f9e2f18a3b0bd5 0x31ea280c50111c9 0x10c47584db0a32) (w 0x19fc627864e9477 0xf9c26f84ff1936 0x28ec02188a518fa 0x16ec3f3850111ce))) (q (q (w 0x23945fb812311d6 0x48e30086b28087 0x1b9a021c77b0085 0x308434045018d16) (w 0x1b0447b868b0dd2 0x2a5a3bdc8e50086 0x11146394a3b8336 0x313e1f6815917ef)) (q (w 0x1bec2f887b3186d 0x135c00e80091812 0x11f428885150882 0x1f3c3ca87a113ce) (w 0x1eec3da87bd101a 0x17c624e83f10b42 0x312a61bc22f0c29 0x2b442d04c4b8a52)))))) (q (q (q (q (q (w 0x155c2904ad18a2a 0x31ee2eb83ef18eb 0x23923c0c78107bd 0xc043504c7d8ade) (w 0x321a640c67d0d06 0x1a041d38685073e 0x20343fc8c3918ca 0x18b42db8c7b0f92)) (q (w 0x10c2228c6d0c62 0x31b647a88eb07da 0x1e5c2d0855b13cd 0x1f2c40687fd0f6a) (w 0x2ee23e4c49d0f92 0x1fec31c87fd04c6 0x201435286610fb2 0x16e433e87c10d0a))) (q (q (w 0x23a445188df0b6e 0x23b42f7861b0cda 0x175a31cc8f1093a 0x23c447685ef0f92) (w 0x31b42ab8c608cc3 0x23c43bd88f50bde 0x15412947cb91da 0x2c54238848b06d2)) (q (w 0x2ee622284a90c62 0x23741a281ab0775 0x236c1c6838710c2 0x1fec3fe87710d9e) (w 0x318429486a5107a 0x1bb434283731772 0x22943e58aa30dce 0x17bc47583ed0086)))) (q (q (q (w 0x23b4478877b11ea 0x30e23e5cc1b11ee 0x18c423286ed06d2 0x2ee62228c730ff7) (w 0x23841f886390cc1 0x23b40218b131772 0x238c47288f508a2 0xdac317463991ee)) (q (w 0x198651a85b70d06 0x27944f687030779 0x16c424884bd0326 0x237433085290b5e) (w 0xdcc36788db070e 0x1b9c37683f10d0a 0x239c6278aa311c2 0x23943e588e30c72))) (q (q (w 0x23b40218c1b11ee 0x1dec47a88eb07da 0x98c523463991e2 0x1dee51086a48cc3) (w 0x1f2e0d081b91461 0x31ba518c54718c1 0x7ca523c1a70376 0xbfc58a86630c1e)) (q (w 0x1a04374845f08ca 0x1fea5dcc68b0a02 0x23dc5dc8b9908ba 0xfb402188a50d82) (w 0x169231cc63911d6 0x1fee03d847b15da 0x52c09b8c3b11b5 0x135c2698bee95db))))) (q (q (q (q (w 0x11e428885f50046 0x1e543d085d70bba 0x1ed43de880d0f9e 0xfc42d08ad10f76) (w 0x18e631c88e48f2b 0x1e8646d83a711b1 0x175a3ddcc210dd1 0x42c18a480d8bda)) (q (w 0x239462386389773 0x1b043dd88f68c73 0x18e631c86810086 0x23923ddc7cb1079) (w 0x150463046398c72 0x306e62d85a297df 0x18bc31680650899 0x30ee64788dc9843))) (q (q (w 0x311e4768c8911e1 0x1a44627c5830dcd 0x15bc37388f698b7 0x228c46f87950ad2) (w 0x42c46c4c6d91d2 0x16cc28185b498df 0x321e2f6866498f7 0x279a647caa30dcd)) (q (w 0x9ac1294c9987e2 0x101c2904c9b86d6 0x308e6118638993b 0x117c47286ed1889) (w 0x326c4758c2307da 0x16ec341862d00ca 0x2294021863915ce 0x229630086628c73)))) (q (q (q (w 0x612611cac30a21 0xcd41df4ca380f6 0x329e1a486b6994b 0xfb427f8c8f183d) (w 0x32a631c804311d6 0x8422dec1db0b79 0x75410c421183aa 0x1a7e2e8869e8433)) (q (w 0xb9a2e0c1db0b81 0x75c12942e783b2 0x95e0eb825684a7 0x85a12ac1d704a9) (w 0x174434e421783aa 0xb960ec82e48d3b 0x1a82534c5d114d1 0x173c32546a18ba2))) (q (q (w 0x18562e686148c97 0x193a30cc5cd0c31 0x173430b464f8b9e 0x29ce0ec8a728c2f) (w 0x2db25b9c3b516e5 0x7541094b6d8132 0x2fee2e88bfa8427 0x326a5ddc5091775)) (q (w 0x17142fd4c9b83b2 0x1a262e486888bf7 0x110a1fcc3d307f1 0x73c121444387aa) (w 0x17f62e285fc8487 0xb5a2ffc5c50bfd 0x73410042d783a2 0x13661eb84d88403))))))) (q (q (q (q (q (q (w 0xfda101c1cd0405 0xf4c1fa43f787a6 0x16e60e985b887eb 0x2f725ffc58517fd) (w 0x76c5884bdd8b92 0x30261eb8c089623 0x30ba5ebc1eb17ad 0x14bc3ca4c2f801e)) (q (w 0x1bee37d80088f2b 0x2237ec6fd0011 0x1ccc0ef40098dee 0x1cce39a81de8def) (w 0x77a39ac73703bd 0x1cec0ef47378e72 0xf7e3bf83de83bf 0x1b4222dc79308b5))) (q (q (w 0x202c39146d19012 0x1c6e3fe871a8e47 0x1c72387c7e90e1d 0x1de4389471d8f7a) (w 0x1c7e3bc871e8e27 0x1f02392c7790e49 0x20143c24739900a 0x1d0e40287428e77)) (q (w 0x1cca3a2c8070e89 0x1fdc3e14733900e 0x1dfe3fb87d48ef3 0x1cd2004c7f70011) (w 0x1fdc3be47358fee 0x1cde3f087368efb 0x1c321efc7e107bd 0x1ecc38b470d8f66)))) (q (q (q (w 0x1e163d987888e2f 0x1e0237dc7b30df5 0x1dac3a047818f66 0x1d763b5875c8e83) (w 0x5a37ec76b0df9 0x79400b41d583aa 0x76e0ed801683cb 0x5a0ebc1d7002d)) (q (w 0x78c00b41d983b2 0x1dae43f801683c7 0x5a3c4c8c5002d 0x233400b479391a2) (w 0x1ef646a80168f67 0x7ca00bc8c9002d 0x4c0f9400f801e 0x5600a81f28027))) (q (q (w 0x7ce2e183d90b71 0x2fea2dcc5cb0b81 0x17445dd45c189fe 0x1f0e0e88bdc8f83) (w 0x30423eac0611621 0x173c61747e1834a 0x23ac6478c448fd3 0xda437647f78086)) (q (w 0x1b0446d88f70ffb 0x18b4317845f0d9e 0x32a402187f70cea 0x14b43c047f78c72) (w 0x117c2d748058a66 0x1fde3fb88e4900f 0x2026245805d0f31 0x202e24884bd13d9))))) (q (q (q (q (w 0xb9243fcc231451 0x94c2f581ed041e 0x7641b784e3081a 0x103427148c581c6) (w 0x19a2464c0e303b2 0x193413981e70c2e 0x23bc36588e48c2f 0x4c00781d8919b)) (q (w 0x235636588ee91a3 0x2db424647f78fee 0x138c071867e9623 0x2f7623586669777) (w 0x19625fdc6451731 0x2202608c3bd0e06 0x1bec3ad4c23875e 0x1aa45618512985f))) (q (q (w 0x32a636688da988b 0x2f42655c1370a39 0x13fc3414bd189fa 0x2bcc0c24cad8cfe) (w 0x2362658c47f195f 0x6144404cb38742 0x32de02f844e996b 0x193265cc48d0912)) (q (w 0x1936331866904e6 0x192a3fbc7f711c9 0x313c65dc6eb04ea 0xdfe1bf86fe989f) (w 0x48a65ec3ef0fcd 0x2c3c32c4cbf8d1a 0x330e06e84e29983 0x162425e81c30b65)))) (q (q (q (w 0x331e02e8254998b 0xefc664ca110d55 0x198c14e85ed1997 0x3c3cc4ccd8cce) (w 0x1a02667c013002a 0x11ea668c2cf09a2 0x1ec2508caf995e 0x2efe1678bbe99a7)) (q (w 0x31ba66ac3870dd9 0x1e62637ca830742 0xdcc5fe4cd7881a 0x336e1d388da99b3) (w 0x32fa66ec0ff17c9 0x1ddc1dd4cbf8a96 0x23cc36388e499bf 0x3112671c7f719c3))) (q (q (w 0xd3c6674c458206 0x1232672c8eb069a 0x339e02f800b0826 0xeea674cc73089e) (w 0x336c6134ceb93e6 0x33b61c686ea99b7 0x18d4677c26d0c9d 0x33ce07b852499e3)) (q (w 0x311267ac1030a25 0x18ec6104c458676 0xeec5a986a899ef 0x1ddc67dc7f919f3) (w 0x17ea67ec7a91582 0x29623e9c7330fa6 0x2faa52cc51500ee 0x32ec3734cff833a)))))) (q (q (q (q (q (w 0x196a680c6971977 0x1bb2681c3bf0e06 0xc2434f4d058612 0x342601985269a0f) (w 0x342e1d581891101 0x341e3738d070dd9 0x198a686c45f0c59 0x12446364d0f8922)) (q (w 0x16ec33a88ed1732 0x10c47a88eb0b6e 0x23ac6674c6d8c72 0x23740d98bcc999f) (w 0xa741378ccf071e 0x198c33388610c0a 0x1ba4232858f06e6 0x333a688c6450dce))) (q (q (w 0x11945aa4d1384de 0x34562dd86751732 0x345e2b48c3d0dd9 0x16ec1288cd70fcd) (w 0x138402188eb15ce 0x1a4c6674cd78c72 0x2e643318b550c0a 0x18bc22e845f0492)) (q (w 0x10c4758c210c5a 0x17b459d86aa9a33 0xeec46e4d1b858a 0x16342c783ec9a3b) (w 0x2bb443086ed1a3f 0x155a576c8eb026e 0x8845244d2187ce 0x1aac32d826305ea)))) (q (q (q (w 0x348e51485ef18a6 0x168a5e3c503178d 0x2f1c6834d258f96 0x34a60dc83ba9a4f) (w 0x149429080dd09c9 0x100430185e29a57 0x34be62188f49a5b 0x3082698c4010bc5)) (q (w 0x16ec6964d3387c2 0x10ac21386629a5b 0x199c21886649a6b 0x34e614e83be9a6f) (w 0xefa69dc5bb1901 0x16ec3164c3b9876 0xf8465e89e69a7b 0x16ec3168c210876))) (q (q (w 0xbd434449e788e6 0x136c33e4cbd8d56 0x32f43524d3f8d22 0x3506349867e997b) (w 0x7437e4d4385b2 0x351623e8479009e 0x145406884d90f3e 0x32cc46e40d18a22)) (q (w 0x351e1d582529967 0x16063be87b10b01 0x11f423c804f0885 0x1ec621485568efb) (w 0x195432d84590cc1 0x1bfc3eb44598bde 0x308e6118b3a8cc3 0x168a6a4c4010a41))))) (q (q (q (q (w 0x35361dd8d4b950e 0x18e266fccdf0f7d 0x353e4758d3b07c6 0x100450e84330a41) (w 0x9ac1294d518c72 0x35166a287909aa7 0x28726aac43b08f5 0x144432a83ef0bda)) (q (w 0x1ed43dc8ac1161e 0xfbc2688c009aaf 0x1edc28a8513141e 0x69c5138cfd0216) (w 0xeac46e8b3b1102 0x16ec1d3839f11b2 0x17ac21585e49803 0x1a4c3088d129ab3))) (q (q (w 0x2d5453b86ed1a6e 0x124424e88f10c76 0x9b403282549a27 0x357618486a09ab7) (w 0x357e31d8a4d16a9 0x168a6b0c0811651 0x1e544764d638f76 0x344c6108c010b6e)) (q (w 0x237c474863b1a2e 0xf8447284731146 0x16845108cbc9a27 0x1b04363855909a6) (w 0x1bbc61e85a089a7 0x2aec34286370f6e 0x134c288887f191a 0x175c0f987390fde)))) (q (q (q (w 0x23b41f885ef0f92 0x344c478849d1802 0x23cc36788db0c72 0x23bc36088f70d8e) (w 0x3462269c8e50d96 0x23d42398d1318da 0x1b3c46d8b1311c6 0x1b0447b86c711e6)) (q (w 0x1bbe47286cb11de 0x1edc23c855b0b41 0x14443d28abb151a 0x1b3c60088da8f93) (w 0x1b0447b86c711e6 0x23c424e86cb11de 0x2c4c47288f50dde 0xfc4476487f91c6))) (q (q (w 0x23c424e87c910fe 0x23d426984d10dde 0x134e4728b1311c6 0x2d5433a8d331a31) (w 0x69c66646ef8c76 0x2cec3ca88810922 0xe7c47683ab11ba 0xe9c61085b70b76)) (q (w 0x228c46f88e90c76 0x19f23cac8e508e6 0x21fe2dd89e70dbe 0x23b42f8843d1931) (w 0x16843da8aeb10fe 0xf843ca88f1093a 0x237c47488eb0c72 0x2c4c47188f51146))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c47986cf11b6 0x1b2c47786c111ee 0x17c6269856911ca 0x16ec69e845f1841) (w 0x20543fc8d1a8f2b 0x127c5608a770cce 0xfc43e485110922 0x18ec1d3879511da)) (q (w 0x23cc36788db08e6 0x23bc36088f70d8e 0x355a43fc8e50d96 0xfc447687950c6e) (w 0x23c424e85a10f92 0x11cc2f884d110fe 0x23cc58988e311ea 0x239436588ef0d8e))) (q (q (w 0x149a269c4d30ad2 0x14922f8c3ef01ee 0xf84690487f881a 0x300669a852093cf) (w 0x1fd42e383dd1979 0x88417a86ff0fbe 0x196c51486ab04c6 0x1ee43db8b0f141e)) (q (w 0xbd62f785a118a6 0xbd23efca970305 0x10cc53b4c3d9886 0x18ec6008c6d885e) (w 0x236419d83149803 0x344e36f8662991b 0x1f943f98a0f1979 0x15b42b584590f02)))) (q (q (q (w 0x116662185ef05ea 0x300447688f1093a 0x23a431c8d51082a 0x23dc47288a311be) (w 0xbd268dc8f311de 0x1b1c45188e91a2e 0x23dc36788db0d96 0x23b4621849d0d82)) (q (w 0x1bbc4788cd70086 0x23bc47a84d31a36 0x23cc36088f70d96 0x239436788db0d8e) (w 0xb6c33f42f588e6 0x333c6abc6931a43 0x2874610860b0c86 0x35961f085bb0802))) (q (q (w 0x10546b2845911d9 0x1bbc478849d05ea 0x228c46f88e91a36 0x236c26988f508e6) (w 0x23dc36388f30d9e 0x239436588ef0d82 0x136c68a83ec85eb 0x18ec47586391a32)) (q (w 0x1bbe33a86e888b3 0x30042c98c21071a 0x18ec22c83e107c6 0x30f661e88ec88b3) (w 0x23d445188e919ae 0x23c42b488f311de 0x335c6b28c3c99af 0x15a447a88a311d2))))) (q (q (q (q (w 0x23dc477845911e2 0x23c424e859b11e6 0x236c2cd847308b2 0x23bc36088f70d9e) (w 0x239436388f30d96 0xefa17ac2f509a6 0x1bbc61044598eda 0x1bbe5de85b289a7)) (q (w 0x30f6226801109c5 0x32ce19d83451965 0x16c266bc39f11b9 0x338a68ac6ef0a82) (w 0x2a3a68cc5af0982 0x180c2df4d1b98da 0x18ec53b8c211acf 0x239468d88d49ad3))) (q (q (w 0xbd44738ce10fee 0x1ddc61d4d6b983e 0x27b44f281af0fda 0x2054476839f11ba) (w 0x10c42618427143a 0x2f142c588610922 0x80261dc8f10fee 0x1d0415881030202)) (q (w 0x1f1c1df85150bb6 0x7cc3bb8ac113e2 0x1aac62b88030ff2 0x23b42f781ab068a) (w 0xfc466b810191e2 0x238c41e8a1d11da 0x14a42a284290866 0x236c4778c3b0b6a)))) (q (q (q (w 0x19b447a86cf0d96 0x2f14472858b10c2 0xbd44738ce10fee 0x138a100cd6b183e) (w 0x1b7c33e867f05c6 0x4023a0c7950b76 0x218446e883d0a6a 0x30ee1c58cce8203)) (q (w 0x23325a9cb530775 0x1fdc60f8d1918da 0x315e17a88e719c2 0x4060de81c10201) (w 0x220403d8c3f13ed 0x287447683f10202 0x19b447a84730c36 0x124462b82010326))) (q (q (w 0x130c40a84270862 0xbd44738ce10fee 0x239436588ef0b5e 0x2d8a080c2f511ce) (w 0x2c3c4f68655070e 0x220403d81870e5a 0x287447685ef1882 0x205407b88ef11b6)) (q (w 0x109c2fc86cb0d9e 0x239424884310986 0x23d408088e30b5e 0x338417a88e70fee) (w 0x23c41008193183e 0x2d3c32c410198ae 0x1dcc5078b0f0d52 0x12841a283bf0ee2)))))) (q (q (q (q (q (w 0x70440a88dd13ca 0x31420e0c193037e 0x1fe440a86ab038e 0x312c57f8ac100f6) (w 0x3fc0c985ef07e2 0x23c429481c11102 0x23d460f820118ae 0x40441e854511c6)) (q (w 0xbd44738ce10fee 0x23b450e88cc8383 0x40421484330382 0xbd44738ce10fee) (w 0x70631d8ccc8203 0x23b24f6cc4111c9 0x2aec28a83f10e82 0x14d407f8beb0e56))) (q (q (w 0x23d4239850d107a 0x64c67087f707c6 0x236c36588ef0402 0x27b444081370d9e) (w 0x404472858b10c2 0x1d0660f82f511ce 0x184426983891875 0xf8431d8a771802)) (q (w 0x2bfe37f87f493ef 0xbb4278868904c2 0x1aac1dd83bf03f2 0x1db418b83150d4e) (w 0x1cac3938a93141e 0x2d3e1a280fd0306 0x3e407d80811655 0x61413083790562)))) (q (q (q (w 0x29141dd83bf0306 0x98c2e340fb8eee 0x1e0432d86550fba 0x159c623843d08ea) (w 0x1a0433f84d10b6e 0x1a9c355868509e2 0x1ebc3e887ed1006 0x2d3c46c82df01f6)) (q (w 0x228c46f88e9068a 0x64c20a866d0da6 0x218409b883d0ad2 0x17bc4f688810b16) (w 0x8042d589f711e2 0x1d044718d6511da 0x236c3fb86cb11de 0x239c08088e50d9e))) (q (q (w 0x11cc60f8ce105ea 0x1b3c46d8cd711ea 0x11ac67740fb91ca 0x21fa080c62d0c6a) (w 0xe410842018226 0x1d0632286e685eb 0xbd62f282f50bc5 0x179464586b90642)) (q (w 0x1f7631e862c8643 0x35824f6c60d07d9 0x150c1f649f78926 0x181c2f145438a92) (w 0x30fe3038d30969f 0x31062f184291941 0x27a6281846513d1 0x198a623cbab18c1))))) (q (q (q (q (w 0x8c46674c4b8c7a 0x315e1818cce98a3 0x33be3218b150dd9 0x1bb268cc64107d9) (w 0x1baa698c6430716 0x80a6b0c6990712 0x19544784d658e7e 0x1ada6b5c5ed0c1a)) (q (w 0xe5c3764d6d868e 0x1ae26b8c6431adf 0x18ec30786650462 0x31266728c489ae7) (w 0x338a672c269058d 0x40c46c4d7587c6 0x338c3098cce9aef 0x2ef453b4ce38c86))) (q (q (w 0x35ee2488ad89af3 0x35f61ca8397199d 0x1baa576caed1101 0x15a42b888611afa) (w 0x15c46b888609afb 0x29dc4784d718ad2 0x19a26bfc491093a 0x2ef46254d818922)) (q (w 0x310428c86389897 0x360e50e85bb0852 0xbd26b6c68f1ad9 0x16ec1904d859916) (w 0x10c3ca85008643 0x9d43754d878c0e 0x362e5e785a49b13 0x153a6c6c0fd0305)))) (q (q (q (w 0x5da6c7c3e107ce 0xb6c34040f381e6 0xe9c5e44d918d1e 0x236c1c388dd0776) (w 0x168c3df87770d9e 0x163c1b98861035a 0x140437488e50ad2 0x23ac2a18641107a)) (q (w 0x3ec345852911ce 0x175a5e4cce1183e 0x19fc3d285b7146e 0x138c1f880e30a22) (w 0x18e447684d109f6 0x11cc2f684331b0e 0x364e471868b0a52 0x1a0441e82df1aed))) (q (q (w 0x236c2ac8ad109a2 0xfc429486cf0f92 0x364c6c18d7f11da 0x3ec34588e708e6) (w 0x2f244718ce1183e 0x144a3e4c8d511ca 0x2aac560831519a2 0x2392568c3bb0eda)) (q (w 0x69c58c47c98f92 0x19a431f8c509633 0xe342c94bc98cc6 0x314634585010dd2) (w 0x190c32a8c491b15 0xf841f18c510c6e 0x23bc46d8d87176a 0x23ac47286cb0d9e))))))) (q (q (q (q (q (q (w 0x1acc2f686b711ce 0x11cc24e86510d16 0x307c67087c911ce 0x191c3744c4981f6) (w 0x30ee1818c3a99a3 0x23bc46d863b0dd2 0x8dc47286cb0d9e 0x33843e4868b0d6e)) (q (w 0x14026bbc0fb183e 0x23c26bfc3ed0c8a 0x315a624cc491aee 0x15a428086eb04ea) (w 0x1a2c11b86b71892 0x3ec67087c9183e 0x2eee5dd867c8f93 0x31261f885d70b6e))) (q (q (w 0x46262bc5bb187d 0x138c0aa85250016 0x189c1b883ab01c2 0x35b417e867f0d02) (w 0x236c61d86e919c6 0x8dc35b8d750d9e 0x16bc472858b0856 0x153434586b30862)) (q (w 0x1f2407d8ce10fee 0x3ee47288d5183e 0x31ca3e4c2330c29 0x94a671c4890852) (w 0x2db465a4d7786d2 0x11141f64cb580ee 0x361e13682529b07 0x28f62048a3d0a49)))) (q (q (q (w 0x362e1f186971769 0x1e626c9c4ff07d9 0x18b26cac093011e 0x14c46924d978902) (w 0x366632186e89a4b 0xfb267ac53119e9 0x61c4404d019a02 0x36765e786589b37)) (q (w 0x1dc07b81911b35 0xfb43208d069b37 0xf8c1fd8d2a9a0f 0x368602e848a9b3f) (w 0x1f726d1c44b0c6a 0x28f43cc47dd888a 0x31dc1084da59b46 0x12341178031148e))) (q (q (w 0x168a523c5eb0bc6 0xf8c2c94a219442 0xab415886fe98ef 0x36a608581869b4f) (w 0x18e258ccb1919ad 0x137c1f64cd787f6 0x102c1fe87990c72 0x111469e4dab91d6)) (q (w 0x315c69f804307da 0x1aca6d6c5bb11d6 0x18dc02185491ad6 0x11142708bd69ad7) (w 0xd9c3188ccf0d02 0x1ba45f183890716 0x12325ebc68b0a02 0xfec24885251b36))))) (q (q (q (q (w 0x2f5c0218d6b0a92 0xeac46e8881034e 0x239436788db073e 0x2f5e07d88e10d16) (w 0x220408581a71849 0xe9c1d588dd11b2 0x2f8e36788db073e 0x2f5c612c8e311ca)) (q (w 0x1ee45228ac1161e 0x2f5e6b187bf0f6a 0x23326b1cd9b1481 0x338447a8c1f17ae) (w 0x117c5c74bd791ce 0x10c42198da49ad7 0x354450e87e709c2 0x354620388eb0b76))) (q (q (w 0x33845eb86a3119a 0x2f8a6d2c0fb11c2 0x1efc3da8a451582 0x11143164be391c6) (w 0x291c1fe8dab0086 0x168c2d084911b46 0x3ec47085bb17c6 0x239c6d288e511aa)) (q (w 0x336c3554a4799c2 0x2f8e3db8a0f0d9e 0x2f8c2d18b191871 0x239447888ed0bde) (w 0x291e4738bd7148e 0x122258cc0770915 0x112c2454bd78856 0x30e66ca879917c7)))) (q (q (q (w 0x148266dc68d0cf9 0xffc61c4cd799ae 0x36966ca84b3091a 0x10c5dd84fd0a01) (w 0x181c2dd8dad17e6 0x34846674dab8d16 0x236c62886430c4a 0x10c424488e50d9e)) (q (w 0x362c5da83e10856 0x3ec47088eb1b56 0x307c34586b3046e 0x23d4523852919c2) (w 0x11145044d21919a 0x36946ca83ed1413 0x941fa4da591d6 0x310c69040258bb2))) (q (q (w 0x198a1fac8e7148e 0x11142444a4788c2 0x2cf62558b3c9a43 0x18c42558a3d1011) (w 0x136c475804307da 0x2e4a404ccd709c2 0x13842914b938962 0xc8630083209b57)) (q (w 0x2f225fbc3e117ed 0x2f2635986b90d1e 0x1e64306844b1011 0x335c2708a3d1792) (w 0x23ac66b84db167a 0xf0c5e688dc8f33 0x199c374829d06e6 0x20f425586450f96)))))) (q (q (q (q (q (w 0x202629488eb0a86 0x34445fb85bd1775 0x2f1c1f64bc987ce 0x1efa688c63b18da) (w 0x349446e8a0b9416 0x20f419683c70f96 0x183458686b5053a 0x1f2e1188668878f)) (q (w 0x16f466786010d6a 0x1a0433e864705fe 0x140c27d8bc70dd6 0x23ac5e48d1107da) (w 0x349634588090a52 0x1ad419683c11a39 0x30d432e83730eee 0x205428086eb0f7e))) (q (q (w 0x124425c89e90b42 0x202447183c71a4a 0x238434588eb0a52 0x1e6446643c181f6) (w 0x1e6607d88e1078f 0x20265aa84fd0c71 0x31cc1f68ce7089e 0x233634588eb1792)) (q (w 0x140440485bd17a1 0x23ac2558c5f07da 0x1a2c359860d0246 0x48c3cc88cc9013) (w 0x202434586b30c1a 0x1e6607d88e10782 0xf043cc83c718c5 0x338447388f5183e)))) (q (q (q (w 0xf0607d88e107ea 0x101c5508cb70919 0xfb426d8638878f 0xfec65c479991d6) (w 0x185e23086169013 0x1932466c2ff05c9 0x185c5cc4a47948e 0x2f2634286808c2f)) (q (w 0x2a0c6378a59030d 0x52c08587a094b3 0x1dc0c2818711ca 0x191457647a1891a) (w 0xfb44728b6d196a 0x366c29384db09c2 0x310c2d187bf148a 0x3ec47088eb091a))) (q (q (w 0x16f469f83ec9507 0x101c5cc80430c8a 0x3ec47088eb1506 0x323441e40438d46) (w 0xb3c02280f7064a 0x34fc3b386810b7a 0x1e643df869109b6 0x124425585a507da)) (q (w 0x3ec47088eb0086 0x1efc5228c248087 0x2c4c2d187b51582 0x10e3dd86a30086) (w 0x366c2928d111971 0x310c2d187bf148a 0xf8447583fb091a 0x3ec47080430962))))) (q (q (q (q (w 0x7043d08c228f33 0x70646e80fb11c2 0x32e23d0c3a71951 0x2b0452c83e10382) (w 0x168c3df8a450f6a 0x1a8c58980430962 0x3ec470879911c6 0xefc3d08b3a8383)) (q (w 0x29dc58288ef053a 0x7041fe842b07fe 0x29145608a5911ba 0x168c3df87b50eee) (w 0x23ac3cc88e31626 0x10c25883e30d46 0x307c3dd80fb11c2 0x338447383f50782))) (q (q (w 0x70622f8baa8087 0x169a1e0c7810fe5 0x1e6632a83f5979e 0x23da3d0c3ef164d) (w 0x23be473804318fa 0x23de107840b0bd1 0x327252cc4fb09c9 0x2a0e203852501ba)) (q (w 0x2c7a576c2290bd1 0x94a589cc391b2a 0x345c316862f0896 0x1f9a58fc63b1ae2) (w 0x169a593c5e30866 0xff45a7477b8ef6 0x2d3e23383ec9677 0x2f925b6cdad1aa1)))) (q (q (q (w 0xeac46c88810216 0x157c36788db074e 0x2db44718c238ab2 0x3ec47085bb163e) (w 0x338447388e50086 0x358c5ca4b6d91de 0x18e466b83e307f6 0x19d45aa463991d6)) (q (w 0x205425388f1163e 0x15a431c84e11626 0x31544018a450922 0x18ec47a88f11452) (w 0x345c342868b0c6e 0x308c46d88e317b6 0x239c07d88e10d9e 0x23b44778ce10086))) (q (q (w 0x239446a88e516da 0x1a2c11b8d7c8c73 0x9601285d6902b 0x338447788151a5d) (w 0x14a4473804311ca 0x2f3c32d40438c72 0x20561ff848c8c73 0x10e47387bb0085)) (q (w 0x1eee1fd84e10a41 0x2c441fd8a3d15e9 0x341a473c3fb0f76 0x10a465c48ef9546) (w 0x10a46368cb89623 0x32cc47a4b1f87c2 0x2db63fb883d0a9a 0x40c28985631a15)))))))) (q (q (q (q (q (q (q (w 0x1b3c46d83a711b2 0x200c3fc8a451582 0x23b42f78b6d0d56 0x123465c8077143a) (w 0x3ec4708d7502b2 0x23c41f088e511d6 0x23d421484330a52 0x20f42a6854511c6)) (q (w 0x20f60218ce10fee 0x239e3dd8b1311cd 0x30ec24486250dd1 0x1acc11b8bbb0856) (w 0x23b6473868b0d6e 0x1bdc062875705ad 0x279415883791b4a 0xc541df83bb04c2))) (q (q (w 0x1cac3938a930eda 0x23744408cab0216 0x228c474839f0756 0x23d461388db1aea) (w 0x236c1d388d911da 0x239447388e30d9e 0x23c467087f70cda 0x162c43085b50326)) (q (w 0x35d40ac883d0b5e 0x10c07d88e111d6 0x20f647288d5183e 0x21861f08d111621) (w 0x18bc0aa867706e1 0x9a400688db0dd2 0xb1c57a86cf04de 0x2dc22583c9031e)))) (q (q (q (w 0x10ac3338bb7091a 0x23946bc863b0c22 0x21842d7858b0b6a 0x56467087f7107a) (w 0x3ec47088eb1aea 0x2eea451cc1f0086 0xff469a85bd0dbe 0x16bc4518cb907f6)) (q (w 0x1fdc1f0883d10c2 0x23846ba815919c2 0x10c60f88eb01f6 0x3ee34c86b68087) (w 0x2a8a41ec5050d69 0x21862da85b30a9a 0x2fd2451c6af0dcd 0x1a4c37448d581fa))) (q (q (w 0xfb4235866291b7 0x1914451866291bb 0x129c6ce85969147 0x239e2db85d88b2f) (w 0x1a9a3f3c5bb0fcd 0x3740ea48e995ae 0x102429248eb806a 0x23d6360890291db)) (q (w 0x2c4e37b87430485 0x306a5b6c6cb1219 0x14d441f4bdb8afe 0xd144894c1b9226) (w 0x308e2dd8634983f 0x1494612c4fb1481 0x23e2613cba10812 0xd146a64c358d86))))) (q (q (q (q (w 0x1d2c1414c398a7e 0x50c0a386fc9877 0xa7c15186f69887 0x5140a486fa98ab) (w 0x16242c283ec98c7 0x22a2639c5af18df 0x31f648480150026 0x31f2646c5830dd9)) (q (w 0x13ec33e4c7d801e 0x3fc41f4ca98a0a 0x32d62dd8ca89967 0x138a04dc09b091d) (w 0xbfc3754cb789f6 0x220c1d288fa99af 0x339e1ca86ea99c3 0x179257dc0ff15f5))) (q (q (w 0x18f43334d07840a 0x330e27d8cc29a17 0x154a57fcaff0d11 0xf8c2aa4d178a0a) (w 0xf0465e45518aa2 0x15564848c7c8783 0x31f615485ef1995 0x28ce3558a330bb5)) (q (w 0x30c11c8437004d 0x9bc13986ec804f 0x85e1178216997b 0x332e69e85bb19e1) (w 0x19fa678c43307d9 0x199a68ec2db0d1e 0x4408e4d2584de 0x353609b81849a5f)))) (q (q (q (w 0x1fcc16b86c30d11 0x19523adc2f10eb6 0x1e6c24a847908a6 0x114e4f887e30f9e) (w 0x354620480930919 0x12226b1cb890bb1 0xc041734d718962 0x148447585249aeb)) (q (w 0x17b40fa8b3691d7 0x2c226bec5e30bd6 0xa126cac1e7056e 0x117426547538ea6) (w 0x2ace55983be8997 0x230252cca590a49 0x36c0ec4d9b8226 0x369618082e49b3b))) (q (q (w 0x12326d6c6830cfa 0x283c3534a7b94f6 0x36c612e8b2a9b5f 0x22f2559c3351565) (w 0x8426d9c113021e 0x36d62f185eb045e 0x24126dbc1b91095 0x6ac4264b5796ae)) (q (w 0x2e8427d85249b73 0x27458d4dbb8812 0x36fe2008db49b7b 0x361e31a8d870c59) (w 0x20ea6e0c4330bd1 0x17aa6e1c849021e 0xcd441d4dc5880e 0x37261f785dc9b8f)))))) (q (q (q (q (q (w 0x36d26e5c40107d9 0x11ac2c94dcd880e 0x20626e7c6eb0dd2 0x2c2c4df4dd18556) (w 0x37563a186f69ba7 0x32926ebc2a91565 0x29ec0224ca58552 0x290253dc4071716)) (q (w 0xa026ecc4fb0a32 0x170c595474b8e96 0x10ac29245c387b2 0x2aac1894ddb8866) (w 0x1f41424ddd8eda 0xc0c1e683509bbf 0x2e021e6c6b7046e 0x2e0629385230066))) (q (q (w 0x378601880330bd5 0x20226f1c4010a49 0x34ba6f2c3e10bf2 0x7f44d04d2f8016) (w 0x2d861ff8b609bcf 0x12c4326842b0919 0x3614115883c8c9b 0x37026f4c5e505ea)) (q (w 0xff45514dc187fa 0x104e21484129bd7 0x3a609d80e902c5 0x234209dc60d0cc5) (w 0x17341b7862f0c86 0x8dc3598a7305fa 0x150c5dd4ded8d6e 0x19fc1b7862f0b9e)))) (q (q (q (w 0x33c435a4def8d16 0x33c61728a7303e2 0x19f40718ded1bde 0xb926f6c68b0cfe) (w 0x117c17f863306d6 0x37be32086e70dd2 0x2344321838b0dd1 0x1acc53982fd0b9a)) (q (w 0x37b26f8c6b7046e 0x38c6f78df11952 0x37b6345867f0cfa 0x79c11886690c9d) (w 0x28fc21986b506a2 0x18bc31a85cf07da 0x33c41b78d1d073e 0x19fc33e80e31bda))) (q (q (w 0x118431a4cf19952 0x23242f54def8c5e 0x7b40eb8253041a 0x2326071836f05ca) (w 0x368c6da8519081d 0x1854464800b049e 0x7a41f084670c7a 0x38c6f7836f05ca)) (q (w 0x199c2f586149193 0x94c28c828b0526 0x18b4224845d1776 0x7a40f686b51192) (w 0x37bc1b782e514e6 0x19f40718cf107c2 0x2c72464cca90cfe 0x22c4094b1d8552))))) (q (q (q (q (w 0x1e440f4cf180fa 0x196a6f8ccf11116 0x12743cc4df38942 0x379e6f389048f33) (w 0x144a6fac2a91605 0x69440d4df78216 0x168a6fcc93b110e 0x3f45814dfb8afe)) (q (w 0x37fe31f862e9bfb 0xbf4539839f06a1 0x38c46482370d6e 0x2fd2464c67f0cfa) (w 0x127423d4e018216 0x127415489349c07 0x1e5a702c6550cae 0xfc464c8aef95de))) (q (q (w 0x24d404588869933 0x4c00787929c0f 0x3c4564e099376 0x382e00a89250026) (w 0x225400780130ed5 0x1a7a706c895002a 0x22c2707c6e90a12 0x24fc0078013002a)) (q (w 0x19fc6568a689c23 0x384e51086a894d3 0x17aa70acd59081d 0xfc449b4e178b76) (w 0x16ec2f24e199282 0x190c7078d309c37 0x27c42ec4e0f8716 0x387e27e84e29c3b)))) (q (q (q (w 0x1b9a34fcb670d3d 0x191c6ca4b679b12 0x3656321862e9b13 0x1a7c34e4245848a) (w 0x127c25389708d3b 0x15bc2b8887a8d3f 0x7bc31f8b089c43 0x266429f884a9c47)) (q (w 0x389e5de86689c4b 0x38a60db84a71445 0x1992715caeb08f5 0x13845c14e2d8c76) (w 0xd341a7800e9707 0x137626e83ec9c5f 0x3884435857f1335 0x16c45e085988aff))) (q (q (w 0x388634586e89783 0x2e4060846900e9 0x110421e8c088173 0x3026235864a88d3) (w 0x38c61f083e30b31 0x1baa2bac57f0ae9 0x165a2bfc6e91812 0x462604c53f036e)) (q (w 0xfb2719c52318ce 0x132271ac4bd0986 0x38de23384310cba 0x347c2328aa30b25) (w 0x10cc61b4e398a12 0x199261bc6b50d6e 0x12742d24e3b8462 0x2284360888e9c7b))))))) (q (q (q (q (q (q (w 0x390644a8aa31c7f 0x390e6548bd10b5d 0xaa4722c5ef0cad 0x178c2138b069c8f) (w 0x223a724c6110bca 0xfb2725c89d0d8e 0x34145aa4e4d995a 0x38e43764d058c76)) (q (w 0x18043324e398dd2 0x34963238d249c9f 0x220c728c335106d 0x2214367888e9ca7) (w 0x1a641c486e89cab 0x396636588989caf 0x395c31d8e5b911e 0x19ae118866a9cbb))) (q (q (w 0x8dc35c86df1c75 0x183c3e54e5f8c1e 0x398644a89e90f97 0x27a47308d130d69) (w 0x344e30788951cbe 0x16ba72fc1b9106d 0x36042d34e61977a 0x6e41dd8775150a)) (q (w 0x8c41b98887106e 0x1ad4375832d069e 0x22626c0c5290c1e 0x398e44e863b0d8a) (w 0x1dd45428d0f0b4d 0x343c72883ba9a1f 0xdcc1c6885f0366 0x14a44418e630dda)))) (q (q (q (w 0x3604345860f074e 0xe7c4434d0f9a26 0x12ec4514d0f9a1e 0x225468788911746) (w 0x1b1444e4d0f9a26 0x35cc11b88990d16 0x343e72e8e0d1a1e 0x1ba2689c697046d)) (q (w 0x343c72a4d818c76 0x39461a786b49a1f 0x104272ec4c507d9 0x13962728d2b001a) (w 0x2322731c543196d 0x2282648c5bb1922 0x1b0c4424e658d86 0x39a62b7888e9ccf))) (q (q (w 0x39ae42f81ad106d 0x39b621984291439 0x81417280111b0d 0x190471f4e6f840e) (w 0x2212738c4451a7a 0x112c31a8c650d9e 0x32b426f888f0ed6 0x39bc2f24e738b76)) (q (w 0x9b46328e0d0c0a 0x16ec69e86351996 0x39be36088a098cb 0x39cc33e86911c7d) (w 0x102c1fe8e7107da 0x3952738c5bb112a 0x342714e7386de 0x13843b54e75881e))))) (q (q (q (q (w 0x34cc73a4e77881a 0x39cc3418cad1cee 0x39c42dd862900ca 0x11fc54882849a67) (w 0x2f41cf8cf113ca 0x445a2805905ca 0x814440844d0876 0x226c7068229040e)) (q (w 0x3204180863b0c86 0x7d461e867d0d06 0x109c200842d1ab2 0x222c1f7889507c6) (w 0x34cc6f7862f1ce2 0x34fc7374c3d8b76 0x223c226800b081e 0x34cc6f78c3d07da))) (q (q (w 0x30f673885bb112a 0x34fc33e869518c9 0x16ec1f38cad09b6 0xaa40d98ad498cb) (w 0x15d44438377093a 0x31641d0885f1122 0x19fc184830b02ee 0x7a430c82f505b2)) (q (w 0x226c450846b1102 0x33c458e888686ef 0x8cc11c80bd0742 0xb9410385e50bda) (w 0xddc3508e0d0cfe 0x190444d8c810a32 0x31941f6863d08ce 0x15c2078881110a)))) (q (q (q (w 0x2d14127806104a2 0x222c44a800b0022 0x34f413686371ce2 0x16ec61e8635047a) (w 0x319468c8c8086ef 0x16ec44a840d1cee 0x32022bacc3d1a7a 0x16ec1f68e750c82)) (q (w 0x1fa416d8e6695ab 0x18d469e826d1142 0x2c762dd8cad07ce 0x195424c84950781) (w 0x1e945608b0f0ff2 0x134441b85350a22 0x18ec348889b0cfa 0x2b542738b1d0da6))) (q (q (w 0x2234650840f0bda 0x222444a83770aea 0xfbc2dd866d1126 0x18dc44f8e711116) (w 0x2f21bbcc3d1a7a 0xa1c1408df1053a 0x1284334889a8783 0x2f44098cf108fa)) (q (w 0x19fc3498e648933 0x8a470682f505b2 0xf043a8879b0932 0x94402b8881110a) (w 0x222c1f78b45049e 0x18d411e8d3d04da 0x10b42158427187a 0xddc6ac81f51ce2)))))) (q (q (q (q (q (w 0x14d462243c18b76 0x134424cc837085b 0x220c6c382e30d06 0x1a4c7068207040a) (w 0x16ec31a8d3d04da 0xe9c6c342058d0a 0x14d462288830416 0x81464084d1106e)) (q (w 0xf043b58bbb0d0a 0x10042028d59111a 0x227c61e837707c6 0x2322102c5bb112a) (w 0x2b9a1bbc67f05b2 0x324c706864314ea 0x1a2c6f6867f05b2 0x8161028e3f0b76))) (q (q (w 0xfb21e0c3a91b09 0x332a202c63d0c06 0x1a4c202861907c2 0xb6433f8cad0d1e) (w 0x92c69e8db51c1a 0x22540058065049e 0x28742dd85eb045e 0x8343b54575840a)) (q (w 0x19f433f825301c6 0x94a56ac68f1a3a 0x38c16d876b041a 0x94a58ec67d0cfe) (w 0xa0261ec20b074e 0x33c16b875718aa 0x1c1c3b383170626 0x221c19b86a71006)))) (q (q (q (w 0xd64449887d073e 0x17b4336888104a6 0xba411e81f5143a 0x30f4441889f0d0a) (w 0x15d40f68ad5163a 0x22062dd82050bd6 0x1dac27084991119 0x30f44418881041a)) (q (w 0x1a543498c8109a2 0x2b5458e889f0d0a 0x16ec2f5889503da 0x1bb224cc575040a) (w 0x92472a45758ad2 0x17ac11784991c1a 0x12661028a1d0b76 0x1a4c33f82db1ca9))) (q (q (w 0x17ac11786431c1a 0x12643178205143a 0xfb2102ce3f0b76 0xca429244998c0e) (w 0x347c1cb86f08ed7 0x24bc29a88409103 0x2b562188618912b 0x26a2528c52f14a1)) (q (w 0x2946528885b0a62 0x29444c38a3912f5 0x211c29889629473 0x14842158c60963b) (w 0x315651b85d8988b 0x319642c8531134d 0x328625a84c71be1 0x19f406d83251b49))))) (q (w 0x32b465484db0a46 0x816102889c99e3 0x193268cc103106d 0x113c4f5464d87c2) (w 0x6546c64d3387c2 0x4c00a80169b1b 0xd3c1a689b31c5e 0x1b4b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(18,886463599420017561080559157320),(19,8597119583838905966732),(32,954875282531164297),(33,1425454),(34,1040449725517127830),(77,932356186829086859),(80,936862535503962271),(92,435806883542358030672054009992),(95,62871780463815627778539664),(104,3813882065134267505692918882532686877061300258),(116,703177750965524787600633831443),(121,544757697290793402271590924428),(125,1139547609419415733),(128,9298240006267967611082),(145,1121530463808970968),(157,1121528814205796553),(171,102265185861787),(172,1026944424327389391),(192,240188175866838093827227697166),(224,1026942225236975816),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209395299),(256,1040450275608092807),(257,10847144907794660253702),(258,1058472916629209118),(264,819750800968704134),(265,1035929631336022183),(266,1035923583082487942),(267,1049465169229701254),(268,1035927981531652230),(283,136905573990569),(289,10994736881380184383498),(290,1139539913509036205),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(338,13577348635934796931113),(357,1080969475564880016),(358,1013428677374107799),(363,11289920815357093109778),(370,837769598330101906),(371,1089971177462849682),(378,8560329705972183711912),(400,75264598474127207284015278),(425,136352328261814),(426,11806208971939372072977),(427,1116998273120764077),(443,9187577560622870315189),(447,1012672734756945604285477224482),(450,851266649557827642),(462,9039899997201130422428),(480,75264192600716640590979254),(483,8634116676221453066444),(486,9187577545776375972001),(495,14794739153262386675778),(506,1661881594719895584),(507,12027736546106405347334),(508,12027736550504451858438),(514,72846525446946367144231124),(521,1035947225669755014),(534,4464634531228745654297),(545,12175328519691929477130),(553,13245271208861257801798),(556,1855518784363036704),(557,124523344331401877609070604),(564,2028466291749516073564784185065478),(588,9187528014429429596364),(598,1026937277300465809),(613,8265082710607321956496),(617,626471110829865672536963514556),(620,12470512453668838203410),(622,8412683687543608770707),(626,599232500218713724553526886600),(640,1139547611231781084),(654,10551929453568162258970),(673,1121521666105204940),(680,136354476007638),(682,819754099772031030),(698,139104060145757),(703,9335151511563211866284),(704,2515266406971510306941989988876316),(714,138553499295900),(715,34156139337730741036646417),(732,16242262243),(734,15705358563),(735,16242229475),(736,136355885244595),(737,245127845437653925773738852358),(739,13429788191944845393964),(760,118211593429015),(764,118211527385238),(765,13282160193960348811304),(766,13282196222757367775272),(767,13282196226605859799080),(778,1080992019110232232),(779,5111781311226121239412233716981960),(780,1117024664621220008),(796,1589832797848731696),(805,1080994218401956012),(806,9298244509316563935374),(807,1135039063399170220),(816,13318999609771288756258),(821,8892393620597372297385),(835,13872496542212319518776),(836,13724936101522781667380),(846,9150688575525389566132),(847,1080977166776803345),(848,1135043461982617780),(872,15053101673180065120314),(887,8892357587952868163744),(889,14351864145614343323654),(890,8486466158039661658246),(891,14315123789751604543522),(892,2312442300355490579888528234397714),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,4340945734233459909459250740641806),(897,3023169),(898,1292559484488826894),(899,3547439),(902,3318029),(903,3481873),(904,3514641),(905,3547409),(907,3318037),(909,3449113),(910,3514649),(911,3547417),(913,3416349),(914,3547421),(915,3383583),(919,963869287847886934),(920,106691061284777037918363670),(921,14499591230488700059682),(922,14647165183078376472610),(923,14794739135668052885538),(924,3187043),(925,3187015),(926,1139547611231617208),(928,1139544862318362829),(929,3186987),(930,3219755),(933,1445681871819456550),(935,3481903),(937,34155991687194967395319822),(939,3186995),(941,14905496195391520399378),(942,3350835),(943,2892087),(944,1400645325454360590),(947,3547447),(949,972895730301067431),(955,3547457),(956,3252579),(957,36574286156395326617550880),(958,827043686533867342118183862342),(959,3252585),(960,14942313105852063088706),(961,15052993570294320398402),(962,3318087),(964,1035908187906162790),(966,3187019),(969,1089951383434608754),(970,8966180598543021744334),(972,34156139369260888915304480),(973,3514703),(976,113808983597127),(977,927821796849270862),(979,3514711),(981,3383643),(982,3416411),(984,1117015867454554311),(985,1080944184179867760),(989,8966090515553747280019),(990,1116972981198831736),(992,136355885326525),(993,4316799350066922192914),(996,1080992019110232241),(997,1121528812326559913),(998,31435871654542306642804758),(1001,2271889873848535090615370251567138),(1002,8929287106547042967691),(1006,1085496717980852429),(1007,29319845686869884500394006),(1008,3579064710499651502097),(1011,614091710584585833374241325254),(1012,623993417178057513059625566343),(1019,1094498417932353582),(1021,240188175867049786649616834577),(1022,1139540462862295211),(1026,122408203798455938494070850),(1027,1013428677374484683),(1028,8634044614779057307849),(1029,7464483870335431241857682461565031),(1030,1612416766616289350),(1034,936862535436583047),(1053,80273610948632),(1054,1121523865128444088),(1072,9335174022963675136160),(1087,1040450275608019079),(1088,76473561164708135369547933),(1098,1116994968142667834),(1105,76473745654662473696542925),(1106,1121528814205984976),(1108,819735405792378934),(1110,837749804301860922),(1112,864771402066083904),(1115,16309330130),(1116,14315123807345938333762),(1118,80273610948698),(1120,1008886590141939808),(1121,7822338331537795268742),(1122,571996610281023758743960379530),(1124,9187577560622870315190),(1126,851282596369686674),(1128,8412526043962317013138),(1130,16926990841650492131713038),(1131,1134987379708313724),(1133,1139544312226742453),(1134,72846340947973834312122568),(1139,1612413468148555814),(1140,7626800096939443895885715120914528),(1141,972895730300936330),(1142,972895730904776839),(1143,626472622208501129055070486728),(1146,12214837302),(1147,1044962121035997319),(1264,8264925050529462878257),(1265,864786793550454801),(1266,864786795631353905),(1267,136354476007629),(1268,125359158403281),(1269,113813011112078),(1270,9187564044325960188108),(1271,11142049619144025038865),(1272,3383655),(1273,2629919),(1274,1445673074652561430),(1275,1115169303443433507736411460740919381498912774),(1276,2941231),(1277,9150621011627119288416),(1278,1117019166458298457),(1279,8486047271590759768153),(1280,2810177),(1281,1117024664016519257),(1282,10551947470165694996502),(1283,6420237140058287759494),(1284,1058459725644046478),(1285,1589806406348177440),(1286,1292568830941724704),(1287,3449209),(1288,3088705),(1289,1445722008624889912),(1290,36574286156377732283760672),(1291,3088753),(1292,8264979067335235330075),(1293,1117015867454554321),(1294,1094503917638443206),(1295,3383599),(1296,1697910392007360544),(1297,299615645461932312132019552281),(1298,36574286124865180886564896),(1299,12986944725439260139551),(1300,13872496542763753201752),(1301,2892063),(1302,1589788262728384526),(1303,3088695),(1304,75264118786712700272099528),(1305,36573843430029008950460454),(1306,36574286196931022469922886),(1307,3481959),(1308,136354475982937),(1309,10588867998056041406493),(1310,972895730972352647),(1311,1026940026280878283),(1312,8412692695292820635790),(1313,3023207),(1314,3547423),(1315,9298244509318241714379),(1316,2515288693821595256373964144181282),(1317,11142297321521979711530),(1318,9039999100585275711690),(1319,34156139261147557071765518),(1320,136354474958935),(1321,11806425149669892284448),(1322,1080949679992873053),(1323,2482463),(1324,8929192521607073153170),(1325,1523819),(1326,10551947470165694996494),(1327,1008885485730537503),(1328,1094477525801844870),(1329,932354531118497878),(1330,1013423728900579470),(1331,11437526296992653131814),(1332,9298276039463032791218),(1333,34156139369264188121284678),(1334,72846267160992591470190726),(1335,1364608281359892494),(1336,10551974489564368805902),(1337,837771247731761298),(1338,139104596893867),(1339,1139543212648366288),(1340,1139543212648120490),(1341,8523422700980246069390),(1342,1139547611231568050),(1343,19647258394216945615552526),(1344,1085491219751624864),(1345,1040450275608486035),(1346,3514721),(1347,2892097),(1348,1445708812874547232),(1349,29319845686888028388589600),(1350,3481935),(1351,1085491219751575712),(1352,2744623),(1353,3449143),(1354,15532703475857474396182),(1355,1292586425543950368),(1356,16912957498),(1357,707150362641645626),(1358,2028448957264014187371642338213922),(1359,9335079445721628926112),(1360,1040449725382910154),(1361,1139536065151606984),(1362,1589806406616612896),(1363,1445681871819423758),(1364,1139536612692541596),(1365,3383607),(1366,36574286156372784414244886),(1367,1445722008624758840),(1368,2629943),(1369,19647073926779507122053142),(1370,2810167),(1371,1292563883072208918),(1372,16980418780),(1373,3449175),(1374,2810143),(1375,26599578080260235488083990),(1376,3383639),(1377,3088727),(1378,1292563883072307222),(1379,1896046233139953686),(1380,1292563332980850710),(1381,1891538234929102862),(1382,14508844000472858901004302),(1383,9150548936445525671993),(1384,40546382714877364928629657437309501462),(1385,3514655),(1386,1117024664621293736),(1387,9150593972441799458873),(1388,1932097572630560800),(1389,16980418748),(1390,16309330098),(1391,1589797059895279630),(1392,7084265876919165763648),(1393,1062978718233223343),(1394,1139547611231699122),(1395,1094504467595583658),(1396,19647258394225192422604814),(1397,3383631),(1398,1044962120431968425),(1399,1508763056686546982),(1400,1139547611231748312),(1401,2744607),(1402,62871780463815627174445190),(1403,1085494517078286505),(1404,2941271),(1405,26599578080260235488075790),(1406,1917114),(1407,2515308503280075497716417898545186),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1410,596757225119620152176533700742),(1411,132505111175335),(1412,74962293209726508034556072),(1413,16711983288),(1414,132505715417264),(1415,3481969),(1416,8634053621978312048841),(1417,2150183023526277184971203076702218),(1418,129206173802669),(1419,1135039063399211180),(1420,114363102478351),(1421,1040445877024571527),(1422,963883576465236046),(1423,9335137988118201360585),(1424,7084382987553988771984),(1425,1035877396009836583),(1426,1035927975893524519),(1427,74962256293719262833090758),(1428,2028448957264014187361744988487686),(1429,2028404384168011861222355525255174),(1430,1693481561117065272),(1431,6862832853051513225232),(1432,13872496542762679066649),(1433,19647258394225192691040270),(1434,936862532081139847),(1435,36573843362457421347078166),(1436,136343804387383),(1437,1121523315976560841),(1438,1085492868750647503),(1439,13872496542762075086873),(1440,13208332681418425950255),(1441,139104060145781),(1442,129207784038539),(1443,1661854653933207566),(1444,11806461178466844147744),(1445,13872496541113814548536),(1446,1139543212648317098),(1447,1067478470241165512),(1448,1661864000386105376),(1449,96723400612527874823880736),(1450,1139544862318485724),(1451,1008906378532102201),(1452,1445686270402904086),(1453,19647258430258388293386262),(1454,139104060407989),(1455,139100838338669),(1456,1085481323139809415),(1457,139102986403949),(1458,1085497268072218825),(1459,139104597278893),(1460,1693488158186602552),(1461,1085491220020134095),(1462,128655075008566),(1463,1139544860908855483),(1464,1139547609688088764),(1465,1080959577744744497),(1466,1080943079768596527),(1467,136905573990505),(1468,3023191),(1469,9150449786876590481433),(1470,1040445877025054862),(1471,68917073721256414755258518),(1472,8486470663288824971407),(1473,73450730012249808406995078),(1474,1013428127551529110),(1475,68917073721254765286482070),(1476,3449191),(1477,1040449725315760270),(1478,118211594215559),(1479,1026942225639637192),(1480,8412710711340798976150),(1481,1085485721589465289),(1482,118211594494102),(1483,1049462423001170121),(1484,74962293209726508034818248),(1485,1103507267595632840),(1486,1026944424662982860),(1487,7084401006900703273116),(1488,968389382498336903),(1489,1121521666642092236),(1490,1026940026280837319),(1491,8707773035480162844736),(1492,1697914241036337190),(1493,1026942225236984008),(1494,13872496542762007986201),(1495,8302025742199469367447),(1496,136903694032953),(1497,864792845495984296),(1498,75264635363109006095352008),(1499,1085491219147604166),(1500,11437373169657520209951),(1501,1099011914909532372),(1502,1085492869623087313),(1503,134156726853683),(1504,9298172441827256565916),(1505,1117016417008984224),(1506,123709823721632),(1507,139104060383445),(1508,133604757094517),(1509,963886330949066886),(1510,29319845722916825407553568),(1511,3023201),(1512,133605831188693),(1513,12986944727638752886809),(1514,1121530462063894697),(1515,1049453076279804105),(1516,1400655221998616608),(1517,37782510927659966457446429),(1518,1085489020191482032),(1519,16107044923),(1520,8154384215269987958920),(1521,1058460275534053515),(1522,26599578134303431016529942),(1523,1292586425544015904),(1524,29319845722898681519357974),(1525,10551929440923711389721),(1526,1013430876196315281),(1527,69521536631065378811396296),(1528,127007620407462),(1529,1099011915513651410),(1530,16926990841650492131688462),(1531,8671005660219488985293),(1532,11806479192865420607517),(1533,626472622171585122908373622984),(1534,36574286084320138514333728),(1535,8855450584058294812829),(1536,9335137998014275797193),(1537,1121528813870252208),(1538,1544788004408262688),(1539,29319698144468883111936022),(1540,36574175493945280184918033),(1541,7626978365443625745080110658355225),(1542,1292586425275514912),(1543,29319698112917294823981070),(1544,34156139261156903793066016),(1545,10551803340134145040406),(1546,702640708921843736),(1547,1139539913509298381),(1548,1099011914909311159),(1549,1116992769119412278),(1550,16926990841650492131721238),(1551,9150404751430072582169),(1552,1062978719843991756),(1553,1094503917571096746),(1554,8412692694743064821902),(1555,8412683685340961161351),(1556,26599578134303431016497166),(1557,29319698112917294823981078),(1558,13577312604388730871887),(1559,11326598117525976858630),(1560,1085494518957400233),(1561,12986944725439193096224),(1562,102266796220470),(1563,75264635363109006095089831),(1564,36573585126059736060657689),(1565,1445681871819456526),(1566,8523220015355098620042),(1567,1121523315976626377),(1568,8560329705974532849870),(1569,123615100291544634567647238),(1570,8597218685024632193230),(1571,569521334997426736627015319752),(1572,7261706826296608980219839304622159),(1573,72846451646456524242059469),(1574,2515308503280075497729613917339700),(1575,626471413208890032881827225804),(1576,626472924476854022259514900667),(1577,34156139369260889183813712),(1578,1914087023150120998),(1579,9187573052624927908041),(1580,130307229155533),(1581,1139544312227045589),(1582,1950088878576943126),(1583,9187577559523492823249),(1584,8486475169637500305608),(1585,122407096840658888262115334),(1586,1089994262777110615),(1587,118761685926023),(1588,113813010128967),(1589,114363102478471),(1590,1139543212648243401),(1591,1026944424931295389),(1592,118211593576519),(1593,8412728726288929980573),(1594,74961665925842512922607814),(1595,1008927826257715356),(1596,1121523865061089449),(1597,123709354016928),(1598,299615645461891771489036132384),(1599,13577312604388260962352),(1600,76171477315282266889027794),(1601,616567892894588977933727752392),(1602,1121520017039089872),(1603,132506990280809),(1604,13208413754460270772294),(1605,1121523315976634537),(1606,1139540463198052540),(1607,9335151509363786260680),(1608,9187577560622870356153),(1609,1121523315976364201),(1610,1121529913046130869),(1611,7896134317234737184967),(1612,279805884750272098667825020966),(1613,851278747542053002),(1614,1040450275608510671),(1615,70126220951341723301773511),(1616,8892344068353730928655),(1617,10551893412126692425745),(1618,96718234826095207838384153),(1619,1121530462130938039),(1620,133605831155925),(1621,86441553801710807428620317),(1622,133605831123122),(1623,24181431311140196295327758),(1624,23879015370781403396653070),(1625,819702964561371159),(1626,1094503917571219669),(1627,119311374639250),(1628,1053956675907190982),(1629,9335151511563212128460),(1630,139102986313901),(1631,9187573055923462873301),(1632,1914091971287842864),(1633,119311374639255),(1634,123708816728209),(1635,1053937981860438159),(1636,1445722007819452472),(1637,76171292834334579537576138),(1638,596758433233301074223644999712),(1639,810743601982406702),(1640,1139544862318100653),(1641,34155069322960886986653713),(1642,1139540462862344379),(1643,1139544860908757171),(1644,57126209611323005865492512),(1645,1121529913046376658),(1646,26599578134303431016529945),(1647,1589806406616678432),(1648,100059853537310),(1649,8486479672687237652682),(1650,7084346957107501006992),(1651,1139544860908757149),(1652,70730646913614396473835720),(1653,1292568831210225696),(1654,1139544860908806301),(1655,1139539913106604205),(1656,1094498968695120058),(1657,118761685827607),(1658,12618009843415447429145),(1659,9335137998015013961932),(1660,7626978369070845925781767211909152),(1661,8357145114802306061043868258205728),(1662,849303339624973870246088081440),(1663,10551929440373620023313),(1664,626472924366164552817562976456),(1665,34155991687204313848217632),(1666,1139543212648267957),(1667,1044962122311000233),(1668,968389378673074311),(1669,1085496716772876464),(1670,1062978719844114637),(1671,9335174030106943537182),(1672,9335137998015148269772),(1673,1139547609419653289),(1674,8892357587952868188320),(1675,1117027412326662344),(1676,711616573571579927),(1677,9335137998014946812064),(1678,1121529913046163637),(1679,1139536064882999453),(1680,1058460275534569670),(1681,281390219126316311108330459184358956596295704282497058),(1682,1139543210836074669),(1683,9335169527061367455961),(1684,11806353092076122865689),(1685,1089989871509602502),(1686,8966203116541158547657),(1687,117659959222411),(1688,1139539913106481325),(1689,1053956125748215946),(1690,132506990485703),(1691,132506990485680),(1692,1441249191900151840),(1693,623996742166823858302160109778),(1694,1094504467595583690),(1695,1139544311555875029),(1696,1139544311555596466),(1697,1139544311555612853),(1698,6775144348107096136484854834585618),(1699,783720904639373450),(1700,1040450275608510665),(1701,1445708812874612768),(1702,10551947455322220896270),(1703,623996742166823858300951838766),(1704,968388282986668167),(1705,851282595832750218),(1706,1504313881341321230),(1707,1139544311555645621),(1708,127008761258150),(1709,1067481768171782315),(1710,1135043461982617789),(1711,76473524293741835720483018),(1712,1139547609687875765),(1713,1896072624640639014),(1714,14462706746241732370438),(1715,1090003616613032137),(1716,626470808782878207967497912521),(1717,1026942225639629000),(1718,1121529912375042229),(1719,1139540462862180509),(1720,1085481323207401670),(1721,9335174030111171870889),(1722,1103514961828012178),(1723,851275998628765834),(1724,76473450479742294387597524),(1725,1932159145617358880),(1726,571996609764109550677930729494),(1727,626472924476876542457211945160),(1728,1139544862318485692),(1729,8670996651920655474888),(1730,75264192600716640590938286),(1731,8670987639222433071242),(1732,76473708761179824573505709),(1733,76473745650164372365574357),(1734,10551785325185745502233),(1735,123159866687693),(1736,1121529911972421813),(1737,1103507267192979656),(1738,1139539913509019818),(1739,8707921672962181816519),(1740,1139544861915447469),(1741,67707778714526292569571424),(1742,98416425255046),(1743,1089989871509561545),(1744,936862535503929483),(1745,1058470171206344843),(1746,9187532497135450030186),(1747,123616834470152191827386402),(1748,10551929453568162258958),(1749,1094493471136465043),(1750,8966135548799832473746),(1751,1896081971361939512),(1752,16616688737389691836617105506075492358),(1753,968361341193633882),(1754,8523413684433464967302),(1755,53332354277409),(1756,1008859097451470877),(1757,968391031765778567),(1758,1040445877024710791),(1759,69823804979450584575099014),(1760,1040450824827379878),(1761,5866744734858665967640),(1762,1040455773166624934),(1763,5387070839943407804471),(1764,1612398074918617126),(1765,8523422700980582056135),(1766,69823804979453883109982342),(1767,9335151502765642449052),(1768,6862837375892594237487),(1769,15369437304),(1770,11031603344631304355874),(1771,279794095952418218034696757270),(1772,8412692696942356586638),(1773,128107534688406),(1774,1445686270402904102),(1775,11142189231282564939793),(1776,127008760782983),(1777,1040450275608436886),(1778,1053960524197863574),(1779,8486511180284925698087),(1780,75264192600716640389611694),(1781,76473081513331774044364999),(1782,9335174031210683580598),(1783,129207784546474),(1784,927828394320977935),(1785,13577312602188029493265),(1786,279794095989311702883513843726),(1787,12617969311018801094687),(1788,8265006123021417054241),(1789,12987070831177165439005),(1790,160949132097932079029763121166),(1791,1085496717980573866),(1792,26296202859679909463449614),(1793,12322934001327489499150),(1794,911186135677808726171221499951),(1795,7600923336362504347663),(1796,8929034874177625145458),(1797,8412553066109837049914),(1799,76473708765686170228523181),(1800,864790096045736000),(1801,36574286124867380446691360),(1802,69823804974949734867583110),(1803,1094503917571063974),(1804,8486466149785069477952),(1805,1094503917638443174),(1806,1860043827621675046),(1807,121510397894802),(1808,1139547611231781052),(1809,74962293205222904917500072),(1810,136345952141401),(1811,8892375604000980631728),(1812,36574175471427282584936465),(1813,1860030631871332366),(1814,1139543212648366256),(1816,138553297805468),(1817,7969961829223346978962),(1818,1026944424327389329),(1819,1067481219825541326),(1820,9335115476167445512380),(1821,1085497268139139241),(1822,12987016787981905813536),(1823,16912728094),(1824,1013431425616298014),(1825,1094498969366208720),(1826,13577348635934797389872),(1827,111225640025577860217970735),(1828,1085494518957547689),(1829,16241639454),(1830,8966144564796388343986),(1831,1121528814205984944),(1832,1121530463204679849),(1833,819741997962567710),(1834,12483543070),(1835,1139547610761617589),(1836,128653464395806),(1837,15704768542),(1838,8892357580805304320145),(1839,711622071800832030),(1840,8892357587952868196564),(1841,9187505488733570433170),(1844,711637467111596062),(1845,711654509541335070),(1846,1094503917571219657),(1850,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38361d383af1109 0x297c40981bb1121 0x38be32086ec94bf 0x39962d9854102b1) (w 0x23fa733cb9d0b69 0x32cc4804e6f8116 0x1bac34d83ec9967 0x1a6e0f68b1708ce)) (q (w 0x38e437584671735 0x2a2a58bc42f13d2 0x146c6614e718366 0x297e52f8df89987) (w 0x1d6a468c01511a1 0x12c409d46718ce2 0x36260f78d888eb7 0x2c7a3eac5cb0fa9))) (q (q (w 0x74c2e14b1f885e 0x37e60f68e0e8b87 0x3202202c5cf0809 0xfac6c54c81916e) (w 0x30de5858c369b17 0x2202707c1e71c45 0x30f4195488183de 0x1a6e2e7869a987b)) (q (w 0x296052800b014d 0x29e08d800d023d 0x35a208dc5491b3d 0x6e461c411f87c2) (w 0x192e136864a9873 0x19fa6b4c9251c15 0x3422705ccad0d42 0x3f44204d09805e)))) (q (q (q (w 0x327a739c8f91c47 0x85a64fca1d0b76 0x95a10bc0390bc2 0x1786314806504da) (w 0x113273bc3f10bb5 0x173c6104e7988ba 0x39f62e583e91cf7 0x39fe2e685cf0cc9)) (q (w 0x3a062f28d590c31 0x3a0e4e585ef13bd 0x18bc316806504a5 0x19413482529d0b) (w 0x1ba2743cae71a7a 0x19842fe4e898796 0xc2618486b48bfb 0x198641284a112cd))) (q (q (w 0x193a745c1b7106d 0x276a746c62f1bde 0x1baa747c9c70bde 0x543de4e918732) (w 0x1ef64df800f0026 0x2e9a2f5ce150bd5 0x1bd25d3c43b087e 0x1aaa37ac00b0896)) (q (w 0x3640aa4a219442 0x11be23780749c2b 0x3342749c535106d 0x2e7274ac6470d3a) (w 0x17bc6f94e978b12 0x4c00a81da9d33 0x75274dc5cb001e 0x12844b94e9d802a))))) (q (q (q (q (w 0x1cdc3b44e9f905e 0x3a8660d89008ed3 0x2f5e30a843117ad 0x1bf2751c5ef0d4d) (w 0x1ba2752c1330262 0x10a45c7469d8d3a 0x1ada5c7c5230a4e 0x1ae2753c6970a06)) (q (w 0x1762754c431085e 0xfc44454eab8bde 0x3461f880d09d5b 0xcec29a8103166d) (w 0x3abe1a68e9a966f 0x3a6a728c6b51ca2 0x2e92758c3470696 0x36163008d851bd2))) (q (q (w 0x370a6f4c3510d6d 0x20ea6e1c50d0226 0x3c4288013002a 0x3c00b4eb390a2) (w 0x3ad64d980150026 0x3ade00a800f03ad 0x54009800f0f45 0x7f447f47a392d6)) (q (w 0x1b843324eb992da 0x2c5c3344ebb8d6a 0xb043078ebd8d72 0x374c75e4ebf83d6) (w 0x38e43334ebd8d46 0x3b0634b83ed0c8a 0x1bac3228ea707d9 0x3af43068ec10dd2)))) (q (q (q (w 0x1ad275ec6a31ba6 0xa12760c6e90cbe 0x27e42ec4ec393f2 0x4d609a886a93f3) (w 0x3af2762c18514ba 0x1b1475a4ec19d82 0x3c70481d7169a 0x1a6474d80150026)) (q (w 0x3afc76085d10d16 0x333a75ecebd057a 0x1b246b44ccf8746 0x23445728e09070e) (w 0x1a8c6e980151d36 0x374e75e838f0722 0x4d275fc68b0d69 0x183c75d41358296))) (q (q (w 0x374e75e8dd30582 0x22f275dcaa30b61 0xe7c6b44ebd8d9e 0x18ec3238eb50d9a) (w 0x3b066e9834f069a 0x38243628b4d1b49 0x7640eb8ec795ca 0x374c1a6834f1d36)) (q (w 0x29cc1298ec69d93 0xd3c74d834906b2 0x3b1e13d8dd3069a 0x2494765c3870dd1) (w 0x3b2400785d11d8e 0x3b046e9834f069a 0x36947448e2c9d8f 0x29cc5728e090d8a)))))) (q (q (q (q (q (w 0x4c2e885cd1d96 0x3a6c1a48ec11d8e 0xd266e9834d069e 0x542e683cb0cc9) (w 0xd341a78ec10692 0x542e886e91ba6 0xd3c1a68ec10692 0xd3c1a68ccf1ba6)) (q (w 0x2eac63343499ba6 0x19943588cd08797 0xd241c882bd1ba6 0x1f44b943499d82) (w 0x1b2436289288d63 0x42c07e88489757 0x1f360fe87cc999f 0x4c00a800f1181))) (q (q (w 0x6c40d6880e9183 0x5040a5885e9b4b 0x374e09b88648283 0x2092659cccf1965) (w 0x2302744c19d0342 0x5470448c1933e 0x3b060fe8acc9c13 0x249c44280fd00f2)) (q (w 0x11ea763c8411032 0x3532548c2831522 0x7f44e447058e0a 0x12e43344ec99226) (w 0x38f40458a2c9d97 0x3b36045847e945b 0x42c18b4ecf87e2 0x3b4e6ce85229da3)))) (q (q (q (w 0x2d461548b511c8d 0x19be353866f0bb1 0x299c2ec8685177d 0x283c5498b890d4e) (w 0x36561248d94977f 0xa02658c3f11961 0xaa41de4ed5847a 0x3b660cf884c9daf)) (q (w 0x3b6e19a819f0775 0x46276ec2d10631 0x3b7e008800b068e 0x2b32770c08b12cd) (w 0x6646fa4ee38116 0xa9c03c8b029beb 0x1d763ae87f49dcb 0x3b9e2e885cd0d65))) (q (q (w 0x27965ba89e51289 0xb925bac2310591 0x67c44b4ee98022 0x2d646524eeb90a6) (w 0x36c2914b59866a 0x3bbe1f8847c9ddb 0x6121abc1ed06ad 0x1e44464ef180f2)) (q (w 0x3bd63bb8d289de7 0x1fd21bdc37b06fd 0x134121437f9b4e 0x15ec2bb87829b4f) (w 0xa046d382848aef 0x30ce29d8c329b4f 0x195a77bccb31119 0x212236ec6a70dba))))) (q (q (q (q (w 0x35641f64ef9833e 0x289e2948a269df7 0x1bca77ec0931635 0x180435a4eff828e) (w 0x3c0e314848a9e03 0x18c2782c4c70ccd 0x3c2631e8f07888a 0x16d42d885851c69)) (q (w 0x3c361598df29e17 0x3c3e3418cad09c5 0x1bca788ccbf1779 0x18147164f138212) (w 0x1bb469b8d1e9e2b 0x18dc2ba4f178c8e 0x2c3c54286590b4a 0x2cb278cc7730eea))) (q (q (w 0xd8c0c14b2d8d0a 0xd6c5634f1b8e4e 0xc52563c1830e56 0x5642d74f1b9e36) (w 0x16c458b85b29e3b 0x3c863068e269e3f 0x1bbe377854b0b61 0x1baa791c68516a9)) (q (w 0x1f746c24f258d16 0x17fa6c2c5bb143a 0x106e2ec85dd0836 0x2c342ffc46b07d9) (w 0x50c77f4f278cce 0x3c4e0828f129dff 0x1682794c1f30835 0x7f46ef4f2b8a76)))) (q (q (q (w 0x16d42c48ba29bbf 0x1b3c4bc4f2d8b66 0x19141f64f2f923a 0x3cce34b8b3c9e63) (w 0x1a2279ac5bb1bd9 0xa741424f378fe2 0x21403f86fa9e73 0x3cf634886ea9e77)) (q (w 0x3bea79fc63b0ccd 0x3c9a77dc5bb0d22 0x12d43344f278a06 0x3d0e52b82829e83) (w 0x18c22f5c5bb0bd5 0x27b27a2c26904e6 0x192633386690c92 0x19244f6c4bf1cb9))) (q (q (w 0xb0c15f872e8c93 0xc1c18186e89cbb 0x3afc21987c89e8f 0x10cc68f47c98e7a) (w 0x3d2639e8ebf1e4a 0x3bea7a5c5bb1a85 0x13c43444efb8c82 0x24727a6c6a70d56)) (q (w 0x19a27a7c9810d9a 0x337a7a8c603098a 0x347c5b84cdf865a 0x3d4e34c857e96e3) (w 0x16c27aac61107d9 0x2ef47964f579746 0x1b044c94f598b0a 0x1b0449c4f5b8d7e))))))) (q (q (q (q (q (q (w 0xcdc4314f5d9296 0x3d8635e89969ebf 0x2d22617cc2f05ad 0x18147654b49854e) (w 0x24390814c9ec7 0x1c8652b8286829b 0xf5c28b4f65830e 0x34c0a643d787a6)) (q (w 0x7440698c2e9ecf 0xccc15783be83a3 0x42c562851c855f 0x30be2948bcc958b) (w 0x2f921c1c7690705 0x15c0bb47698ab2 0x2f9603c8a7e82ef 0x2d027b0c6c11ec1))) (q (q (w 0x19ec4644f6987e2 0x9bc7274f6b8cf2 0xa9c5f24f6d84ea 0x242c300890e97cb) (w 0x207c24e882c9edf 0x1b1c4ee469f8d3e 0x2fa24eecf611336 0x1afc4d14be9826e)) (q (w 0x3dce0428c629ee3 0x2d6a7bac6bf1229 0x153a7bbc3350206 0x1adc35a85030866) (w 0x183c16186689ef3 0x39bc4414f7b8972 0x2ce460f883e9cdf 0x2ce45bd8842983f)))) (q (q (q (w 0x14346598d189673 0x34661248dfe96f7 0x3fc7bec08b030d 0x36163008d849eff) (w 0x2eea75bc0131d6d 0x19047834f818d16 0x3e0e15489d49e0f 0x2f9e655857117cd)) (q (w 0x3e1636386cb139d 0x23027c3cd830c59 0x2342460c38b0712 0x2fa27c4c2bf0586) (w 0x1b2c4d14be98ae2 0x25bc36289729f17 0x38264dd8e089f1b 0x25be4b286cb12dd))) (q (q (w 0x3e3e153807d1665 0x3e464188337102d 0x3e4e1de83bb054e 0x31fa660ccc10e59) (w 0x1f440d4c7f8552 0x2f3c71e4f95926a 0x2f3c6164f9798fe 0x18e471e4bcf9c7a)) (q (w 0x15bc4114639893a 0x39a44504f999066 0x21d409b89949cd3 0x38f45438a529f37) (w 0x97410f83829f3b 0x9741c14f9f85e6 0x3e8e31b8cc09f43 0x15e62be85790f05))))) (q (q (q (q (w 0x3e964a886cb12b1 0xeec3c183790dfd 0x3ea65228d4c9f4f 0x1f0a2edcec30bb5) (w 0x1b0c4cd4ec381ae 0x3eb611486649f57 0x240a7d7c6010d71 0x3b427d8c9790216)) (q (w 0x157c3b44ab19562 0xcbc1998fa08ed3 0x1cc43b485a29f43 0x1da625c8f3e8e63) (w 0x3d9e042807f1ecd 0x265a7d9c57110ed 0x3e167c289930d8a 0x3ed6005800d02a9))) (q (q (w 0x56a7dbc30111a1 0x23e20adc00b001a 0x1a5c35b4fb98296 0x3eae3678faa9f77) (w 0x19a220bc41707f1 0xe5c7104fbd8c0a 0x1db469c4fbf8c86 0x3d8e1618f629f83)) (q (w 0xc627e1c6410c61 0x3dc53f47618ec2 0x3f1e2db85dc9f8b 0x3f26374846b0dd5) (w 0x1ada795c4971e55 0x2b040684fcb8d1e 0x7f473b40d195d6 0x276435f89cc9cef)))) (q (q (q (w 0x266c36589d29f9b 0x14bc35549d39eb6 0x1b2c4ca4f5b866e 0x1b044ca4fcf939a) (w 0x3d7c43c4fd193b2 0x23fc19b89749ebf 0x155419b87bc9fa7 0x1a145aa8afc8f7b)) (q (w 0xe546b44fd597fa 0x543d94fd7872e 0x21a27ecc013001e 0x254454e4fdb8366) (w 0x2a727eec98d1176 0x2a7646589b512b6 0x36d2473c5ed11cd 0xe144334fdf87de))) (q (q (w 0xfb43208f86870b 0x3f8634786b49f0f 0x3ada7f1c19b10cd 0x3f9e1198fe584d2) (w 0x2eac49686cd139d 0x10fc09b8cd29757 0x234400a8f0e99a7 0x22c0cd8ec49fd3)) (q (w 0x247c4b2888f10d6 0x24ac751892e9fd7 0xe3c74d4fed924e 0x2a5c6a64fef8722) (w 0x1b2c4cc4ff18ae2 0x1b2c4c84ff393a2 0x8447404ff59386 0x3fe64688f0e9fef)))))) (q (q (q (q (q (w 0x3fee44c86bf1141 0x3ff648d808b1109 0x2a626e8cdd11255 0x1b044114a999f56) (w 0x400636089909fff 0x293a7ffcfff1065 0x2f9a527c23d0c6e 0x3de43754be78336)) (q (w 0x215c0dc8944a007 0x1b1c367892ca00b 0x69c0d08842925b 0x247c3648996a00f) (w 0x69c72f5009925a 0x212c36788409cbf 0x212c3638858a017 0x403e36788f8a01b))) (q (q (w 0x14c439850119206 0x3a6c7fc473181fe 0x3c45e4ff9802a 0x20d2809c0150026) (w 0x39ae73581a10336 0x30327ecc9b71fb1 0x14fc4ba5015893a 0x263c8095017908e)) (q (w 0x406629f892ea027 0x204207dc34701f5 0x36966d28835036e 0x406e611826d1a79) (w 0x262280cd0191081 0x353280ec85d0a62 0x21ec4bb901f8116 0x3a2e0d28e8aa043)))) (q (q (q (w 0x3a2c40981a1101d 0x259403e88229d17 0x408c1558284a047 0x21d2811c9951046) (w 0x2b92812c857035a 0x184c2a7502791a2 0x184e75f873d1952 0x3a1257dc3f115f5)) (q (w 0x22c57d50298c76 0x208c0a5881895f7 0x40ae0c3818300f2 0x40b64b9849f105d) (w 0x38aa2f1c5cd0bc5 0x34aa715c7b5093e 0x34ae2038c9d09fe 0x18d2817c4070a49))) (q (q (w 0x3c74e503184a2 0xe446cc4e9d8026 0x246c36789649b33 0x40d65ef892aa067) (w 0x1ec629187b10a4d 0x290261bc68b186d 0x118465c5037880e 0x40e62038aa10cce)) (q (w 0x219481dc137123d 0x40fe3f1865aa07b 0x41066098a0510d5 0x410e10382330bc9) (w 0x260a537ca6f0505 0x25d2822c8570a62 0x20ba823c83100fa 0x9dc23746b18d62))))) (q (q (q (q (w 0x11be13d89e484ef 0x3f5a4f2c30f16f5 0xfa46254b7b871a 0x2c2673f8b089897) (w 0x17f2627c583189d 0x7b474a45fd8b8a 0x3c861f18f209d2b 0x2f9277dc5d11df5)) (q (w 0x68c7724be58346 0x334e0cb8cd29dcb 0x1922582ce7f1609 0x7bc78b464983de) (w 0x313e3488c4e9e2f 0x1922793ce7f1e4d 0x66c5f44649857e 0x2f6e0d98bda97d3))) (q (q (w 0x3c5a7ebc19b1fe1 0xcc52c4f17872e 0x39144ca4a599a12 0x41261368eb69fe3) (w 0x225a825c3ef0871 0x1b344204ead9d5a 0x1b3c411504d90aa 0x31ec2a9504f9032)) (q (w 0x6744254c7b8b6a 0x2042828c88f1046 0x305441b5053833a 0x22840ca887a982b) (w 0x30540ca9052a0ab 0x16d45888c7aa0a7 0x415e2508eee9623 0x1a0a588cbc31621)))) (q (q (q (w 0xf5c4a74bc381ba 0x260429a885487af 0x391450b8a28a0b3 0x24742978920a0b7) (w 0x25fc29a8852923b 0x24bc5108920a0bb 0x417e0ca886c9443 0x122a679c3ef19e5)) (q (w 0x21da146c631051a 0xfb2830c859032a 0x3fc44cc4d499a92 0x249c36789909fe3) (w 0x173c468867ea0c7 0x41966cc86e91d36 0x26544b282ab1d31 0x2c3c367904f1332))) (q (q (w 0x204a74ccec50e5a 0x414c60a885f0352 0x3056364892a8353 0x268a829c91d125d) (w 0x3222833c9210d9a 0x75c746506987de 0x41ae1a28c7c9d1b 0x401e8038e5f110d)) (q (w 0x30405e806d0395 0x6de0db881aa0db 0x41be48b81b91081 0x401a838c3a71531) (w 0x1b5c5e65073875e 0x23c37a46d78db2 0x25cc3638964a0eb 0x1d2e3a583bca0ef)))))))) (q (q (q (q (q (q (q (w 0x31f483cc3452015 0x41f61a28858a0f7 0x41fe48b86cf1271 0x41ec80c86cf1c49) (w 0x10c1d0907f20c6 0xfd432d507b874e 0x42060478be287eb 0x41ea0dbc1b71085)) (q (w 0x41fa83dc3a120e6 0x22b2841c3a70742 0x6b442148ad9d7a 0x3f8e7f188869d7b) (w 0x41ec842c3a72069 0x421e26d8680a0f7 0x217a83dc3ad20f5 0x3f8e7f181b3034e))) (q (q (w 0x422649a81a71115 0x422e4a081a7112d 0x20d2839c3a120e5 0x41fa846c1b30372) (w 0xe9c497508f834e 0x41ee83d89990d9e 0x424649786cf1331 0x212a6d0c0651b41)) (q (w 0x2fec1f65093868a 0x382a84acde517f7 0x75c0f281d9169a 0x11845cc41e583b6) (w 0x32e424483e107d2 0x283c83c86a8a12f 0x1a142b485a30f6e 0x2bf431d86e90dda)))) (q (q (q (w 0x30e480550999532 0x3f5284dc37320fe 0xdcc84d856920f2 0x2a641d0907f2132) (w 0x1b3c1d3901920f6 0x427e1d39008a13b 0xd1461c85691fa9 0x2d3413590289fab)) (q (w 0xdcc7ea900aa143 0x2a641d089392132 0x42741d38e2520f6 0x335e1808cd69fab) (w 0x10e270cce191269 0x122283dc6110082 0x3843415099967a 0xe9c57e509d81be))) (q (q (w 0x120e241844ca147 0x42960dd81b9101d 0x39527ead0731fa9 0x12e48405073a11e) (w 0x2fec6ed8a76a11f 0x42a65e88590a14f 0x3a42855c4fb07d9 0x2d8c7224b6796ce)) (q (w 0x3a460cf884696c7 0x323a52cc00d14b1 0x421a856c3e10c82 0x17c24650878d22) (w 0x320e3468c82a15f 0x12a40ac84db16fd 0xb842708682a163 0x2e1426e8b7ea167))))) (q (q (q (q (w 0x185c2e68a4689bb 0x291e12682c68c2f 0x2dfe2e685cf0cc5 0x42d652982a9154d) (w 0x2f8a2f1c5e3164d 0x76c6e24b278132 0x2a0e2038a8311d6 0x21525f1c4db1939)) (q (w 0x11145ce50b781fa 0x2e6431e8b9ca173 0x2dac2a290b91542 0x42ee2308d26a173) (w 0x3bda85ec54511dd 0x313c0ac49e593ca 0x2a0a77bc4b50952 0x42fe51e8aa10896))) (q (q (w 0x2c1c147802b0421 0x180c33485e90872 0x2a8422f83c6851f 0x430e1fd8aa2a183) (w 0x2f4464081c10201 0x43166d082528203 0x2142863c1fd14cd 0x4f437950c98356)) (q (w 0x14d442341398272 0x6ac0da8810827b 0x243c86389c4a197 0x36ae0878daaa18f) (w 0x433641681b510ad 0x3cba746c1e31d19 0x78474050cf8756 0x36f40ed8dbd03aa)))) (q (q (q (w 0x434e0c68ddaa1a3 0x3332746c1db1d19 0x9c403a50d58a6a 0x23c203ac0bb0182) (w 0x2ecc33f40bba18e 0x2c2a138c6b7046e 0x23c60f881eb06a2 0x243a86bc6250911)) (q (w 0x436647f88171e1a 0x291a620c6011881 0x18bc331823304d2 0x2e7454f4a478cce) (w 0x43762138520a1b7 0x75a4dbc9b707d9 0x6ac43250df84a2 0x2ce447d50e19082))) (q (q (w 0x250476088faa1c7 0x1492872c8871c0e 0x2042873c033005e 0x2242408c1a30332) (w 0x3a26745884d1d12 0x24e2745d08912cd 0x6ec40f5089834e 0x223a874c967126a)) (q (w 0x6844255089a112 0x66443550eb911e 0x65444350ed911e 0x20d2877c8671086) (w 0x36dc49c4835833e 0x250c0dc88549b6f 0x43ce0898d9ca1e3 0x2a3a6bec33b1af9)))))) (q (q (q (q (q (w 0x166287acc6f037a 0x1e542dd846b17a2 0x199c3078ce4a1ef 0x117c6258b990c62) (w 0x16ac0df83e918b2 0x318427e8bc10b32 0xe941d88e3121ee 0x3b6c07e89f4a1f3)) (q (w 0x39ee2e58e7aa1f7 0x43f61f083e30b21 0x90641182411f1d 0x127c03e8e2b0b49) (w 0x21340da88249c57 0x11ac85450a5a14a 0x328a854c7950b76 0x240a54bc49f152e))) (q (q (w 0xafc80950ff875a 0x11945ee51018586 0x11942358b9897bb 0x117c7a28bdca207) (w 0xf447e58e9aa20b 0x2f7431682c1057a 0xe8417243d188d6 0x441e88185909f97)) (q (w 0x352263cc60f18f1 0x67c4074d49916e 0x3222885c1a32213 0x130c2da510d8b6e) (w 0x444627082e4a21f 0x162477384990d65 0x3b9c5da44998b0a 0x68407e8a2c976b)))) (q (q (q (w 0x19fc1a69110945b 0x329e65386b70cfa 0x20d2888c1c3221d 0x13847e548358332) (w 0x17a43b5828e9f97 0xbd2889c6030802 0x17362e581eb0b9a 0x30e61ba8c391095)) (q (w 0x24ec43681991121 0x36c3414fe39fc6 0x224288ac5231b5a 0x3b66803893b1db2) (w 0x60a88bc35915f9 0x30e44355119956e 0xfb41d78dbe9873 0x173c2358d3f0762))) (q (q (w 0x8063ca85bb0402 0x36fe68d90d31af1 0x3d32869c63b1a6d 0x34fc2c9511b8fea) (w 0x44763ca85bb08d6 0x12842da81bf209d 0xaa41a28d030922 0x2654021884b0bde)) (q (w 0x8046df83b11322 0x263c551896506b2 0x446288fcfab0b06 0x1dac07b8903066e) (w 0x10046ac852503ea 0x402a890c9990b76 0x29fa891c35921f6 0x10c14e80f70116))))) (q (q (q (q (w 0x35e41d690d31bb6 0x1aac090900aa24b 0x1c8c507904102c6 0x1db43b787710e4e) (w 0x4d41ba83590776 0x44944ca85ef20f2 0x44844c891231206 0xdd488f888f026a)) (q (w 0x2a8c2c1858b10d6 0x25944cc89391316 0xd642b486cf131e 0x31da090d1171f56) (w 0x30e449c4c7787c2 0x4842b486cf1332 0x1744172867e9873 0xebc68f81f10b96))) (q (q (w 0x300484d84d2a23f 0x212a84dc9990c76 0x426c4ca849d1446 0x40cc8088999066e) (w 0xebc831907f0d9e 0x15a46d58201223e 0x163c090911706b2 0x240a6d5cfab1872)) (q (w 0x1dac3df80f718ba 0x38f4167852503ea 0x265433f84011ab2 0x18ec36f89651a3e) (w 0x1e542dd86cf0b9e 0x263a84dcfab0ad2 0x127444d511f8d9e 0x1ec82751219116)))) (q (q (q (w 0xe5407b910114fe 0x134c14e852506e6 0x18ec60090d31a6a 0xcfc37b512392ca) (w 0x1f7c1af8eff0776 0xfbc1f9852501ee 0x18dc61085b71912 0x2c3c15882ad0caa)) (q (w 0x1ee431c877713e2 0x38f42f787bf0f6a 0x223c8918995093a 0x25944cc89391322) (w 0x1b3c4a8898d1176 0xd642b4911f1a3e 0x36ac84d8fab0b1e 0x48688b81211872))) (q (q (w 0x318488184fd0b25 0x6bc4114c399546 0x162c2da886b1c6a 0x263c49c898b0b06) (w 0x3eac09081930d9e 0xb0c85281b69b57 0x134c1ca83971d36 0x39ec1f68c0121a6)) (q (w 0x163c2cd863b1842 0x8048034eff8b1a 0x36ac3678db68403 0x11d488641218242) (w 0x19fc18f827088eb 0x2a8c3038ddb0b7a 0x1a2c3598ee70e7a 0x36ae3458c90863f))))))) (q (q (q (q (q (q (w 0x304e1ba8ceb1825 0x1b3c49c886b111e 0x218407b8193031a 0x3b9c55184311bb6) (w 0x1cf4196868b0d66 0xc0c58a839899d7 0x33ac63b8dcf0382 0x1cf4773868b06b2)) (q (w 0x19846814ceb89fa 0x2f7a803c93b134a 0x401c34f907f1a06 0x6dc49d4bdf86b2) (w 0x11bc5ef81b7a14a 0xc140a7817100da 0x37b41a881db072a 0x4540898043031a))) (q (q (w 0x1b6270832d0762 0xeea0a7c6cf1315 0x1f7c3df877706be 0x2654447849d1c7a) (w 0x53c36789651272 0x1b476c80f7065a 0x162c68f860d1bb6 0x445c6d58c4519d6)) (q (w 0x8dc773873d0ad2 0x48434586b30bda 0x1c0c702406d9f56 0x3f2c33f412194a6) (w 0x2a8c0f885cb116e 0x22de1d2806c860b 0x30e468d83c921a5 0x18ec3ca85871cf6)))) (q (q (q (w 0x31dc73e8c3897bf 0x2f7e31d879517be 0x161c18285d107d9 0xd46da43058b06) (w 0x16ec2008d590a4a 0x208c0cb8e989873 0x2594045886b06b2 0x33ae0e3910e832f)) (q (w 0x1b3c44781971321 0xc1445b8c3919d6 0x2f7c1ac83a30086 0x65e7d5806d222e) (w 0xe944478a3b1fd5 0x262c4358995093a 0x2f7c0cb86cf12ca 0x445c1d180430ad2))) (q (q (w 0x65e1ac8fab00da 0x39ec2698c0107d9 0x28b442543058c76 0x262c4ca888f1206) (w 0xc141d286cf12ca 0x162c2c7858d0726 0xe8c0218569032e 0xe847d5806d222e)) (q (w 0x3f4425419780da 0x22de07e911889a7 0x177c1f684fd0a41 0x38842de846b0c0e) (w 0xd3474d8fef1b32 0x3b9c3598237194e 0x1b40cb868b0e7a 0x2a8a036cfab06b2))))) (q (q (q (q (w 0x3f6c49a41978a8a 0x140c63b85569477 0x3eac0368aa9032e 0x4474881455786b2) (w 0x1b2c4d94ca798ee 0x2bf473d8d109367 0x3eac1ac85570b1e 0x2aa40cb4e0580da)) (q (w 0x26447368afc9553 0x36dc42583451446 0x262c4ca8d1f093a 0x263c4b289991272) (w 0x38142ab858b0d9e 0x155e0368fab06b2 0x329a6dbcc1f077d 0x348a702cd110b1e))) (q (q (w 0x44742c9899108a2 0x186c45d898d0da6 0x1edc50787b9161e 0x15a44b2849d0b42) (w 0x2d7c6294d239316 0x39b44c885ef1452 0x283c69183931a3e 0x265424e85a10f6e)) (q (w 0x65c4c591171c0a 0x1b3c4c789651332 0x14a47d585690aae 0x40122abc06d0a06) (w 0x168c2d08a3b093a 0x164c2328f269453 0x21ac0d68bcd053a 0xdcc4c585690a52)))) (q (q (q (w 0x3eac34585031b9e 0x1b42ab884b0a8e 0xcd487f4a3b9272 0xaa43bb80431a52) (w 0x28a45e689950f7e 0xdcc29489391476 0x262c425886b035a 0x1a2c2818dcf0d9e)) (q (w 0x155c2a385691f56 0x4e40b14a3b80da 0x1cd43be80eb07e6 0x171c3ec87db0f1a) (w 0x17b4616863904c6 0x3afc3928aeb161e 0xd3c3df87b50f72 0x404c24e8e3d0436))) (q (q (w 0xd246cc838f132a 0x21ac4c881ad1476 0x22ec4b2898b1096 0xdcc3678951131a) (w 0x44742c98dcf08a2 0x151c28186d30ad2 0x1b42ab8fab0d16 0x347a09cd1170c36)) (q (w 0x445c09c858f1cf6 0x3eac03685570a92 0x20dc0d5885e80db 0x311a09cd0ef106a) (w 0xfce73e9103173a 0x340a2abc4fd17dd 0x3ffc1a2878d8942 0x20d60c981bf10ba)))))) (q (q (q (q (q (w 0x18cc2b384750cb5 0x8f43d68b89161e 0x29bc394872b0e5a 0x390409b808b2042) (w 0x272c74182a9106a 0x25dc43d89df1296 0x318426886c11fa2 0xfcc2b481930b52)) (q (w 0x117c54c8ae30fee 0x43dc2ab859908d6 0x11d6718859513a6 0x2f04294906b10b9) (w 0x3f444ef894b1396 0x2b8c3fb83f30d82 0x1664235845f1532 0x16544e990f70aae))) (q (q (w 0x4e223ac4751c62 0x11d654c84750756 0x1a9a319c1ab1095 0x2c3c72286d52126) (w 0x3b5c3b88773141e 0x2b8c3fb82a90c66 0x16642f7846b08be 0xfcc2ab8991132a)) (q (w 0x24e41c089d321ee 0x266c48f899910d6 0x1654718806d08ea 0x18ce1cf8a9888eb) (w 0x4dc6c6447588ea 0x216c43c889f1226 0x1284155903e8f5b 0x25948118823143e)))) (q (q (q (w 0xcd44874835932a 0x4dc5374a3b90ae 0x21ec450808b16bf 0x2ba243dc6c112ee) (w 0xe040458bef83fa 0x24e44c8888f1206 0x21ec4b2899b10d6 0xa2c35b87f71d62)) (q (w 0x8f433a829d1e8a 0xf44318862d17ba 0x3b9c51881c121f2 0x2f040c9859908d6) (w 0x38c44e990f70aae 0xf462ca84750a8e 0x21ee41481fd102d 0x11ac1e88a4d1769))) (q (q (w 0x28c42ab81c10b32 0x151c77389d321ee 0xf46718859508ea 0x1fea23ac43f1c55) (w 0x3bb47194557893e 0x250c23a881a8b2b 0x41bc4904475926a 0xcb407b8ee48ff7)) (q (w 0x29360a881da9463 0x3b9c33a8c3f18dd 0x16242a384991a92 0x2d5c80344998b0a) (w 0x9541b84b579276 0x30fe6a58ca49783 0x25c447f88470372 0x2932623c967126a))))) (q (q (q (q (w 0x8ac2f44a4d82a6 0x348e154863898a7 0x11d62d28aa508e9 0x2a9640b80fd101d) (w 0x21022abc1a50aad 0x2b8a6a4c885145a 0x2a626a5c46b08be 0x3f47714e058752)) (q (w 0x228442e82a703fa 0x25dc4a589cb122a 0x64c0e186c11ffe 0xeac61c8a8f0086) (w 0xe9c74b8c6f073e 0x381454c89d31cf6 0x30e2718c3d10b12 0x16ec2e681011d2e))) (q (q (w 0x39f607e88568203 0x2efa74cc76d1b6d 0xeac4504bbf866e 0x2efc3a682850116) (w 0x277c74182a903fa 0x25dc4a589cb122a 0x2a6402186c11fa2 0x274c7028e310202)) (q (w 0xe9c54c839f07a2 0x140c63041019532 0x43f48838e3189fa 0x3bb64e981012152) (w 0xaa474181a70c71 0x25dc4a589ab1142 0x15a41d586c11fa2 0x3bb44e990a91532)))) (q (q (q (w 0x381670280430202 0x28b64438a2d1085 0x381654c839f1c09 0x38141f483eb0b21) (w 0x18fc59041018202 0x4ec79086b90386 0x3b9c5de860d151e 0x15940d18ca29643)) (q (w 0x124471a847b1ffe 0x64c652885c9947 0x1e6c3b68ca31e5a 0xa143a88a1f15a6) (w 0x228415481fd0116 0x25dc4a589cb122a 0x2c841d586c11fa2 0x12642c289d30086))) (q (q (w 0xf442a38ee718de 0xe7c0808a990752 0x3b52080d0711532 0x11ac5ee8631053a) (w 0x7f44fc8ca388be 0x16dc36089cb122a 0x1194331862d0bda 0x352c021845f08d6)) (q (w 0x7f44874e058b22 0x3b561548e83938a 0x3bb60dc83351f39 0x252c4d5891510ba) (w 0x38143608fd112ee 0x2a646a580430ad2 0x43f48548e310b22 0x40631989d30202))))))))) (q (q (q (q (q (q (q (q (w 0x14246c882371bd1 0x14245da463389fa 0x38160d088409bd3 0x3b92080d0710201) (w 0x223c425882301fa 0x31bc54790f50386 0x444441a4fab931e 0x7f47d589950bde)) (q (w 0xea461c88e51322 0x274c1e88e9718de 0xcdc036891f131e 0x20d608089031272) (w 0x23944ca90891f39 0x16446a591030756 0x25944c785691c62 0x43f449c806d123e))) (q (q (w 0x4044c589d32152 0x240c49c8337106a 0x247c1cf81011332 0x208a41ac10100da) (w 0x38d475485f91462 0x32944254a31931e 0x1db45188f2d0326 0xaa40458285143e)) (q (w 0x7f41d58995111e 0xea44c888e51642 0x16142a3849918de 0x25944c789d307a2) (w 0x20d4481806d123e 0x358a1e8c1011272 0x198c3a685b70bda 0x11ac2328ca30c5a)))) (q (q (q (w 0x3bb4425449988be 0x12644ca45859272 0x352c47281fd0b0a 0x164224cc91f0ad2) (w 0x262c4c884991c62 0x274c1e890fd2152 0x404481806d12ca 0x1b4080891f073e)) (q (w 0x404036891f074e 0x7d407b91188203 0x16ec2008d590a4a 0x29fc03d881887a3) (w 0xdcc14e82bb01ee 0x2ef418290d3214e 0xec4442891b124a 0x7e437f911a8933))) (q (q (w 0x44641be8379141e 0x3f487d81f98e56 0x16160cc83371b1a 0x126449585ef1082) (w 0x4dc0cc83d1124e 0x1b4c33683b1110a 0xcdc491891f1156 0x36fc1d943d1925e)) (q (w 0x1dc487083be8933 0x24ac2f782a9177e 0x30e449381fd0932 0x24bc19b83d10086) (w 0x245c43288f9124a 0x2f43938fc087a3 0x439c09b8d8d04ee 0x7244428e211dbe))))) (q (q (q (q (w 0x6341e683510232 0x218427081931082 0x376c21b8431188a 0x1cf45ea86b3065a) (w 0x245c1e8868b18ae 0x160c2c388f9123e 0x219449281971546 0x1b40808afd0b16)) (q (w 0x17bc5a38df284ef 0x24bc5ef892b1ba2 0x1b448d881900fa 0xf4608083a30086) (w 0x1cf45ea8d991d5d 0x7f41e8868b1bda 0x33ac0218c39124e 0x65c57e82770746))) (q (q (w 0x2494080858b1546 0x24a213bc06d11f2 0xcd477a43d18d96 0x21043df83730933) (w 0x14a428185a31b9e 0x248443281b30ad2 0x1b41e8891e8b23 0x14ec3bb8fa687a3)) (q (w 0x1efc15682b10a6e 0x17bc71e86391442 0x15a42288ca71256 0x248c48d88ab124a) (w 0x21940d9892f1232 0x40488e89271242 0x38c42c9483580da 0x40463b911d106a)))) (q (q (q (w 0x245c19b8afd04ee 0x20d6036892f11f2 0x287449585ed179d 0x100469686370402) (w 0x246c2b487951cda 0x40403689251a3e 0xa7480c8bcc8403 0xc148698eff06e6)) (q (w 0x16342c789170ad2 0x40403689251a3e 0x196c5df87e49443 0x1274518c5ef0552) (w 0x10c0fe8a211256 0x245c497891b0762 0x28860368201124e 0x434c1d982b916f5))) (q (q (w 0xbe41c14b21860a 0x1ddc50783bb1fda 0x1efc3db82ad0562 0x24ac2f78e3d0c72) (w 0x1b4c44281a71642 0xcdc491891b1156 0x57449788f9122e 0x23e42b48a21124e)) (q (w 0x163c4928d1f0b1a 0x2bf441a82010202 0x20d603682771242 0xe944428ffd1fad) (w 0x10c653892b093a 0x249471883a30b26 0x31dc490891b123e 0x1b4080911d10ca)))))) (q (q (q (q (q (w 0x288641a827715fa 0x3522590ce6d1871 0xc14021892b074a 0x23e448d85690746) (w 0x163c13b892115fa 0x28841c9806d0b1a 0x3cfa41ac101106a 0xeec13787751af6)) (q (w 0x38847a383730732 0x1cf45da832d0c76 0x31dc43285910366 0x245c34589210ad2) (w 0x41bc5e7892a8b23 0x3d1c2f6860d0c6e 0x2f5474d873d0d66 0x163c68f8fbf0a86))) (q (q (w 0x23e449285690b22 0x3cd46f6868b1242 0x4fc07581628b23 0x1f643ed86f30e6a) (w 0x176413185c703fe 0x3afc2f686390f32 0x27c4074821b069e 0xdcc7f781ad0e4a)) (q (w 0x210422887bf0f6a 0x140c2a185a11b9e 0x31dc4328bb50a52 0x22ac49286d30ad2) (w 0x1a2c48c8923123e 0x24ac24e89270b6e 0x4192074c9210692 0xe4c5ea8f49069a)))) (q (q (q (w 0x3cd42c880e91a3e 0x186c41a868b1bda 0x246c47c827715fa 0x3a6080806d124a) (w 0x2a8c0cb8bbd2225 0x263a09fc5830b9a 0x1b2c4e141ad9366 0x215409b88b683ff)) (q (w 0x7f436588731132 0x64c1d4804303fe 0x3df2131c337151e 0x7f42698277956e) (w 0x98c269c88f1322 0x64c1d48043066e 0x1b2c4a14263951e 0x3fca2d0c9390b23))) (q (q (w 0x25bc1d585a104c6 0x4fc0d681971546 0x4fe08080e90752 0x4fc131cb6d1205) (w 0x21cc6fa89cc827f 0x21ac6fa89948b9b 0xcdc04585cd0d96 0x10c1d585a11cb6)) (q (w 0x100429280f70752 0x6b455181971fe6 0x404074813f12de 0x6fc2da45cd84c6) (w 0x161442a47258986 0x270c4e681370bde 0x231c4d888731132 0x3fcc2c8866d0d96))))) (q (q (q (q (w 0x1ec1598b028f33 0x322430e8e448fb3 0x1dcc23b89f1161e 0x36dc6818b030eda) (w 0x1caa23bc5ef066e 0x23540c387c31b5e 0x1c6c3b8461d81fa 0x3ac1dd8129106b)) (q (w 0x1c2437b803f06f2 0xac430e80870de6 0x4cc3ec8477055a 0x212c07e85850262) (w 0x66419b88bb131a 0x26444ca89990bde 0x21ac4c98939111e 0x1b433683ab0f32))) (q (q (w 0x4fc7d280e90da6 0x6b4551841512de 0x4a613181010b9a 0x20404381050df9) (w 0x14ec6a681830f06 0x268c39381370a6e 0x1db446389b11132 0x333414e83bf0d96)) (q (w 0x1144232846b17ba 0x4144fb413f866e 0x353479585a50212 0x1dd43938a850306) (w 0x3f5a23bc1370eda 0x1d5424882b50116 0x86c30287350cd2 0xdf41bc8cd11d6a)))) (q (q (q (w 0x11dc1df83bb06e6 0x4dc54b882b1f12 0x231c4d888991346 0x142484382db0d96) (w 0x194409f859309ce 0xcdc2b48fa50756 0x4fc3658872827f 0x3f8c0d685911fe6)) (q (w 0x4a407481010756 0x4404411413f92de 0x3d342d282e9093e 0x1dd43f98a0f150a) (w 0x14dc1df87810ee2 0x333414e85ed0a76 0x11942358bdd0cc6 0x26344a8856908a2))) (q (q (w 0x2a1471285a2856b 0x3d32174c98b0eea 0x1edc29d8a0f0bf6 0x124434485a5144a) (w 0x1bfc33487d70fea 0x3344809821b0c0a 0xa741b9837d06f2 0xb6c17483bf0776)) (q (w 0x164c2738509210e 0x24e44c58337056a 0x263445d886b1332 0xeac7f1896f027e) (w 0x1b4c33685690ca2 0x174c09480e90202 0x86e1d580e8827f 0xab415883790ded))))))) (q (q (q (q (q (q (w 0x1ddc78983bf0776 0x1f7c7eb87bf0102 0x273409b849d1c7a 0x231c4d888731132) (w 0x3fcc19b8f8b0d96 0xad67d28fe30b22 0xcdc7ce83a911c9 0x266449c89951316)) (q (w 0x86c4b782b51fc6 0x4a40748569027e 0xad61d488d8827f 0x2ca209fc13f04c5) (w 0x22404180cf0a6e 0x299c18b85f50b46 0x2aac5df8a85050a 0x1db43b88775143e))) (q (q (w 0xba619b81fd077e 0x11940d68c7717f5 0x4fc2de8d3f0b26 0x215223bc1290202) (w 0x273419b849d1446 0x1b2c4e889431386 0x14dc7ee45859f16 0xeec35583790a76)) (q (w 0xab41588777141e 0x38f431c87bf0f6e 0x26544c585ef066e 0x21ac4cc89391322) (w 0xeac7f142ad8b0a 0x34fc2c98451055a 0x11dc4b781010b7a 0x15a40748129027e)))) (q (q (q (w 0x2c841f6412984c6 0x34fc2c385cf0752 0x4042dd911d0f2a 0x184474d413f81d2) (w 0x39ec1c4838b1af2 0x18ec1f983051842 0xab608085830b0e 0x294c158cbbf0ee1)) (q (w 0x25b42f788ff1d72 0x11de248865a87e7 0x2efc0c987e50b6a 0x17bc1548eb907e6) (w 0x23fc4b8896d032e 0x25ac49a89751fa6 0x17bc15883be8a77 0x26fc15487bd03fa))) (q (q (w 0x7c40f581ef135e 0x160c2c38aa3136e 0x27146ef882c8563 0x90c3a287868b0b) (w 0x97c0fd844107f2 0xa1423d847d0506 0x20a4250807d0cb2 0x17362f78bbe83f7)) (q (w 0x7f42e690470509 0x2bac587858503f6 0x1db43b88773143e 0x1c9459c8b73077e) (w 0x151420a80430a1a 0x7f473e827683f7 0x271444d83370b0b 0x225a2fac04313ae))))) (q (q (q (q (w 0x17322fdc871203e 0x1dc439385fb03fa 0x17ee19b8a530eda 0x227c764808b0e09) (w 0x17d415485fb10f2 0x1dc20fdc04303f6 0xcdc0fe8a530b9a 0x7ec4cc8991132a)) (q (w 0x14ec30d806d0562 0x3a415683a90086 0x7ee0808129027e 0x1f6250807d0ea5) (w 0xac64a2881b08de 0x210c44380fd04ed 0x17bc15887251672 0x2514551819703fa))) (q (q (w 0x7ec49f89411292 0xab41d480430a76 0x404094813f01d2 0x307c3c6881683f7) (w 0x1c9c74c45f58e4a 0x17d4441808b1a9a 0x2a8c0cb85ef0552 0x218c48588fb121e)) (q (w 0x7ec48189131212 0xab41d480430a76 0x404094813f01d2 0x17d6864886e83f7) (w 0xeac42f81af1025 0x65c2da8e351022 0x64c08085830bea 0x23ec0fe82b08beb)))) (q (q (q (w 0x65c2f785b51c6a 0x24fc4a08949128a 0x14ec0fd81930bea 0x4fc15685830086) (w 0x40407481290752 0x3f4c1f9897083f7 0x14dc54e42ad92ea 0xeec2d18f2b06f2)) (q (w 0x2f82158c7710f6e 0x1494208802d21ce 0x14a43e186a8805b 0xc5c07b80cf005a) (w 0xac45078a93218e 0xa7423782a3053e 0x269419b81fd05d2 0x232c4ad8875138a))) (q (q (w 0x11442b489d7136a 0x7f45df402d855a 0x26844fd87710563 0xba619b8f9d14a6) (w 0xba44d48b391f39 0x31dc0368569005a 0x17bc691402d855a 0x2414485890f07e7)) (q (w 0xab401689130823 0x164c02183e9194e 0x4042b48e310752 0x31dc094813f01d2) (w 0x6cc4d2402d83f6 0x36e4436453b90ea 0xb60fd802d211a 0x7cc2e387790fb5)))))) (q (q (q (q (q (w 0x27c458785d9185a 0x18e43da87b90542 0x7f44a285ef1c7a 0x164c0218451194e) (w 0x19b42b48e310752 0x31dc30d81010da6 0x25244a08935127e 0x23ec49d8ebd1276)) (q (w 0x4fc074802d10ce 0x262a016c1fb0252 0x22c72d41299f16 0xefc3b68a1f050a) (w 0x3dc13b41fb866e 0x3d4458688130a4a 0xcdc0fd829d054e 0x100430185e903ea))) (q (q (w 0x10c4b783ab1fe6 0x3e747e741fb8752 0x7ec0948ff3066e 0x347c2c5856912de) (w 0x404016838d15b6 0x98c07483a90086 0x7f485b827683f7 0xea402188991386)) (q (w 0x1b2c26942a1866e 0x10c19b83ab0542 0x7ec4b78ff30752 0x226a0fdc26301d2) (w 0xcdc17489c50b0a 0x22c56f42a18ad2 0x3b2444f82a91c7a 0x1042174c9d71352)))) (q (q (q (w 0xab41d582e90542 0xc141d480431642 0x16342c7856903f6 0xe3456d8d1f0b16) (w 0x7ee080802d01d2 0xa864d481a7113d 0xab648281a71105 0x4a40d38e592111)) (q (w 0x162c0fd80e90756 0x2b2a174c101005a 0x7f4154808b0b9a 0x10464d089a51122) (w 0x448444d81fd1461 0x2c8420881a72116 0xba418283a90086 0xeac74582a1055a))) (q (q (w 0x163c56d8d1f03f6 0x162c074838d0b1a 0x25120fdc101005a 0x15a418283ab145a) (w 0x24d41c6858d0b1e 0x10c080858b1276 0x24e407485910752 0xb601681fb11f6)) (q (w 0x7ee42a86cb1095 0xb6074839f0059 0x2b6c31d8e391731 0xab62a3831e8543) (w 0x2242174c2310f91 0x268c4d2882519a6 0x3a218fc98b10da 0x140c31944118752))))) (q (q (q (q (w 0x2f3423a893888a3 0x11d62378da50d3e 0x2344307866b1d7d 0x134e45285bd15ca) (w 0x311c0618475063d 0x3afc2948b75046a 0x10c3458609046e 0x3bb4759431f8396)) (q (w 0x23042aa8fd90f46 0x11d61c583891c22 0xc7c2de836715c9 0x11b410d84d308ea) (w 0x1b941c4838b08ca 0x11446e7859306e6 0x1a2c074856911e2 0x10c080802d055a))) (q (q (w 0x3a6c81342ad8822 0x189c7da8370863f 0xf340c68e210232 0x376c2708f6b10c2) (w 0x2a8c3598c450862 0x4fc34580e90a8e 0xb41568ded0b96 0x42945ab418d8202)) (q (w 0x18e44a244119276 0x11bc2088da5179a 0x2ba2208c529188e 0x24ec4d081fd214a) (w 0x198a228c46f120a 0x9c20844758c1e 0x3ea444344118bda 0x2f343df893910ce)))) (q (q (q (w 0x11bc6f884511452 0x104475f82350186 0x3f8c0e5847505d2 0x3a6c11b85290436) (w 0xe241c5846508da 0x373c2c983730dca 0x10c0c68c771c62 0x1a2c07485690752)) (q (w 0xb41568ded027e 0x4fe074839f0202 0x1acc30385bd04e1 0x1a2c1c68adb0a86) (w 0x4840c0889a831b 0x37c487290070d3e 0x9c07b8a5f08de 0x4bc0b281671bb6))) (q (q (w 0x2dd402183710756 0x189c74d83a905b6 0x15a40c68ded0c86 0x3d241968bd50c6e) (w 0x181c2c58e370bda 0x163c2a186b30c1a 0xe3456d8d1f0d16 0x16342c58c51073e)) (q (w 0x3a4016813f0b1e 0x2bf41d380278202 0x64c1b98fc4805b 0xa747068ddb1ffa) (w 0x35e46df8d1b060a 0xeb4021892521a6 0xefc1a2884081d3 0x4dc0c287270eda)))))))) (q (q (q (q (q (q (q (w 0xebc4428ffd0332 0x2a8c074892b0552 0x249408085870b06 0x21944978917123e) (w 0x9c01683ad0086 0xfcc49540e980da 0x249c7188593194e 0x248463b911d0366)) (q (w 0x15a41d6804301d2 0x249401680270202 0x219448b892f1236 0x8047ea40e980da) (w 0x404074858b1242 0x1b4497802d004e 0x9c1d08027074e 0x22147fe8b02805b))) (q (q (w 0x24ac07b81150552 0xcb43068ddb21c2 0x2aa4551873d0d66 0x3a648b89250d16) (w 0xa747fe823d1665 0x117c5ee83af0c62 0x2ed41548c2e822b 0xdcc37281151256)) (q (w 0x6cc7188dcf0b26 0x3a44908c77223a 0x245c345856910ca 0xf441d6804300da) (w 0x3a6080802d004e 0x150c5ea8d6d1ad1 0x1a2c2c78fbf1a3e 0x1b41e880e9124a)))) (q (q (q (w 0xe84080802d004e 0x1392013c027074e 0xb60138c611c62 0xa7403b81f50535) (w 0x1d9c1df8187062e 0x2162036c777148a 0xeb402140e981fe 0x2e8a08ac08b0203)) (q (w 0xe9444e41219146 0x59662f86e6827f 0x1f420b3cab91afd 0x2794441418198ba) (w 0xeac0e4418d9966 0x86e18d8a728403 0x2ef2156cec711f1 0x7f43b043058b96))) (q (q (w 0x2eec3478fe88637 0x1a3c1188ff887a3 0x183413986b30d72 0x4ee7738f210276) (w 0xfce31f8f450ccd 0x1a02208c3b10085 0x1a3427e86b71766 0x134e55e851688a3)) (q (w 0xc145518ba30275 0x160c2c38bbb0b96 0x1834551413b8d16 0x4ec2a38ee70d66) (w 0x3804445413b8d16 0x242a272c96311fe 0x16164bf88971c02 0x164625d865d1841))))) (q (q (q (q (w 0x17360c18a051ba5 0x61a2facef31041 0x9942fe45fb80f6 0x61a30ec65b0cb2) (w 0x439c541463380f2 0x19ae679847c8c73 0x14e629c853d0f05 0x251a183c30706a1)) (q (w 0x2a1c2d3453d874a 0x1c264f981848e0b 0x16d23a2c08f0919 0x31944c247539e4e) (w 0x1d8608b88ec8eab 0x364a3c0c3a71221 0x1e1e35c86b70c1a 0x18523c6c08b08f9))) (q (q (w 0x3c641df47999bb6 0x1f7e7a181868f7b 0x6e442c47f380f2 0x217e80a8f7c9023) (w 0x13de27b80c71651 0x20d652988350255 0x144011821f1b61 0x6141428283019a)) (q (w 0xbcc5228707030e 0x8c02886fc90db 0x6141428283019a 0x22c3938a1f1efa) (w 0x228e306866890df 0x300a45bc6970245 0x17f2472c8a504e6 0x21b41de45fd844e)))) (q (q (q (w 0x60a436c777077e 0x31e07c812b018e 0x14f207cc5ed1eb5 0x68442c453d9022) (w 0x31ba29ec53d113a 0x742408c5b119d6 0x162c4ee48ed8292 0x27741c98b1691e3)) (q (w 0x14f44d381931022 0x23c42d948119376 0x14f44d381931022 0x20bc0ce813e9023) (w 0x4fa408c8591022 0x3c7a09fc81120c2 0x1c9463748118b16 0x23c443b49a38b62))) (q (q (w 0x4fc4a388590356 0x4022478c53d134e 0x277437589af871a 0x16cc71a89b38a0a) (w 0x20bc43b89a311e2 0x67c0da81ab113a 0x269c09f894710b2 0x4fe4dd81930a7a)) (q (w 0x1c12478c3ab1139 0xeac8044705893a 0x265c39888589347 0x26144d1889d027e) (w 0x4844ed49b7934e 0x11ec74f89d51816 0x1c9c5078a8d0eda 0x1ec2fd872b0e5a)))))) (q (q (q (q (q (w 0x20bc29489bb12e6 0x11147c2412181fe 0x1db45a98bac937f 0xd143958727141e) (w 0x144c2b189969387 0xd144e18cfd19fe 0x4844df8ba313b6 0x20bc4a3885901fe)) (q (w 0x27742d981c3038a 0x14a409f8985136e 0x28fc21d89a3113a 0x42ea090c9b31376) (w 0x26de4dd8b9d0a8e 0x61c03b848d0899 0xfb42148a3f027e 0x33e24dfc9bb08c2))) (q (q (w 0x1cac3938a0f0eda 0x27363b68cfa9387 0xeb45868f8311e5 0x279609f83bf053a) (w 0x1bac2c0838d1259 0x168c342845509ea 0x283c54286a90b4e 0x24444f287710eea)) (q (w 0xd144e189bf01fa 0x57409f895d1372 0x1b4c4d1889d0a52 0x10544ed89b7134e) (w 0x118442c89b307da 0x160609089bb1a4e 0x4b400d804b09ed 0x1c7c53881830256)))) (q (q (q (w 0x384c4018455148a 0xcec07e86a9144a 0xe8437589110d0a 0x21642c089470726) (w 0x349c23083ed082a 0x25744dc89bb13b6 0x26cc294813f119e 0x26dc4d389a3113a)) (q (w 0x26bc37645818242 0x26ec2c0854308c2 0xe7c4a341218242 0x48609089dc8b03) (w 0x2a842d3849d12e5 0x41ac3ba89c7150a 0x21644ea834514a6 0x26ec1f68d11085e))) (q (q (w 0x269c4ed85810a52 0x23cc4dd8b9d0a86 0x1f7a2c0ce2f0752 0x22c5818a7f1f42) (w 0x122448889730216 0xe7c4a382a9074e 0x10a44ea8581130a 0x38bc1f68d11085e)) (q (w 0x26e44dd83a911e6 0xd64369813f119e 0xefc7cf83bc8b03 0x1c9c3a7876d050a) (w 0x22c0c28a6f0e5a 0x16047c2492d8552 0x268c44e89dd071a 0x4864d9812102ba))))) (q (q (q (q (w 0x40222c0c1e90c31 0x35d437541218242 0xe341288371074e 0x44804815313ba) (w 0x4860908f85135f 0x13d417d84a31899 0x169c2d185f70dae 0x283c54286ab0d52)) (q (w 0x294c41a87710eea 0x265a17dc2a9068a 0x18c411e8a6f0aca 0x10ec09f861f139e) (w 0xd9436844f58c6e 0xa0c0c286230aca 0x1f8c3838a4510de 0x257427a86590fda))) (q (q (w 0x13d623d813f119e 0x15044dd85472179 0x1a243ae82d68bef 0x20d417780cb0c3f) (w 0x24440818f770a26 0x33f480486cf074e 0x4fc1b9834517fa 0x1bac4c289db10b2)) (q (w 0x1b4c2948b9d0a96 0x34444ea850509ce 0x140c4cb89bb07ce 0x2f340908fb28197) (w 0xaa437583730a52 0x14f44cb85050a06 0x269c0658cba85df 0x140c1f3865105de)))) (q (q (q (w 0x2d547c240cb8a0a 0x141428180cb13aa 0xbbe1c08ed68197 0x120a273c52b1309) (w 0x3c542df448388ba 0xe241c58c211c12 0x434c25f8e390972 0x20bc4ea863b1e7e)) (q (w 0x26ec14e82a70552 0x12fe8048f8513ba 0x15c4295c38d10ed 0x124426285a51c72) (w 0x14fc2d1453d9376 0x341472b856913b6 0x3cfc16182bf1c12 0x1d5229ec63b0a7a))) (q (q (w 0x1b46294859b217e 0x1bc2f483ab017d 0xfb42c983fd0c0e 0xe2c3748d310d2e) (w 0x42fc4c2406f8c86 0x37e205fc5290a5e 0x11344dd859b00de 0x164231862f0b7e)) (q (w 0x190c80482490c62 0x1232037cf8513ba 0x218403883fd0166 0x1bb434e858b1546) (w 0x16fc1d4806f134e 0x164231844d0c5e 0xe2c321863104f2 0x40244dd81ed0492))))))) (q (q (q (q (w 0x227202cc9dd1f0a 0x4fc398806f9346 0x20f41f64071932e 0x18242f28b3b0456) (w 0x14545008d288167 0x17a448883ef0206 0xcb4115834b128e 0x182405986b51ca2)) (q (w 0x21645d189a70a52 0x2ce4dd8543130a 0xeb43df84991221 0x6e42b888f30b46) (w 0xe544a388770196 0xdcc0598e09071e 0x140c3758cef132e 0xfb44d388590a0a))) (q (q (w 0x2ce4dd85291746 0x27a45518aa10a9d 0x9e64dd86990dce 0x227459380a11a8d) (w 0x2a8443b898517ce 0x14a44f48d1f132e 0x28678383e11376 0x6cc2b882a91799)) (q (w 0x2b8c4a3887711e6 0x118e1b98cd5071a 0x10bc24cc4290911 0x118c37646d78166) (w 0x28424c80b288c7 0x18c4124846313d2 0x28648889bb0a52 0x2ce3958a931da1)))) (q (q (w 0x3442231c6410dad 0x27543048a770956 0x395c05082491c12 0x40244dd84630c62) (w 0x2e8c03889a68143 0x26ec2a1898510b2 0x111484f80a080e3 0xe62050c99700e2)) (q (w 0x33bc1b483c502d2 0x2a8c71785b308e2 0x9e405089a702b2 0xf9c22286411e0e) (w 0x1c64dd807107c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,1053922586415644778),(18,886463599420017561080559157320),(19,133605495595214),(22,8486497688185728516296),(32,954875282531164297),(33,1425454),(34,1040449725517127830),(44,1089985470845526130),(54,8782716688776668839248514517295126),(55,16241279006),(56,626472924439956034361094692978),(58,515044717463179285298995609736),(62,34155991682691367767949329),(77,932356186829086859),(82,927837191354318991),(83,117659959279767),(89,10588822942266880737311),(92,435806883542358030672054009992),(93,6288141257870824840332470433357874),(95,4908925025725309231915586382733401),(99,708186330525489717430808944659),(101,76473487292155195501846575),(104,562165413741641321675455296180960576946210),(116,1089933787825168407),(121,544757697290793402271590924428),(124,113647623771502378138214455),(125,1139547609419407541),(128,1499182),(138,100610615795727),(141,1121529362552316105),(143,76473487400253687496032457),(144,1089992070666625138),(145,1121530463808970968),(148,15705309280),(154,85765866643483),(156,105563720744993),(157,9335174031211086225629),(158,927808049665204302),(159,16241279009),(160,711654509138894875),(166,1825580289944514897476308764278790),(167,15033172027),(171,102265185861787),(172,1026944424327389391),(173,102265185853575),(178,76473745668184817652138193),(179,76473745663681218024734920),(187,66497856824778177679360139),(192,1616822506151526422),(198,117659959279639),(203,9335079445721964552407),(212,86871888756769),(214,1917157),(219,123158188392481),(224,1026942225236975816),(232,282270278373146871828672757766),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,74962367019223544285446278),(249,194621209395299),(252,118071179614531193319503968690908673177191760875039581545097805846),(253,1916952),(255,128658296324187),(256,864793943598137488),(257,10847144907794660253702),(258,1058472916629209118),(264,819750800968704134),(265,1035929631336022183),(266,1035923583082487942),(267,128106460790951),(268,1035927981531652230),(269,102266997989522),(283,136905573990569),(288,2920931929297993432087000225538080),(289,10994736881380184383498),(290,1139539913509036205),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(305,15704965174),(312,75264635376617605148704950),(315,195611453197918226425913270294),(326,71335294263840300300902575),(327,72846304000435343800713398),(336,76473708761182573486997692),(338,13577348635934796931113),(342,4665414777546452971113285337604128),(343,11806208971389213605905),(344,1042418959786412277015595376687),(346,102816551452718),(357,1080969475564880016),(358,1013428677374107799),(363,11289920815357093109778),(370,837769598330101906),(371,1089971177462849682),(372,76473745663680668939722921),(375,96718677764131256539545629),(378,8560329705972183711912),(381,1349350272047792569611518550783156927389179926),(386,1085492319867273425),(387,1103487474238668968),(388,1121523863249158325),(397,31131869222130632009891854),(399,76473745663674068514472104),(400,75264598474127207284015278),(420,139104932995265),(425,136352328261814),(426,11806208971939372072977),(427,136352328261805),(443,9187577560622870315189),(445,123617277192009961460531234),(447,112736502093620529255030818),(449,2515266397298923014271456770277404),(450,7084400972808057208860),(462,9039899997201130422428),(480,75264192600716640590979254),(483,8634116676221453066444),(485,68916926151810173283926151),(486,9187577545776375972001),(488,616567590220394194411441193128),(491,188030850195478),(495,14794739153262386675778),(505,1085496716772851885),(506,34155991763778153507848224),(507,12027736546106405347334),(508,12027736550504451858438),(514,8892398125847945208020),(520,1302574),(521,1035947225669755014),(523,12027736550505055838214),(525,891425031574052344718489354278),(534,4464634531228745654297),(545,12175328519691929477130),(552,616567589962094740832135856296),(553,13245271208861257801798),(556,1855518784363036704),(557,124523344331401877609070604),(564,2028466291749516073564784185065478),(567,1080969473349263407),(570,1121528814205796521),(571,1657439569421598768),(577,114912589373578),(598,1026937277300465809),(607,1089933786348920879),(613,8265082710607321956496),(617,1292580927314640918),(620,12470512453668838203410),(622,68917073721254765286047891),(626,4340945741489597362302450498011150),(627,8929187964674353340501),(634,454657453868547356229094253940381680132110),(635,16617236399593237087901235419493253126),(640,1139547611231781084),(654,10551929453568162258970),(661,9335142476323255894044),(668,123314123386405014953541657),(669,8855446047466539458593),(670,3925275560910749177731837655266125617740120089),(673,1121521666105204940),(680,136354476007638),(682,819754099772031030),(683,3579082724901046706193),(698,139104060145757),(699,123315045737123898500644930),(700,123314123386407213708361757),(703,9335151511563211866284),(704,1117024664621220021),(706,4665484102188652763256395961466894),(712,72846451650959024357777614),(714,7969961829223347151006),(715,34156139337730741036646417),(720,15705047104),(732,16242262243),(734,15705358563),(735,16242229475),(736,136355885244595),(737,29922832695026112912244742),(739,13429788191944845393964),(742,86445058993852977741291542),(749,31435871654537908059422734),(752,130305752514731),(753,9150666051479267909830),(757,73450914551752541345202310),(760,118211593429015),(762,7895918111459421577231),(763,76473487373226592777724018),(764,118211527385238),(765,10551893412126692392977),(766,297137347494716231541116469282),(767,1067478470845169864),(777,626472924476808986263375249577),(778,1080992019110232232),(779,623996742093032377856596467912),(780,1117024664621220008),(782,500915584819723041118006952914951292125218),(783,307044495029234019142147137554),(793,10551749296938616537105),(796,8523368657784717566090),(804,1121528812594897041),(805,1080994218401956011),(806,9298244509316563935374),(807,1135039063399170220),(816,8265069165717538734161),(821,100953275899579284265820174),(823,931039112868091513011654033446),(824,1819518576525467666),(835,13872496542212319518776),(836,13724936101522781667380),(845,72544293924475519219761333),(846,9335169527061367193780),(847,1080977169931051089),(848,1135043461982617780),(856,8929151952371149299727),(872,599234011929359037098600702041),(878,7627097172625338603273428251639856),(887,9187564041576979857568),(889,14351864145614343323654),(890,8671005660219421343883),(891,14315123789751604543522),(892,2312442300355490579888528234397714),(893,14942159955973048975366),(894,15089733908562725388294),(895,15089887040847405711394),(896,4340945734233459909459250740641806),(897,3023169),(898,11843318655411645177888),(899,3547439),(900,1445673074652561422),(902,3318029),(903,3481873),(904,3514641),(905,3547409),(907,3318037),(909,3449113),(910,3514649),(911,3547417),(912,1292558934397468686),(913,3416349),(914,1013428676904345745),(915,3383583),(919,963869287847886934),(920,3579078225696647274521),(921,14499591230488700059682),(922,14647165183078376472610),(923,14794739135668052885538),(924,3187043),(925,3187015),(926,1139547611231617208),(928,1139544862318362829),(929,3186987),(930,936862535235281035),(933,19647258394225192691089440),(935,3481903),(937,8892344074954157195424),(938,1089994269488201817),(939,3186995),(941,1121528814205788361),(943,2892087),(944,972895730905047175),(947,3547447),(948,9335137998013738647697),(949,972895730301067431),(955,3547457),(956,3252579),(957,36574286156395326617550880),(958,827043686533867342118183862342),(959,3252585),(960,133053457252406),(961,15052993570294320398402),(962,3318087),(963,75264524628593670587252920),(964,1035908187906162790),(966,12322785372643577421855),(969,1089951383434608754),(970,8966180598543021744334),(972,8855486620552029077654),(973,3514703),(976,113808983597127),(977,927840490828922958),(979,3514711),(981,3383643),(982,86447346507248549999083611),(984,9150593985088197378198),(985,1080944184179867760),(989,8966090515553747280019),(990,5131915129334377353029298560565280),(992,136355885326525),(993,4316799350066922192914),(996,76473745663680668939780273),(997,1121528812326559913),(998,31435871654542306642878486),(1001,2271889873848535090615370251567138),(1002,1090000867430719627),(1004,279798327561762279809043578897),(1006,1085496717980852429),(1007,14508844018487257410486286),(1008,3579064710499651502097),(1011,614091710584585833374241325254),(1012,623993417178057513059625566343),(1017,14508844018487257410486289),(1019,1094498417932353582),(1021,1008911882129981473),(1022,1139540462862295211),(1026,122408203798455938494070850),(1027,1013428677374484683),(1028,8634044614779057307849),(1029,7464483870335431241857682461565031),(1030,1612416766616289350),(1032,9335079445719749492893),(1034,936862535436583047),(1053,80273610948632),(1071,279803768576604364068803043350),(1072,9335174022963675136160),(1078,71946493676246668789299004826024402958),(1079,8377647825138995449960361045000223),(1085,8486322008206566809616),(1087,1040450275608019079),(1088,9335151509361906786461),(1098,1116994968142667834),(1105,1121528812326690992),(1106,1121528814205984976),(1108,819735405792378934),(1110,102264380407942),(1112,864771402066083904),(1115,9335174030110903435477),(1116,14315123807345938333762),(1118,80273610948698),(1120,9335061411529963667552),(1121,7822338331537795268742),(1122,571996610281023758743960379530),(1124,9187577560622870315190),(1126,851282596369686674),(1128,1026919683100868776),(1130,16926990841650492131713038),(1131,1134987379708313724),(1133,1139544312226742453),(1134,72846340947973834312122568),(1138,1121528813870252205),(1139,1612416774937829414),(1140,7626800096939443895885715120914528),(1141,972895730300936330),(1142,2312420019852856447709170228224006),(1143,626472622208501129055070486728),(1144,133053457252382),(1146,12214837302),(1147,1044962121035997319),(1166,8265105217604838694970),(1174,1382800026555699317580573137118768429172752410),(1207,15705161806),(1233,1982623),(1239,1090000317205160075),(1249,710654055225011279457386168352),(1254,1020139065046356348182167224352),(1257,2064618),(1262,2064626),(1264,8264925050529462878257),(1265,864786793550454801),(1267,136354476007629),(1268,125359158403281),(1269,113813011112078),(1270,1085492868750647441),(1271,11142049619144025038865),(1272,3383655),(1274,1445673074652561430),(1276,1364647868610920486),(1277,9150621011627119288416),(1278,1117019166458298457),(1279,8486047271590759768153),(1281,1117024664016519257),(1283,6420237140058287759494),(1284,1058459725644046478),(1285,1589806406348177440),(1286,1292568830941724704),(1287,3449209),(1288,3088705),(1289,1445722008624889912),(1290,36574286156377732283760672),(1291,3088753),(1292,8264979067335235330075),(1293,1117015867454554321),(1294,1094503917638443206),(1295,3383599),(1297,299615645461932312132019552281),(1298,36574286124865180886564896),(1299,12987485162342346924063),(1301,2892063),(1303,3088695),(1305,36573843430029008950460454),(1306,36574286196931022469922886),(1307,3481959),(1308,136354475982937),(1309,1080963973643771961),(1310,972895730972352647),(1312,8412692695292820635790),(1313,3023207),(1314,3547423),(1315,596758434229898198144056254608),(1316,2515288693821595256373964144181282),(1317,11142297321521979711530),(1318,1022419930287661190),(1319,71635164107590728847581198),(1320,136354474958935),(1321,11806425149669892284448),(1322,1080949679992873053),(1323,2482463),(1324,1089989317391147143),(1325,1523819),(1326,10551947470165694996494),(1327,1008911880251637793),(1328,1094477525801844870),(1329,932354531118497878),(1330,1013423728900579470),(1331,11437526296992653131814),(1332,9298276039463032791218),(1333,34156139369264188121284678),(1334,72846267160992591470190726),(1335,14508844018487257410519054),(1336,10551974489564368805902),(1338,139104596893867),(1339,1139543212648366288),(1340,1139543212648120490),(1341,8523422700980246069390),(1342,1139547611231568050),(1343,19647258394216945615552526),(1344,1085491219751624864),(1345,8523368657784717525126),(1346,3514721),(1347,2892097),(1348,1445708812874547232),(1349,29319845686888028388589600),(1350,3481935),(1351,1085491219751575712),(1352,24181431311148993462222862),(1353,3449143),(1354,15532703475857474396182),(1356,2064570),(1357,707150362641645626),(1359,9335079445721628926112),(1360,1040449725382910154),(1361,1139536065151606984),(1362,819734299099193360),(1363,1445681871819423758),(1365,3383607),(1366,36574286156372784414244886),(1367,1445722008624758840),(1368,11843201539279130247199),(1369,19647073926779507122053142),(1370,2810167),(1372,16980418780),(1373,3449175),(1375,26599578080260235488083990),(1376,3383639),(1377,3088727),(1378,26296202859679909463449626),(1379,151046518514938761147261861910),(1380,1292563332980850710),(1382,14508844000472858901004302),(1383,9150548936445525671993),(1384,40546382714877364928629657437309501462),(1385,3514655),(1386,1117024664621293736),(1387,9150593972441799458873),(1388,1932097572630560800),(1389,16980418748),(1390,16309330098),(1392,7084265876919165763648),(1394,1139547611231699122),(1395,1094504467595583658),(1396,19647258394225192422604814),(1397,3383631),(1398,1044962120431968425),(1399,1508763056686546982),(1400,1139547611231748312),(1401,2744607),(1402,62871780463815627174445190),(1403,1085494517078286505),(1404,2941271),(1405,255042247670909137507758366745),(1406,1917114),(1407,2515308503280075497716417898545186),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1410,72846340956976084891861126),(1411,132505111175335),(1412,9150670557827942449320),(1413,16711983288),(1414,132505715417264),(1415,3481969),(1416,74962034905761082764812448),(1417,2150183023526277184971203076702218),(1418,129206173802669),(1419,1139536064614637756),(1420,114363102478351),(1421,1040445877024571527),(1422,963883576465236046),(1423,1139543211440201929),(1425,1035877396009836583),(1426,1035927975893524519),(1427,1058460275534192779),(1429,2028404384168011861222355525255174),(1430,1693488165703065656),(1431,6862832853051513225232),(1432,13872496542762679066649),(1433,19647258394225192691040270),(1434,936862532081139847),(1435,4464580488031405129753),(1436,136352327213111),(1437,1121523315976560841),(1438,1085492868750647503),(1439,13872496542762075086873),(1440,13208332681418425950255),(1441,139104060145781),(1442,129207784038539),(1444,96718529974000387191210001),(1445,13872496541113814548536),(1446,1139543212648317098),(1447,1067478470241165512),(1448,299615645646426766220542205984),(1450,1139544862318485724),(1452,279794095952431733781381193750),(1453,19647258430258388293386262),(1454,139104060407989),(1455,225319595993957697289051152398),(1456,1085481323139809415),(1457,911200341589544643311241584688),(1458,1085497268072218825),(1459,76473561092630749182853276),(1460,1693488158186602552),(1461,1085491220020134095),(1463,1139544860908855483),(1464,76473745596111829109014685),(1465,1080959577744744497),(1466,8855301948225745174700),(1467,136905573990505),(1468,3023191),(1470,1040445877025054862),(1471,16175112400),(1472,8486470663288824971407),(1473,73450730012249808406995078),(1474,1013428127551529110),(1475,68917073721254765286482070),(1476,3449191),(1477,1040449725315760270),(1478,118211594215559),(1479,8412710711340798935190),(1480,8412710711340798976150),(1481,1085485721589465289),(1482,118211594494102),(1483,1049462423001170121),(1484,74962293209726508034818248),(1485,1103507267595632840),(1486,1026944424662982860),(1487,7084401006900703273116),(1488,968389382498336903),(1489,1121521666642092236),(1490,1026940026280837319),(1491,71333707672649395509747776),(1492,1697914241036337190),(1493,16242262202),(1494,13872496542762007986201),(1495,8302025742199469367447),(1496,136903694032953),(1498,9187577558973267247304),(1499,1085491219147604166),(1500,11437373169657520209951),(1501,1099011914909532372),(1502,1085492869623087313),(1503,1042418959786412277015595376678),(1504,579412764798963876194101182602),(1505,1094498966211584147),(1506,123709823721632),(1507,139104060383445),(1508,133604757094517),(1509,963886330949066886),(1510,29319845722916825407553568),(1512,133605831188693),(1513,12986944727638752886809),(1515,8855486620551492485288),(1516,1400655221998616608),(1517,4612122915974116999197),(1521,8966158070098450620623),(1522,2398346971400487747601),(1523,29319808829440772280672285),(1524,3579078226246335963158),(1525,10551929440923711389721),(1526,1013430876196315281),(1527,255035295351214087569393582094),(1528,127007620407462),(1529,1099011915513651410),(1530,16926990841650492131688462),(1531,8671005660219488985293),(1532,11806479192865420607517),(1533,626472622171585122908642083016),(1534,36574286084320138514333728),(1535,8855450584058294812829),(1536,9335137998014275797193),(1537,1121528813870252208),(1538,1544788004408262688),(1539,29319698144468883111936022),(1540,36574175493945280184918033),(1542,1292586425275514912),(1543,29319698112917294823981070),(1544,34156139261156903793066016),(1545,19647221536757595215470614),(1546,131953878524016),(1547,1139539913509298381),(1548,1099011914909311159),(1549,1116992769119412278),(1550,16926990841650492131721238),(1551,136351656190009),(1552,1062978719843991756),(1553,1094503917571096746),(1554,8412692694743064821902),(1555,8412683685340961161351),(1556,26599578134303431016497166),(1557,29319698112917294823981078),(1560,1085494518957400233),(1561,12987052816778052313120),(1562,102266796220470),(1563,76473745663680668939780263),(1565,1445681871819456526),(1566,571983915489858026226276548746),(1567,2292152473388800892537029227970585),(1568,75264524642109967430238414),(1569,123615100291544634567647238),(1571,4868332964280764831693917704011823),(1572,7261706826296608980219839304622159),(1573,8892389116998885998797),(1574,2515308503280075497729613917339700),(1575,76473524289237686672859340),(1577,1044962120432033961),(1578,1914087023150120998),(1580,130307229155533),(1581,1139544312227045589),(1583,9187577559523492823249),(1584,8486475169637500305608),(1585,122407096840658888262115334),(1586,1089994262777110615),(1587,118761685926023),(1588,113813010128967),(1589,114363102478471),(1590,1139543212648243401),(1591,1026944424931295389),(1592,118211593576519),(1593,8412728726288929980573),(1594,74961665925842512922607814),(1595,123160135016604),(1596,1121528812863414441),(1597,9150598488137800417440),(1598,299615645461891771489036132384),(1599,111225344855148633803726895),(1600,9298276039463033012434),(1601,5050921702712394336472547949453512),(1602,1121520017039089872),(1603,132506990280809),(1604,13208413754460270772294),(1605,1121523315976634537),(1606,1139540463198052540),(1607,9335151509363786260680),(1608,9187577560622870356153),(1609,1121523315976364201),(1610,1121529913046130869),(1611,7896134317234737184967),(1612,279805884750272098667825020966),(1613,851278747542053002),(1614,1040450275608510671),(1615,73450914556265487358607560),(1616,8892344068353730928655),(1618,96718234826095207838384153),(1620,133605831155925),(1621,86441553801710807428620317),(1622,133605831123122),(1623,24181431311140196295327758),(1624,255041945144283802426570653710),(1626,1094503917571219669),(1627,119311374639250),(1628,1053956675907190982),(1629,9335151511563212128460),(1630,139102986313901),(1631,9187573055923462873301),(1632,1292595222710714416),(1633,14564352151),(1634,123708816728209),(1635,1053937981860438159),(1636,1445722007819452472),(1637,76171292834334579537576138),(1638,596758433233301074223644999712),(1639,117651435413527),(1640,1139544862318100653),(1642,1139540462862344379),(1643,139102986346675),(1644,57126209611323005865492512),(1645,1121529913046376658),(1646,26599578134303431016529945),(1647,1589872377649922080),(1648,100059853537310),(1649,8486479672687237652682),(1650,7084346957107501006992),(1651,1139544860908757149),(1652,70730646913614396473835720),(1653,1013428676904624273),(1654,1139544860908806301),(1655,1139539913106604205),(1656,1094498968695120058),(1658,12618009843415447429145),(1659,9335137998015013961932),(1662,849303339624973870246088081440),(1664,626472924366164552817562976456),(1665,34155991687204313848217632),(1666,1139543212648267957),(1667,1044962122311000233),(1668,118211594018951),(1669,1085496716772876464),(1670,1062978719844114637),(1671,9335174030106943537182),(1672,9335137998015148269772),(1673,1139547609419653289),(1674,8892357587952868188320),(1675,1117027412326662344),(1676,1085496717980688557),(1677,9335137998014946812064),(1678,1121529913046163637),(1679,1139536064882999453),(1680,1058460275534569670),(1682,1139543210836074669),(1685,9039994594235594236111),(1687,117659959222411),(1688,1139539913106481325),(1689,1053956125748215946),(1690,132506990485703),(1691,132506990485680),(1692,1441249191900151840),(1693,623996742166823858302160109778),(1694,1094504467595583690),(1695,1139544311555875029),(1696,1139544311555596466),(1697,1139544311555612853),(1698,6775144348107096136484854834585618),(1702,10551947455322220896270),(1703,623996742166823858300951838766),(1704,968388282986668167),(1705,851282595832750218),(1706,1504313881341321230),(1707,1139544311555645621),(1708,127008761258150),(1709,1067481768171782315),(1710,1135043461982617789),(1711,76473524293741835720483018),(1712,1139547609687875765),(1714,14462706746241732370438),(1715,1090003616613032137),(1716,837768498281513018),(1717,1026942225639629000),(1719,1139540462862180509),(1720,1085481323207401670),(1721,9335174030111171870889),(1722,1103514961828012178),(1723,851275998628765834),(1724,76473450479742294387597524),(1725,1932159145617358880),(1726,571996609764109550677863374870),(1728,1139544862318485692),(1729,8670996651920655474888),(1730,5050921703014810272329389951074478),(1731,8670987639222433071242),(1732,9335169526511208620205),(1733,9335174029561080512725),(1734,10551785325185745502233),(1735,123159866687693),(1736,1121529911972421813),(1738,1139539913509134509),(1739,8707921672962181816519),(1740,1139544861915488429),(1741,67707778714526292569571424),(1742,98416425255046),(1743,1089989871509561545),(1744,114363102224523),(1745,1058470171206344843),(1746,85771571437601),(1747,747805852612901954708832616486),(1748,10551929453568162258958),(1749,9335174031210683621561),(1750,8966135548799832473746),(1753,968361341193633882),(1754,8523413684433464967302),(1755,11807033199941621514272),(1757,968391031765778567),(1758,1040445877024710791),(1760,1040450824827379878),(1761,968361341193633816),(1762,1040455773166624934),(1763,5387070839943407804471),(1764,1612398074918617126),(1765,8523422700980582056135),(1766,69823804979453883109982342),(1767,9335151502765642449052),(1768,8855274904080005603375),(1770,11031603344631304355874),(1771,279794095952418218034696757270),(1772,8412692696942356586638),(1773,128107534688406),(1774,1445686270402904102),(1776,127008760782983),(1777,1040450275608436886),(1778,1053960524197863574),(1779,8486511180284925698087),(1780,75264487744115471537578184),(1781,76473081513331774044364999),(1782,9335174031210683580598),(1783,129207784546474),(1784,927828394320977935),(1787,12617969311018801094687),(1788,9335169527061300076717),(1789,12987070831177165439005),(1790,160949132097932079029763121166),(1791,1085496717980573866),(1792,26296202859679909463449614),(1793,12322934001327489499150),(1794,837722860897443871),(1795,7600923336362504347663),(1796,1089970077414260850),(1797,9298276039463032750258),(1798,12281397278),(1799,9150670557278186635437),(1800,864790096045736000),(1801,36574286124867380446691360),(1802,711654513434615946),(1803,1094503917571063974),(1804,8486466157489234174016),(1805,1094503917638443174),(1806,1860043827621675046),(1807,121510397894802),(1808,1139547611231781052),(1809,837701420219359255),(1811,8892375604000980631728),(1812,36574175471427282584936465),(1813,29319845682389375690997777),(1814,1139543212648366256),(1815,1139539913106628796),(1817,7969961829223346978962),(1818,1026944424327389329),(1820,9335115476167445512380),(1821,1085497268139139241),(1822,12987016787981905813536),(1823,16912728094),(1824,1013431425616298014),(1825,1094498969366208720),(1826,13577348635934797389872),(1827,111225640025577860217970735),(1828,1085494518957547689),(1829,16241639454),(1830,8966144564796388343986),(1831,1121528814205984944),(1833,819741997962567710),(1834,12483543070),(1835,1139547610761617589),(1837,15704768542),(1838,8892294512816187121750),(1839,86867928686625),(1840,8892357587952868196564),(1841,9187505488733570433170),(1842,68917073743778261719703712),(1843,8412728725739174199456),(1844,1134993974026280990),(1845,86871888371745),(1846,1094503917571219657),(1847,7600878300365559554063),(1848,29319845686888028388589597),(1849,837769590141607959),(1850,7896161342680993431751),(1851,108202698242195238399959087),(1852,114912791191690),(1855,16175112368),(1856,9150666051479267508390),(1857,8855473083357954695207),(1858,8707921672960638042284),(1859,73450951463264431780536494),(1860,123155906691105),(1862,9298240006262598221958),(1863,9150675058121249792105),(1864,927784408554151967),(1865,711635267551420446),(1866,9335169527061702738093),(1869,124806650757288),(1870,1026919682631073959),(1871,8929151952371149840465),(1872,1117010367546597430),(1873,13872496542763753201720),(1874,123615100178952994481725446),(1875,1139547609755197624),(1877,13208413754460270772262),(1878,8486430102296889712670),(1880,1121521114201645228),(1882,1053941280395296874),(1883,1026919682631098536),(1884,8486430115490425069607),(1885,9335079445721628868768),(1887,1139547611231748280),(1888,255032272593907155633241767950),(1889,4316911943906366947368),(1890,10552240204141474078734),(1892,9150620988537844391975),(1893,1085495067438088337),(1894,12322780866295170981919),(1895,100949106358957323512569887),(1896,11437373169657520111647),(1897,7969961829223145488518),(1898,72544035498842526474166311),(1899,11806425149670160719904),(1900,123158188507169),(1901,11806208974138932191257),(1902,11437247068317056942099),(1903,9187311814154826997899),(1904,8265069139324829949967),(1905,23878056036510077672480790),(1906,2398328957001978265617),(1907,16711983320),(1908,837769598330101899),(1909,1035914782559445025),(1911,12322888959833724805134),(1912,10551749296938616569873),(1915,76473524262212790373720271),(1916,963817603619627039),(1917,76473598089726430331855014),(1918,1040445877024596103),(1920,1121530463808970936),(1921,8744815151213861757070),(1922,1085497267669303441),(1923,1139539912234213546),(1924,1085496716705767594),(1925,8412728726285708402833),(1926,13577312602188029632529),(1927,1094498968627724434),(1928,75264598474125008059506897),(1929,117570471175457090184601610),(1930,9335137998015349260457),(1931,1139543208688459933),(1932,794833976715789493584905240608),(1933,1022632166377712273343293677590),(1934,8412728728488490205391),(1937,1139543212648267893),(1938,1139547611231649980),(1939,1085489020795486384),(1940,59822521789457141373682874577469112358),(1942,9187505493131415257245),(1943,14362820694),(1944,9335137999114659856584),(1945,76473745672688417816322255),(1946,9335174031210683621558),(1947,14757953769650516557876),(1948,1360184397399375886),(1949,122406174417886809864421391),(1950,1139544311153205436),(1951,1139543212648169648),(1952,1085495068646301872),(1954,129206173704365),(1955,139104060121269),(1956,76473745663674069051441309),(1957,9335147005214604058805),(1958,931043344219167655751412285492),(1959,128657223270486),(1961,76473745650166568704188588),(1962,8892380107599735521449),(1963,9187505493132220924064),(1964,75264524628598619060306077),(1965,113643491624268673533354039),(1966,16913006656),(1967,9150404801458388541468),(1968,1982589),(1969,1085494517682217105),(1970,14206428078128464511811598),(1971,14955153735230604675867090717352615951),(1972,108202661326189092844003375),(1973,9187573052623585460403),(1974,1121528813870096557),(1975,9187527987483609186358),(1976,128657893859424),(1977,1002758937318736161087940681743),(1978,138550679789622),(1979,26296534923593984359268377),(1980,9187577550176570228920),(1981,1121528812259319953),(1982,10551893420373096783894),(1983,86441406191725022686732313),(1984,9335174031210079502548),(1986,1982698),(1987,76473229087284912872612040),(1990,133056612122702),(1991,23878683284360327426474001),(1992,9150404794861318774800),(1993,792356585258722879859044245536),(1994,7600923328665922953231),(1995,279807093454708262015361998880),(1996,1134986277444886544),(1997,1080949679992332315),(2000,20605062336577204562979010959798190108),(2001,1292663392767180848),(2002,1916995),(2006,1085497268139008167),(2007,1121528813870317752),(2008,963870381855465495),(2011,1103507265045233832),(2012,6863008500583537827867),(2013,1139547609419653304),(2014,1085494517749383337),(2017,1139539912099971242),(2019,1612413468081176614),(2020,139104597156028),(2022,138554573144176),(2023,16108044400),(2024,16913399920),(2025,9150512902143969075257),(2026,1117019163706990689),(2031,8523413675636834746439),(2032,1121529913448792245),(2033,1008911880251736097),(2034,1026919682966642856),(2035,1049464069583937707),(2039,1139535513248047272),(2040,111230326070529735120338992),(2041,16644915320),(2042,15705358438),(2043,614090803558139169737283010694),(2045,138554169868318),(2046,7600896314764337471503),(2047,16912613392),(2048,15436062822),(2049,76473745668175471400419512),(2052,1982650),(2053,1523736),(2054,1982488),(2055,102266795941942),(2056,12483739702),(2057,98967590600794),(2059,1117005963795832910),(2060,1116994968679555130),(2061,1094503917571096749),(2062,1135024762163830873),(2066,1080949679992872993),(2068,76473450479738993033724076),(2069,86445058939785592957034518),(2070,8929151952371149709393),(2071,1040450275608486038),(2072,1058470170803527819),(2073,13825949774),(2074,16107651184),(2075,69823878775441777262977166),(2076,72846414748457629229113520),(2077,837701418608730139),(2078,837755296490446875),(2080,10552240204141474078742),(2081,1040455771018895529),(2082,1080981565830078553),(2083,9150512881256066572303),(2084,1067478468093370536),(2085,8560262142083443261511),(2086,15704997912),(2087,12483428368),(2088,86871083008033),(2089,9150593984536695742522),(2090,9297870667660967288857),(2091,100949475365900790123339790),(2092,1053959968669909081),(2093,36574286196933771584536624),(2094,1035945570160394329),(2095,8264843959342521901081),(2097,15436562534),(2099,128657894359136),(2100,13208765039629923311714),(2101,299615645461891771488432029721),(2102,4543774792309250200223153719959688),(2104,2064567),(2105,864793393640513569),(2106,8671005660219421368459),(2107,16242032718),(2108,102262702088249),(2109,4888595568657767060404891605606545),(2110,1089937637928083513),(2111,12886425664),(2112,1058460275534078091),(2113,1499200),(2114,16107626608),(2115,1139544310817661106),(2116,864777996384026657),(2119,1085496716705276043),(2120,16644522104),(2121,66526493810745),(2122,344406966280499197357080562409029649424534),(2123,74962293200719307437891782),(2124,8892357580805170086086),(2126,133605830647955),(2127,1982647),(2128,76473450479738993235148974),(2129,1917111),(2130,123154966519841),(2133,1026940026213728456),(2134,9335151508814030446797),(2135,936862535571259531),(2136,73450656270314461604733078),(2137,1094498968694874259),(2138,34154552733070276633559054),(2140,5030634339837354449519372133859535),(2143,8671010164919097753807),(2144,8634116679520457720015),(2145,76472970819354333479035079),(2146,7674777882052298899627),(2149,702640711069343769),(2150,1080943082922844193),(2151,14362599510),(2152,614090803558058118686878875786),(2153,1139543212648112304),(2154,4888645085047202395536500210270233),(2155,8744815161659289624774),(2156,911196412064095052748571549750),(2157,76472970819351034407256224),(2158,972895731106586825),(2159,1058448728246075526),(2161,1116998272918487097),(2162,38219483530618670629929661365341126678),(2163,118761685377159),(2164,8265069192107898028065),(2165,86867928891425),(2166,711654509071835169),(2168,1053947873035296801),(2169,968372336846889098),(2173,19647258425742143007178777),(2176,1085466478122246234),(2177,74962293182703810289180872),(2178,1085496717645291693),(2180,648554082684100624),(2181,79169199546399),(2186,73450582442805770187129014),(2187,1916987),(2188,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9344a380cb11e5 0xfb4804850516de 0x338c4dd89e9085e 0x18d431686410a86) (w 0x1c603885bf1376 0x27ba050c5290b45 0x35644e341698556 0xaa414081f503fa)) (q (w 0xe9c1cf8911128e 0x23cc11e87bf0e0e 0x24c4174279849a 0x169424884a7091a) (w 0xffc09f89a704f2 0x118e667891087ff 0x1dc3ef83a71b3e 0x2cf469a829d091a))) (q (q (w 0x26ec31d8d371a22 0x3f442c4471827e 0x1b444e381fd1eca 0x22e224cc8f3027e) (w 0x123437983fb09ce 0x126403b807f010a 0x124425180c51222 0x168c2d281d7074e)) (q (w 0x11c44ea827907fe 0x15a4467895d1372 0x269c2c6858f047a 0x26ec68f84150b16) (w 0x4fc12688f304a2 0x1efc3838168818b 0x124425985a5105e 0xff46b8848913aa)))) (q (q (q (w 0x4fc06285bf0c56 0x26ec68f823d0ad2 0x934479858b134e 0x13445608512818b) (w 0xffe0ce884284f3 0x1056089810f1161 0x1452238c4d30311 0x18145fd4499956a)) (q (w 0xf841f384bb1896 0x134e7aa8d788967 0xe160a581370709 0x1aca273c45f0899) (w 0x9ac75b46d78d2e 0x1d7635b8303046e 0x72241acdeb1971 0x2fda41ec48d031e))) (q (q (w 0x1d6c59e83ed114a 0x19143068ce88eb7 0x3cfc3338c030cd2 0x26de3e586b89367) (w 0x1232100c38d0401 0x26fe3338d35016e 0x2796421810311f5 0x3dfa4f7cc1f21c5)) (q (w 0x70c2d849f3833e 0x1c9475d49f78b16 0x6f42d84725837e 0x2a3c75d41bd8b16) (w 0x22942e88bbc9403 0x28861d882c6940b 0x16bc36f8b651545 0x2a8c2d5811e9453))))) (q (q (q (q (w 0x28c634b8c5e945b 0x16e251fc6471add 0x183c5788c8b1ae6 0x29ce15f81c88b73) (w 0x281609188b71409 0x1dd454285750b49 0x43a415b88e106aa 0x393c248881f12ce)) (q (w 0x23943248f6d140a 0x22dc49a87a30c8e 0xcb409186990b72 0x2cec46145759f5e) (w 0x54009800f0c8a 0x2cf447288a51d36 0x16e42e886990aea 0x3822091c123116e))) (q (q (w 0x1a6475a85758d8a 0x1ae435986470f96 0x16e65788a770cc6 0x3ad42bacae50ae9) (w 0x191c31d8e9b11a2 0x19262dc860f16fe 0x3adc5a68575002d 0x54009800f11a2)) (q (w 0x183c5bf85759d36 0x2d347c246c58b72 0x199c1348e210b7e 0x192632486c51a4a) (w 0x1b162df8b4d1755 0xeac76f8e151781 0x13f41d489b3171e 0x191431d865f1b9e)))) (q (q (q (w 0x358472b8d1f1546 0x7b42dc860d16fe 0x1a6435b830305fa 0x18ec5d5465f8c92) (w 0x1a6435b8f470cbe 0x2a8c6e7465f8c92 0x197c79284511a3e 0x1a6435b8303068e)) (q (w 0x16e4306860f0c92 0x41fa228c12316fe 0x24822dcce110716 0x2304324c98b0d9e) (w 0xeec3ba8a850b4a 0x12441b98a5f0b72 0x16e622884b9096a 0x39fc32fcfbb1679))) (q (q (w 0x297c70883bd053a 0x207e1b984b9096a 0x1ddc40f81ef0cbd 0x297c24885a50f7e) (w 0x197a40fc4b50972 0x16e4196881f133e 0x2cf22dcc451096a 0x2b6c32fce391462)) (q (w 0x1974710481f8962 0x2dc459e48a595e2 0x16e440f48b78962 0x344c59e45b988a2) (w 0x16e622885b903d6 0x1ada2e6c5cd123d 0x230634c881f8606 0x395a2e6d0410b99)))))) (q (q (q (q (q (w 0x291434c85cd18be 0x173624885a50f7e 0x238607b8b910319 0x17344d386c71315) (w 0x1adc27e834711c2 0x230445288b70dd6 0x7c434c8d0f167a 0x12d452f85b903da)) (q (w 0x3cca0f8c4510972 0x15a40b2c1650ba2 0x2a2a0f8c45103e2 0x15a41b981bb053a) (w 0x267c56d88271cfe 0x1aea2dcc93f1572 0x15d22e6c60f1c76 0x12e425a85b9103e))) (q (q (w 0x1b9437185cd0922 0x17341a8873c8aeb 0x1b8c2ba81ed0dca 0xe2c13586c5075e) (w 0x12c432f45758aea 0x124425c84b50b72 0x18ec71c45758aea 0x5962ba81648b73)) (q (w 0x15d66d290a51275 0x48c228816503e1 0x18b422e8c2082cb 0x168c0168b1c88a3) (w 0x259c1dd8775150a 0x1b9c1b985691546 0x211c43481ab19a2 0x1adc306832d1102)))) (q (q (q (w 0x1e8c323896b0d66 0x246a016cc7901f6 0x1a2c4b986c9074e 0x48c0b28935005a) (w 0xb43458270805b 0x9c66f6907681f7 0x3d1c74d838b2065 0x16fc6b9873d1c42)) (q (w 0x594016863b04e2 0x3ec7c6402d8246 0x48c0b2802d0b7a 0x3f40cf8ab281f7) (w 0x9c633985168247 0x66403f8f130305 0x197e0cf90fa8b9b 0x24d2362d0011395))) (q (q (w 0x3fc28946e39fa6 0x67c5f547a38a6a 0x87c0348a48903f 0x2bc32c82f306fa) (w 0xbbc52983bd050a 0x1ddc38387130fc6 0x6be0d7879d15d6 0x1f6c03582ef0b8d)) (q (w 0xbcc0ef87350e1a 0x199a035c267077e 0xea402142678972 0x171e360897885df) (w 0xeac446470d9312 0xe7c79747139df2 0x1f6c38989368fb7 0x15bc2d147139e5e))))) (q (q (q (q (w 0xefc32985a6904f 0x283c3b687b50d56 0xc22329c72b0e4e 0x368412a43098606) (w 0x7a40f682c890d3 0xd361a68fe09103 0xc1e35983070d71 0x30ea0b4c62102d1)) (q (w 0x22961548a530116 0x42423f841708f5 0x21bc7be86230f16 0x1c9c154808b114a) (w 0xaa4091441795d6 0xeac44688490c47 0x7f4797839f126e 0x2c0a45bc8e31202))) (q (q (w 0x3cd456788c1831a 0x1c4c4bc86cb1302 0x433c44688b712fe 0x238c3ed89370552) (w 0x39322e3c5c71312 0x2d640fa82cf1ab2 0x2824424818d0c46 0x240436589810b76)) (q (w 0x1dc45b897f12fa 0x22342e3808b12c6 0x1f6c49b88e3219e 0x25e22e3c9790e26) (w 0x171c45bc9850d8e 0x63419a8b028b8f 0x223448087131092 0xaa42e385f58bea)))) (q (q (q (w 0x238c86787db126e 0x223617686f88b8f 0x3d4a470c49d0b4d 0xea42e3496b83da) (w 0x180c71345c79e5e 0x1f4a4c4caa30b06 0x140c2a747d3844a 0xa7472e85f4933f)) (q (w 0xa742f68a148beb 0x3a924d9c6670cc6 0x28160c281870212 0x20844bd8a891691) (w 0x15a424889ed177a 0x25f438986ed1366 0x2b3c3078ebe9043 0x22dc2e38983065a))) (q (q (w 0x2b3c410497b8fb6 0x38843428691130e 0x24041c5864719a2 0x24dc45b85c71306) (w 0x3cbc1d488e30fb6 0x26043658978942b 0x2084518c63b12f3 0x1a2c3488987159e)) (q (w 0x171c4c189010d0a 0x238c3ed8937116e 0x138a410cf2f0752 0x1ba2545c4fd01c2) (w 0x171c4c188211462 0x19945868f309043 0x2bc4340823109f6 0x28c6345860f1d7e))))))) (q (q (q (q (q (q (w 0x260c2fa8e2d12f1 0xea447183ab0b8e 0x24dc4108f2f0712 0xac44bf45f58fb6) (w 0x261c2fa85ed0c0a 0x25ec1dd87711462 0xdcc1c483670e5e 0xea44718a151042)) (q (w 0x240438987db126e 0x22dc2e3898312fa 0x16dc70e42b19e5e 0xac438645c78eda) (w 0x16ec2138e4c8563 0x436447d45f5943a 0x1cbe24885a48e1b 0x369c19981cf1ba9))) (q (q (w 0x1f6e0fe83bf1496 0x20864a386c71271 0x22de4898b4b1215 0x1df2471cc5b02b1) (w 0x14441ee84d51a8a 0x1b345758ac101a2 0xfc42d387b50d9e 0x98417b8b2a81a3)) (q (w 0x31c09582230036 0x88e0c3812d077e 0x35aa17bc9ef1181 0xf76245848d0852) (w 0x13560a881530f65 0xeea111c2230775 0x43b449c48c193ea 0x24bc19b89169203)))) (q (q (q (w 0x26540a5892a92f3 0x276c19b8a5292f7 0x2c224bec911128e 0xa024bfc1e70c8e) (w 0x344401649838552 0x133e21784ce805b 0x2fc4e38e8f0049 0x1ce429789cf03e6)) (q (w 0x257429b88b90e76 0x25cc251841d1372 0x9624889db093a 0x3684136862904ad) (w 0x13a426c42578536 0x1d6a20ec5150a2e 0x40c42c44d98c7a 0x13a64c283af1222))) (q (q (w 0x261427480e91139 0x1dc0c3806e81d3 0x3a428a83ef1482 0x4fc4dd87271582) (w 0x2fa074c9850a52 0x4fc2d285a30922 0x13a63818c7e817f 0x18c229bc2110bd1)) (q (w 0x1db411e8aeb1aaa 0xdcc76b87039f1e 0x9ac31747398dda 0x29ec4c2426b8dda) (w 0x123410b82568e77 0x25c76582670916 0x25e25c83ad0576 0x26ec07b810b0e75))))) (q (q (q (q (w 0x112c1278634842f 0xe4c0e2881084af 0x2a8c5168d1a8577 0xd7c599473b9376) (w 0x1c241de475b94de 0x1d6c1ae8365130f 0x33040c249cf8116 0x40a24fac079094e)) (q (w 0xaa44e74a158516 0x28b61cf9008939f 0x144a54bc3a911e5 0x13a476b4a9d980a) (w 0x2aa66ba837089d3 0x23c5f883fd15e9 0x112c81889eb0b7e 0x18ec4ea8f9712e6))) (q (q (w 0x7a437482110c6e 0xdc44d382e71aea 0x9442b48d1f0b16 0xe9c4a38f85135e) (w 0xea4479839f1346 0x4fc4dd838d02a6 0xb9e80480110016 0x29da264cbff0991)) (q (w 0x404a479cf3f0466 0x11ea4a3ce090d8e 0x41dc81685a50ab6 0x21b43df49738d8e) (w 0x26be04582a91c7a 0x1efc4b9853d10b1 0x402425f886d0f3a 0x1b1c4dc895d119e)))) (q (q (q (w 0x27747c290770116 0x25ce1cf88208a7b 0x380a29ed0090a7a 0x291457581850aca) (w 0x275471e87bf0f6a 0x41dc04586c70a7a 0x2ade65287808a7b 0x159c0b084ed01de)) (q (w 0x90c00180530092 0x1bdc0ef87430e2e 0xefc1bc825d043e 0x1ebc391876d077a) (w 0x21b414287290e4e 0x186c80483591a9a 0x26e44ae88cf1f0a 0x21dc0cc8137097e))) (q (q (w 0x48c3c040498d8e 0x12fc804827f201a 0x353452b804881df 0x6642b489d501de) (w 0x1b1c4ee858b10ee 0x35e46b38b4c8093 0x3be4dd8aa30b06 0x292c03b8b7d138d)) (q (w 0x9fc0c341618506 0x268c72580fd0c46 0x1c9c25f815902c2 0x2444652876d143e) (w 0xf8c4dd8d7913aa 0x23c20b0c9dd1f0a 0xcd46fe427f8116 0x268c725885909db)))))) (q (q (q (q (q (w 0x41dc25f900904fe 0x38ba13fc6c7027e 0x32c1de83ed06e6 0x26ec7c289dd097e) (w 0x2dbc3208b9a8e53 0x27cc4784abd99aa 0x1ca43b68727201a 0x17dc4c28abd1042)) (q (w 0x3e148048aa30b5e 0x4fc83b89dd1376 0x24440b0827e8bef 0x4fc4cb9009074e) (w 0x402454b900d0866 0x1ca65af887684ff 0x196421e844100d5 0x233c74f8a91015e))) (q (q (w 0x1c444178f8f1372 0x287c3f1876d0ea2 0x11ea035c6b10506 0x26e446786b1035e) (w 0x10ec54b8e9f105e 0x3e1430d90090c62 0x111403840afa0ee 0x32c2fb83ed11de)) (q (w 0x26ec7c289dd04fe 0x4dc0248a6e80e3 0x287c1a084588093 0x2ada035c28300d6) (w 0x339479f41af827e 0x582077c0ef11e6 0x1234806842b074e 0x12403b808b20ee)))) (q (q (q (w 0x12fc09f89972012 0x162c43b89bb1546 0x1bc4ee80710b5e 0x1ae44ed40499042) (w 0x1ddc529832d068a 0x2bc31b86590fda 0x3e1430d806b047a 0x41dc25f813f132e)) (q (w 0x10c442c806b8d62 0x27a443b8e3502b2 0x26ec2c585831546 0x12444ea882113ba) (w 0x13b448840af8092 0x21dc0de83a71c96 0x10c426186b100d6 0x4fc4ee9009085e))) (q (q (w 0x1ce2035c491097e 0x20bc35884cd0c82 0x12444ea8f8513ba 0x1e7427a4161a0ee) (w 0x2574467808b10da 0x22720dec13f1372 0x38d40de80cb0e4a 0x41dc806806b02c2)) (q (w 0x4fc4ee89bb1ec2 0x1ae24889d5097e 0x34ac1d3846317c9 0x32343738e8f06e6) (w 0x19642f686370dae 0x1e443687ed0cb6 0x32c41789a31c96 0x2bc0358159096e))))) (q (q (q (q (w 0x40244ea80490922 0x26ec4dc895d119e 0x208425f813f13ba 0xdcc38183bc8093) (w 0x16e483b882f0d62 0x124426084b5098e 0x3e1431d84bf1376 0x26fc077406b93ba)) (q (w 0x16bc2da8aa30e76 0x12431d806b00e2 0x27744dd8f851042 0x40241cf827b027e) (w 0x1ae19a87808093 0x1268048049152d 0x299a038c3352019 0x4022057c33717b2))) (q (q (w 0x15c473840cb8752 0xe3447988770922 0x34c43768e0906e6 0x3e144ee90090c76) (w 0x12fc02489a7132e 0x2752077c0cb0086 0x58631b863b0cb2 0x2c3c1de83730dda)) (q (w 0x16943df87b90eee 0x15c425f8f8513ba 0x69c4cb80cb0086 0x6f602489a700de) (w 0x9fe4888ca510b1 0x85c37b85f3138d 0x35340c180770b9a 0x233c13f876d0e4e)))) (q (q (q (w 0x244409b89b912ba 0x271a13fc37d06f2 0x1f6c0c18077042e 0x1ddc3838a4510da) (w 0xdf413f86570fda 0x233c30d835906f2 0x4dc25f89b912ba 0x265c0d385710a7a)) (q (w 0xe9c4888049134e 0x18ec4ea86372012 0x22e210bc9dd1f0a 0x35340b185cd09e6) (w 0x1db43b787270e46 0x129410b8ed7179a 0x277431d89d50946 0x26e44ae88cf1f0a))) (q (q (w 0x269c2b881a7097e 0x24444cb81370092 0x2f320b1d009074e 0x18bc1b985bf0da2) (w 0x14f425f81630dda 0x1bc4cb81a70ae2 0x32c0218049134e 0x6f42488f8513ba)) (q (w 0x1234204898482c7 0x60c2b380770a1e 0x10ec39387ab030a 0x10243aa41bd98d6) (w 0xa1210bc077091a 0x1cb41c1874f043e 0x85c537818504ba 0x6f43b683bf05e6)))))))) (q (q (q (q (q (q (q (w 0x233c80483591ec2 0x69c29e84bf1372 0x2afc02489a7132e 0x1234097810b07de) (w 0x28f40498371130a 0x14f41c687931aea 0x1244d38997034e 0x24444ee887705ce)) (q (w 0x40320ded009074e 0x38c29189850e62 0x340a883711b3a 0x2754253882f037a) (w 0x124437686eb0c76 0xb9c804838d1f0a 0x32c021812113ba 0x269c03781a7132e))) (q (q (w 0x4860b188770092 0x5867c2816113b9 0x16943dc8b0f0dda 0x32c02184bf0242) (w 0x1244d3806f034e 0x27740b18877071a 0x49c42c4121a012 0x291454281830b4e)) (q (w 0x27543f687eb0f7a 0x3e14376863b02c2 0x69c0658043097e 0xe3402489a700de) (w 0x40244ee816310ee 0x1fc04286f2824f 0x1c9c38d8185018e 0x1ac0d7876d0ee2)))) (q (q (q (w 0x275425288b9201a 0x233c7c286ed0c76 0x32c02189b912ba 0x1244d3806f034e) (w 0x1ae80489dd071a 0x15b42b581270b3a 0x1244d389970abe 0x2612093c16310ee)) (q (w 0x1a5c1f68c650236 0x1bac31d89d5004a 0x27c454285a50dda 0xef45e6876d0eea) (w 0x49c29e81211e0e 0x40240b18877071a 0x26ec7c2861b13ba 0x32c02184bf132e))) (q (q (w 0x1244d3806f034e 0x7f431188588237 0xe9c48886d1138e 0x3e144ea90090086) (w 0x1244d3806f0196 0x275424e90770922 0x3c0a090c049134e 0xdcc43686ed00ee)) (q (w 0x69c2d18bcd0f7e 0x15c40358876824f 0x484093855f0ad6 0x2754251849d20ee) (w 0x25744678f8513ba 0x10c25f89971372 0x1244d3806f0196 0x3ba035c4910236))))) (q (q (q (q (w 0x3be7c289dd1a0a 0x1aa08dd07d077d 0x14ac376406b81de 0x1fb42d281610ae2) (w 0x265c4ee90090f7e 0x69c0658043097e 0x1ac02489a700de 0x4860d7885880d7)) (q (w 0x3bc4ea806b0eee 0x25cc80480cb0086 0x12fc54b406ba012 0x3be8048a2d1042) (w 0x16943dc8b0f02c1 0x1ac2b48049134e 0x314394412781de 0x122c03b80951c96))) (q (q (w 0x49c24884a7105e 0x18a44ea8f9720ee 0x277480486370c76 0x1244d389971f0a) (w 0x10c077806b0ad2 0x2c645374095847a 0x164c09b8e3908be 0x14f4062887718ee)) (q (w 0x265c4dd8f852012 0x3bc2b48049134e 0x1ba4284823d0086 0x254037806b13ba) (w 0x256516882100df 0x92062d0090752 0x124479f89d5046e 0x14a44f88a850b4a)))) (q (q (q (w 0xef45e6876d0eea 0xe7441081619c12 0xdcc1c683870712 0x269c30d8249018a) (w 0x1ac07785690092 0x31680489dd1f0a 0xe341c5839d02c1 0x186c4ee900906e6)) (q (w 0x15a402489a71f0a 0x5861da80ef00d6 0x150c05080e90f69 0x3a62b489bb0a06) (w 0x16fc1fe860b0871 0x142431783ed0082 0x26ec07482370dbe 0x3c1c0358049134e))) (q (q (w 0x168a020cf8513ba 0x1dd44f88a85004a 0x10409080258eda 0x129c24e882f20ee) (w 0x3cfc02c89d51c12 0x1244d3861b0922 0x1ac1d480430ad2 0x31480489dd1f0a)) (q (w 0x994113838280b3 0x434c4ea86590cb6 0x164c1f682f302ba 0x117c28483bd077e) (w 0x18c43748777161e 0x169409387bf0f72 0x27747b0816100b2 0x233c80483591f0a)))))) (q (q (q (q (q (w 0x1244d389bb1372 0x314077806b0ad2 0x395c1d3897c80b3 0x1244d381271e32) (w 0xe241d4804301de 0x10a062d00913ba 0x3a680483a90242 0x28431b8b770cad)) (q (w 0x2c3c54286991cae 0x3a43b98775004a 0x269c7c2861b018a 0x3bc03585690092) (w 0x40244ee8059076a 0x3cfc86985b88143 0xe2405089d5018b 0x3e144ee900900b2))) (q (q (w 0x16680489731376 0x23ca050c9732011 0xef475b87751af6 0x402404a83730712) (w 0x15a402489a71376 0x3e1405080ef00d6 0xcdc505409593ba 0xe9c4ed8911017e)) (q (w 0x402429e847302ca 0x15a402489a7132e 0x10c05083b501de 0x117c6888b4d0b7e) (w 0x2774035863b0c62 0x2544788f851376 0x10ec7154095a012 0x44147a2882f005a)))) (q (q (q (w 0x2541c582bf1d2a 0x26ec7c289dd2012 0x1ac2b48049134e 0x10c05083b500b2) (w 0xff477e8536812b 0xe9c31785bf0c0e 0xeac725853d095a 0x18c4284845f07da)) (q (w 0x9246fc86430dd2 0x277480481e70716 0x269c4cb89bb1f0a 0x10c03585690092) (w 0x2841da80950596 0x27a435c40bf80b2 0x265c4dd853d0082 0x1ac2b48049134e))) (q (q (w 0x8cc5ba82cb0086 0x25405f82c900de 0x23c40508059076a 0x14a435d4041a012) (w 0xdcc1c6839d179a 0x269c4ee90090082 0x3bc03585690092 0x2fc164823316ea)) (q (w 0x16405083b5012a 0x1dd40128ad88083 0x275402089db0236 0x269c7c2861b012a) (w 0x3bc03585690092 0x4fc80483a90142 0xe241c58946804b 0x2352020c9dd2012))))) (q (q (q (q (w 0x38b44ca4049833e 0x29fc1888ae880b3 0x1be276900c80d7 0x12204ac19f2019) (w 0x392c8068049866a 0xb3c516882100ee 0x94363909f1206 0x2fe0818b588143)) (q (w 0x28680483ab0141 0x2082074cca52019 0x3be7258a2d012a 0x3ec41b88a5921bd) (w 0x29bc3ef812f01ee 0xe9c01286c71f0a 0x32c02180770142 0x3e8453f411ba012))) (q (q (w 0xbc52c8fb11606 0x22ec4c6815d1536 0x16c0aa890300ee 0xe9c08d823d06e2) (w 0x40241ac8f610237 0x392c05080250d8e 0x10c51688210552 0x110a090c0ef0196)) (q (w 0xfe483b847f092a 0x17c248841f1542 0x264445e86590cae 0x42c0fe8a5904be) (w 0x1d244818fb10486 0x1bec3c58791074e 0x61406680511d4a 0x1db407b80230e4e)))) (q (q (q (w 0x29fc5748b3310d6 0x4841b9838d1dae 0x3bc436879d0fda 0x40241ac89dd0552) (w 0x25444c68f850c36 0x10c01286c71176 0x28b441080770196 0x17c24140239c96)) (q (w 0x2ccc14e8f1480a3 0x18c4316823d0b7e 0xdcc02088f300a2 0x208403b80cb0086) (w 0x27747c2863b145a 0x27b459e80a4819b 0x3cfc14e811a8243 0x1bb46c085090242))) (q (q (w 0x40241ac8f61019a 0x28b441080cb131e 0x265431d8e4b0142 0x3e1401286c70046) (w 0x5c2011c0ef13ba 0xcdc48140a182a2 0x28487689b3074e 0x36044cc86850616)) (q (w 0x440405b80411cae 0x99c25c82c3016a 0x1b1c4ee90090c76 0x28c5168821004a) (w 0x8c00680110152 0x240a011cf850196 0x26541548e4b00de 0x10c01286c70046))))))) (q (q (q (q (q (q (w 0x28b441080770196 0x392c04a9009074e 0x40241d58a2d1042 0x18ec32c89948047) (w 0x11ec21d86310c6e 0x943638f8513ba 0x33624e8a228143 0x4032077c5ef0f99)) (q (w 0xcdc4d9411b81fa 0x49e72b89990243 0x18ac1fe8e390915 0x41dc2f285e90c4e) (w 0xa0c525808b1322 0x1b1c4c78f8513ba 0x8c0658043004a 0x4fe11e89a31c96))) (q (q (w 0x208406580e90085 0x287c3b68a2d02a3 0x4224408898a82ab 0x5864c781931202) (w 0x27744d18a2d02a2 0x54601286c7132a 0x1ad434b8ba50d71 0x2d442f2899082c7)) (q (w 0x1a7419b86370c4a 0x122c24681631332 0x2820b8c98f1e0e 0x1274436879d0fda) (w 0x22ec4a8898d0116 0x32c02180250d8e 0x28b441089a31c96 0x124478c81508143)))) (q (q (q (w 0x3e14050907702e2 0x220441080230086 0x268c0b08155027e 0x1b1c4ca8b7513ba) (w 0xb241198229004a 0x28614e8a2d0196 0x22c83b84b702e1 0x2844c5900d09da)) (q (w 0x8cc1148155027e 0x10c7c28b750592 0xa744108e4b0046 0x26544ee89a302c2) (w 0xb2c44080250d8e 0x2df2050c0cb145a 0x1f54554413f895a 0xfb409f84e70022))) (q (q (w 0x18bc284845f0b7e 0x190c65e8f450dd2 0x402416580a10492 0x32c4c78f8513ba) (w 0x1b1c4818a2d0046 0x27b409340a1804a 0xfb2093c98f2202 0x23cc08f82c7220a)) (q (w 0x2ef42d2898a823f 0x21b43df811f0922 0x3e144ee90770116 0x22ec4a8898d131e) (w 0x32c02180250d8e 0x28b441089a31c96 0x16fa08fc569053a 0x29dc523848d0bbe))))) (q (q (q (q (w 0x1a14093811f167a 0x18ec3768d810a12 0x277480481610142 0x268c011898f1f0a) (w 0x1b1c4818a2d1042 0x120483b40a1804a 0x10ec03c85e908f6 0x18c441184910b7e)) (q (w 0x18ec88088f3169a 0x943638f8513ba 0x268c72580cb0086 0xc5208fc2290466) (w 0x145c4cc8673066e 0x282453181630216 0x17a41f78ecd20ee 0x18bc21d85bf0ba6))) (q (q (w 0x263c7c289dd0c62 0x32c02180250d8e 0x20844d18e4b0046 0x14c2214127945a) (w 0x3b3424a88a50f22 0x122c83b805390de 0x17942f4862507de 0x26647f883371322)) (q (w 0x1b8432c86b50922 0x265416581270c6e 0x3e1430d8369023e 0x32c02188bb12a2) (w 0x8c41c48e4b0046 0x2aac02082290466 0x2c3c3b68ac115d6 0xe3487683bd0ee6)))) (q (q (q (w 0x94363900913ba 0x20841b9829d1346 0x1b1c48180a1145a 0x1e456640a1804a) (w 0x49e19a8316823f 0x268c725900d01fa 0x10c0fe8a2d1042 0x9436389030196)) (q (w 0x268c08d8e4a82a3 0x46e01286c71206 0x41da0aac1a30c65 0x188c7be89950ed2) (w 0x554411900d033e 0x5443b28ad30236 0x268c7258f8513ba 0x7f40508a2d1042))) (q (q (w 0x1b1c48180cb0086 0x2a9c1aa411b804a 0x1620a8c2a700f2 0x173202cc5ed0bde) (w 0x15f404288b91d4a 0x1c9c4358579140a 0x340c3b6838d0846 0x25444c68a530f7a)) (q (w 0x1c427782a91176 0x32c02189dd2012 0x268c84488211c96 0x58601286c7145a) (w 0xcdc19984230c39 0xefc76b865b065e 0x1efc3dc8777161e 0xaa445d81610b4a)))))) (q (q (q (q (q (w 0x422406580431042 0x943638a2d1346 0x58e246907682c3 0x5c60118491093a) (w 0x169c3df877701d1 0x268c844817102c2 0x32c0218a2d1042 0x9436389030236)) (q (w 0x8e011816281d3 0x20844d180951c95 0x12dc0114095945a 0x1e4045882320ee) (w 0x32c02180250d8e 0x25403789a31c96 0x10c15480e91316 0x20844d18e4b0196))) (q (q (w 0x943638903145a 0x3c540208e388047 0x265431d8f3f21a6 0x277408d89910046) (w 0x94363898f1f0a 0x365c22840238142 0x38e40208f150b7e 0x277431d8f3f21a6)) (q (w 0x94363898f1f0a 0x2642020c0230142 0x1be01286c70236 0x1db457580530f19) (w 0x2ee2029c2a9077e 0x101c5318fb104e2 0x2aac560805320ee 0x3e1430d83bf0eda)))) (q (q (q (w 0x268c72588bb12a2 0xaa401183ef1206 0x943638041132a 0x32c0218a2d1042) (w 0x254038806f0ba6 0x208401286c71206 0x8e80483a7145a 0x963e888030cdd)) (q (w 0x214a020c9e91e4d 0x225c029c9a10342 0x1c6298880e80df 0x217404ac6bd10b1) (w 0x33140e18f568143 0x41144d240cb98de 0x46e734889081d3 0x5864bb86c112c9))) (q (q (w 0x58e34f86611349 0x47a0b8c38d0271 0x5e441289e11d12 0x7bc78888e4835f) (w 0x85e250847c837b 0x87e47f81591e59 0x17f2113c08b05dd 0x40c28a425f883e)) (q (w 0x123213fc53104e3 0x2a8a161c48f08ba 0x2dfc54f85b3163e 0x44429342c9896a) (w 0x222a173c40709c2 0x284c52943119d22 0x10e66ee8a52873b 0x91e1c5824706e1))))) (q (q (q (q (w 0xaa472386211495 0x110e29785a28883 0x14bc2d344598ad2 0x120e045886c88c7) (w 0x1256153807917dd 0x596239854302c9 0x356a251c09316c1 0x144a252c3710752)) (q (w 0x215225fc98120b2 0x240446044c1833e 0x4122277c88f1272 0x1b344a144f38b9e) (w 0x1d1457a44f5922e 0xeac26088988a1f 0x7ea260c94315fa 0x67c0fd452b8356))) (q (q (w 0x1b2c49c83ab111e 0x2bf41cf8afd0982 0x14de1cf8afc8983 0x19f229ec3e71895) (w 0xd2407d45718d16 0x15e61f38c4e81f7 0x8022bec3e92159 0x67c2764201873e)) (q (w 0x5460d1815089db 0x2e62020ce7f0081 0x2b6c71c459d96fe 0x173e1f18c828b7f) (w 0x440a2f9c4b52171 0x7ac26945f787c2 0x12ce1f484b289a7 0xb22fec5c50fa5)))) (q (q (q (w 0xf8c09f402d8692 0x12560d18494827f 0x1cc2287c00b0a1d 0xf8c83d461d8342) (w 0x18ce25c89be8c43 0x1322330c6450dd9 0x242410f44c987c6 0x19be2e88a28843f)) (q (w 0x27d2339c1a7135d 0x273c49646978556 0xbee29f82fa8d33 0x173a34fc6a31fa9) (w 0xfa42fb43eb87d6 0x173e0d187d887d3 0x4fa2fbcee70eb9 0x1314310413f87ca))) (q (q (w 0x164625a8590898b 0x28c2264c3e70991 0xa9c4c341eb83d6 0x3b0c354462180f2) (w 0x2f245d646b18a26 0x3e1425f885509a2 0x243225fc9d10a1a 0x11742d746b59eea)) (q (w 0x1af615387f28d77 0x277a363cf711355 0x187a368c9d10d7e 0xc5417884f90192) (w 0x40c19d8b3f0256 0x1ea43b3871f0a6a 0x16f230fcac10ff2 0x33f428946d78c12))))))))) (q (q (q (q (q (q (q (q (w 0x1c0e1d58afc8df7 0x7f4388c5ef166d 0x1c962978e128e47 0x3a6a394ce130251) (w 0xdc2398c38b0712 0x3884545846b0c96 0x16f430087310dd6 0x2b943458af1046e)) (q (w 0x2bf428689d31f0a 0x1cee2948ff30e73 0x38823a2c7031cb5 0xfb43aac6eb08d6) (w 0x1a2c30486070e62 0x17a400582108ebb 0x192c214825503d6 0xdc41f683a914ea))) (q (q (w 0x1bac7108a8b08d6 0x1d74345850d2146 0x2b742de873909f6 0x3e144e98afd15ca) (w 0x1ddc1dd85a08c97 0xdcc0c685130f52 0x1d7475f832d0c96 0x1ce456e85bd09f6)) (q (w 0x134439d8ff315ca 0x274c26090a31f0a 0x2bf429b87030a1a 0x192c53e8ff28c97) (w 0x27ba325cf8513a6 0xbb42fe4739a146 0x1a9c35483bb0846 0xa7c1548a0f0eda)))) (q (q (q (w 0x38043958727039a 0x22c7be82771606 0x3df4177473b8216 0x1dbe39886ea8ed3) (w 0x145a1fbc5d507ed 0x7421fbc3f701ae 0x2ee41bc804b003e 0xeec6d4851d1da2)) (q (w 0x17563bb8a450ece 0x3d3416b800107ed 0x1bdc3c287f50eae 0xbb41be81df0dfe) (w 0x2ee41dd83bf043a 0x1c9c549876d1da2 0xfde19b810b0e56 0xdf43c0c21d0d61))) (q (q (w 0xfdc1dd83bf0a66 0x1c9c3d488030eda 0x32ac2ea8ac52232 0x1e160858337026e) (w 0xbb4130821d0705 0x1db41dd8791877e 0x2b1488c851d0e4e 0x12e443447938216)) (q (w 0x294c14e8fcf1e2e 0x12fa3d5c043077e 0x1db43b88ac1141e 0x1a8c4e984c10f56) (w 0x42c0218ee51056 0x98c19b87031cb6 0x192c29b85a12146 0x1e4c09783710752))))) (q (q (q (q (w 0x25bc3c28873071a 0x1b4c2608f850cda 0xcdc57e835913a6 0x14dc2d090a304c6) (w 0x231c3818e5b0c96 0x12fe36589591362 0x7dc14f87c30e75 0x9dc5818e0103fa)) (q (w 0x5141d480430116 0x274c36984c10f26 0x168419b8afd06b2 0x396c085864b0a6e) (w 0x231c85182630e06 0x1e1625f86cb1362 0x15cc21e84d70acd 0x1ac43ac880505ae))) (q (q (w 0xdf410e873703be 0x1db41dd83bf06f2 0x1c9c3d487af1006 0x32ac2ea8ac52232) (w 0x256425f8785026e 0x19b436588c71362 0x2bf41ac84c11f0a 0x192c29b85a1066e)) (q (w 0x98c3818e5b0216 0x1cec10141dfa146 0x406b851707e2 0x1cfc296868905ae) (w 0x1ccc35887f50eb2 0xefc10e86ff0e6e 0xde41be87270eda 0x13bc56291190a3a)))) (q (q (q (w 0x5744c688bb0216 0x25442ea88030f52 0x2eb442540d7866e 0x25442ea88030f86) (w 0x3e143368359066e 0x21c1bc8b2a887b 0xcdc21e8bf516b6 0x26344a888bb0216)) (q (w 0x2bf415182ee887b 0x135e29b85a1097f 0x74439380871b51 0xdf41dd8b5b0eda) (w 0x776099810b03ba 0xcdc08582271605 0x159c26b843c8acf 0x35c098813303ba))) (q (q (w 0x1b4c2608f850cda 0xcdc57e835913a6 0x14dc2d090a304c6 0x25443818e5b0c96) (w 0x34c3e140d783be 0x2c0c700873b053e 0x22c13b81fd03ee 0x35c3c983a90086)) (q (w 0xd644e986d30982 0x14dc2d0833715fa 0x1c0c72d810b0c96 0x263445d90a304c6) (w 0x3d9c5dc40d383be 0x1db43938aab1b52 0x10c77288230f56 0xe3409783710752)))))) (q (q (q (q (q (w 0x1b4c260886b0f26 0xcdc57e835913a6 0x42c32585370b42 0x428c13187031cb6) (w 0x77c4c689511176 0x4a206bc0d312de 0x123424884b708c6 0x3a943cf841d07de)) (q (w 0x42c77280851046 0x1ea4069896f1176 0x77c4a885d50f7e 0x428c131864b066e) (w 0x2bf41ac85370b42 0x4c47c2866d0982 0x1dc3818e5b01ae 0x1ac2098cafd05de))) (q (q (w 0x1db429983bb06fa 0x380439383f709ae 0x1b4c0988da91606 0x263445d810b13a6) (w 0x175440187a901a6 0xcdc0ef895101ae 0x168485182630c96 0xd643818e5b0a6e)) (q (w 0x3e1433684c115fa 0x14cc3c083be8263 0xdf439383f70eda 0x13bc56291190a3a) (w 0x17543d488030262 0x263406980d702ba 0x42c0ef88bb12a2 0x98c2d083371cb6)))) (q (q (q (w 0x14dc57e83590c96 0x3e1433690a30e06 0x34e4e986d30982 0xf6c2fe8a5305dd) (w 0x16f43448afd0ba6 0x1a1437f867f0fea 0x1fe435586a9044a 0x3e144e986d30cda)) (q (w 0x2bf206bc4c1077e 0x9f4098c0430752 0x3e1433686f90626 0x61408284bf0267) (w 0x35c3938aab0306 0xeec1df837906fa 0x89c4b740d78982 0x2bf40efca7b03bb))) (q (q (w 0x1dc342867f0b7a 0x60c0c286a901ee 0x1db43b88727141e 0xac456e84c101ae) (w 0x35e7c290a301a6 0x35c4d886cb1319 0x35e851911704c6 0x1cfc52980010405)) (q (w 0xdf439985fd0df2 0x1714211822506f2 0x1a9c18a83bb077e 0x1c9c5078a930eda) (w 0x60c191190e56 0x61407b807703bd 0x2bf456e84c10306 0x428c06982b11f0a))))) (q (q (q (q (w 0x294c6b2831283bf 0x8942fe86f90e66 0x41408485c50846 0xde41df80010d4e) (w 0xb5a000c3bb06fa 0x87488c8a67020a 0x1fbc3f887570e6e 0x42e484f10d12)) (q (w 0xeec1df837906fa 0x1c9c5078a930eda 0x19b42e981df0e56 0x274c36984c11f0a) (w 0x2bf41ac90a304c6 0x7f4177400181ae 0x25bc765881c81af 0x4c404585cd06aa))) (q (q (w 0x299c3b28ad3030a 0x1bdc37c8fcf01ae 0x17142f682250bde 0x1a9c1bc837d053a) (w 0x1db43fc83bb077e 0xd6413184c10cda 0x19fc3428ff515fa 0x3e1485180010b7a)) (q (w 0x170c2e285d88263 0x9f4151807f0266 0x98c1bc837d05de 0x4ce57e83592146) (w 0x22c4b78b3d0cd1 0x17bc7e783a90086 0x1dc450786a70bda 0x130414e81330776)))) (q (q (q (w 0x3fd457e8add210e 0x16f433f868513a6 0x3e1485180d30562 0x77459e90948267) (w 0x283c35385ef1f9e 0x61409983bf0ee2 0x4c43938aab13e2 0x130407b81050212)) (q (w 0x2bf43518add210e 0x1a144e98ff504c6 0xac400085bd0cfe 0x4c67c290a301a6) (w 0x3fd409880d72231 0x130457e82630002 0x1b2c45d4001a146 0x1ce2000c001118e))) (q (q (w 0x396a06bc3b50d46 0x43a241318756 0x1b2c435400181ae 0x9c079413390e6) (w 0x19402b805d1716 0x370464e41dd83b6 0x84437680271a3e 0x4412a81e704da)) (q (w 0x16f4526837103ba 0x421c34086830d26 0x428c06982b115ba 0x3e144e9838d0752) (w 0x9c37541dd95fa 0x77e2de86751716 0x80e01389eb1a3d 0x15c0ef8d4101e6))))))) (q (q (q (q (q (q (w 0x91c1b88cc700ca 0x774270801702a6 0xac456e90870752 0xe347c290a301a6) (w 0x20aa00bc9d315fa 0xfb41aa8403098a 0x19143b68529001e 0x3f3c39389c3147e)) (q (w 0x1b4c0458699030a 0x1a4c37689b1118e 0x2bf4099838d0dd6 0x12b46a840f39f0a) (w 0x2d2403c870882a7 0x3cc4b781531056 0x421c26083a90086 0x3e1406982b115ba))) (q (q (w 0x2bf4851826301ae 0x4cc365801713a6 0x3ce00087031cb6 0x14fc7e786530305) (w 0x113c0fd909901fa 0x162c2c784090252 0x5c00580f3004e 0x274c84384c10d96)) (q (w 0x3e1406982b115ba 0x396c851826301ae 0x5e00081330e06 0x2a4c3b687910629) (w 0x60c88c872b0e4e 0x26340fd80fd0cbe 0x396c1ac80171176 0x43818afd04c6)))) (q (q (q (w 0x274c36984c101ae 0x1a145b74001a146 0x2bf41cf85a0802f 0x1cc2000c00101e7) (w 0x7762de8afd18a6 0x774792858f1b9d 0x3afc28c85430a8e 0x29f42de875d15e2)) (q (w 0x2bf47f98ae50d16 0x2b744e990870002 0x3e1485180d30562 0x11ac0b2857e8003) (w 0x3c947108a75004e 0xac456e89d30d16 0xdc47c290a301a6 0x2bf4000812f073e))) (q (q (w 0x12946638b8a83bb 0x1ba453a85bd004e 0xac44e9867f0dd6 0xdc47c290a301a6) (w 0x2bf4000812f0752 0x14a40cb872883bf 0x16f433a8c9d043b 0x3e1401385690d0a)) (q (w 0x2c81b88ea844f 0x37346e28de1080e 0x8762b4821c848f 0x331c02e90e703c5) (w 0x36844f585be83c7 0x16fc51e427d80ca 0x78c13e81d71a66 0x89c34184e1043a))))) (q (q (q (q (w 0x274c26080270dbe 0x428c06982b115ba 0x35c1d483711f0a 0xe7c2d081dd1fe6) (w 0x1a1457e8001025e 0x2d3c24541e383be 0x34e4582421d93d6 0x3dc50f85250eda)) (q (w 0x3fd40fe8277050e 0x34c15890870982 0x22c4e98f852146 0x100433a8520844f) (w 0x34c15882271c92 0x89e3088f852146 0x2c3414e84ed03f5 0x3f3c32283ed044e))) (q (q (w 0x8744b7808b114a 0x13cc66382550016 0x78c37684a504da 0x3fcc06b81df0d26) (w 0x10c2d08e5b03ba 0xea41cf83ab047a 0x274c84384c106e2 0x3e1406982b115ba)) (q (w 0x98c57e8001025e 0x19d464e41dda146 0x1aa47fa85291b9a 0x1a2c7f980d70882) (w 0x34c1588f850d0a 0x1db450f90a304c6 0x1dcc5878771141e 0x2bf41c385a11dae)))) (q (q (q (w 0x7741b9804313a6 0x5a441141df8982 0x143c24884ad0cb2 0x77c33f85bd080e) (w 0x1db43b98a1f161e 0x421c26082a91dae 0x428c06982b115ba 0xe1c2d083731f0a)) (q (w 0x4dc4c9800b0086 0xe3409983ab1cb6 0x44e98afd03ba 0x101c1fd8bfa82d3) (w 0x3f3c0f58b3d0a1e 0x2b74009908702d2 0x3e1485180d30562 0x274c0ee838b0712))) (q (q (w 0x26ca0b4cafd0756 0x1a14370882313da 0x16f47fa867f092a 0xac456e90870982) (w 0x428c1318f8501a6 0xe34099813706e6 0xe1c2d080d70002 0x77e4e98afd03ba)) (q (w 0x1e340948c3307f1 0x372a0f1c491177a 0x2c1c33185e90c8a 0x77c2e9860503c6) (w 0x3df450281090f16 0x1dd43938aeb150a 0x3fcc06b83bb0eda 0x2b7484384c103d6)))))) (q (q (q (q (q (w 0x98c7c280d30562 0xe1c2d083732146 0x4cc09b89511176 0x44e981dd071a) (w 0x2bf41d58e5b0116 0x1db40fe841681af 0xaa476b806b15d2 0x25bc04580d71f9e)) (q (w 0x22ec4a8899302d2 0x4c1d58e5b026e 0x3e140698add0982 0xdcc85182630002) (w 0xe3409983890716 0x2bf40ee83870b42 0x105a0b4c04313a6 0x1db4154808b00d6))) (q (q (w 0x1d7475f406b9dae 0x3e1419683371fe6 0x314c75f41e395fa 0x1dc81b42278eba) (w 0x9560fa88eb216a 0xfb429486390585 0x17a42f6860b0d56 0x78c1138ff304aa)) (q (w 0x1ac4b78a63048e 0xac456e90871fea 0x428c1318f8501a6 0x404c4c989511176) (w 0x5a41d58e5b026e 0xe2c000838d0266 0x3b5c3b88a0f0712 0x274c57e83870b42)))) (q (q (q (w 0x13040ee83730086 0x16f45728ff280d7 0x2c3c03585d30882 0x3b5c3b68773143e) (w 0x428c13184c11f0a 0x10c1c385a106e6 0xeac72d81371326 0x2bf40ee838d0266)) (q (w 0x17a2035c00113a6 0x101c59e8605160e 0x35c7f9896f03be 0x404c0358fcf03d6) (w 0x421c1d58e5b026e 0x428c06982b115ba 0xe241c580011f0a 0x2bf40ee838d0266))) (q (q (w 0x7ea000c04313a6 0xea4000406b866a 0x7142d8400195fa 0x5a61038efa81af) (w 0x3bba0eec1352075 0x1e1a0efc3f115de 0x90449c41e389f6 0x212a0f5c99312ca)) (q (w 0x1694298901d0ade 0x2132113c50d0b4e 0x198a120ce6b20be 0x18f422886671fce) (w 0x1b0448a42559bde 0x240a1bec90304fb 0x17921edc84b01fa 0x16821fbc6051f5a))))) (q (q (q (q (w 0x52c48d4017802e 0x252a1fcc88b12ca 0x3ba412944098d82 0x3b1481e8184882f) (w 0x13841718682883b 0x10f617581d08847 0x3c94280827511a1 0x5d47f1444195ca)) (q (w 0x27ec47444958326 0x23e2252c9a51352 0xcdc4eb44bf92f2 0x227a260c90f128a) (w 0x33da262c8971d46 0xd14511425584aa 0x210c066894489af 0x24ec49a89411292))) (q (q (w 0x204c19d8e28819b 0x220c44f88371136 0x29ba277c891112e 0x1402278cdf108de) (w 0x22422b3cf2504ea 0x405c835456f9dc2 0x25b44b8884712ea 0x226c04589708ae7)) (q (w 0x7f413e8b248aff 0x1a4c673458f8d8a 0x17161f885108b87 0x2ae473087411739) (w 0x17bc2f38ff48b93 0xc4c35581f50bda 0x27343b88aab141e 0x27bc7f981930776)))) (q (q (q (w 0x14a42a385190b66 0x168462c846706e6 0x2dbc65d86e70dd6 0x3f3c1318001059e) (w 0x37147fa45cd93a6 0x14822eac1f503fa 0x5c59f45e7a186 0xcec4e987f9139a)) (q (w 0x8c00082df04c6 0x17242e6401795fa 0x44e982df0cf2 0x4c22e4c02315fa) (w 0x5c555831501fa 0xcec29482cf0326 0x416f826303f6 0x151c7f98afd0046))) (q (q (w 0x2ff200bc9d3032e 0x16841b9838d2196 0x1b9c66a86ed0d0a 0x5c2d98e3508ce) (w 0x14a44e98197173a 0x98c0fd833b0a82 0x2bf4011800105be 0x202200bc5471fe6)) (q (w 0x161c2c18aa302b2 0x6b44e98023004e 0xcdc07b8b5a832f 0x16847f983730a46) (w 0x335428086ed0cf2 0xb7c13182cf0dce 0x40cb85b10326 0x5c4e9802315fa)))))))) (q (q (q (q (w 0xd9c37545cd835a 0x148421383ed0d22 0x19ec2e445fd8b5e 0x173423385fd09b6) (w 0x274c00b81970b5e 0x6b40118afd0002 0x7f40ff8b24802f 0x1fe459881fa832f)) (q (w 0x7fe16f82631556 0x172657e83670001 0x3fcc57e81ff0001 0x1bac34280231e4a) (w 0xcec0fd41ff93a6 0x148c07b81ff062a 0x3c943758ff30cf2 0x98c4e982cf0b92))) (q (q (w 0x2bf4011800105be 0x4c20ffc0170252 0x4c62d08afd034e 0x17262de867b1939) (w 0x28f469984650795 0x9c0d6800b21ce 0x16921e5c02303fe 0x3dc24883190ebe)) (q (w 0xfb41fd8de51972 0x6b416f8263059e 0x9c2e48d3f0ad2 0x4a41cf813103fe) (w 0x2bf400089d3002e 0x1240fd45cd8046 0x1dc04c8e5b0c17 0x1734232845f0916)))) (q (q (q (w 0xe7c2d083cb03b2 0xb7c13182e3059e 0x8c0138afd0002 0x175417743cb83fe) (w 0x7fc01385c90796 0x8c00082df04c6 0x3f241e341ff95fa 0x10c2ea85bd0cee)) (q (w 0x274c1b383a9162e 0x8c00082df04c6 0xf1e0ff81ad15fa 0x396c021808b0c15) (w 0x98c16783ab0752 0x2bf4011800105be 0x16841e383cb92de 0x98a1e3cafd073e))) (q (w 0x8c00082df032e 0x1ac21c419795fa 0x98c16785a10262 0x2bf4011800105be) (w 0x1ae1e380170252 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,15705317591),(17,242),(18,130568453148416927244681254),(19,133605495595214),(22,76473745654670720771915854),(32,132505983983792),(33,1425454),(34,1040449725517127830),(36,2398324455051618361358),(40,14027415695),(41,1035951066442899487),(44,76473228853040000707387482),(53,1053960523190509615),(54,8782716688776668839248514517295126),(55,1035951070201561121),(56,648571678628700176),(58,515044717463179285298995609736),(62,34155991682691367767949329),(74,16241369112),(75,1085481322133446801),(77,932356186829086859),(80,16913416216),(82,927837191354318991),(83,117659959279767),(87,36572404367797585294180384),(89,10588822942266880737311),(92,435806883542358030672054009992),(93,6288141257870824840332470433357874),(95,279800745413397015364444094489),(98,9335137998015148032176),(99,708186330525489717430808944659),(101,9187505493130878361745),(102,5030631862445970944704149973303328),(104,1271282688770091462077457424766480533688680471),(105,15704932439),(107,1013430876934512797),(116,1080987070233444441),(119,299615645461810701747874029590),(121,1916992),(124,113647623771502378138214455),(125,1139547611097399374),(128,1499182),(138,100610615795727),(141,1135030262003638302),(143,14508844000472858901004305),(144,596758433233301089616807780384),(145,2398324453952576544793),(147,11437274089914821189654),(148,15705309280),(152,128655746146337),(153,15704752156),(154,85765866643483),(156,105563720744993),(157,9335174031211086225629),(158,927808049665204302),(159,1040445326866129038),(160,711654509138894875),(166,1825580289944514897476308764278790),(167,15033172027),(168,2398328957002448101393),(169,8412683688093565460615),(170,10551830369978246414353),(171,102265185861787),(172,1026944424327389391),(173,102265185853575),(176,16913121358),(177,1080987069696835665),(178,626472924403031012219519860928),(179,76473745663681218024734920),(180,626471715551038917278556414121),(184,9334917296341887729697),(187,66497856824778177679360139),(192,1616822506151526422),(198,117659959279639),(203,128658295873575),(212,86871888756769),(214,1917157),(215,4543690597877144389958563132596246),(219,123158188392481),(222,9187573055923462873261),(224,1026942225236975816),(232,282270278373146871828672757766),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,837755294678491163),(239,31435871731116696058249230),(240,92918531571846),(241,75264524628592021319811256),(242,74962367019223544285446278),(245,4746593936584428865029299748855840),(248,626472924402976964624937893966),(249,194621209395299),(252,118071179614531193319503968690908673177191760875039581545097805846),(253,1916952),(255,15705243863),(256,1139514622124236944),(257,626471110534654719161581936782),(258,1058472916629209118),(264,819750800968704134),(265,1035929631336022183),(266,1035923583082487942),(267,12322933991431280402446),(268,1035927981531652230),(269,102266997989522),(270,8744783628215493673102),(271,616562149463711930147339354166),(273,239478555724302879372056982676053456799775627191435274),(275,12987642788329774776352),(283,136905573990569),(288,1008893188418838559),(289,10994736881380184383498),(290,1139539913509036205),(291,571997215260460432665081200814),(297,837765199746654346),(298,76473450479740095229968564),(299,1058470171138973835),(303,297137347494756763937762803746),(305,15704965174),(307,1085497266461343889),(309,9335115480016877224109),(312,12617969311017995788313),(315,195611453197918226425913270294),(316,1860102650487037974),(318,138550679658550),(319,12618009843414642122777),(326,71335294263840300300902575),(327,72846304000435343800713398),(336,76473708761182573486997692),(338,13577348635934796931113),(342,4665414777546452971113285337604128),(343,11806208971389213605905),(344,14362787926),(346,102816551452718),(349,1139536065151377565),(353,113813212414094),(356,1139543211977072800),(357,1080969475564880016),(358,1013428677374107799),(363,11289920815357093109778),(370,837769598330101906),(371,8966158069548157690003),(372,76473745663680668939722921),(375,1531950),(378,8560329705972183711912),(379,41210408780411560557331122427602919438),(381,164715609380834053906844411840907626881046),(386,1085492319867273425),(387,9187523502581048852648),(388,136904768463029),(392,927828389891940385),(397,31131869222130632009891854),(399,76473745663674068514472104),(400,75264598474127207284015278),(420,139104932995265),(422,1121529913448865973),(425,136352328261814),(426,11806208971939372072977),(427,136352328261805),(443,9187577560622870315189),(445,123617277192009961460531234),(446,16912924726),(447,112736502093620529255030818),(449,2515266397298923014271456770277404),(450,58035412769258448464633883),(462,299616552525263421529146122272),(480,75264192600716640590979254),(483,15705235495),(485,15705161793),(486,9187577545776375972001),(488,616567590220394194411441193128),(491,188030850195478),(493,100061598179351),(494,8412710712440176369806),(495,14794739153262386675778),(500,1117025214175879373),(501,75264598469620858474914005),(505,1085496716772851885),(506,34155991763778153507848224),(507,1085497268072366249),(508,927843788423544859),(511,864726315042070545),(514,8892398125847945208020),(516,138551350747200),(520,1302574),(521,1035947225669755014),(522,7932964730244871307328),(523,56221766037669437796352171),(525,891425031574052344718489354278),(526,10552375365456609140750),(529,1094498968694907027),(534,4464634531228745654297),(540,279794095989347741577211330592),(542,282270278373169389826809610246),(544,626472924476817994562544238760),(545,12987052816778924843040),(552,1062978719844016334),(553,13245271208861257801798),(556,12987503189936136970272),(557,124523344331401877609070604),(561,12987052816778589241376),(564,2028466291749516073564784185065478),(567,1080969473349263407),(568,26297162157915291007500302),(570,1121528814205796521),(571,1657439569421598768),(577,71946493708433412669367604883407241247),(586,554663635604325655665584472097),(588,1400667868462891030),(593,1085481323139833991),(594,7626800101776549316084055187292256),(598,1026937277300465809),(601,76473708761182573151494313),(607,9150449853955188408377),(608,9150666030035837517881),(610,931005871429635980159749652510),(612,8855410050012112601245),(613,8265082710607321956496),(615,8855446081008154804368),(617,76473450479738445022986409),(618,8855279414832968810608),(619,299615645461932312132623532057),(620,616566986015747811328042590413),(622,68917073721254765286047891),(626,4340945741489597362302450498011150),(627,121509860958346),(628,279807093454649707523289243680),(630,2398324453952106733582),(631,614090803521236674389535227934),(632,39881018525342561399556333858569052186),(633,130304208887976),(634,128655746875456),(635,16617236399593237087901235419493253126),(640,1139547611231781084),(647,7674777888649368551563),(654,10551929453568162258970),(661,128647222796317),(667,1917121),(668,123314123386405014953541657),(669,8855446047466539458593),(670,1085496718383653069),(673,1121521666105204940),(680,136354476007638),(682,819754099772031030),(683,3579082724901046706193),(691,1139547611231649965),(695,8265069173412978876431),(696,1139547611231699154),(697,5030631862445306370962464950312992),(698,1008911880117420065),(699,123315045737123898500644930),(700,9335147007963584798933),(702,1139544861915750605),(703,8855364983772758269967),(704,1117024664621220021),(706,4665484102188652763256395961466894),(711,1135033562148757543),(712,8892389117548709028049),(714,7969961829223347151006),(715,34156139337730741036646417),(718,9150670557827942711496),(720,15705047104),(732,76473450479740094089068732),(734,15705358563),(735,1139540462124204220),(736,136355885244595),(737,1139544311152943261),(738,12618036865563303231567),(739,1445780281935847462),(743,34155069282441684479819793),(749,31435871654537908059422734),(752,130305752514731),(753,9150666051479267909830),(755,626466576952150700410548142287),(757,73450914551752541345202310),(760,118211593429015),(761,614091105937177056826095231183),(762,601709892044926880138495885490),(763,1121530462130905259),(764,118211527385238),(765,10551893412126692392977),(766,344406135249308220993723874277912777023667),(767,1067478470845169864),(777,626472924476808986263375249577),(778,1080992019110232232),(779,623996742093032377856596467912),(780,1117024664621220008),(782,436899197472727065),(783,6957173539756478022558477596229657),(784,19647258389713345988214801),(785,34154552728566677006180377),(793,8892393606853006991505),(804,15033909344),(805,128654806810711),(806,9298244509316563935374),(807,1135039063399170220),(809,710614156725252678529719926816),(815,2398346975798534291481),(816,1139543211641512124),(821,100953275899579284265820174),(823,76473598080715931871019216),(824,1819518576525467666),(825,18777373921610477701906416211834716191),(835,13872496542212319518776),(843,279807093454505574191325200401),(845,72544293924475519219761333),(846,9335169527061367193780),(847,126456119107681),(848,1135043461982617780),(856,511841506800300719987525046715560516452374),(858,138554170064950),(861,1013430876934611147),(862,19646778751849431402987537),(866,16913317990),(867,138554170409056),(872,138555110015096),(875,1121524965713928361),(878,7627097172625338603273428251639856),(881,9150512907648506642489),(887,9187564041576979857568),(889,14351864145614343323654),(890,8671005660219421343883),(891,14315123789751604543522),(892,2312442300355490579888528234397714),(893,42041297796418856933272514776873041942),(894,15089733908562725388294),(895,15089887040847405711394),(896,4340945734233459909459250740641806),(898,11843318655411645177888),(899,3547439),(902,911196412064140109638250856502),(903,3481873),(904,36574175471421784959795225),(905,14362001441),(907,3318037),(909,3449113),(910,3514649),(911,3547417),(912,1292558934397468686),(913,36574175471421784959868953),(914,36574286124867380379582496),(915,3383583),(919,1585381974309830688),(920,1139535512979595432),(921,14499591230488700059682),(922,14647165183078376472610),(923,14794739135668052885538),(926,1139547611231617208),(928,1139544862318362829),(929,3186987),(933,19647258394225192691089440),(935,3481903),(937,8892344074954157195424),(938,9335174031760976093372),(941,160950038534037874867708354574),(944,972895730905047175),(947,3547447),(948,10552379826725038841878),(949,972895730301067431),(951,9335151504415446753448),(955,3547457),(956,3252579),(957,36574286156395326617550880),(958,827043686533867342118183862342),(959,3252585),(961,15052993570294320398402),(963,75264524628593670587252920),(964,1035908187906162790),(970,8966180598543021744334),(972,8855486620552029077654),(973,3514703),(976,113808983597127),(977,12618117929806504124441),(979,3514711),(982,86447346507248549999083611),(984,9150593985088197378198),(985,1080944184179867760),(989,8966090515553747280019),(992,136355885326525),(993,4316799350066922192914),(996,76473745663680668939780273),(997,1121528812326559913),(998,31435871654542306642878486),(1006,1085496717980852429),(1007,14508844018487257410486286),(1008,3579064710499651502097),(1011,614091710584585833374241325254),(1012,623993417178057513059625566343),(1019,1094498417932353582),(1021,1008911882129981473),(1022,1139540462862295211),(1027,1013428677374484683),(1028,8634044614779057307849),(1029,7464483870335431241857682461565031),(1030,1612416766616289350),(1032,9335079445719749492893),(1034,936862535436583047),(1039,10551929459065653248025),(1043,12987070831177367224352),(1050,5132029055486136986701179913887948),(1053,80273610948632),(1054,62871780463825522980520080),(1071,279803768576604364068803043350),(1072,9335174022963675136160),(1078,71946493676246668789299004826024402958),(1085,8486322008206566809616),(1087,1040450275608019079),(1094,2312442301262406305528384630046738),(1098,1116994968142667834),(1105,1121528812326690992),(1108,819735405792378934),(1110,102264380407942),(1112,864771402066083904),(1115,931005871429744064899861381174),(1116,14315123807345938333762),(1120,19647258430245742634549270),(1121,7822338331537795268742),(1122,571996610281023758743960379530),(1124,9187577560622870315190),(1126,851282596369686674),(1128,1026919683100868776),(1130,16926990841650492131713038),(1131,1134987379708313724),(1133,1139544312226742453),(1134,72846340947973834312122568),(1136,12987016787981637378080),(1137,76473524271219989628461263),(1139,1612416774937829414),(1141,972895730300936330),(1142,2312420019852856447709170228224006),(1143,626472622208501129055070486728),(1145,1139543212648169641),(1146,12214837302),(1147,1044962121035997319),(1166,8265105217604838694970),(1205,9335174029561348718773),(1207,15705161806),(1213,1080966172666748955),(1215,9335169526511208628397),(1217,11142342363015744405542),(1220,76473450461725696653500592),(1231,1008927827130237128),(1241,596758433233301089616807788576),(1243,9187564043775399035049),(1249,710654055225011279457386168352),(1254,1020139065046356348182167224352),(1255,34155069282443334821085215),(1257,2064618),(1265,864786793550454801),(1266,864791189852258327),(1267,136354476007629),(1268,125359158403281),(1270,1085492868750647441),(1271,136352328237113),(1272,3383655),(1275,1139534415279661201),(1276,1364647868610920486),(1277,9150621011627119288416),(1278,1117019166458298457),(1279,8486047271590759768153),(1280,9335137994166656237728),(1281,1117024664016519257),(1283,6420237140058287759494),(1284,1058459725644046478),(1286,1292568830941724704),(1287,3449209),(1288,3088705),(1290,626470506330021830932468957355),(1291,3088753),(1292,8264979067335235330075),(1293,1117015867454554321),(1294,1094503917638443206),(1295,3383599),(1296,7084346956007787978896),(1298,36574286124865180886564896),(1299,12987485162342346924063),(1301,2892063),(1303,3088695),(1305,36573843430029008950460454),(1306,36574286196931022469922886),(1307,3481959),(1308,136354475982937),(1309,1080963973643771961),(1310,972895730972352647),(1311,1139543211641249949),(1312,8412692695292820635790),(1313,3023207),(1314,3547423),(1316,2515288693821595256373964144181282),(1317,11142297321521979711530),(1318,1022419930287661190),(1319,71635164107590728847581198),(1320,136354474958935),(1321,11806425149669892284448),(1322,1080949679992873053),(1323,2482463),(1325,1523819),(1326,10551947470165694996494),(1327,1008911880251637793),(1328,1094477525801844870),(1330,1013423728900579470),(1331,11437526296992653131814),(1332,9298276039463032791218),(1333,34156139369264188121284678),(1334,72846267160992591470190726),(1336,10551974489564368805902),(1337,72844864978737964850069660),(1338,139104596893867),(1339,1139543212648366288),(1340,1139543212648120490),(1342,1139547611231568050),(1343,19647258394216945615552526),(1344,1085491219751624864),(1345,8523368657784717525126),(1346,3514721),(1347,2892097),(1348,1445708812874547232),(1349,121510397894811),(1350,3481935),(1351,1085491219751575712),(1353,3449143),(1354,15532703475857474396182),(1356,2064570),(1358,29319698144469983294652438),(1359,9335079445721628926112),(1360,1040449725382910154),(1361,1139536065151606984),(1362,819734299099193360),(1365,3383607),(1366,36574286156372784414244886),(1367,1445722008624758840),(1368,11843201539279130247199),(1369,19647073926779507122053142),(1370,2810167),(1372,16980418780),(1373,3449175),(1375,26599578080260235488083990),(1376,3383639),(1377,3088727),(1378,26296202859679909463449626),(1379,151046518514938761147261861910),(1380,1292563332980850710),(1382,14508844000472858901004302),(1384,40546382714877364928629657437309501462),(1385,3514655),(1386,1117024664621293736),(1387,9150593972441799458873),(1389,16980418748),(1390,16309330098),(1392,7084265876919165763648),(1394,1139547611231699122),(1395,1094504467595583658),(1397,3383631),(1398,1044962120431968425),(1400,1139547611231748312),(1401,2744607),(1402,62871780463815627174445190),(1403,1085494517078286505),(1404,2941271),(1405,255042247670909137507758366745),(1406,1917114),(1407,2515308503280075497716417898545186),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1412,9150670557827942449320),(1413,16711983288),(1414,132505715417264),(1415,3481969),(1416,74962034905761082764812448),(1417,2150183023526277184971203076702218),(1418,129206173802669),(1419,1139536064614637756),(1421,1040445877024571527),(1422,963883576465236046),(1423,1139543211440201929),(1425,1035877396009836583),(1426,1035927975893524519),(1427,1058460275534192779),(1430,1693488165703065656),(1431,6862832853051513225232),(1432,13872496542762679066649),(1434,936862532081139847),(1435,4464580488031405129753),(1436,136352327213111),(1437,1121523315976560841),(1438,1085492868750647503),(1439,13872496542762075086873),(1440,13208332681418425950255),(1441,139104060145781),(1442,129207784038539),(1445,13872496541113814548536),(1446,1139543212648317098),(1450,1139544862318485724),(1452,279794095952431733781381193750),(1453,19647258430258388293386262),(1454,139104060407989),(1456,1085481323139809415),(1457,911200341589544643311241584688),(1458,1085497268072218825),(1459,76473561092630749182853276),(1460,1693488158186602552),(1461,1085491220020134095),(1465,1080959577744744497),(1468,3023191),(1472,8486470663288824971407),(1473,73450730012249808406995078),(1474,1013428127551529110),(1475,68917073721254765286482070),(1476,3449191),(1478,118211594215559),(1481,1085485721589465289),(1482,118211594494102),(1483,1049462423001170121),(1484,74962293209726508034818248),(1486,1026944424662982860),(1487,7084401006900703273116),(1488,968389382498336903),(1489,1121521666642092236),(1491,71333707672649395509747776),(1492,1697914241036337190),(1495,8302025742199469367447),(1496,136903694032953),(1498,9187577558973267247304),(1499,1085491219147604166),(1500,11437373169657520209951),(1501,1099011914909532372),(1502,1085492869623087313),(1503,1042418959786412277015595376678),(1505,1094498966211584147),(1506,123709823721632),(1507,139104060383445),(1509,963886330949066886),(1510,29319845722916825407553568),(1512,133605831188693),(1513,12986944727638752886809),(1515,8855486620551492485288),(1517,4612122915974116999197),(1521,8966158070098450620623),(1522,2398346971400487747601),(1523,29319808829440772280672285),(1524,3579078226246335963158),(1526,1013430876196315281),(1529,1099011915513651410),(1530,16926990841650492131688462),(1532,11806479192865420607517),(1533,626472622171585122908642083016),(1534,36574286084320138514333728),(1535,8855450584058294812829),(1536,9335137998014275797193),(1538,1544788004408262688),(1539,29319698144468883111936022),(1540,36574175493945280184918033),(1542,1292586425275514912),(1543,29319698112917294823981070),(1544,34156139261156903793066016),(1545,19647221536757595215470614),(1546,131953878524016),(1547,1139539913509298381),(1548,1099011914909311159),(1549,1116992769119412278),(1550,16926990841650492131721238),(1552,1062978719843991756),(1553,1094503917571096746),(1554,8412692694743064821902),(1555,8412683685340961161351),(1556,26599578134303431016497166),(1557,29319698112917294823981078),(1560,1085494518957400233),(1562,102266796220470),(1563,76473745663680668939780263),(1566,571983915489858026226276548746),(1567,2292152473388800892537029227970585),(1568,75264524642109967430238414),(1569,123615100291544634567647238),(1571,4868332964280764831693917704011823),(1572,7261706826296608980219839304622159),(1574,2515308503280075497729613917339700),(1578,1914087023150120998),(1581,1139544312227045589),(1584,8486475169637500305608),(1585,122407096840658888262115334),(1587,118761685926023),(1588,113813010128967),(1589,114363102478471),(1590,1139543212648243401),(1591,1026944424931295389),(1592,118211593576519),(1593,8412728726288929980573),(1594,74961665925842512922607814),(1595,123160135016604),(1597,9150598488137800417440),(1598,299615645461891771489036132384),(1600,9298276039463033012434),(1602,1121520017039089872),(1603,132506990280809),(1604,13208413754460270772294),(1605,1121523315976634537),(1607,9335151509363786260680),(1608,9187577560622870356153),(1609,1121523315976364201),(1610,1121529913046130869),(1611,7896134317234737184967),(1612,279805884750272098667825020966),(1613,851278747542053002),(1614,1040450275608510671),(1615,73450914556265487358607560),(1616,8892344068353730928655),(1620,133605831155925),(1622,133605831123122),(1623,24181431311140196295327758),(1624,255041945144283802426570653710),(1626,1094503917571219669),(1627,119311374639250),(1628,1053956675907190982),(1630,139102986313901),(1631,9187573055923462873301),(1633,14564352151),(1634,123708816728209),(1636,1445722007819452472),(1637,76171292834334579537576138),(1638,596758433233301074223644999712),(1639,117651435413527),(1640,1139544862318100653),(1643,139102986346675),(1644,57126209611323005865492512),(1645,1121529913046376658),(1646,26599578134303431016529945),(1647,1589872377649922080),(1648,100059853537310),(1649,8486479672687237652682),(1650,7084346957107501006992),(1653,1013428676904624273),(1654,1139544860908806301),(1655,1139539913106604205),(1656,1094498968695120058),(1658,12618009843415447429145),(1659,9335137998015013961932),(1664,626472924366164552817562976456),(1665,34155991687204313848217632),(1666,1139543212648267957),(1667,1044962122311000233),(1668,118211594018951),(1669,1085496716772876464),(1670,1062978719844114637),(1672,9335137998015148269772),(1674,8892357587952868188320),(1675,1117027412326662344),(1676,1085496717980688557),(1677,9335137998014946812064),(1678,1121529913046163637),(1679,1139536064882999453),(1680,1058460275534569670),(1682,1139543210836074669),(1687,117659959222411),(1691,132506990485680),(1693,623996742166823858302160109778),(1694,1094504467595583690),(1695,1139544311555875029),(1696,1139544311555596466),(1697,1139544311555612853),(1702,10551947455322220896270),(1703,623996742166823858300951838766),(1704,968388282986668167),(1705,851282595832750218),(1707,1139544311555645621),(1708,127008761258150),(1710,1135043461982617789),(1711,76473524293741835720483018),(1716,837768498281513018),(1717,1026942225639629000),(1723,851275998628765834),(1724,76473450479742294387597524),(1726,571996609764109550677863374870),(1728,1139544862318485692),(1729,8670996651920655474888),(1730,5050921703014810272329389951074478),(1731,8670987639222433071242),(1732,9335169526511208620205),(1733,9335174029561080512725),(1734,10551785325185745502233),(1735,123159866687693),(1736,1121529911972421813),(1738,1139539913509134509),(1740,1139544861915488429),(1741,67707778714526292569571424),(1742,98416425255046),(1744,114363102224523),(1745,1058470171206344843),(1748,10551929453568162258958),(1749,9335174031210683621561),(1750,8966135548799832473746),(1753,968361341193633882),(1754,8523413684433464967302),(1755,11807033199941621514272),(1757,968391031765778567),(1758,1040445877024710791),(1760,1040450824827379878),(1761,968361341193633816),(1762,1040455773166624934),(1763,5387070839943407804471),(1764,1612398074918617126),(1767,9335151502765642449052),(1768,8855274904080005603375),(1771,279794095952418218034696757270),(1772,8412692696942356586638),(1773,128107534688406),(1776,127008760782983),(1777,1040450275608436886),(1779,8486511180284925698087),(1780,75264487744115471537578184),(1782,9335174031210683580598),(1783,129207784546474),(1784,927828394320977935),(1787,12617969311018801094687),(1789,12987070831177165439005),(1791,1085496717980573866),(1792,26296202859679909463449614),(1794,837722860897443871),(1795,7600923336362504347663),(1797,9298276039463032750258),(1798,12281397278),(1799,9150670557278186635437),(1801,36574286124867380446691360),(1803,1094503917571063974),(1804,8486466157489234174016),(1805,1094503917638443174),(1807,121510397894802),(1808,1139547611231781052),(1809,837701420219359255),(1811,8892375604000980631728),(1812,36574175471427282584936465),(1813,29319845682389375690997777),(1814,1139543212648366256),(1815,1139539913106628796),(1817,7969961829223346978962),(1818,1026944424327389329),(1822,12987016787981905813536),(1823,16912728094),(1824,1013431425616298014),(1825,1094498969366208720),(1826,13577348635934797389872),(1827,111225640025577860217970735),(1833,819741997962567710),(1834,12483543070),(1837,15704768542),(1839,86867928686625),(1840,8892357587952868196564),(1841,9187505488733570433170),(1842,68917073743778261719703712),(1843,8412728725739174199456),(1845,86871888371745),(1846,1094503917571219657),(1847,7600878300365559554063),(1849,837769590141607959),(1850,7896161342680993431751),(1851,108202698242195238399959087),(1852,114912791191690),(1856,9150666051479267508390),(1857,8855473083357954695207),(1858,8707921672960638042284),(1859,73450951463264431780536494),(1860,123155906691105),(1862,9298240006262598221958),(1865,711635267551420446),(1869,124806650757288),(1870,1026919682631073959),(1872,1117010367546597430),(1873,13872496542763753201720),(1875,1139547609755197624),(1877,13208413754460270772262),(1878,8486430102296889712670),(1880,1121521114201645228),(1883,1026919682631098536),(1884,8486430115490425069607),(1887,1139547611231748280),(1888,255032272593907155633241767950),(1892,9150620988537844391975),(1894,12322780866295170981919),(1895,100949106358957323512569887),(1896,11437373169657520111647),(1897,7969961829223145488518),(1898,72544035498842526474166311),(1899,11806425149670160719904),(1900,123158188507169),(1901,11806208974138932191257),(1902,11437247068317056942099),(1905,23878056036510077672480790),(1906,2398328957001978265617),(1907,16711983320),(1909,1035914782559445025),(1911,12322888959833724805134),(1912,10551749296938616569873),(1915,76473524262212790373720271),(1917,76473598089726430331855014),(1920,1121530463808970936),(1922,1085497267669303441),(1923,1139539912234213546),(1924,1085496716705767594),(1925,8412728726285708402833),(1926,13577312602188029632529),(1927,1094498968627724434),(1933,1022632166377712273343293677590),(1934,8412728728488490205391),(1937,1139543212648267893),(1938,1139547611231649980),(1940,59822521789457141373682874577469112358),(1942,9187505493131415257245),(1943,14362820694),(1946,9335174031210683621558),(1947,14757953769650516557876),(1948,1360184397399375886),(1949,122406174417886809864421391),(1950,1139544311153205436),(1951,1139543212648169648),(1952,1085495068646301872),(1954,129206173704365),(1955,139104060121269),(1956,76473745663674069051441309),(1957,9335147005214604058805),(1958,931043344219167655751412285492),(1959,128657223270486),(1964,75264524628598619060306077),(1965,113643491624268673533354039),(1966,16913006656),(1967,9150404801458388541468),(1969,1085494517682217105),(1970,14206428078128464511811598),(1972,108202661326189092844003375),(1973,9187573052623585460403),(1975,9187527987483609186358),(1977,1002758937318736161087940681743),(1979,26296534923593984359268377),(1980,9187577550176570228920),(1981,1121528812259319953),(1982,10551893420373096783894),(1983,86441406191725022686732313),(1984,9335174031210079502548),(1986,1982698),(1987,76473229087284912872612040),(1991,23878683284360327426474001),(1992,9150404794861318774800),(1993,792356585258722879859044245536),(1994,7600923328665922953231),(1995,279807093454708262015361998880),(1996,1134986277444886544),(1997,1080949679992332315),(2001,1292663392767180848),(2002,1916995),(2008,963870381855465495),(2011,1103507265045233832),(2012,6863008500583537827867),(2014,1085494517749383337),(2017,1139539912099971242),(2019,1612413468081176614),(2022,138554573144176),(2023,16108044400),(2024,16913399920),(2031,8523413675636834746439),(2034,1026919682966642856),(2039,1139535513248047272),(2041,16644915320),(2042,15705358438),(2043,614090803558139169737283010694),(2045,138554169868318),(2046,7600896314764337471503),(2047,16912613392),(2049,76473745668175471400419512),(2053,1523736),(2055,102266795941942),(2056,12483739702),(2057,98967590600794),(2060,1116994968679555130),(2061,1094503917571096749),(2066,1080949679992872993),(2068,76473450479738993033724076),(2069,86445058939785592957034518),(2071,1040450275608486038),(2072,1058470170803527819),(2073,13825949774),(2074,16107651184),(2075,69823878775441777262977166),(2076,72846414748457629229113520),(2080,10552240204141474078742),(2081,1040455771018895529),(2083,9150512881256066572303),(2085,8560262142083443261511),(2086,15704997912),(2087,12483428368),(2088,86871083008033),(2089,9150593984536695742522),(2090,9297870667660967288857),(2091,100949475365900790123339790),(2093,36574286196933771584536624),(2094,1035945570160394329),(2097,15436562534),(2099,128657894359136),(2100,13208765039629923311714),(2102,4543774792309250200223153719959688),(2104,2064567),(2105,864793393640513569),(2106,8671005660219421368459),(2108,102262702088249),(2111,12886425664),(2112,1058460275534078091),(2113,1499200),(2114,16107626608),(2115,1139544310817661106),(2119,1085496716705276043),(2120,16644522104),(2121,66526493810745),(2123,74962293200719307437891782),(2124,8892357580805170086086),(2126,133605830647955),(2128,76473450479738993235148974),(2129,1917111),(2130,123154966519841),(2133,1026940026213728456),(2135,936862535571259531),(2136,73450656270314461604733078),(2137,1094498968694874259),(2138,34154552733070276633559054),(2143,8671010164919097753807),(2144,8634116679520457720015),(2146,7674777882052298899627),(2150,1080943082922844193),(2152,614090803558058118686878875786),(2153,1139543212648112304),(2154,4888645085047202395536500210270233),(2155,8744815161659289624774),(2157,76472970819351034407256224),(2158,972895731106586825),(2162,38219483530618670629929661365341126678),(2163,118761685377159),(2165,86867928891425),(2168,1053947873035296801),(2169,968372336846889098),(2178,1085496717645291693),(2180,648554082684100624),(2181,79169199546399),(2186,73450582442805770187129014),(2188,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299c19b8aab1399 0xe7c1e585a08b93 0x3c947f943cb95fa 0x98c16789d30b92) (w 0x2bf4011800105be 0x373c3458bfa85bf 0x140c6b58d1f1542 0x3f3c1e58b1f05be)) (q (w 0xea458b804300d6 0x7fc29481ad06ce 0xe7c09885a1078e 0x44e980170252) (w 0x18c2035c02315fa 0x1744f181871f46 0x221c40d8a5f0136 0x12440ac84ad1162))) (q (q (w 0x122403b90e715c2 0x136c4a2893f091e 0x149407b852109c2 0x13cc31a409b926a) (w 0x15142d741318c5a 0x2ad428b41ad8b3a 0xebc52f42df8632 0xf2e6a98630878f)) (q (w 0x1ddc1df829d0081 0x3d3c0dc8bd30f7e 0x152427a9067209a 0x4ec578832d1a22) (w 0x15a40118ebf0692 0x13ce30683e507c2 0x2a6227acc351229 0x27a446e44f389e6)))) (q (q (q (w 0xa3486245cd8a06 0x5946b589e91e12 0x9bc31d83490b96 0x1a2c01380411b02) (w 0x175450a8b4c8bab 0x1a2c6c0804104de 0x9c57e847301f6 0x17560118a9909e6)) (q (w 0x704008821b14f9 0x17dc239863109ce 0x18ec77380fb0e7a 0x32da10dc68b1b02) (w 0xa2c34082530022 0x35ac5cf863105fe 0x3e0413785cb1a3e 0x360410d85030082))) (q (q (w 0xd242798afd0c76 0x17540118a990d16 0x263c36789248083 0x6c4061904e8437) (w 0x1f3c54285a30326 0x17b411c846d0bb2 0x27a475f81b187da 0xba41a785290a06)) (q (w 0x2ed483185b703fa 0x37b480880431d36 0xe841d1838f1e6a 0x262c57e80410ad2) (w 0x86c68f886b1546 0x3cd21c7c0230d16 0x7a418486151e96 0x347c1c7839888db))))) (q (q (q (q (w 0x10457e846d0436 0x35ac58a438f8046 0xe3c53a8ae7176a 0x86c57e80410d9e) (w 0xe3e37280230d16 0x14a475f8cdf0b45 0x41fc5da86150366 0x79c53a8d9915ce)) (q (w 0x6ce57e80230d16 0x418c2db81fd0361 0x1f24753852913d2 0x37b480880431d7e) (w 0xe8c1a782371e6a 0x6cc1cc8d690742 0x11b41c788651242 0x1042b483730dca))) (q (q (w 0x86c5518d1f15fa 0x362a0d8c0230d16 0x373c28184fd17e6 0x86c68f8aa30362) (w 0x8c345804115fa 0x29f417e8e9a8363 0x2be428b41b38ae2 0x3cbc1f881030bae)) (q (w 0x18945eb80272066 0x37b4808900b0b6e 0x418c2f68041068e 0x6cc26881b10c0e) (w 0xc7c0118afd0c86 0x2bc439e8041846e 0x2bf463b86431746 0xf941f080230d16)))) (q (q (q (w 0x6ce0118e210362 0xf947a4804115e1 0x2bf4321868b0362 0x1060118e210366) (w 0x395476c806d20fd 0x3da402183b10746 0x14543d487a5146e 0x4044819810307e2)) (q (w 0x18943138eb10912 0x15247978bbb0b6e 0x104294842f0852 0x36ac32190632016) (w 0x162c7a48afd065a 0x8c3458e210366 0x1060d883e507c6 0x30c08190a515a1))) (q (q (w 0x5bc805901120fe 0xd3c118839902da 0x8c345831f0696 0x1b947a3832d06e6) (w 0x1b41cb859280db 0x15342a484351e5e 0xf8c1f08529085e 0x1b602081b107ca)) (q (w 0x9c8198c491e5d 0x107472a416d8046 0x5b424683af00ee 0x1db439389f1079a) (w 0x418c43081930776 0xe5c1c88c7720fe 0x181c218842b063e 0x1b457882370bda)))))) (q (q (q (q (q (w 0x8c345832d1e8e 0xdcc0d883e507c6 0x1cf2020c0410dca 0x10475f806d8866) (w 0x24d2020c0230362 0x1ae20b6c945093a 0x140c6f4416f9746 0x1060208a988363)) (q (w 0x6ce2dd8c8b0261 0x2bea118c68f06ed 0x8c409842fd8342 0x7f40c085d8868f) (w 0x402c83190110206 0x37c53e4181859e 0x53c3fd437781c2 0xe3e83f900b0372))) (q (q (w 0xb3c3b6827914f9 0x40c1c78f770776 0xd2c805901120fe 0x3c941b9832d069e) (w 0x150c7978ba30a52 0x140457e8641046e 0x10455c80230d16 0xcd45ad42799532)) (q (w 0x40c1d1907f071e 0xdcc0c090110086 0x18242f68f2f1e4a 0x402c53e82cf0b6e) (w 0x3afc21983ed09f6 0x150c5d182790c26 0x140457e8641046e 0x10455c80230d16)))) (q (q (q (w 0x25ec55f41819532 0x24c01d83ef14d6 0x413c248907503b6 0x3fc8198be519c6) (w 0xe3c0218e5515f6 0xb841d7832520fe 0x418c0c083a1075a 0xfb427d8a7d2016)) (q (w 0x8bc11c85b70c4a 0x184c2f684330c12 0x2e8c79782791d7e 0x2ae411b85290a86) (w 0x1a2c79283730c6e 0x140457e86410c76 0xee02080231532 0xc0c184806d08d9))) (q (q (w 0x2bf431d803b063e 0x159c2808f251572 0xee01180411532 0x1a4c66b90ab0d01) (w 0x5465688c28083 0x4c468800f1d36 0x39144ba406d8082 0x3fe32c849d12da)) (q (w 0x22b20c0c03b2121 0x9e6009800f002a 0xc267228a431911 0x168c2d384970aed) (w 0x2cf48578b928697 0x19841f6434f87f6 0xe1c0b843cd9a3e 0x3cb426180ca82e3))))) (q (q (q (q (w 0x38d426384c88197 0xf966628e67173a 0xf9466284b71ccd 0x10a675088b687cb) (w 0x9cc236ce210045 0x38d4407449784de 0x19d431788088987 0x9c37481590bce)) (q (w 0x9cc0f78aa30046 0x161c2c1826904de 0x10ac41e44c9997a 0x12d433786630b3a) (w 0x13ce374858b1502 0x2e241d38e7711f5 0x11fc3678797122e 0x24d47ca8e19174e))) (q (q (w 0x152649c89371282 0x15de4e481211215 0x26cc76490470bb5 0xac42bb83f113de) (w 0x32c22bbc6630bda 0x3cbc4938ffd026e 0x15dc1d38e0d075e 0x26cc19b890c8aef)) (q (w 0x18c449489d1074e 0x17560c9843b087e 0x21944d983a71ebd 0x1a142ea857710f2) (w 0x1b3c0c980430dd2 0x266484989b28aef 0x40cc1d386e28bab 0x17542bb89751366)))) (q (q (q (w 0x162c33185ed0a92 0x64c02186e90d0a 0x13cc37485b50cde 0xa7415b82bf177a) (w 0x9a4137827303de 0x132424b8cbd0b06 0x10fe21f847a84e7 0x85c2f6803d2095)) (q (w 0x1c3c5468f0d0162 0xf615984a1161e 0x247c09b814110c9 0x181c55140b1826a) (w 0x5063458236826b 0x337211bc2cf0001 0x216a24bd00b0a6a 0x134a264c9491db6))) (q (q (w 0x20a2269c63b18b6 0x240a279c8310bde 0x50418f45499f72 0x16d609c81848aef) (w 0x2aec28b85630311 0x17563ce8797148a 0x227a2f3c2a90cb1 0x17c54145f79d26)) (q (w 0x182e51e8aa1091a 0x122c6c583fb1b05 0x11cc07d90bf091a 0xc4618889348c23) (w 0x3b7230ac00d1705 0xb6c0004639820e 0x190c13546459f0a 0x13661f384d884d7))))))) (q (q (q (q (q (q (w 0x19861f68b3d1145 0x5047738303063d 0x3562181cf250e7a 0x16ec2008e6d11d6) (w 0x32b46548ed2863f 0x163479e466f89b6 0x1a261d489168cf3 0x13da34cca771289)) (q (w 0x16dc5a046b98842 0x18d447d80430dc3 0x1b0c48b83a70752 0x221c6a6872b1712) (w 0x219c49c85230316 0x2dac639819309fa 0x2e741f68e671296 0x24fc318863d0c76))) (q (q (w 0x122c03b8bb707de 0x62e25a8aa11282 0x11d467280b71501 0x2e6433382970a8e) (w 0x3d7223ac4b50c4e 0x24fc23a862d0c76 0x62c25a8aa10916 0x2e2437088fa8317)) (q (w 0x94c3a683a70c5a 0x199c14e82690506 0xb1a23ac043047a 0x2522370cf3f11e6) (w 0x37dc294852f0e7a 0x3804395832d1576 0x24c4438a5f1b52 0x1b962cd8077013a)))) (q (q (q (w 0x41fa381c3a70075 0x14479f47098756 0x1b9470c40519abe 0xe141b882cf05be) (w 0x1b044a5812f0ac6 0x24dc1d388fb0216 0x1d0c001824285bf 0x88412d86f70df2)) (q (w 0xc6418b828505d6 0x1cac3968a930e9e 0x8f416f86e58312 0x24f430d866d00ee) (w 0x221c08586cf115e 0x23ec0fe89370e12 0xcc70b8941074e 0xbac47642df8062))) (q (q (w 0x2a4c56983170312 0xa1c18d874d0ea2 0x64c566470f83fa 0x1d24121881104b6) (w 0x524631838510ce 0x22bc499893f026e 0x24ec37283859296 0x42c0fe870f05be)) (q (w 0x1b3c36083a711f6 0x186c336807720fe 0x644578933127a 0x24dc49c8709110e) (w 0xc40198e171282 0x159423842df8086 0x3bbc23f849b08d2 0xeb447d810b0baa))))) (q (q (q (q (w 0x27c40d89351c32 0x1dc49b82df0122 0x250400c88af127a 0x221c01880331c2e) (w 0x41fa16fc9390e12 0xe140c444698752 0x1b3c3608ad30e1e 0x2ce407e83170eca)) (q (w 0x210c49c893303fa 0x23ec1d3907e870b 0x1dc2348043070a 0x250400c861b0cda) (w 0x14942a38709110e 0xcc70b82df005e 0x52c34443858062 0x27c40d89350fc2))) (q (q (w 0x24e438488870122 0xb7c01785250a52 0x24601983851276 0x4dc433838d1eb9) (w 0x27bc066409f9272 0x342405a847180a2 0x9c0488709014a 0x385c1c282df1eba)) (q (w 0x11c205ac0310066 0x3c9405a8175016e 0x219c04f8ed91eba 0x24e4443812f026e) (w 0x1c2405283851a12 0xe9c16f80270122 0x27e01880331c2e 0x5b43a78f3900a1)))) (q (q (q (w 0x3d740c28c0f0e5a 0x3424384888700ee 0x24ec01785250a52 0x7f416f8027070a) (w 0x385c4a083a711f6 0x24402180310066 0x1c241c28ed9013e 0x34444a24051a0fe)) (q (w 0x24fc24884a71a42 0xa1412d8242813f 0x1efc3a48707050e 0x303c2d3814918c6) (w 0x23ec0fe8f5d013e 0x297c3678917074e 0x10c02880931036 0x14a41c2893b0122))) (q (q (w 0x1dc49c82df0a4a 0x6445789330c36 0x1c244438941005e 0xce01880331c2e) (w 0x1462f685ef0d31 0x12b44a489ef155a 0x2a4348868b03fa 0xea44a580430146)) (q (w 0xcc49f907f0d82 0x1a0434288fb1272 0x3dc0878d9d0222 0xcc45884e11282) (w 0x3d7411e8fc28123 0xfb43e88707050e 0x16dc0fe850b0bba 0x23ec02180e50d02)))))) (q (q (q (q (q (w 0xe9c1d48a610846 0xfbc1fd848720fe 0x138404885271702 0xcc49f80771162) (w 0x29e423740919282 0x27e02f805d011e 0xdc4443838d0b69 0x221a052c67b0756)) (q (w 0x11bc07b808d0312 0x12440528f3f1702 0x24d423f847d0aca 0x1b0414e894b013e) (w 0x1c1c522879b050a 0x16dc2ee87d10f9e 0x24402e893900ee 0x2440fe8b451282))) (q (q (w 0x236177894111f6 0x24fc5ce86410811 0x32140d885fe814b 0xfbc24283091292) (w 0x62c4a2846f0136 0x18dc2398941127e 0x24e42348043014a 0x2e4c1fd809a816b)) (q (w 0x11cc49c80a5016a 0xe9c1f7808c814b 0x52c29489170136 0x251423786970b2e) (w 0x206c23480431272 0x23431d8408811b 0x18dc052893b14be 0x16c5a286310b6e)))) (q (q (q (w 0xcc0518a0700be 0x11cc44384691272 0x3c2431e847480b7 0x14141f683ef1282) (w 0x24fc06f86810a46 0x38406c852707f6 0xddc204405f9162 0x17c4a28a351292)) (q (w 0x14a41f78485090e 0x148c29385b70d0a 0x38406c909d0d02 0x23c458809101be) (w 0x24e4019807700b6 0xc0a02dc94108d2 0x343467b405f8ace 0x293c31a408d8c76))) (q (q (w 0xffc40d40918c5a 0x2960d1880e8137 0xfb204dd10b0135 0x21b205accb51cda) (w 0x1d206fc2a700f2 0xe0443840758396 0x1e444d40e19396 0x67c44f4137905a)) (q (w 0x1a2c3aa417590b6 0x6c62228d868317 0xb7e1d083af1db1 0xf1a181c02f1669) (w 0x246443643818742 0xa0c1af81cf1246 0x29140c28707179a 0x18821c2c5a30f7e))))) (q (q (q (q (w 0x1d6c1e3c36506ba 0x102659e909687ff 0x110c497875b113d 0x11a61418751150a) (w 0x20c449783c7113d 0xe141ae8884878f 0x11a41e3852f179a 0xe16153904e86bb)) (q (w 0x224441283ff1241 0xffe22290a2878f 0x12c42dc863b0795 0xe9c1d68c6b1532) (w 0x163405844698016 0xe048278b550c42 0xfb425a84b90d22 0x41fc01187030b3a))) (q (q (w 0x10c1d78e550742 0xffc54c863b075a 0xe061d3821b08d2 0x11c625884a30dc1) (w 0x11c415083730701 0x2c1d0825315ce 0x18ec1d680230e06 0xe02238c3a71532)) (q (w 0x360453a837315ce 0x18ec01183ed0d22 0x86c23483ff1532 0xd721c0c471074e) (w 0x32f40d183c70ad2 0x413c1c2807704e6 0xe042518b6121a6 0x34443b08f2f08e2)))) (q (q (q (w 0x3954021846907fe 0xeb454c821b20fe 0x1c0c1d083af074e 0xaa41fa4273a146) (w 0x45c5d0435d8202 0x1c0c50d855109f6 0x428c32188e30703 0x56c0b98398870b)) (q (w 0xebc58b850700e6 0x56425485ad0082 0x27a400583a1096e 0x23dc8314041885e) (w 0xe02039c5ed0bde 0x40d2020c3850082 0x1ce0c0827300e6 0x1924039852f06b9))) (q (q (w 0x420c13990350302 0x1d8424882df1e5e 0x304481a415b8082 0x316c375863706e6) (w 0x2dcc0c985ab0d22 0x12dc54f8159075a 0x9cc020908302b6 0x340a020c0230922)) (q (w 0x56e154818120f2 0x56c0b9c19f2015 0xeb41d780431caa 0xe8483f8273206a) (w 0x5cc83f435d80e6 0x332452943818742 0x402c1c2c3450a6a 0xebc0218e550702)))))))) (q (q (q (q (q (q (q (w 0x40d45c383ad1e5e 0xe8483f818104e6 0x31ac1ff830300e6 0xe1408043818082) (w 0x413c6a88f2f2016 0xe0416f8649094e 0x604139903506ba 0x10403983a120fe)) (q (w 0x86a020d071074e 0x172c2e880231832 0x1b0442e40418082 0x1e8c80540739096) (w 0x7d44c1874d1576 0x13448698d59206a 0xffc3418f2f07da 0x2b7480d85bb05ce))) (q (q (w 0x41fc0c082e10002 0xebc72a8a990742 0xd5c1954273874e 0x29d43488273042a) (w 0x10c12981e704d2 0xe841708a99075a 0x8f41d3803b0082 0x85602081d70046)) (q (w 0x564139cce30b5d 0xfb434f8649172a 0x2b7434886df0cea 0x2a6432085bb0302) (w 0xb7e1708001074e 0x28c32484b704e5 0xebc1d6869f043a 0x2b741d381810082)))) (q (q (q (w 0x22b417080010c62 0x28e02083a7042a 0x162c80581390709 0xeb434f80430c92) (w 0x138479780a3075e 0x17bc16f868109be 0x604318863b206a 0x418c54c83a120fe)) (q (w 0x22b417080010b76 0x28e1d38041042a 0x9ce0c084d1092d 0x1a04072869301e9) (w 0x2c4797813904e6 0x316c2c584dd02ae 0xebc34f8e550c92 0x2a641d0818115ba))) (q (q (w 0xe9c17080010b76 0xb84000862507fe 0x14a483c8bfc81cb 0x5645e285af0326) (w 0xdcc342869107da 0x1a7c37686e70c92 0x28c1ff862501ca 0xb840008add0b76)) (q (w 0x41fc0c08041115a 0x28e1d38a990742 0x14a405a905b20c5 0x5a434f40e58302) (w 0xaa40728f1d0c92 0x40d400a83ad0086 0x1a1436f86370c86 0x18bc6f78d43169a))))) (q (q (q (q (w 0x2a64051867f195a 0x2b74000818120fe 0x85445683a105c2 0x560118041074e) (w 0x2b0428885352015 0x19f479787e309a2 0xfbc3488d3f0cb2 0x368c247821d0922)) (q (w 0x18dc31d90350552 0x95c5a2862d0086 0x86c1d0907f0302 0x112c01183a71532) (w 0x56a051c0152146 0x40d42f7830918d2 0x18c40d186370c76 0x41d402e809f209e))) (q (q (w 0x2a6483f81810dea 0x40d202ed0630896 0x17cc0c08b730612 0x2a8c31883ef0c6e) (w 0x2e148408da10a1e 0x10c72a805d2162 0x1a7c32483ad075e 0xe8483f81810076)) (q (w 0x542258a990436 0x28c2dd90630b6e 0x561d390a30046 0x134432b8b790a2d) (w 0x3cbc021867d0552 0xeb41f78efb0bda 0x81c70b8e1b1b8a 0x3dc2dd8f4b04f2)))) (q (q (q (w 0x86c1d0907f002a 0x40d432186370046 0xe9c54c90a30c76 0x67c1c28f2e80bb) (w 0x4204456900b0222 0x29140aa904f096e 0x10c72a8e470fda 0x17bc32483ad075e)) (q (w 0x40d402e90630d3e 0x3dc02086370c76 0xe8483f8181002a 0x17685183a71532) (w 0x3cbc805819f0709 0xeb402183a120fe 0x418c2f783af1caa 0x18c204fc3a70302))) (q (q (w 0x4352051c44b1b42 0x402c81a819f068a 0x22b40888f2f013e 0xebc0ac8e550146) (w 0x10434f864918b6 0xe8483f8181002a 0x8c1d38a990436 0x2f0a04fd0a300ba)) (q (w 0x34f422588ad1b3a 0x428c02e809f0b76 0x541d380410046 0x13fc2239098802b) (w 0x10658585210f0e 0x17621b82390c31 0x24ba04fc70514a5 0x147c6d640e58d9e)))))) (q (q (q (q (q (w 0x39b46b540f59b6a 0x101c244860b2182 0x27a45f14111804e 0x4460138111167a) (w 0xfcc333828d04a5 0x12ac78484450c7a 0x55e30789b682ab 0x1120add0dd18c1)) (q (w 0x2640ed84e1021e 0x1162e59037013a 0x26629085df2229 0x1a042ef80db0a4d) (w 0x177c21141698cfa 0x5a435785210132 0x213459b89a88133 0xfc47974169920a))) (q (q (w 0x95e0e183e4842b 0x3df20bac1751291 0x191c376427381fa 0x1d4c2d9428d8716) (w 0xb9e22b8a4885bf 0x9c2184c33b062d 0x1e842d342718a6a 0x1c9c55d87b50a2a)) (q (w 0x8cc576432b8e56 0xd5e5478c6e868b 0x10fa1aec19d0bf5 0xa5c6bb438195e6) (w 0x1bb467786310146 0x1b0442e8aa30c82 0x1514222848b1096 0xa5e4238851173a)))) (q (q (q (w 0xe1642e86bf10a9 0x211c0ac829700d5 0x1ca14bc54110a2 0xea480543c78c82) (w 0x1f9440585b287cb 0x7f463e8bbf0326 0x216c2f7883f13de 0x1a142be43f39086)) (q (w 0xfd640186a500e6 0xffe1b986ed00e5 0xebc71a80a5106d 0xffc1de81930b66) (w 0xaa41f983f50eee 0x14a41e383e50086 0x17bc2a08851173a 0x11cc013854710b6))) (q (q (w 0x1f2052c843052e 0x1fdc40781fd0556 0xe841d18bed107e 0x2e742a28027014a) (w 0x17bc14b847310a2 0x1f6429854710b6 0x1f442888ef0141 0x1f62a385410a8a)) (q (w 0x2ef41f4863d0359 0x2e742a3807d10ae 0x1ca03ec54110a2 0x2b9c1348eb716ba) (w 0x14f4302863d10a2 0x2e7431e86670046 0x1f44288541177a 0x28455180728143))))) (q (q (q (q (w 0x8a050c8510a8a 0x6b623580a58f2a 0x2543f385191a75 0x15142a388510da6) (w 0x256050807d0a82 0x64c42189ef17f9 0x94c2d983ad0746 0x1144135844906d2)) (q (w 0x1a143168ae706e6 0x15f432086ed0b76 0x14a404a885d11de 0x11cc03e81ad0a82) (w 0x2e742a3885b052e 0x1f6035854510a2 0x16bc73084db02b5 0xd3c41d409596d6))) (q (q (w 0x101c30540a18f76 0xc9417241ad896a 0x335c29185fd01b6 0x398425d908709b6) (w 0x28206dc1110b5e 0x160c2d58027147a 0x280406d80951546 0x8c03e885100e6)) (q (w 0x36e1d5900a8143 0x4d602f813515e1 0x64c09c858b0b61 0x4648738814852f) (w 0x12bc3dd8b85074e 0x1cc5518023004e 0x402c06d807d10a2 0x421c26d8594864b)))) (q (q (q (w 0x36c4288159074e 0x1f419285af2016 0x421c2e784c2869f 0x2144291859501ee) (w 0x20dc42180a110ae 0xd3c42385af01b6 0x1f4192805f13de 0x19042fa8852869f)) (q (w 0x170400085ed0bde 0xe346768d030dda 0x38d440781c90566 0x21444f7834f09b6) (w 0x36c14b900b1086 0x215c2d784910b62 0xc9402f885b0142 0x8c80583a700fa))) (q (q (w 0x19ac2fd407d80e6 0xe7c03e40a180f6 0x154a192d00b01b7 0xd3e31d8c6d178e) (w 0x22e21e3ce170045 0xe3a1f2c56b0ada 0x213472f83e98756 0x62c01143f3876a)) (q (w 0xfd66f680228317 0xffe40b807b11fd 0x10de418807b12e9 0x26844d285ef02d1) (w 0xa120b4c9a91bce 0x2a4c0fb8ed10442 0x886396874f0e56 0x36a21fc3a51131))))))) (q (q (q (q (q (q (w 0x3b0206dc18d01fa 0x1e44ec89cb0556 0x111e2e88fb680f3 0x122a22bc0fd0649) (w 0x1a0c0114469896a 0x199c69b85be88e3 0x11f65de866688eb 0x121e26885b708e1)) (q (w 0xab224bc3931021 0xe7c74242ad9ba2 0x128e53e80228937 0x1402162c2c504cd) (w 0x115c66744c3804e 0x137630a802288af 0xe02282c5871069 0x204a1aec35d00f6))) (q (q (w 0x68c41b4381a212 0x327a1c0c381036a 0x2fca283c5bb0b22 0x8a285cd3b0d2a) (w 0xb64011450f95ce 0xb6e16d802285b3 0x8a16ec2dd0045 0x1a4c01145118d1e)) (q (w 0x154633f80228a7b 0x8a2c1c67d0045 0x16ec01145978d02 0x16d653080228b5b) (w 0x8a2dcc6770045 0x19d401145bb8cf6 0x170634580228b7f 0x8a2e5c6910045)))) (q (q (q (w 0x137c01144db89b6 0x1386270802289bf 0x8a2e7c68d0045 0xb8401142e385c6) (w 0x1756640802285c3 0x8a280c5010045 0x15e401145f398b6 0x17d669d80228af3)) (q (w 0x8a2feccbf0045 0x287401145ff9a7e 0x18566a780228c1f 0x8a310cbd10045) (w 0xc84011462d995a 0x19ae69e80228643 0x8a33acbbb0045 0x32a401146778fce))) (q (q (w 0x19f63dd80228cf7 0x8a33fccb50045 0x332c01146819192 0x1a2668e80228d07) (w 0x8a345cc910045 0x39b4011468d9c86 0x1a4653480228d1f 0x8a349cae50045)) (q (w 0x327c01146959c16 0x1a6667880228d2f 0x1a72352cd410045 0x3afc011469d8cda) (w 0x1b866c880228d7f 0x8a372cdad0045 0x3c9401146f59aae 0x1c1639e80228e07))))) (q (q (q (q (w 0x8a384ce870045 0x350c011470f9e96 0x1ce664a80228e53 0x8a39dcf0f0045) (w 0x3614011473d9e6a 0x1d1661180228e7f 0x8a3a4cbf30045 0x30dc01146138c26)) (q (w 0xfae1f580228ea7 0x8a3aad0b30045 0x7940114757a10e 0x1d76858802283cb) (w 0x8a013c0270045 0x3dac011475f977e 0xba617480228ec3 0x8a1e8c3d10045))) (q (q (w 0x2bc401145718ae2 0x4ee09d80228f03 0x8a0b3c1670045 0xd3401147859c36) (w 0x6f60de8022869b 0x3e123c5c66d0045 0x2b74011466d8cda 0x80e10180228f1b)) (q (w 0x8a3c8ccdb0045 0xddc01145678ace 0x15de2bb802286ef 0x8a269c4d30045) (w 0x170c01141b38366 0x8c611880228b87 0x8a220c4410045 0x108c01141418282)))) (q (q (q (w 0x1b603680228847 0x8a1a3c3470045 0x19e401141118222 0xc7e18f80228cf3) (w 0x8a05ac0b50045 0xcc0114045808a 0x3d607a80228067 0x8a02fc05f0045)) (q (w 0x3bdc011466f8cde 0x26604c80228f27 0x8a02dc05b0045 0x25401145eb8bd6) (w 0x4d609a8022812b 0x8a3cac8db0045 0x141c01144c38986 0x8e28580228a0f))) (q (q (w 0x602285cf911035 0x275a3cfd011066e 0x1e8614e82a921a6 0x26620bbc06102ed) (w 0x6223d1c98b0a5e 0x97c32b47ab9592 0x14c4606425f8cb2 0x65467047af9efe)) (q (w 0x6ae41f88630356 0x23ea3dcc3ab2021 0x6840cf8905092e 0x20fc0d587b91106) (w 0x16c20d5c1931212 0x6ac1be435786ae 0x125e0e18f0a8357 0x345c4f48ced06f9)))))) (q (q (q (q (q (w 0x95c0e180cb085e 0x22da3ddc909092e 0x23ec4f783bb1422 0x15e41b983930cfe) (w 0x243c3dd84f50cf2 0x3a840d584c71c6a 0x125c12b81c30196 0x162c1be44f59212)) (q (w 0x70c27a85b30cff 0x207c2b186fa89eb 0xe7c47d89ef1386 0x23e436089150b16) (w 0x6ac441818d0d9e 0x3a84158883f1226 0x35a3ddc9030f72 0x399a06bc1c51cca))) (q (q (w 0x35c6378589095e 0x80471740d7838a 0x16cc00b86c1122a 0x240c4848b9d0952) (w 0x136c64e890a802f 0x243c1598d030bde 0x16bc5b58f1d0922 0x205c0d58909002e)) (q (w 0x8062c5827c802f 0x23ec4f79011002e 0x24243dd890301ae 0x56200bc91309ea) (w 0x148430580d789b6 0x1b3c1d488f88953 0x16261cf900e895f 0x283c2c58b6919d9)))) (q (q (q (w 0x1b048088771122a 0x23ec4f788d906aa 0x6ac4818589095e 0x13d440b85291226) (w 0xcb42f68d02895f 0x243c35b86b30566 0x32740d68f1d09fe 0x321424881ab1212)) (q (w 0x1c9c57580a0835b 0x23ec1968b028143 0x14441a6818d1e02 0x389c14e82290aaa) (w 0x3dbc2fe81bd0bd2 0x24241f783f11216 0xac432888830356 0x39842fe8094837b))) (q (q (w 0xc1a04ac547004e 0x55e63981570c1a 0x243a183c03b002d 0xdcc14e82b3018a) (w 0x24343b683bb1b6e 0x240c52e86cb0e4e 0x205c47c81ab13de 0x220c18384f507fe)) (q (w 0x245415d88fb0f72 0xc1e484803b186a 0x240c25782010b61 0x14461d482f4869b) (w 0x183c2d68609068d 0x11ec1f7890b0876 0x2a34486821720ae 0x1ec250872d06ba))))) (q (q (q (q (w 0xac40c6821f0bf6 0x8042d885470a96 0x220c0d5890f069a 0x240c27a88170f72) (w 0x2424377407b907e 0x80603d89091eb2 0x1ec10084af06ad 0x3b9415a407b9212)) (q (w 0xc1c0138201831a 0x7144f788fb102e 0x220c27a801700f6 0x80444142178f72) (w 0x87e050876c8403 0x16bc46c849106aa 0x85c10081ab0752 0x5c25789ef11fe))) (q (q (w 0x205c18387b91106 0x1ec0e288fb09ea 0x145c2b089028403 0x2aec3968a8d08fe) (w 0x205c0d585fb0e56 0x2540de82b1031a 0x13d41ff82011212 0x25647f87b91106)) (q (w 0x16a40b384d90d69 0x15342a38ba30a96 0x80404a84b502ae 0x25603d81c51212) (w 0x151c0d683eb1e39 0x23d41c141579212 0x2f941a0833d04ba 0x55c0c68ee50d7a)))) (q (q (q (w 0x5c1d488d90cfe 0x5740d588a7120e 0xc1c1ac87b91106 0x71447d84f5102e) (w 0x5e04a807b107e 0x12bc6db821f05ed 0xc1c0d58ced0b82 0x1ec0e288fb0566)) (q (w 0x12843dc888307fe 0x254487801711fe 0x36da0abc4f5102e 0x220c0d584af043e) (w 0x71447d82b30f72 0x5c47f84a100f6 0x13d440b8095121e 0xefc5d8870c82cf))) (q (q (w 0x151c050876d0fc6 0x1ee444181ab02ce 0x1ec0e288fb0566 0x243c00b88ff0942) (w 0x28627a8817012a 0x55e481815704f9 0x31bc2d485ab0079 0x6342fd81570e5a)) (q (w 0x5c47f83ff0142 0x71447d8095121e 0x242427a881700f6 0x5e3dc88830356) (w 0xbd43018aa30251 0xfdc2e88475056e 0xf604685c10f82 0x2cf45a685050251))))))))) (q (q (q (q (q (q (q (q (w 0x174423a803d1fca 0x1f041fb853d0b96 0x4847f9403d8b82 0x347c2ba807b8b42) (w 0xaf47f28b65169a 0x1a1423a8b3d057e 0xfdc29e85cb0ba2 0xf42cd85c10f82)) (q (w 0x1b8c24f850a807b 0x25629787250ef6 0x25449d8ad71365 0x25fa04ac6630bda) (w 0x6ec82740a184de 0xeac15e907f0c92 0x59e323847482af 0xaf423a415782ae))) (q (q (w 0x297a0dec647035b 0x59a0abc1bd02ae 0xfb20abc157057e 0x14ac2d041678b0e) (w 0x162c0b38d1b0266 0x1ba42e581bd02ae 0x64c32381ef0dda 0x7bc2f9847c8267)) (q (w 0xe44137838f0c8e 0xea099c1330716 0x191c23641578716 0xcdc3924167872e) (w 0x1ac09485a10562 0x162c2b48133061e 0xe5c37486850dda 0x7160b38ff30c8e)))) (q (q (q (w 0x169403183710c91 0x124459e8e79150a 0xcdc1df89b30eea 0x24d40198b608403) (w 0x206c1b88e2b149a 0x10ec100907f1276 0x1b3c19783828067 0x1ddc7c982af077e)) (q (w 0x198c2f685d90fa2 0x3b247158975167a 0x26644e489a91062 0xcc4de88d31292) (w 0x2d3428785b70b72 0x3f941e6843b0086 0x3d1414e82bf056e 0xc3c36981c5018a))) (q (q (w 0x9640f781e703da 0x19e40b3815d0266 0x1a14376858b0ad2 0x6b432383970dd2) (w 0x6f2019c647072e 0x2f9c44241678722 0x219448f8921123a 0xeea0d6c30f0562)) (q (w 0x6f619b86a71422 0x2bf483f8e2d0bda 0xd640b381330302 0x7ac04a80e4838b) (w 0x426204ac04306b2 0x4cc04a803d0bbe 0x15a40b382b7057e 0xac4331845f220a))))) (q (q (q (q (w 0x11b4232859d0222 0x14242c981ef18ee 0x71413786ed0dd2 0xf618780330c8e) (w 0x24bc1378c870379 0x4cc323828d0dda 0x164c232807a812b 0x2bf41c586e90a12)) (q (w 0x59c01981330c8e 0x282072c03d012a 0x172c27e8d810e92 0x25407291050b26) (w 0x168204ac03d0066 0x1ba42848593220a 0x25448b838b0dda 0xf40b380330c8e))) (q (q (w 0xf40ab846c807b 0x143c57e403d8c8e 0x9bc1c58a7512fe 0xf43428cd10c8e) (w 0x1a14668838b0076 0x4ec2b3403d807a 0x7bc4c4897e812b 0x26ca050c03d012a)) (q (w 0xc3c0c0907f0f3e 0x1a141ac81670266 0x191c050826f0dd2 0x191c2f981ef177a) (w 0x9bc23e40a1807a 0x17cc0f780a10dda 0x2ff2050c03d0c8e 0x245c3428e610a52)))) (q (q (q (w 0xa34373892f097e 0x25432385f303de 0x34945a189b281cb 0x191c49784bf122e) (w 0x16dc5d486a682af 0x7f42d08d9500a2 0x1a1409080519282 0x10c0ab838b0dd2)) (q (w 0x3945518b651b12 0x17cc5de81330142 0xf404a81ef0c8e 0x25459c8167061e) (w 0x29da090c167007a 0x3fcc4f88d9511ce 0x3b2459c83bb0eda 0x55c09089491392))) (q (q (w 0x2ef45b28d890086 0x191c2f981ef1546 0xf405080e5012a 0xf6187813302ce) (w 0x1a144a4805120fd 0x2a8c5b28d890086 0x1bb43748509177a 0xf41b9846d03de)) (q (w 0x2d32028c1670c8e 0x272476483bf0b8e 0x26cc14e8fe50bda 0x79c0f68e0f14ee) (w 0x14403d864703de 0x362402186850266 0x14245de8aa316ca 0x11b40f786ed0dd2)))))) (q (q (q (q (q (w 0xc3c323803d06e6 0x11b40b38b3902ce 0x146323803d06e6 0x1a140b3813300f5) (w 0x14242c98465220a 0xcc37680510dd2 0x191c01e837308da 0x33c17886f88067)) (q (w 0xefa01ec313062e 0x1464a489a91512 0x1ee1208e6b1121 0x366a04ac39f1ca9) (w 0x66c4c540a1821e 0x2c3c32b40e590d6 0x48676b82a90ee6 0x2092099cb1d12cd))) (q (q (w 0xcdc1dd407180e2 0x1a9c18b891282af 0x19520b3ca0f1526 0xd9c56d419b8922) (w 0x86c360878d1382 0x15a471e41c5931e 0x129c159865883d7 0x8061d1849a83df)) (q (w 0x85e2898ac30d55 0x47a03cc0791065 0x1e448a411f8556 0x20947cc85a480f3) (w 0x29e00a80a68437 0x5406e81530231 0x87e0e280a709b6 0x265459281a5023d)))) (q (q (q (w 0x906447811f9046 0x3a2415686490d9e 0x8ec6ca800e84b3 0xe7c37a82cb06a6) (w 0x9be0e283f504b2 0x6be4d28de7035d 0x6bc12086c100f1 0x10c74480f71c7e)) (q (w 0x8ec39886e880f3 0x18941cf82cb06a6 0x1e0413782590b7e 0x87c07b804300f2) (w 0x123c01a83c70052 0xb0c1f68431167a 0x28f426d851f005e 0x146c06e80150232))) (q (q (w 0x418a03cc1c5014e 0x402c82790351c52 0xa74373856900a2 0x18ac2df86250536) (w 0x604604903480a3 0x18dc14e900b209e 0x1e520d7c62f0536 0x8ec75b86a505fe)) (q (w 0x9140d785e10516 0xe8c4f7835300a2 0x28f459e84910f02 0x192454c81c509b6) (w 0xf1c014821f1d12 0xfb4218848f006a 0x136c28f802f0586 0xea4053851b147a))))) (q (q (q (q (w 0x37400a811900f2 0x38144424029838a 0x71459e830280a3 0x29c014806a80f3) (w 0xbc00a81188053 0x35c24641af81ba 0xa4053851f035e 0x13f45d78029838a)) (q (w 0xb32053c1c502b2 0x35e05380290a36 0x29c06b83031795 0x2a72053c029075e) (w 0x124425c81b700e2 0xebc014407189a2 0x26ac31b869c81af 0x57c056845b05ae))) (q (q (w 0xfc034837517f2 0x1d64385878301e2 0x1ccc37f830d0e2a 0x13e416780c90e6e) (w 0x98417c842501ce 0x4ac18a822506e6 0x1d9c6db8157025a 0x2b0434287770e3e)) (q (w 0x144c21682170f52 0x3dc52883531352 0x26744a988bf09a2 0x2414426893b066a) (w 0x374286811d0032 0x1e427d80fa8033 0x32dc02f403f88e6 0x37470f80a71356)))) (q (q (q (w 0x1a4360898a80d3 0x35c21d850d0032 0x112c0354019814e 0x6415880a100d3) (w 0x6606b80a70052 0x144c050c4911809 0x47451c80ad8606 0x37426880f70562)) (q (w 0xe12073c0d7014e 0x4740738cf5007e 0x35c06e84d10562 0xfc28d81fe807f) (w 0xb3c18a87650f4e 0xfe00c80f70002 0xac408e85310159 0x3dc01f883f00d6))) (q (q (w 0x6406b80dd09a2 0x1e416181e2807f 0x37408e809d006e 0x1e60e280d70052) (w 0x1adc0208dc71151 0x1e4089851b0a3e 0x37401f832d13de 0x27ba01fc0d70052)) (q (w 0x1060e2832d0f0e 0x14c467a80a10605 0x23ec03582b1023a 0x374268803f1086) (w 0x210a01fc01901ae 0x144c021853106aa 0x1ddc56080410762 0x2d5411387bf0f6a))))))) (q (q (q (q (q (q (w 0xc0c27f849100e2 0xac408e8e1f09c6 0xa406e84d101ee 0x111400c80d7014e) (w 0x235a020c03f1986 0x75c0ed8b4d0d82 0x112c02081131b66 0xfe01480dd007e)) (q (w 0x1e2402181fd1bad 0x2a0c6e183b11152 0x37407b87b3082a 0x146c014811301ae) (w 0x2aca020c03f00d2 0x714612406983fa 0x104697844e80e3 0xf9c271407981ae))) (q (q (w 0x13fc5da80e68143 0x1c427183c707c6 0x27401b80a100f2 0xfc020811d006a) (w 0x35c01480dd0032 0x2f2a00cc029074a 0xde06b80370a3e 0x7a417a865d0d35)) (q (w 0x368c81882e5119a 0x19ac0eb824f0c5a 0xfe1f187450b5a 0x6401b8191091d) (w 0xe941f440198052 0x660148019014e 0xfb2014c1c504ad 0x7145364037838a)))) (q (q (q (w 0x1c60e28a9e8083 0x2e1a03cc1c51545 0x7140ac40a1838a 0x2b60e28b9c814f) (w 0x290206bc1c51779 0x7145d140dd838a 0x3ee0e285f481cf 0x3a009c1c50025)) (q (w 0x714647400f838a 0x5660e28542823b 0x34420c8c1c51a01 0x71468a41af838a) (w 0x78e0e28d78836f 0x19da0ffc1c513d1 0x71468f4217838a 0x89e0e28c26843f))) (q (q (w 0x376211dc1c511a1 0x71471a4241838a 0x95e0e28e60848b 0x398a12cc1c51679) (w 0x7140e04261838a 0x9be0e28e268383 0x1cfa145c1c5162d 0x71475b429b838a)) (q (w 0xab60e28bfa8557 0x436a157c1c50eb9 0x7144f642b5838a 0xaf60e283d0856f) (w 0xf7215fc1c51401 0x7147f242cb838a 0xb5e0e284ac859b 0x3e1a016c1c50059))))) (q (q (q (q (w 0x7140a942f7838a 0xbfe0e28e9c82a7 0x592123c1c5048d 0x7141014165838a) (w 0x8760e2821c8407 0x1982186c1c50aed 0x7142204341838a 0xd4e0e285cc869b)) (q (w 0x5ba13cc1c504f1 0x714065416f838a 0xd5e0e284d88197 0x1b21aec1c50c21) (w 0x71412a406d838a 0x4460e2811084ab 0x102205ac1c50169 0x71478e4375838a))) (q (q (w 0xe460e287928707 0x8a09ac1c50269 0x7140624023838a 0xe5e0e28504818b) (w 0x12a21e6c1c5092d 0x71415d43d1838a 0x40e0818308838b 0x6660cc810b1825)) (q (w 0x115409586b90259 0xc261bd83ba8577 0x23f21eec5190825 0x42c1eb43e9874e) (w 0x6481743eb929e 0xeac44443ed993a 0x25421ffcecd07ef 0x5641f644098d96)))) (q (q (q (w 0x246436789508827 0x2542216c3a9082b 0x312218c9610d82 0x55c220c29d06e6) (w 0x6f2227c337077e 0x17b41b9821f1e46 0x18ec33280c521a6 0x16b43ee80b4837b)) (q (w 0x2584019902888b7 0x10244ac85ad0d86 0xfb222fc359085a 0x1bd412a446588b6) (w 0x16b44a886c112c2 0x256422f891908ca 0x356401b447d8812 0x3b4416781f50c5a))) (q (q (w 0x1f744af83371772 0xe7c2d6829b1266 0x1d9c5468ecd129a 0x42c1eb87a90f4a) (w 0x117c48c847d129e 0xf541e9842d11be 0xfdc2048959061e 0x1b3c48c429b882a)) (q (w 0xffe1ff894c87af 0x2a044a981a707ed 0x6bc4af844f0326 0x1ddc2398f09005a) (w 0x1b044b0839f1266 0x17743e8841512a2 0x237c0fe83d307b2 0xffc14d8957085a)))))) (q (q (q (q (q (w 0x10543e7879b07aa 0xf4c1ec81fd0bba 0xa6c4ab842d11be 0xa9c133881c87ff) (w 0xe1c23c8933129a 0xa7479f80c50922 0x18ec1ff823d0502 0x10544a886c112c2)) (q (w 0x1f443e787070f36 0x10b446f81fd0bba 0x255c1ec83d507a6 0x173c01b42678536) (w 0x99e1338fa48537 0xe1e1ec83d31681 0xa1418b817d07ed 0xcdc133895b0552))) (q (q (w 0x2074065895282fb 0x222409c81a3034e 0x25320d1c1931266 0xf4c76683eb07da) (w 0x255c5608aeb07aa 0xfdc1eac9f1070e 0xc3c39e843087d7 0x2c4a1fbc40912b2)) (q (w 0xef4197833304ba 0x1c1c52581a3077e 0x255c1c387d10eee 0x22cc4aa83ab07ee) (w 0x24cc1548359000a 0x237c204826712b6 0x1d9c0be8a528347 0x32243e887770e0e)))) (q (q (q (w 0x256c1ec83d303fa 0x1a9a197c33704ce 0x17b417c8657142e 0x7d40fb87850dee) (w 0x99c4ad88b312aa 0x8a411680c083ef 0x17b440e878505ea 0x196432b84910156)) (q (w 0xa143b18077161e 0x256c154830f02fa 0x18dc0c985ad04ce 0x237c19789570a1e) (w 0xc4c152888c82fb 0x1d3450f8a930fc6 0x18dc3a181f702fa 0x8f412e850f0486))) (q (q (w 0x1c00288b312aa 0x99c4ad82a906b2 0x25641978957066e 0x494422400591be) (w 0x154434286a9000f 0x16b418b8313059e 0x254a092ca93141e 0x25842cf8685023a)) (q (w 0x196c35386ab0c6e 0x35642f686570dba 0x1f8c09281f50f0a 0x256c3a68a1f141e) (w 0xc5208ec5ad04ce 0x1a142a882cf000e 0x283c54986a70d56 0x30440e40078b5a))))) (q (q (q (q (w 0x1f9432d84910156 0x17b402e8233000e 0x7d403b87851d02 0x1408e82810506) (w 0xcdc133895b0552 0x257c19789570b5a 0x160c9895911be 0x7d43c285ed000d)) (q (w 0x141dc8771024a 0xcdc133895b0552 0x237c4af832f12ae 0x4344273400592b2) (w 0xdac378888904a2 0xf54287866b01c6 0x12443a4855112c2 0x1a1436a85290c6e))) (q (q (w 0x1a9c35586570cb6 0x16b44af826712b6 0x37bc05a83ea800f 0x1e140fa8983047a) (w 0x283c58780070bda 0x1db43b88773143e 0x255c2d68005077e 0x68c4af8337065e)) (q (w 0x99c4ad89330552 0x1e2c46f840912b2 0x1e10483c6800b 0x1620a839f0009) (w 0x91a02ec54707d9 0x2ae2d683ed0cf6 0x161f4842d0009 0x3cfa060c3970b5d)))) (q (q (q (w 0x30c43878b4d059a 0x1a4461e411d8b5a 0xf5a092c1ed05b2 0x372002c951000a) (w 0x5f620383ed0a82 0x2c6c05385cf15a9 0x143c6f7863f089a 0xc041b7823b0262)) (q (w 0x8bc2c184710dca 0x3784006800b0c1e 0x68e1e3820f0b5a 0x1a343b08591042d) (w 0x183c2d683e30c5a 0x1aa43d683da83db 0x1d44507816715a6 0x1a1410282810e9a))) (q (q (w 0x15444f783ab0386 0xa741e48709058e 0x199c11e88c504d2 0x37bc25d81b7080a) (w 0x21fc01b82170a52 0x138c0be8027063e 0x17b40fa81a303da 0x16b46f0860f045e)) (q (w 0x10c005800d006a 0x59e1e3820f041a 0x1abc01b845d100d 0x1a0430383470b9e) (w 0x183c11785ad02ce 0x2e5a0b3c3c7041e 0x5f405a8037004e 0xa4c14c86991bde)))))))) (q (q (q (q (q (q (w 0x36d430783c70752 0x1e420bec1670b5a 0x29c2c88ad509be 0x8bc0ea844d091a) (w 0x1b940f684e28347 0x1d146f781a30022 0xf1c1d482930532 0x59c2d68db50c1e)) (q (w 0xc8c238417d82fa 0x18b20d1c3c70b5a 0x5f41e385ad0646 0x7b43b584e283db) (w 0x16b46f780b50346 0x68e008817d078e 0x101430c83e10d05 0xb6439c87290c5a))) (q (q (w 0x68c032866b0262 0xf1c307822f0b5a 0x5422641a382fa 0x18641f083a71b0e) (w 0x82c307822f0b5a 0x7b60d183c702fa 0xdc35781c10d75 0xd1c191855108e2)) (q (w 0x70611785ad0c0e 0xc8c08e81250d29 0x7040f685910652 0x5f430783c70b5a) (w 0xb840ea411d8346 0xf3457a41258c5a 0xe0c1d786df0b32 0x2d41e880a70cea)))) (q (q (q (w 0x143c3a28def089a 0x82c0d18125023a 0x16b41e3816702fa 0x5bc32180fa823b) (w 0x143c103831d088e 0x16b46f780371ab2 0x59e36f85ae824b 0x1b940b383c101f5)) (q (w 0x4439d84e3024a 0x10ac200844d0cea 0x143c01b83fd084e 0x16b46f780b50e8a) (w 0x1a2c35b4125823a 0x4946f780b50b9e 0x112c34b416f8b5a 0x3a0430c803903aa))) (q (q (w 0x5f62d6864f03ce 0x136c0be8b6b192d 0x2d43a2850f09be 0x18841f1811d1bde) (w 0x68e0b785ad024a 0x3b343718bf511fd 0x32840c3872d151a 0x16bc07b8193040a)) (q (w 0x148c0db839f0756 0x341c20786e50c2a 0x111c3f48c310c0a 0x143c1f78dff16d6) (w 0x37bc05a87450876 0xb3c31083e3023a 0x16b42c181250c5a 0x6de0b781a30046))))) (q (q (q (q (w 0x186419385110dc9 0x5f40f385231d02 0x1d1428781b70c9e 0xf8c08e8def016a) (w 0x5bc2d681250c5a 0x1204346416f8346 0x1d140b78011089a 0x16b4092811d1bde)) (q (w 0x12045ff839882df 0x16bc2d883c506ce 0x190c2e586eb19ae 0x18b4310816f169a) (w 0x1d146f780b5024a 0x49608e85ad0a1e 0x27dc0e385cb16cd 0x335c21384cd006e))) (q (q (w 0x19d20b7c5af0b62 0x5bc31086df004e 0x137c00a803e82df 0xdc03c85cb0e92) (w 0xdbc0b7840b07fa 0x18ec09286290b5a 0xfe08e8641016a 0x18b40b38427006d)) (q (w 0x190405a803f0aa2 0x114201fc11d0b5a 0x146473a4167814e 0x2941f085af02df) (w 0xfc2f981671842 0xda0bec5ad023a 0x6de1fe81a3888a 0x61c21b8bfd20fd)))) (q (q (q (w 0x1db435684c88383 0x7043958727141e 0x27bc2f6820508ae 0x341c1d883070386) (w 0x14a40c98399075a 0xdcc1b483c51936 0x16cc2388685088e 0x14042d7826b16ba)) (q (w 0x2940be857d0dda 0x1940b381b71842 0x16b401f85f30cd6 0x1a5a01fc125023a) (w 0x160c07d8c850d5e 0xfc08e85ad02de 0x2941f0816f8b5e 0x16b40b381b71842))) (q (q (w 0x16ba052c66b023a 0x19ec3108c210902 0x16b433580a507ce 0x16b434640a5823a) (w 0x141c1b7869882fb 0x18843418b6b02fa 0xf8c1f3867b0c5a 0x294314803f0b5a)) (q (w 0xb6417a417d824a 0xb920dbc5ad03d2 0x1e140db8131040e 0x119c0b741318b5a) (w 0x5f4052803708d6 0xe9c008825282df 0xa2422382f50e76 0x1a0c13786750452)))))) (w 0xf846ac842b0802 0x18a401f811d0b5a 0x5f409280a504da 0x36f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(2,67),(3,1058472919314014343),(4,14647012050793696149510),(7,98967590600839),(9,98967590600843),(10,1695927),(11,123707273224246),(12,14161666199),(17,9298276035065322029237),(18,130568453148416927244681254),(19,14832820430),(20,123709487816849),(22,9335174030111171772494),(25,139104395567159),(27,14228750536),(29,2039994),(30,421969577253844349444863903249165602570274),(31,1139539913844990066),(32,8892366588004559020166),(33,1425454),(34,69823841881953629843873951),(36,2398324455051618361358),(40,837756398619541537),(41,1035951066442899487),(44,76473228853040000707387482),(45,581901339631788872761827516480),(46,1121523315909517519),(47,139104932823256),(52,255035295166715121084143968278),(53,1917143),(54,76472675635411010251489448),(55,1035951070201561121),(56,1139534415280070816),(57,2064408),(58,37222603128312774286405201633557430408),(60,139103322218696),(61,123155906789409),(62,123709488103448),(70,9335137998015014084814),(72,581900130225930512271197724686),(74,12953305118),(75,1085481322133446801),(76,75264229494198740293435539),(77,105562780213279),(79,279803768576604373966018437152),(80,8302003220902328230038),(81,1062978718636040331),(82,1062978720179691634),(83,123709286916303),(85,8671010164368804855982),(86,123709622509772),(87,36572404367797585294180384),(88,837756402578743323),(89,10588822942266880737311),(90,129208120189132),(92,435806883542358030672054009992),(93,6288141257870824840332470433357874),(95,279800745413397015364444094489),(96,76473192207307014848250063),(98,1139543212648005808),(99,708186330525489717430808944659),(101,1121520013012082833),(102,5030631862445970944704149973303328),(104,1271282688770091462077457424766480533688680471),(105,15704932439),(107,132506252378321),(109,68008977255348455740792855),(110,977397681265098894),(111,8782530966338704681682979587874833),(112,9298194926832661831741),(114,1008892084478025759),(115,136904298930380),(116,1080987070233444441),(119,299615645461810701747874029590),(121,1916992),(122,4685796232327918672648607372558470),(124,113647623771502378138214455),(125,9298276035065322045650),(127,911198830801286066893874798640),(128,1499182),(129,11437526309087280939033),(136,132506655105239),(138,100610615795727),(141,1135030262003638302),(142,1058472921126191218),(143,4868347812305910068331294738341910),(144,34156139369243294849949728),(145,2398324453952576544793),(146,1058472921125961842),(147,11437274089914821189654),(148,15705309280),(152,581901944684971969139858325650),(153,1008923978100318286),(154,1139547610426384600),(155,8855148803294063091727),(156,105563720744993),(157,1139547611097473245),(158,927808049665204302),(159,1040445326866129038),(160,139104932790441),(166,1825580289944514897476308764278790),(167,15033172027),(168,2398328957002448101393),(169,968390482009923719),(170,8892389103253648261258),(171,11806461178467179749408),(172,136903762043084),(173,8486475169637500330190),(176,16913121358),(177,1080987069696835665),(178,76473745654659724246352064),(179,8707921672963255599313),(180,614090803521236674385374011439),(182,8855365002463449587776),(183,8671010169866296033394),(184,1139514622124212257),(185,102258943729695),(186,1116998271308333089),(187,8117414163180929843339),(190,1058472921126314098),(192,1523832),(197,139104932700348),(198,117659959279639),(200,76473745650166570851860680),(203,128658295873575),(204,26296534919090934823247901),(205,1657439569421631592),(209,1058462474557808840),(212,86871888756769),(213,12214255649),(214,554661821994100195746759786551),(215,1139543212648243404),(216,71032730763038616022532234),(217,9187537021627878949044),(219,1058472921126215794),(222,5132046387853694033956232042569760),(226,139103321989277),(232,282270278373146871828672757766),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,837755294678491163),(239,31435871731116696058249230),(240,92918531571846),(241,9335137998015416770772),(242,9150670557272549179526),(245,12987503185538090393632),(247,13577312604388260847633),(248,626472924402976964624937893966),(249,194621209395299),(252,118071179614531193319503968690908673177191760875039581545097805846),(253,1916952),(255,14832836817),(256,1062978719843885228),(257,9335047915025739260046),(258,1058472916629209118),(264,819750800968704134),(265,1035929631336022183),(266,963872581751529543),(267,9150666053678626570438),(268,1035927981531652230),(269,106394770293986003725320208),(270,1067469673812541582),(271,139103053611165),(272,86743637538542289527496718),(273,239478555724302879372056982676053456799775627191435274),(275,968387729405624455),(280,136904970092725),(283,1916979),(285,98968060395688),(288,977399330801049742),(289,10994736881380184383498),(290,123709286916241),(291,69823804979456633566838958),(298,9335137998015013961908),(299,1085491220020134100),(300,132505379938511),(303,61146921975065661993044060364001869858),(304,1121515618388508818),(305,15704965174),(309,1139539913509404845),(312,12618117929805699014681),(313,86441110935733452277014553),(315,195611453197918226425913270294),(316,102266662387880),(318,138550679658550),(319,12618009843414642122777),(325,139102785249468),(326,1139543211641364653),(327,72846304000435343800713398),(331,9335065929973333475361),(333,136905641001160),(336,76473708761182573486997692),(341,98967590625448),(342,76473708761179823500034248),(343,1013428127685795990),(344,14362787926),(346,9335065929424584671392),(347,132505379938449),(349,209530010150096005081521412084636491548285924710367238),(350,9187496479885115097256),(351,1139543211977146528),(353,113813212414094),(354,1085497266461483153),(356,1139543211977072800),(357,995414828620832910),(363,116562259992721),(364,12282405043),(365,12550840499),(366,12148170899),(367,1085491219214500000),(369,12550824083),(370,837769598330101906),(371,2515288693821595278891962281033762),(372,9335174029561080193193),(375,1531950),(378,8560329705972183711912),(379,9335110971468507898056),(381,164715609380834053906844411840907626881046),(382,255044967790932804961032200217),(383,98967590600871),(385,114363102060679),(386,1085492319867273425),(388,8296297847301297351307029624668192),(390,1139547609419382956),(392,927847086958428193),(397,31131869222130632009891854),(399,1058472920455127178),(400,9187564045425673175214),(402,15101255704),(405,710640149700285549333606301718),(416,9187564032779678744752),(418,127006882013353),(419,1121525514999775400),(420,139104932995265),(421,8276094665860160089353458796740640),(422,9335174021863827734696),(423,9335169526511544508630),(425,1085495068377948360),(426,11806208971939372072977),(427,9187564045424532250829),(430,626472924181616040139543928974),(442,74962293200719307706327238),(443,139104932290707),(445,123617277192009961460531234),(446,16912924726),(447,112736502093620529255030818),(448,86871082803233),(450,16913350680),(455,123158188736545),(456,1139539363686392015),(459,76473192207307015183794383),(462,299616552525263421529146122272),(483,129208120033446),(485,71335294236808805858263178),(486,123709554925713),(493,100061598179351),(494,1035947225468428422),(495,14794739153262386675778),(498,117269494288334069109948482),(502,127008090284239),(505,123149664657432),(506,1139547610694828214),(508,927843788423544859),(520,1302574),(521,1121523315238363340),(523,56221766037669437796352171),(525,891425031574052344718489354278),(526,10552375365456609140750),(529,124259243876499),(532,931005871429888218022766116918),(540,279794095989347741577211330592),(542,282270278373169389826809610246),(543,128655813328926),(544,1139543212646965297),(545,12987052816778924843040),(551,792358098593123057195991621664),(553,13245271208861257801798),(555,123698749366295),(556,12987503189936136970272),(557,1085496718316478671),(561,12987052816778589241376),(562,1085496718316462287),(564,1085491219147604110),(566,139104932954300),(567,1080969473349263407),(568,15168323762),(570,1139543212715114672),(571,1657439569421598768),(577,71946493708433412669367604883407241247),(579,11946188883),(586,554663635604325655665584472097),(588,1400667868462891030),(593,139104932741298),(594,7626800101776549316084055187292256),(601,76473708761182573151494313),(607,9150449853955188408377),(608,9150666030035837517881),(609,1139547610761846990),(610,931005871429635980159749652510),(613,8265082710607321956496),(615,8855446081008154804368),(617,9335137998014946836649),(618,8855279414832968810608),(619,299615645461932312132623532057),(621,14430150867),(622,1035946125620854931),(623,14295916691),(624,14430134419),(626,4340945741489597362302450498011150),(628,279807093454649707523289243680),(630,2398324453952106733582),(631,614090803521236674389535227934),(632,39881018525342561399556333858569052186),(633,9150620967646654177296),(635,16617236399593237087901235419493253126),(640,139104932954332),(647,129758144553130),(654,10551929453568162258970),(667,1917121),(668,123314123386405014953541657),(669,8855446047466539458593),(670,16980549813),(676,837769589873172507),(680,16376414386),(683,3579082724901046706193),(695,8265069173412978876431),(696,139104932872402),(697,5030631862445306370962464950312992),(700,1139542662825386197),(702,1139544861915750605),(703,8855364983772758269967),(704,1117024664621220021),(706,4665484102188652763256395961466894),(711,1135033562148757543),(714,7969961829223347151006),(715,16376283314),(718,9150670557827942711496),(726,15772475619),(730,102816350814342),(732,16443531443),(733,15235440819),(734,15705358563),(735,16443531475),(736,16980582645),(737,139102986346653),(738,12618036865563303231567),(740,5131994359914411147643331310567456),(741,16980549845),(743,16712114389),(746,1135043460707549394),(749,31435871654537908059422734),(753,9150666051479267909830),(755,13577312604387119996975),(757,8671010163818981802118),(760,118211593429015),(761,139104060448981),(763,1116979574979878942),(764,118211527385238),(767,139103389278421),(775,129208187412678),(777,76473745587110678107717801),(779,623996742093032377856596467912),(782,436899197472727065),(783,6957173539756478022558477596229657),(785,34154552728566677006180377),(790,15168348338),(793,8892393606853006991505),(796,11437373171306787553299),(802,15705006261),(804,15033909344),(805,128654806810711),(806,9298244509316563935374),(809,710614156725252678529719926816),(815,2398346975798534291481),(821,129758144553162),(822,1917043),(823,1017931727581036678),(824,1819518576525467666),(825,18777373921610477701906416211834716191),(826,134155586945236),(828,139102516641949),(829,15168381141),(830,972895730905194643),(832,1121530463406276790),(835,13872496542212319518776),(836,136904365793461),(839,129208120189129),(841,139104932872370),(842,1135043460707287218),(843,8671014676764995207368),(847,126456119107681),(848,1135043461982617780),(850,139103388999858),(856,511841506800300719987525046715560516452374),(858,138554170064950),(863,139104932921528),(866,16913317990),(867,138554170409056),(872,138555110015096),(875,1121524965713928361),(880,136903292051637),(881,9150512907648506642489),(882,1017928976990388370),(889,14351864145614343323654),(890,139103389049013),(892,2312442300355490579888528234397714),(893,42041297796418856933272514776873041942),(894,15089733908562725388294),(895,15089887040847405711394),(896,4340945734233459909459250740641806),(897,139104932823228),(898,139104932790456),(904,36574175471421784959795225),(905,14362001441),(907,3318037),(909,3449113),(910,3514649),(911,3547417),(912,1292558934397468686),(913,36574175471421784959868953),(915,3383583),(919,1585381974309830688),(920,1139535512979595432),(922,14647165183078376472610),(924,136904365760693),(925,124259176693906),(926,1139547610694869174),(928,1139544862318362829),(930,129208120066218),(932,134156191064274),(933,19647258394225192691089440),(935,3481903),(937,9335174029561080250535),(938,124259243843731),(939,139102651064498),(941,160950038534037874867708354574),(943,127243907094936548807204902),(947,3547447),(948,10552379826725038841878),(951,9335151504415446753448),(955,3547457),(956,3252579),(958,827043686533867342118183862342),(959,3252585),(960,139104932921560),(962,129208187412646),(965,115),(970,139104060145845),(972,8855486620552029077654),(973,3514703),(975,102266795728953),(976,626472621950093530251439513647),(977,1117015858930720855),(979,3514711),(981,16624574865262352122691598),(982,86447346507248549999083611),(983,240186664709775253519741476889),(984,9150593985088197378198),(985,1080944184179867760),(993,4316799350066922192914),(997,1121528812326559913),(998,31435871654542306642878486),(1006,1085496717980852429),(1007,14508844018487257410486286),(1022,1139540462862295211),(1030,1612416766616289350),(1039,10551929459065653248025),(1043,12987070831177367224352),(1071,279803768576604364068803043350),(1078,71946493676246668789299004826024402958),(1085,8486322008206566809616),(1087,1040450275608019079),(1098,1116994968142667834),(1115,931005871429744064899861381174),(1116,14315123807345938333762),(1120,19647258430245742634549270),(1130,16926990841650492131713038),(1136,12987016787981637378080),(1145,1139543212648169641),(1166,8265105217604838694970),(1205,9335174029561348718773),(1207,15705161806),(1213,1080966172666748955),(1217,11142342363015744405542),(1231,1008927827130237128),(1255,34155069282443334821085215),(1257,2064618),(1266,864791189852258327),(1267,136354476007629),(1271,136352328237113),(1272,3383655),(1276,1364647868610920486),(1277,9150621011627119288416),(1278,1117019166458298457),(1279,8486047271590759768153),(1281,1117024664016519257),(1284,1058459725644046478),(1286,1292568830941724704),(1287,3449209),(1292,8264979067335235330075),(1293,1117015867454554321),(1295,3383599),(1296,7084346956007787978896),(1298,36574286124865180886564896),(1299,12987485162342346924063),(1301,2892063),(1303,3088695),(1305,36573843430029008950460454),(1308,136354475982937),(1309,1080963973643771961),(1311,1139543211641249949),(1314,3547423),(1317,11142297321521979711530),(1318,1022419930287661190),(1321,11806425149669892284448),(1322,1080949679992873053),(1323,2482463),(1325,1523819),(1330,1013423728900579470),(1336,10551974489564368805902),(1337,72844864978737964850069660),(1339,1139543212648366288),(1343,19647258394216945615552526),(1346,3514721),(1347,2892097),(1349,121510397894811),(1350,3481935),(1353,3449143),(1354,15532703475857474396182),(1356,2064570),(1362,819734299099193360),(1365,3383607),(1367,1445722008624758840),(1368,11843201539279130247199),(1369,19647073926779507122053142),(1373,3449175),(1376,3383639),(1378,26296202859679909463449626),(1379,151046518514938761147261861910),(1385,3514655),(1403,1085494517078286505),(1404,2941271),(1406,1917114),(1407,2515308503280075497716417898545186),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1412,9150670557827942449320),(1414,132505715417264),(1415,3481969),(1416,74962034905761082764812448),(1423,1139543211440201929),(1425,1035877396009836583),(1426,1035927975893524519),(1427,1058460275534192779),(1430,1693488165703065656),(1431,6862832853051513225232),(1432,13872496542762679066649),(1435,4464580488031405129753),(1437,1121523315976560841),(1439,13872496542762075086873),(1440,13208332681418425950255),(1442,129207784038539),(1445,13872496541113814548536),(1446,1139543212648317098),(1450,1139544862318485724),(1452,279794095952431733781381193750),(1453,19647258430258388293386262),(1457,911200341589544643311241584688),(1461,1085491220020134095),(1465,1080959577744744497),(1474,1013428127551529110),(1476,3449191),(1478,118211594215559),(1482,118211594494102),(1500,11437373169657520209951),(1506,123709823721632),(1507,139104060383445),(1513,12986944727638752886809),(1517,4612122915974116999197),(1524,3579078226246335963158),(1526,1013430876196315281),(1530,16926990841650492131688462),(1532,11806479192865420607517),(1536,9335137998014275797193),(1539,29319698144468883111936022),(1546,131953878524016),(1547,1139539913509298381),(1549,1116992769119412278),(1550,16926990841650492131721238),(1556,26599578134303431016497166),(1557,29319698112917294823981078),(1567,2292152473388800892537029227970585),(1568,75264524642109967430238414),(1569,123615100291544634567647238),(1571,4868332964280764831693917704011823),(1574,2515308503280075497729613917339700),(1578,1914087023150120998),(1587,118761685926023),(1590,1139543212648243401),(1592,118211593576519),(1594,74961665925842512922607814),(1597,9150598488137800417440),(1598,299615645461891771489036132384),(1609,1121523315976364201),(1612,279805884750272098667825020966),(1616,8892344068353730928655),(1623,24181431311140196295327758),(1627,119311374639250),(1628,1053956675907190982),(1634,123708816728209),(1638,596758433233301074223644999712),(1644,57126209611323005865492512),(1649,8486479672687237652682),(1653,1013428676904624273),(1654,1139544860908806301),(1666,1139543212648267957),(1669,1085496716772876464),(1675,1117027412326662344),(1676,1085496717980688557),(1677,9335137998014946812064),(1680,1058460275534569670),(1702,10551947455322220896270),(1704,968388282986668167),(1708,127008761258150),(1710,1135043461982617789),(1716,837768498281513018),(1726,571996609764109550677863374870),(1728,1139544862318485692),(1734,10551785325185745502233),(1735,123159866687693),(1738,1139539913509134509),(1745,1058470171206344843),(1748,10551929453568162258958),(1754,8523413684433464967302),(1755,11807033199941621514272),(1757,968391031765778567),(1758,1040445877024710791),(1760,1040450824827379878),(1764,1612398074918617126),(1767,9335151502765642449052),(1773,128107534688406),(1776,127008760782983),(1777,1040450275608436886),(1779,8486511180284925698087),(1783,129207784546474),(1784,927828394320977935),(1787,12617969311018801094687),(1789,12987070831177165439005),(1792,26296202859679909463449614),(1795,7600923336362504347663),(1801,36574286124867380446691360),(1804,8486466157489234174016),(1807,121510397894802),(1809,837701420219359255),(1817,7969961829223346978962),(1822,12987016787981905813536),(1823,16912728094),(1824,1013431425616298014),(1826,13577348635934797389872),(1833,819741997962567710),(1834,12483543070),(1837,15704768542),(1847,7600878300365559554063),(1849,837769590141607959),(1851,108202698242195238399959087),(1856,9150666051479267508390),(1857,8855473083357954695207),(1860,123155906691105),(1862,9298240006262598221958),(1869,124806650757288),(1873,13872496542763753201720),(1877,13208413754460270772262),(1878,8486430102296889712670),(1884,8486430115490425069607),(1892,9150620988537844391975),(1895,100949106358957323512569887),(1896,11437373169657520111647),(1898,72544035498842526474166311),(1899,11806425149670160719904),(1900,123158188507169),(1905,23878056036510077672480790),(1906,2398328957001978265617),(1909,1035914782559445025),(1911,12322888959833724805134),(1912,10551749296938616569873),(1922,1085497267669303441),(1923,1139539912234213546),(1924,1085496716705767594),(1926,13577312602188029632529),(1933,1022632166377712273343293677590),(1940,59822521789457141373682874577469112358),(1943,14362820694),(1947,14757953769650516557876),(1949,122406174417886809864421391),(1951,1139543212648169648),(1952,1085495068646301872),(1958,931043344219167655751412285492),(1965,113643491624268673533354039),(1966,16913006656),(1969,1085494517682217105),(1970,14206428078128464511811598),(1972,108202661326189092844003375),(1977,1002758937318736161087940681743),(1980,9187577550176570228920),(1981,1121528812259319953),(1982,10551893420373096783894),(1991,23878683284360327426474001),(1995,279807093454708262015361998880),(1997,1080949679992332315),(2008,963870381855465495),(2014,1085494517749383337),(2019,1612413468081176614),(2022,138554573144176),(2023,16108044400),(2024,16913399920),(2031,8523413675636834746439),(2039,1139535513248047272),(2041,16644915320),(2042,15705358438),(2043,614090803558139169737283010694),(2045,138554169868318),(2046,7600896314764337471503),(2047,16912613392),(2049,76473745668175471400419512),(2053,1523736),(2056,12483739702),(2057,98967590600794),(2060,1116994968679555130),(2066,1080949679992872993),(2068,76473450479738993033724076),(2069,86445058939785592957034518),(2072,1058470170803527819),(2073,13825949774),(2074,16107651184),(2076,72846414748457629229113520),(2080,10552240204141474078742),(2081,1040455771018895529),(2087,12483428368),(2088,86871083008033),(2089,9150593984536695742522),(2090,9297870667660967288857),(2094,1035945570160394329),(2097,15436562534),(2099,128657894359136),(2100,13208765039629923311714),(2102,4543774792309250200223153719959688),(2105,864793393640513569),(2111,12886425664),(2112,1058460275534078091),(2114,16107626608),(2119,1085496716705276043),(2123,74962293200719307437891782),(2128,76473450479738993235148974),(2138,34154552733070276633559054),(2150,1080943082922844193),(2155,8744815161659289624774),(2162,38219483530618670629929661365341126678),(2165,86867928891425),(2168,1053947873035296801),(2169,968372336846889098),(2188,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c102818d1ec9 0x6c41d385b3031e 0x8f40fa82950086 0xdc2338da308d6) (w 0x87403b85ad080e 0x18a408e81b702de 0x63e0be8125014a 0x6c60f486090d41)) (q (w 0x17940d882bd1d01 0x1f74203818f0cea 0x5f40db803702de 0x49401f80a504da) (w 0x61201fc5ad023a 0x209a040c0810292 0x207c4b140a59456 0x28340c2411d908e))) (q (q (w 0x67c19a8276824b 0x1d650d807482df 0x190431385ff006d 0x149420181d682fb) (w 0x1aa407b852909ba 0x243c260803d062e 0x283c54988cb136a 0x130c3d082870e9a)) (q (w 0x1e2c1da823d0afe 0xf614f82a31d06 0xf41fd82d70911 0xf8c33583b508de) (w 0x63e27081d6807b 0x138429383fb09b9 0x226c01e81228363 0xe7c4a281b1021e)))) (q (q (q (w 0x18ac313890f1d06 0x10c1ac8423074e 0x215c18f8fd1049a 0xe7c4a2403d84a2) (w 0x215c4b881b182de 0x37471941b79136 0x243c74181b70032 0x3dc08b8113005e)) (q (w 0xc7c1f1824d0086 0x94401e81d70806 0x3d9403b8226805f 0x226c07e81a1036e) (w 0x2b44d28857047a 0x75c201802f0a4a 0x3a0c48783e1007a 0x94418f824d0086))) (q (q (w 0xf604e8226805f 0xbe1d383ab005d 0x3f440be80270ff9 0x87c376409d805e) (w 0x33c3e14113871a 0x2ec18b8225053e 0x1ddc3b3875f077e 0x384c2d187bf0f6e)) (q (w 0x1e44d2853b1406 0x275c26086ed0ad2 0x2714487835908da 0x93402180ab1d06) (w 0x44c1cf8945002a 0xbc04e836902fa 0x12e46a8402f9fa2 0x148c28187b0813b))))) (q (q (q (q (w 0x3b44025843c8177 0x1d9c28e8da90632 0x221a089c005148a 0xe04421881b033a) (w 0x184c36b86be822f 0x15b42b58c4c82fb 0x2fb405641b7800a 0x26ac01488328383)) (q (w 0x228482a81a1033a 0x71e0da8354833b 0x16b43c28b2d0aa1 0xc5c16781f50002) (w 0x7565498a0f062a 0x7b601b80b51bc5 0x279c291887f031d 0x11142618def00ca))) (q (q (w 0x7b401f86410cd6 0x1ac0c7c5ad0bfe 0xaac34489e683ef 0x8240fb8a990492) (w 0x21fc05a8def078e 0x7de206803f0b5a 0x44270866f01f5 0x160409840fb8b5a)) (q (w 0x7a47fb420785ca 0x118412782070d2a 0x136c0f683e11bde 0x3ec74685ad0dca) (w 0x136c291420783ee 0x2d605a81ed0417 0x3a342309031040d 0x3ec05a85ad0c7a)))) (q (q (q (w 0x2444bd41ed83ee 0x58c23784f11be2 0x410c11c8495017a 0x1a54009839b0262) (w 0x10c2d68b45007e 0x1072048c2050742 0x584045828714ae 0x3574185849502ee)) (q (w 0xb64740855103ea 0xebc102809103d2 0x10c31e81ed0742 0x119c6d18057004e) (w 0x93c12582510cd6 0x3ec0eb806100ca 0x37bc11e83e703ee 0x15e01f85ad016a))) (q (q (w 0x16b464987390025 0x146411881b28027 0x9440098db50dca 0x44224824f0496) (w 0x16b405a8def03ee 0x105a009c18f00ae 0xb74149821103ce 0x1d5404c84710f0a)) (q (w 0x4c0eb84e10846 0x2d46f781f700ae 0x60a009c18f0b5a 0x15e00281871ee6) (w 0x3412030c55f0b45 0x14f43a44065811a 0x14c42d340238046 0x1960328254811b)))))) (q (q (q (q (q (w 0x33b2048c7051fa1 0x2b403a86350b7e 0x2c1cf83ab089a 0x1b9a03ac02709f6) (w 0x1d43208def0b7e 0x1d4c2608151105a 0x84c7e8802f004e 0x1494113878b03ee)) (q (w 0xac5c680390062 0x226c0fa9085006a 0x25141d480430756 0x147c238402b873e) (w 0x1e2c00985ad0c1e 0xac10c8211045e 0x4202015d0850752 0x197c42b403185ae))) (q (q (w 0xdc41b9838d1f36 0xe7c4a283ab1136 0x106c1bc81568073 0x1de43bf873503e6) (w 0xa8c14f82430e8e 0x1d3c3b68285050e 0x1cac39687271712 0xc409b40759a9a)) (q (w 0x271474180750afe 0x4e41d487450086 0xe426a806310ea 0xeac1cf889b128a) (w 0x3f444ca802f008e 0x232c27084db0f66 0x186c842890f136a 0xc42bf406386b2)))) (q (q (q (w 0x3a0c0a88075105a 0x21d409c83a90086 0xe4260894509aa 0x26543ab84a3073e) (w 0xeac128889b1fa2 0x243c4da88cb008e 0x18c1ac861b210a 0x3b6466c4031938a)) (q (w 0x36429480ad06e2 0x3c1c01b8b950cfa 0x275c26089450756 0xbc3ab84a3073e) (w 0x165c34290851fa2 0x11c42d680310f66 0x6c201cc78b00c6 0xea442b80431d06))) (q (q (w 0x137407b810f1136 0xc43d9803912e2 0x1e2c03184710b5a 0xf1a018d085121e) (w 0x3f40b74039881a 0xea40218e8310ae 0x2514842890f1136 0xc401c83ab073e)) (q (w 0xf2023c9710056 0x48c559889b01ee 0x2dcc7418857219a 0xe41d481530086) (w 0x243c01580310eae 0xae1cf8945210a 0x319c4d28a271135 0x136c24884b721e6))))) (q (q (q (q (w 0x20b40a98d511b76 0x2aac542876d038e 0x215c19a83130eca 0xea402180ab1d06) (w 0xe7c4a2890f0016 0x2b42674031859e 0x123c2448521011e 0x13040ac8090807b)) (q (w 0x1f443b38313065a 0x3a0c01e83ef0bba 0xea42db85bb0086 0x1d1481889c51e0e) (w 0xb8c01881d90896 0x3f441cf802b059e 0x3f3c0179085121e 0x15fc02488568057))) (q (q (w 0x251448783ab1136 0x11c16790850086 0x3f3c01583a9073e 0x7dc01a80388057) (w 0xc620385e2805f 0x4a01aca2f0d51 0x40942d14039821e 0xf64d280e914aa)) (q (w 0x6da023c1fd0205 0x168c41382f1083e 0x283c3da86a90d56 0x30ac60e872b0e4e) (w 0xac81a40638306 0x2600280088057 0xf7a03ac0050df9 0x1445c408f800a)))) (q (q (q (w 0x26600286f28123 0x3cea05ac0051885 0x140a640bd800a 0x3a600281d081b3) (w 0x14e207dc00510d9 0x1427b410f800a 0x4de00282fa8263 0x19ca0a6c0050445)) (q (w 0x140684151800a 0x58e002848281a3 0x37a0b7c0050695 0x141f240df800a) (w 0x1600282ba82ef 0x1ed4095815f0b45 0x363439587270e36 0x69c19a80fd0cbe))) (q (q (w 0x63e1f78fc682bf 0x77204bc3a9012d 0x5e4058415d82ba 0x5961a481648163) (w 0x1eba06dc17901b5 0x14c417e41a78342 0x24604c80908363 0x6ce18a868705aa)) (q (w 0x12ac31e80a302a9 0x6c2b681308147 0x4ac2d185a70842 0x1d9438e8a85025a) (w 0x235418a8c1d0096 0x12098c0fd0342 0x168c2d3801b0292 0x2a14096818314e2))))))) (q (q (q (q (q (q (w 0x3f40d0871d15a6 0x3c438b8670800b 0x68409580c909f2 0x6cc074401b85e2) (w 0x52400f856d083e 0x60c53885a30b4e 0x1c6438f87270f7e 0x1aac18b82f10036)) (q (w 0x1440087651662 0x14fc0d080fd0262 0x1e040a08798800b 0x7e1fe828e8037) (w 0x12064c5ad0dc9 0x3ec3df40f197d2 0x106404c81768293 0x157423c847b0042))) (q (q (w 0x252010c081028a 0xea040c3a50342 0xe7c8054095873e 0xc9442640818102) (w 0x53c1cf89208133 0x2fb20a2c0290102 0x53e2a280ad1c82 0x53c2d88ceb1c81)) (q (w 0x5562a28cea829f 0x21aa0bbc1c10b61 0x5dc03c819d0d82 0x5540c9814f032a) (w 0x20404c814500f6 0x1b04828407b874a 0x6a474481c5033a 0x20404c83a500f6)))) (q (q (q (w 0x19042d6820080f7 0x26620080368103 0x41fa0a2c18b02b1 0x45a0a7d04f036a) (w 0x1ec76c81390052 0x5de839864882ab 0x136c0cac5cf0b2d 0xfec00c8520833b)) (q (w 0x12f405641a9970a 0x9a0d9c5b30b62 0x53c0d98587056a 0x1ec0c983251532) (w 0x55203dc07b071e 0x140203dc07b0756 0x904293414f8c82 0x68421f41558a4a))) (q (q (w 0x18a0d9d0f110aa 0x14098814b05a6 0x231c1d2889901fa 0x243419d81b31362) (w 0x2544e8853f0742 0x10fa098c99310aa 0x21541d0890d01fa 0x11540478f368297)) (q (w 0x1aac07680eb084a 0x169c2d18dfb167e 0x2a143fc812b025a 0xc543b28aab0e3a) (w 0xcec000866d059e 0x2744098814b0a7e 0xe844868855012a 0x55a000c9b10366))))) (q (q (q (q (w 0x1a143bb86eb06e6 0x23e2d38a250f7e 0x121a04ac5b71019 0x7f47b48319059e) (w 0x3b62488ccc81d7 0x200c3fc87671e35 0x4b62d680648257 0xa6a098c85f0085)) (q (w 0x28644c5414b888a 0x73c0e682868367 0x266419b8198836b 0x36020ccc90310d6) (w 0x36a20dbc53d072a 0x1d43e340b38166 0x4b454c407583e6 0x71e23981c195fa))) (q (q (w 0x21020e8c03f15f9 0x4c79741d7800a 0x3a6a0eec0f70216 0x35a20f3ca3f0b86) (w 0x2bf20f4ca3f0b86 0x7b60e083ed08b6 0x87c12c8b1f003d 0x1244047401f8b1a)) (q (w 0x3d04334892120a6 0x7c0f486050572 0xb22047c8f9125e 0x25c04781ad0392) (w 0x541d988f9097e 0x5e448b892f03da 0x9d45e3408f8382 0x12ac12c828b00da)))) (q (q (q (w 0x23e367808e80db 0x1b424682912071 0x44458f845b15ee 0x2a62036c3ed080e) (w 0x544b2408f811e 0x301a04bc08f038e 0xfbc248898b0f46 0x2bdc15c8fbd1e82)) (q (w 0x7c2e190130c0a 0x1b47978fb10332 0x25940bc80330766 0x240c49c891f038e) (w 0x7e54c808f012e 0x2c42036c1790621 0x1e2c76c84b9007e 0x64c03d809b00da))) (q (q (w 0x7e0bc81c7003e 0x1b629483ed20a5 0x32ba047c01f2069 0x3ff40a8855f0ab6) (w 0x248424e83ad0086 0x1b3c0bc89231156 0x273c0804097a066 0x25c4b2891f0137)) (q (w 0x38f401088e0812f 0x1cac3db87970306 0x127457e81dd03aa 0x24bc47c84bf1242) (w 0x1b3c3c589231156 0x86819808f012e 0x1cac0ab835f0305 0x2bf40ee81d50ee2)))))) (q (q (q (q (q (w 0x247c4cc8903066e 0x23c3c580970042 0xfb2010c78b03a2 0x5401040318062) (w 0x18c3db8060811f 0x248403681dd03aa 0x248c49788f9097e 0x1e2c01f808f0042)) (q (w 0x55a030cafd0d9e 0x7540c1877106be 0xc479787a30ca6 0xfc2d681dd1316) (w 0x266419b8995123e 0x23c030890315fa 0x41fc3c5801f0042 0x5e401f8176803f))) (q (q (w 0x7e57e801f0f16 0x1692010c2711085 0x5ba018c4930af6 0xcf437f8061821e) (w 0x4240c340638062 0x7344c188ca80db 0x127426b8840811f 0x14a41e640979236)) (q (w 0x28622280a08203 0x391432d826505cd 0x17bc19f8343076e 0x16bc31b819a821f) (w 0x1aac34285290dce 0x1dcc5078b0f1d46 0x4462f783bb0ee2 0x31ea0a8c4b309a5)))) (q (q (q (w 0xa40e18245178a 0x172c15b416f8b16 0x5de5aa904f11e6 0x194013855703ce) (w 0x66654c8afd1236 0xcc0de82b904f1 0x5447c819b8766 0x6dc0c081790332)) (q (w 0x246a0ccca9915fa 0x113c2e288f9002a 0x1efc3da87771582 0x66479790530886) (w 0x60454c8afd0b36 0x7a20ccc01f20c6 0x664490858b02a2 0x25a0ccca9915fa))) (q (q (w 0x25e8318181002a 0x25c47c84bf03ad 0x25ec455892302ba 0x157c2b185650332) (w 0x7c0c080b1123e 0x3c3406f87ec812f 0x541d6891b0086 0x2d8a06fc8ab1246)) (q (w 0x4443b98373161e 0xacc06f84bf077e 0x6042f780291032 0x2a642c5801f20c6) (w 0x3b3c0b1879c8053 0xeb448d80430552 0x37e4558923002a 0x12fc08588950df5))))) (q (q (q (q (w 0xa479780df11f2 0x25ec04b89210b16 0x157c2b185650332 0x6040588a99123e) (w 0x5da04bc01f20c6 0x9c02181e71f1e 0x541d6806507f2 0x152206fca9915fa)) (q (w 0x5e40db80df0336 0x6040588a9915fa 0x5404d83f881bf 0xd9406f899502f2) (w 0x1492088c6cf06be 0x1f1c29481f320d2 0x27c450780b50d56 0x1db43b880f70212))) (q (q (w 0x15243cf815716b6 0x37c4ca85ef0222 0x418c0c08a5b0f16 0xd941af8363003e) (w 0x1c0205ac6cf1176 0x6cc3d1849101a2 0x413c14e8f051e7e 0xfc47c7808b0eb6)) (q (w 0x541d683f90086 0x22ec1b2835f02f2 0x2bf431d8f2f0d9e 0x1e7c5ad40d19532) (w 0x265206fc5491f62 0x5406883f90136 0xd8c1af80b501be 0x5e483180970d9e)))) (q (q (q (w 0x428204bc78b003e 0x18ec5aa86ed0b7e 0x175c0138214816b 0x78c63685ed04ae) (w 0x24842f98305055a 0x6143958b890d3e 0xeb42db80431ffa 0x24bc0bc863b00ca)) (q (w 0x5448d8afd124e 0x1db408783bc81a3 0x3ec09287270fda 0x10c7fe82a9030a) (w 0x54068892b075a 0x24bc455892302f2 0x34652d89271262 0x1db43938e230305))) (q (q (w 0x1206fc8f9089e 0x248c420901902be 0x23e448f892f1156 0x197c0fc8d8c800b) (w 0x22ac491884108ae 0x17bc47c802910ca 0x37c49580051242 0x34425f892f15fa)) (q (w 0x24c43c58097124e 0xdfc1df4005803e 0x283c3b682ed1e9a 0x42c39587271182) (w 0x14797851d158a 0x12fc06f892b0bde 0x249c57e80d111f2 0x248c455892f1262)))))))) (q (q (q (q (q (q (q (w 0x1604b878b003e 0x9641ba83fb0559 0x102014c5bd0bfe 0x117463a83cb0016) (w 0x172c2ce8037060a 0x2d45aa86ed1802 0x9c1d6863b00ca 0x106215859c8017)) (q (w 0xfec0d7820b006d 0xa601481550146 0x10631d804114ed 0x2bf4005809b2109) (w 0x2e00a90331532 0x256032809514ed 0x124404a809b2069 0x1cb45c48a8d1dde))) (q (q (w 0x2a6457e81850e56 0x418c00a903307e2 0x40cc0058f2f022a 0x4ac355400b802a) (w 0xf6c56388c0802b 0x2c36790110f3e 0x1604b801f000a 0x2e31d8c010b39)) (q (w 0x25615780a10915 0x1600286d31531 0x12d4326861708d1 0x26e1fd81a2812f) (w 0x41fc0b9800520fd 0x1b6043806c800b 0x21e0a7815900bd 0x2d3481482690189)))) (q (q (q (w 0xfc29b40a1a142 0x262068c78b018b 0x17fc6da826b0102 0x2a6401785ad0746) (w 0x20601383a10a6e 0x4b41d181311329 0x2594361899b0a6e 0x266367898b0f46)) (q (w 0x4b41d181311255 0x248448d85371532 0x3cbc085809920a6 0x4044068803b0102) (w 0xbfa040c78b0742 0xe8480840998412 0x419c366800081a3 0x4fc33c80368003))) (q (q (w 0x410481580770726 0x305c068810b1b52 0xe8c02180810b5a 0x145206fc5371532) (w 0xcac55d8de11fbe 0x16b41d180df0e56 0x2041d0852f0a6e 0x262a068c0d10216)) (q (w 0x1b3c4cc80d1018a 0x402a068cf2f0f16 0x34448f8f2f0c3a 0x37c062892081bf) (w 0x85a062c78b01a2 0xfb429b84650d1e 0xec04080c5080e 0x31609e89748103))))) (q (q (q (q (w 0x1c82028c0511241 0x3463d5818906c2 0x5e436790eb0c91 0x2040bc80510102) (w 0x1443c581d080a3 0x1d60e9807480a3 0xa1a040c1fd1b91 0x60459285ef13f2)) (q (w 0x5fc03a9063206a 0x1d462a40df8212 0x17bc18c80850ec6 0x40d40c08b250636) (w 0xd8c1b280df20c6 0x1b2430d81470286 0x8fc03a40df8d9e 0x2e243a785d9050e))) (q (q (w 0x3ee0c2872b0e5a 0x43e1d086cf07b5 0x21403f82d100e9 0x17bc06883190bb2) (w 0x418c81a8181164a 0x60c3958a931712 0x186c1d080df021e 0x1441d180430002)) (q (w 0xe8480886cf0d92 0x14e028805281bf 0xe8c021831b00dd 0x1c4c085805102f2) (w 0x5ec1d081ab00f6 0x1be1b2836301be 0x1c4c0858051023d 0x10c1d081ab00f6)))) (q (q (q (w 0x43e06f86cf0746 0xfbc28a8af91601 0xe4c33c82d7091a 0x2a640c080e50f46) (w 0x1dc0458847206a 0x43c02981fd01a2 0x1ec389810b0342 0x1bc01d83a10356)) (q (w 0x37c36783a30086 0x1214020406f8c92 0x6bc014c0290a4a 0x3ec4020c03b1532) (w 0xb0413c40df8146 0x18ec1c981b708ea 0x404454c80b10066 0xf0c02c40e58742))) (q (q (w 0x18ec04586ed01f6 0x9c5928109020a 0x404454c81812066 0x1b3c02883a120c6) (w 0xe847d886c90d9a 0x28c02040fb8d9e 0x3dc06f80fa8083 0x37e36780510742)) (q (w 0x40cc592808b01a1 0xe8407dc6cf2022 0x39402180df00a2 0x41603780010746) (w 0x2840d7818f0a41 0x418c54c8b250032 0x10605180430082 0x1e8c06880770655)))))) (q (q (q (q (q (w 0x1047979011164a 0x60c3958b89020a 0xe8c02180e501be 0x1b3c01d80510742) (w 0x14a020c06f0002 0x5ec1b183650636 0x6ac03d87130216 0x10c1d086490082)) (q (w 0x14407d40538746 0x6ac03d87130216 0x10c1d086490082 0xb12029c0530746) (w 0x14c54c904f0c76 0x43248041034a 0xe84739400180de 0x3a2029c0010083))) (q (q (w 0x21418c831705d6 0x3c2025c04b03fa 0x248c42090190676 0x61a037c92f1156) (w 0x29143b381830096 0x2484037891e8097 0xe8447c80530076 0x2a5442040018002)) (q (w 0x1f1448f80570e56 0x12c3e885d903e6 0x1e2c1d1804303fa 0xe8447c88ab0c36) (w 0x249c01d892f0bde 0x106028892b0082 0x52029c3a107b5 0x1e437540158676)))) (q (q (q (w 0x1c479783c50352 0x3a8c29485350d0a 0x402c19d80150256 0xe8480880530002) (w 0x17bc02086cf1532 0x40d402890630302 0x71405880fa802b 0x1441d083a30086)) (q (w 0x1b3c54c80530002 0x1e5200ac041002a 0xb2479f8279079e 0x2a6431d803302a2) (w 0x41d084b52022 0x9e2020c03b002a 0x1940a88fef0f2a 0x404454c863b0066))) (q (q (w 0x5400083a10082 0x2cdc80540158076 0x17bc1d1804303fa 0x14483190350302) (w 0x540d5807b0e26 0xc140b340418742 0x18ec68d85f30b3a 0x1440208a990087)) (q (w 0xec00a81930002 0x1244046400195fa 0x1ea43b38046802b 0x14a41f689fc8083) (w 0x60008e54808f 0x2a2028c27b058d 0x9ec190405384f6 0x1be13d82f480af))))) (q (q (q (q (w 0x282038c27b1b69 0x9ec123407984f6 0x28613d80f4811b 0x2d2054c27b0155) (w 0x1ec38940ab84f6 0x40d4388900a8163 0x61d28000816b 0x34600080051ca9)) (q (w 0x1d7c3b840df8822 0xc3c25f891714a6 0x7f449785ef0002 0x2c3c23b848c81cb) (w 0x2cbc51987ff07de 0x2c40dd891d1eb6 0x7f415480e500f6 0x245c25f85ef01be))) (q (q (w 0x2484493892b125e 0x11cc0008005061e 0x3a6000907e800b 0x2c9483185ef0ebd) (w 0xcdc5298771061e 0x3a400286cf206a 0x6e41f9400581be 0x1407ac64901e3)) (q (w 0x10e2002c18101d2 0x7f40728a4b06c2 0x294c3b68a1f0552 0xcdc81a80df20c6) (w 0x243c740e581d2 0x1d9c3cd877d0c72 0x2243e887cf08a6 0x77c58086cf009e)))) (q (q (q (w 0x38642f781fd1932 0x24ec4a2816d126a 0x448b88af1282 0x1ec05880f10013) (w 0x186c00280df01ca 0x14b42998090809f 0x41c086808308a6 0x1f342ed8e771466)) (q (w 0x259c4fd82a907e2 0x26744d089a51bce 0x2419b804f117e 0xc3c072807b0162) (w 0x60406f80050c36 0x14bc0768462800b 0xb3c3ab82588013 0x3dc00c83150016))) (q (q (w 0xa605181af0052 0xa415880090c91 0x2aac19b863b061e 0x113c3ba8a850eda) (w 0xc5a014c00501d2 0x7f45a080ab0be2 0x1e42db9063004e 0x259a027c0df000a)) (q (w 0xac400489a11ed2 0x27c45428029009e 0xcdc3b687751556 0x16dc31d830f089e) (w 0x3a400280df00f2 0x2a6407480f50302 0x8670c8020800b 0x33c49580751d55))))))) (q (q (q (q (q (q (w 0xc5c1b0801d009a 0x7f452580af050a 0x1db44f88aab143e 0x9200ec337077e) (w 0x30542f78a530eee 0x741549034804b 0xcdc30d81fd004a 0x7606f906301d2)) (q (w 0xab468d81bf1441 0x5442f98b0901ae 0x400e80330c76 0x7654c80d1000a) (w 0x2c483181fd0169 0x14021801d01be 0x20a2002c01d0326 0xa7415382df098e))) (q (q (w 0x6040028a98803b 0x960138086800b 0x39c08b8cc50271 0x282401b4029852e) (w 0x1601d80048087 0x262278a870011 0x4064420851f1af9 0x4c01c80f70192)) (q (w 0x400f8205061e 0x24bc002878b0b5a 0x7c2088204809b 0x13e3c580050002) (w 0x36f459380e303c1 0x124403787490aa2 0x169c48d85ed0d0a 0x2a1404f8f5b0d52)))) (q (q (q (w 0x1dd41589053141e 0x2484529804d0ee2 0x81448b84bf1256 0x1e41878001003e) (w 0x143c585ad009e 0x4c01c80a0809b 0x1d2a01cc5ad005e 0xaa421c835b06c2)) (q (w 0x283c07c878480df 0x294c037877103ea 0x3a419b90350c92 0xe415885ad00f2) (w 0x400f8205009e 0x13418780050f16 0x1e2c002803f0302 0xfc07480f51532))) (q (q (w 0x195a000c78b000a 0xec00040058552 0x7e31b825e8003 0xe6340814b068d) (w 0x104a000c00115f9 0x1402026c4070586 0x1dd431b8a8503d6 0x3e5a027ced709d2)) (q (w 0x1c0c23685690c6e 0x232027c04f06e6 0x104c1f683e7008a 0x226c027888a808b) (w 0x13b2037c8871122 0x217445082c300ee 0xc3c0228413080e 0x1e61fe8036808b))))) (q (q (q (q (w 0x652041c2cb06b9 0x4808408989be 0x2363128ce28003 0x24665b8e1f00bd) (w 0x2860ed81d90aa1 0xb623983570059 0x142051c45b00ad 0xec0684051816e)) (q (w 0x182000c001075e 0xd6400040318062 0x1861cf80008077 0x2055c2db0001) (w 0x16d400040af8712 0x2de1b68000816b 0x2064c3710001 0xec12140cf871a))) (q (q (w 0x35e1d3800081a3 0x206fc2ef0001 0xdbc00040e38756 0x3a61b3800081cb) (w 0x2076c3690001 0xe2c00040f185c6 0x3de344800081eb 0x207cc6e10001)) (q (w 0xec06c40fb8dea 0x416526800081b3 0x1ac2083d0310001 0x1cc400041098076) (w 0x43e6ca8000821b 0x2088c03b0df1 0xec30f41159a32 0x4963228000823f)))) (q (q (q (w 0x2095c76f0001 0x108c000413182e2 0x50e6768000827b 0x20a3c28d0001) (w 0xec08940db81b6 0x63b480008227 0x9c201dc03b0095 0x1b4371404b823e)) (q (w 0x42c3b38ed10226 0x42e214890e80db 0xeea010c0211291 0xcdc05941139562) (w 0x53e3d689988297 0x124465084b90435 0x55e03b80df091a 0x22ba075c0eb0a2d))) (q (q (w 0xeea047c1cf011e 0x210a0accb030882 0x3220aec16d034e 0xcec01a415f8c4e) (w 0x25aa01ac1030a6a 0x18c1844103815e 0x18e018829f0546 0xefa0b1c76d0f6a)) (q (w 0x112c0834167955e 0x5b42988c06820f 0x24ec70c884313ca 0x49c423416d8a1a) (w 0xfc407541279d72 0x153c21a80b881d7 0x3d4086830d05d2 0x2be2e08dcf015e)))))) (q (q (q (q (q (w 0x2bc067815f0dd1 0x28405a80530112 0xfd439e802501be 0x15406140538b82) (w 0x50411a828b20da 0x3a4801835105d2 0x4404880f90946 0x170439e802500a6)) (q (w 0x2414027890e8023 0x19c03b8bf509ca 0x189c06482cf016a 0x1ba40b5832d0c4a) (w 0x72c06781432006 0xfd406f806f0b82 0x3b64158816d031a 0x46008873d004a))) (q (q (w 0x29fc19683732005 0x17046f8846f1606 0x13e06f8ed900de 0x294c05b832d2005) (w 0x1ed4048803d0946 0x4140c187270eda 0x1704008812f06ee 0x13c1fa80df00de)) (q (w 0x63476c82b102da 0x20fa008c73d004a 0x2fd42c289050362 0x5042948c470116) (w 0x1bac19683510ad2 0x37c03785c12006 0x3e476c82b1031a 0x128c07484a3059e)))) (q (q (q (w 0x34048873d004a 0x322008c0250022 0x2ac07c86271516 0x17c08683510dd2) (w 0xfd42e087050282 0x446c781ae807b 0x4606b8025007a 0x44027c57d01cd)) (q (w 0x170406b8025007a 0x16b420080708023 0x3fc252402581be 0x1dcc5078b0f00a7) (w 0x3341548a530ee2 0x18dc3208037004a 0x1bac37686850b96 0x9601589ef01be))) (q (q (w 0x16b4009813d0231 0x48407f89fa8027 0x27fc0b340558552 0x1b9c34284a5073a) (w 0x33c0a780550c6e 0x9c012805586e6 0x283c3b687270552 0x294c3b98b0f0ee2)) (q (w 0x1e2c0158013019a 0x37c76c801113de 0x1a1431b8052804b 0xaa402a86eb0dda) (w 0x1dc4507876d0e4e 0x3345298773161e 0x9c06f8ed913de 0xac0088025005e))))) (q (q (q (q (w 0x39bc0c340258f16 0x14543d48a4500da 0x17ac03881f507de 0x1e2c06f85ad040a) (w 0x3a0c05940538562 0x27c44d857f121e 0x27bc06681690ae6 0x1aac4ba40559db2)) (q (w 0x2b0452287f91efa 0x17b41f785150f52 0x3c1048785078e 0x81402980fb021e) (w 0x63451c80550b5a 0x1e2c06f80250562 0x9676c801113de 0x300431882b70995))) (q (q (w 0x172c2df80ed11e6 0x51c5aa86ed1d36 0x18ec03280271a0a 0x4e017801280ab) (w 0x24d442181b11281 0x562017c8871276 0x3df404587270eda 0x259430e896680cf)) (q (w 0x9fa033c067108e 0x220c756889f023e 0x19c36988371122 0xac40c6812d005e) (w 0x37c76c802500aa 0x9600889ef0f16 0x9da017c78b007d 0x24d44a080fd03fa)))) (q (q (q (w 0x188a02ac88711f6 0x1314033c2731d72 0x2b445b857d0d0a 0x1db4393802f0a52) (w 0x1ec5298771141e 0x33c0e4406d81be 0x136c31b82450dda 0x16c4248815b0bce)) (q (w 0x1dcc587806d0b5e 0x1f402a802714a6 0x27bc012802f00f6 0x1bb2036c0df0022) (w 0x18ec0a88065021a 0x44013806d0056 0x1544214027804a 0x9dc76a8b0280ab))) (q (q (w 0x17dc0628c1b0116 0x39bc045812680db 0xaa43b68b031556 0x3a0c0a5406f94a6) (w 0x1bc2bf89d7121e 0x225c63e889e8113 0x15403680891136 0x19e40b7406d93de)) (q (w 0x22609c81170262 0x1e542c58a731d35 0x43458482bf04ae 0x544032834f0be6) (w 0x634044806d0c76 0x9401780270562 0x4606b801101be 0x9649d815d1269))))))))) (q (q (q (q (q (q (q (w 0x4740638bdb01b1 0x211c09989770c3a 0x15bc393871b116a 0x1dc403f80850116) (w 0xaa45298b030eda 0x58a013c18d0562 0x243c6d48b030e4e 0x215c4da88cb13b2)) (q (w 0x9c2bf89a512e2 0x143a013c18d0562 0x9741798b0f003e 0x29fc39681cd047a) (w 0x22c7be8ee30fbe 0x7e06f82a90ba6 0xbe423833511fd 0x9c017801f1475))) (q (q (w 0x81400880df004a 0x1e2c009818d0562 0x310402b401f9db2 0x16b406f86a3003e) (w 0x9200fc78b0026 0x9676c82b1004e 0x252400081d50e55 0x1e2c10288fb126a)) (q (w 0x3c30286968003 0x4542ea802307c6 0x534423400f8b5a 0x291438f8969116a) (w 0x1ea403f808b0eee 0x3c26885131852 0x28e402980250002 0x37c76c801f13de)))) (q (q (q (w 0x63415882050022 0x1e2c01f878b0026 0x22c2c790b48003 0x211c03388fe801f) (w 0x294c3b68727001e 0x400880551c7e 0x3e0158ed901be 0x4e06f858f1dc5)) (q (w 0x1cc1ed833504f9 0xac06f82a90026 0x3c7ae8e53005e 0x3e76c80010022) (w 0x1ed412d86ff0061 0x7f439390e51eca 0x29c419c833101fa 0x252c703894100aa))) (q (q (w 0x24ec47d89351086 0x3b6444388af127a 0x26b403189ca8027 0x9dc6f381fd10a6) (w 0x1ed43b6808b1606 0x245200fcf7d0e4e 0x241c482883f00c6 0x1db43da81b5003e)) (q (w 0x3df439687270e9e 0x1ca00fc08b1606 0x1b041ed402381fa 0x7c012c023122a) (w 0x2cc4794402781be 0xdec36c87c70fae 0x1f44401876d0776 0x48c01d8aab0546))))) (q (q (q (q (w 0x25b44bb80fd062e 0x259c42388ff1d72 0x1e2c0138969116a 0x9e32880df0c36) (w 0x2acc18b8aab02c5 0x9e0138e3e8063 0x9c1be833500e5 0x40098ed9001e)) (q (w 0x2f4a007c0df0022 0xec08987bf0db6 0x23fc75c896d12ee 0x1e2c00f8967108e) (w 0x7f4018401f81be 0x224444188971142 0x21f444988371116 0x214a00fc0df003e))) (q (q (w 0x2a4c06f833501d6 0x242a013cb891576 0x9c482883f0362 0x394c06f8f7d0e56) (w 0xac40c6801f005e 0x37c76c8013001e 0x342007c0010022 0xc643a381110006)) (q (w 0x3d9412d8a930e6a 0x9cc0fe90e50e56 0x15419c80db0662 0x24d44218e071282) (w 0x221c457893d11f6 0x218a001c0df0f16 0x4e48a801717f2 0x21ec07081c30039)))) (q (q (q (w 0x4c13b8e8303fa 0x2c0c393876d0776 0x22c7be806f1dca 0x5e06d837c8027) (w 0x440b080df0026 0x186c000800f0006 0x2122009c0111c7e 0xdf419a8027064a)) (q (w 0x5c06f8f7d0e56 0xc009802f0022 0x394c007861b0002 0x430d80030026) (w 0x1040104003801e 0x1452008c8431282 0xc5c3b287a70202 0x4477581fd07e2))) (q (q (w 0x63406589ef02ea 0x4e40d581170622 0xc0c9807b0162 0x35c06f8001001e) (w 0xe30e89388003 0xd32007c23716b1 0x17040be8f790256 0x22c11b80488023)) (q (w 0x5e00080f28027 0x98c06f801303f5 0x396c000801712de 0x607180d70002) (w 0x4ec3a080e700bd 0x27ec3af40138b82 0x24146f389a11352 0x126418a401781be)))))) (q (q (q (q (q (w 0x1704027803c803b 0x7ec16780be803f 0x20a010c0d31f9e 0x9e04385690e5e) (w 0x27bc4a4853f1695 0xec3df8803004e 0x23ec4a0893b01fa 0x2a4443884300b6)) (q (w 0x406f878b01ae 0x14646908260804f 0x64270801b03fe 0x21c06f80d70152) (w 0x3a40a285948037 0x6e06b801b0946 0xbe3548ea3008d 0x1b9c2fc83fb21ad))) (q (q (w 0x3b47838593006e 0x1a142cb8dcf0032 0x1d5c06b814f005e 0x1bb403b82028063) (w 0x8f4313862b0506 0x37c01880cf0192 0x216c53889128083 0x554262802f00ee)) (q (w 0x11c41fd86850032 0x37c05482f70aa2 0x60a017c75701ae 0x54c2778ef1154a) (w 0xc4020812f020a 0x2a40158757005e 0xbe00d80df01ae 0x38cc08c81ff0605)))) (q (q (q (w 0x16e42dd86eb0176 0x12018c0f101ae 0x18dc0a981ef09e6 0x17fc083862f016a) (w 0xbc07480e50062 0x283c3b68a1f0e4e 0x2c3c0548771002e 0x35c00d8db70ee6)) (q (w 0x9c06f802b0552 0x35c00d89ef0056 0x31c435540058002 0x17bc07780191006) (w 0x252407e80950076 0x221c02d88fb1282 0x1e2c06b80df0152 0x122c04d848c802f))) (q (q (w 0x2b40d48036804f 0x1dc141823d1e0e 0x9e06f80a7004e 0x136c3ab85410b29) (w 0x294c3b68a1f004e 0x1403e80170552 0x37c015801b13de 0x24ea002c00101ae)) (q (w 0xe44388430006 0x226a00bc0d70562 0x1dc1968c2914a6 0x10cc3bb848d0d7e) (w 0x153c3d483dd085e 0x24427d8513001a 0x63415880df09a2 0x23200dc52901ae))))) (q (q (q (q (w 0x128c074846d0516 0x1cf41fa803d0036 0x1400b800101ae 0x356404c80708037) (w 0x18b408782f707fa 0x35c06f85ad0d4a 0xc5c2ac8b22804f 0x2a14289810b0b46)) (q (w 0x1dd45558ac1141e 0xbe158876d0ee2 0x3a0c30e8059166d 0x243c42b89d7138a) (w 0x36dc529829d1136 0x6341588169005e 0x102c003402f9472 0x41c08780b50476))) (q (q (w 0x1e2d6802701f6 0x5c00d89ef005d 0x400380d701be 0x1c8c4a4401b800a) (w 0x210c47d89451282 0x31c05e8670804f 0x214c28984eb1606 0x7f482e8167112e)) (q (w 0x42c18a83171d92 0x2b04507871b011e 0x1dc43938a1f1556 0x6341548a530eda) (w 0xbe15889ef004e 0x20b41f7807714c9 0x3a0c772804b0296 0x226c487885713ae)))) (q (q (q (w 0x7c4f78027005e 0x14158818d0036 0x1b4c3c580d701be 0x3c22002c001000e) (w 0x18ec0b2846d01da 0x2c00c8dda8037 0x2e31d859d14ee 0x96415080e90ead)) (q (w 0x1c00d800b0962 0x244c76481228017 0x18ec79f8ccd053a 0x2244004889e8033) (w 0x208a004c63b1106 0x6425c88250c3a 0x203c25c8ccc8033 0x24772801910b6))) (q (q (w 0xac431d8a390006 0x722004c9ef031a 0x2dac2ce86330b16 0xd3c00484b50592) (w 0x1431d800b005a 0x406b80df000e 0x62a003c06b000b 0x267c0c8400981d2)) (q (w 0x8ac0a08dc11b1e 0x406b801106a2 0x24325400b8206 0x1a8c005813501ce) (w 0x1406b80070562 0x241409b89128013 0x37c483883f121e 0xc010800b8f16))))))) (q (q (q (q (q (q (w 0x1406f818d0562 0x6606b80070012 0x154c1f083fd1971 0x641c885790182) (w 0x1c00280010012 0x15c407880908013 0x2400285bd0d26 0xbe457f4019800e)) (q (w 0xa7c1518df709d6 0x44c29a811f006a 0x232c4eb8e830246 0x226c4878857136a) (w 0x644f78027005e 0xac436980df0012 0x263c580d7000e 0x13ec38180e90945))) (q (q (w 0x180458f854f06a6 0x11cc00381f10026 0x5a00cc0010012 0x3d8c411401b800e) (w 0x7ec094823b0c3a 0x3b9401980d3024a 0x1874482401f81be 0x7c010c83f1206)) (q (w 0x1400d8e5b01ae 0x27bc004818d0562 0x406b80070032 0x3741a280508037) (w 0x7e1f183fd161a 0x13ec37580e90b2d 0x51c00f85531a2e 0xe4416483970182)))) (q (q (q (w 0x1406f80190036 0x660048001000e 0x441a882590f95 0x7c400980f70cf6) (w 0x1c000847301ae 0x1400c85bd0012 0x17243df84588023 0x3fcc09482cf0076)) (q (w 0x1e2c0698ff5032e 0xc72d802101be 0x140c682b11472 0x35c00880070032) (w 0x7ec0258ff28007 0x425c1f782630f16 0x6400880030722 0x1400382b10012))) (q (q (w 0xe369800101ae 0xc76c80290111 0x3f405281868007 0x23ec49d89391296) (w 0x209a002c8871086 0x20e442580078292 0x114276884d109e 0x13403b805d01be)) (q (w 0x2452004c3ed0a52 0x241c4818905000e 0x35c06f8009114e 0x14a4026807700ba) (w 0x30fc448400787da 0x1c41b88830236 0x1dc29480050552 0x17402683ed0056))))) (q (q (q (q (w 0xc00080d701be 0x37c0078fcc800b 0x18b40214007870a 0x2d6427682cf00ee) (w 0x3b947e88fff0552 0x2603980df066a 0xfc59d80170042 0x63415882050b5a)) (q (w 0x406b8003000a 0x1600189d30f16 0x37c00280a313a5 0x3d72002c0030002) (w 0x163c091400f8006 0xdf406f80730552 0xac00180d70023 0xc71f8005001e))) (q (q (w 0x220c03488968027 0x3f441548011106e 0x4c00bc0df031a 0x1400180d7001e) (w 0x342c0ce83408027 0x12e4847829d016a 0x163c7ff8123013a 0xcd477280d701be)) (q (w 0x274c011807301be 0x4c00180d706fa 0x38fc0008005001e 0x189401c40198006) (w 0xd04333848b07c6 0x3dec25c829d00ee 0x163c7ff81230166 0x35c06f8ee500e6)))) (q (q (q (w 0x1cc19a89d306ae 0x63471f80d70562 0x3c00c837d01ae 0x406b80050026) (w 0x2a44e940058006 0x4fa009c0d701be 0xff47ff80710126 0x27bc772800b0012)) (q (w 0x16b406f800101ae 0x1e2004c78b007e 0x37c05a80710c5a 0x8bc11d400b81ae) (w 0x1cec30783c70156 0x1f74005800d0816 0x16b40838009022a 0x4c0c689d30002))) (q (q (w 0x406b80050006 0x8147fd4009801e 0x263c580030012 0x61c2db808102ad) (w 0x1d940f28ad3027a 0x423c04e87bf0fa2 0x163c7ff803b062e 0x1e2c06b80df0d8a)) (q (w 0xac1be80df1dca 0x3c4f780030022 0x406b80050012 0x274c06b8003004a) (w 0x14d4084400b8006 0x3b2414f8a0f1576 0x2cc581872b0442 0x1d2006cda91c02)))))) (q (q (q (w 0xfbc28b8b4101aa 0x1fc3d487d1091a 0x446425c8077010a 0x163c7ff800d0076) (w 0x1e2c06b80730d8a 0x5c1be80df1dca 0xac400480030c36 0x144f7800b031a)) (q (w 0x46007800101ae 0x1b1c54280150919 0x7404b876507de 0x14d416780771772) (w 0x1b441c280d3001a 0x1ad406b80df000e 0x2c158818d0022 0x2400789ef0006))) (q (w 0x38fc00080d7000a 0x67c03940018006 0x38fc00780010006 0x3080e30006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,Z938,Z1780,Z2678⟩,⟨⟨Z315,Z3963,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z1985,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3333⟩,⟨⟨(R Z746 u47 47),Z4119,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1516,Z2354,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R u34 Z1812 34),(R u61 Z2709 61)⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,Z1186,Z2021,Z3017⟩,⟨⟨Z569,Z4056,Z569,Z569⟩,(R u95 Z1372 95),(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨⟨Z784,Z4135,Z784,Z784⟩,(R u127 (R u95 Z1586 95) 127),(R (R Z2456 u47 47) u64 64),Z3716⟩⟩,⟨⟨⟨Z186,(R Z3924 u76 76),Z186,Z186⟩,Z1038,Z1867,Z2787⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,Z1226,Z2054,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z628,Z4073,Z628,Z628⟩,Z1411,Z2250,Z3506⟩,⟨⟨Z813,Z4152,Z813,Z813⟩,(R u95 Z1633 95),(R Z2539 u97 97),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3943,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),(R u98 Z1937 98),Z2901⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2106,Z3221⟩,⟨⟨Z693,Z4101,Z693,Z693⟩,(R u61 Z1465 61),(R u61 Z2293 61),Z3575⟩,⟨(R u82 Z901 82),(R u98 Z1735 98),Z2630,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3872,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,Z1790,Z2682⟩,⟨⟨Z319,Z3967,Z319,Z319⟩,Z1156,(R (R Z2005 u111 111) u119 119),Z2990⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,(R u82 Z1332 82),(R u98 Z2160 98),Z3351⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4123,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1533,Z2370,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3912,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),(R u98 Z1827 98),Z2736⟩,⟨⟨Z352,Z3984,Z352,Z352⟩,Z1191,Z2039,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z586,Z4060,Z586,Z586⟩,(R u95 Z1384 95),Z2223,Z3462⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,(R u127 (R u95 Z1594 95) 127),Z2474,Z3724⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3929 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1058,Z1888,Z2795⟩,⟨⟨(R u1 Z414 1),Z4008,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1230,Z2058,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z633,Z4077,Z633,Z633⟩,Z1427,Z2257,Z3524⟩,⟨⟨(R Z824 u76 76),Z4156,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u95 Z1640 95),(R u34 (R u18 Z2561 18) 34),Z3784⟩⟩,⟨⟨⟨Z262,Z3949,Z262,Z262⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,Z1288,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z711,Z4106,Z711,Z711⟩,(R u95 Z1475 95),Z2329,Z3602⟩,⟨(R u82 Z907 82),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R Z1795 u97 97),Z2692⟩,⟨⟨Z332,Z3972,Z332,Z332⟩,(R u95 Z1163 95),Z2011,Z2997⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,Z1349,(R (R Z2191 u47 47) u59 59),Z3397⟩,⟨⟨(R u95 Z767 95),(R Z4127 u109 109),(R u95 Z767 95),(R u95 Z767 95)⟩,Z1541,(R Z2376 u109 109),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z378,Z3988,Z378,Z378⟩,Z1200,Z2043,Z3112⟩,⟨⟨Z619,Z4064,Z619,Z619⟩,Z1397,Z2230,Z3467⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,(R u127 (R u95 Z1599 95) 127),(R (R Z2484 u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3933 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,Z1905,Z2859⟩,⟨⟨(R u1 Z421 1),Z4012,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,Z2064,(R u61 Z3149 61)⟩,⟨⟨Z650,(R Z4083 u109 109),Z650,Z650⟩,(R Z1441 u76 76),(R Z2272 u76 76),Z3542⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4160,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1649,(R u98 (R u82 Z2587 82) 98),Z3792⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3955,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1114 82),Z1955,(R u61 Z2919 61)⟩,⟨⟨(R Z484 u2 2),Z4030,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨⟨Z718,Z4110,Z718,Z718⟩,(R Z1498 u125 125),Z2333,Z3616⟩,⟨(R u82 Z914 82),Z1763,Z2653,Z3847⟩⟩⟩,⟨⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z969,(R u34 Z1801 34),Z2699⟩,⟨⟨Z341,Z3976,Z341,Z341⟩,(R u95 Z1172 95),Z2017,Z3004⟩,⟨⟨(R Z559 u76 76),Z4051,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1367 u31 31) u59 59),Z2198,Z3432⟩,⟨⟨Z780,(R Z4131 u109 109),Z780,Z780⟩,Z1547,(R Z2380 u109 109),Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3920 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),Z1850,Z2778⟩,⟨⟨Z400,Z3996,Z400,Z400⟩,Z1215,Z2047,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z624,(R Z4069 u109 109),Z624,Z624⟩,Z1402,Z2236,Z3493⟩,⟨⟨Z796,Z4147,Z796,Z796⟩,(R (R Z1628 u31 31) u64 64),Z2513,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3937 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,Z2089,(R u61 Z3184 61)⟩,⟨⟨(R Z668 u109 109),Z4093,(R Z668 u109 109),(R Z668 u109 109)⟩,Z1447,(R u61 Z2282 61),Z3559⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4164,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨Z308,Z3959,Z308,Z308⟩,Z1126,(R (R Z1979 u47 47) u55 55),Z2948⟩,⟨⟨Z513,Z4034,Z513,Z513⟩,(R u18 Z1306 18),(R u34 Z2137 34),Z3324⟩,⟨⟨Z724,(R Z4114 u109 109),Z724,Z724⟩,Z1512,Z2342,Z3620⟩,⟨Z926,Z1770,Z2665,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,Z940,Z1781,Z2679⟩,⟨⟨Z316,Z3964,Z316,Z316⟩,(R (R Z1153 u31 31) u55 55),Z1988,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z522,(R Z4040 u109 109),Z522,Z522⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3335⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4120,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1525,Z2367,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3908 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z982 18),(R u34 Z1813 34),(R u61 Z2720 61)⟩,⟨⟨Z347,Z3981,Z347,Z347⟩,Z1187,Z2025,Z3071⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,(R u95 Z1378 95),(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨⟨Z785,Z4136,Z785,Z785⟩,(R u127 (R u95 Z1588 95) 127),(R (R Z2458 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z3925 u76 76),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1048,Z1877,Z2788⟩,⟨⟨Z405,Z4004,Z405,Z405⟩,Z1227,Z2055,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z630,Z4074,Z630,Z630⟩,Z1412,Z2252,Z3517⟩,⟨⟨Z818,Z4153,Z818,Z818⟩,(R u95 Z1634 95),(R u34 (R u18 Z2551 18) 34),Z3769⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4023,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,(R (R Z2112 u97 97) u109 109),Z3222⟩,⟨⟨Z694,Z4103,Z694,Z694⟩,(R u61 Z1466 61),(R u61 Z2295 61),Z3577⟩,⟨(R u82 Z902 82),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,Z1791,Z2683⟩,⟨⟨Z320,Z3969,Z320,Z320⟩,(R u95 Z1157 95),(R (R Z2008 u111 111) u119 119),Z2992⟩,⟨⟨Z531,Z4044,Z531,Z531⟩,(R u82 Z1334 82),(R u98 Z2163 98),Z3352⟩,⟨⟨Z755,(R Z4124 u109 109),Z755,Z755⟩,Z1535,Z2371,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3913,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2745⟩,⟨⟨Z362,Z3985,Z362,Z362⟩,Z1192,Z2040,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z588,Z4061,Z588,Z588⟩,(R Z1391 u123 123),Z2224,Z3463⟩,⟨⟨Z789,Z4140,Z789,Z789⟩,(R u127 (R u95 Z1595 95) 127),Z2476,Z3733⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3930 u76 76) u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1059,Z1894,Z2802⟩,⟨⟨(R u1 Z415 1),Z4009,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1232,Z2059,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z634,Z4078,Z634,Z634⟩,Z1429,Z2261,Z3536⟩,⟨⟨(R Z826 u76 76),Z4157,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1643,(R u98 (R u82 Z2577 82) 98),Z3787⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3951 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R Z2911 u128 128)⟩,⟨⟨Z471,Z4027,Z471,Z471⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z712,Z4107,Z712,Z712⟩,Z1478,Z2330,Z3613⟩,⟨(R u82 Z909 82),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3897,(R u65 Z29 65),(R u65 Z29 65)⟩,Z965,(R Z1796 u97 97),Z2693⟩,⟨⟨Z333,Z3973,Z333,Z333⟩,(R u95 Z1166 95),Z2013,Z2998⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2193 u47 47) u59 59),Z3399⟩,⟨⟨Z777,(R Z4128 u109 109),Z777,Z777⟩,Z1542,(R Z2377 u109 109),Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R u98 Z1839 98),(R Z2751 u125 125)⟩,⟨⟨Z381,Z3989,Z381,Z381⟩,Z1202,Z2044,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z620,Z4065,Z620,Z620⟩,Z1399,Z2231,Z3488⟩,⟨⟨Z793,Z4144,Z793,Z793⟩,(R u95 Z1600 95),(R (R Z2485 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3934 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,(R u34 Z1911 34),Z2878⟩,⟨⟨(R u1 Z423 1),Z4013,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2065,Z3177⟩,⟨⟨Z652,Z4085,Z652,Z652⟩,(R Z1443 u76 76),(R Z2273 u76 76),Z3543⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4161,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R u1 Z1663 1) 34),Z2594,Z3794⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3956,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),Z1958,(R u61 Z2931 61)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4031,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1299 18),(R u34 Z2132 34),Z3317⟩,⟨⟨Z719,Z4111,Z719,Z719⟩,Z1500,Z2338,Z3617⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2654,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3903,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u34 Z1802 34),Z2700⟩,⟨⟨Z342,Z3977,Z342,Z342⟩,(R Z1178 u119 119),Z2018,Z3010⟩,⟨⟨(R Z561 u76 76),Z4053,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u95 Z1368 95),Z2200,Z3434⟩,⟨⟨Z781,(R Z4132 u109 109),Z781,Z781⟩,Z1548,Z2435,Z3686⟩⟩,⟨⟨⟨Z139,(R Z3921 u76 76),Z139,Z139⟩,Z1021,Z1852,Z2781⟩,⟨⟨Z401,(R Z3997 u109 109),Z401,Z401⟩,Z1218,Z2051,(R Z3123 u128 128)⟩,⟨⟨Z625,Z4070,Z625,Z625⟩,Z1404,Z2240,Z3495⟩,⟨⟨Z797,Z4148,Z797,Z797⟩,(R (R Z1629 u31 31) u64 64),Z2525,Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3938 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z1929,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,Z2093,(R u61 Z3187 61)⟩,⟨⟨(R Z670 u109 109),Z4095,(R Z670 u109 109),(R Z670 u109 109)⟩,(R u61 Z1454 61),(R u61 Z2284 61),Z3560⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4165,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨Z309,Z3960,Z309,Z309⟩,Z1129,(R (R Z1982 u47 47) u55 55),Z2958⟩,⟨⟨Z517,Z4035,Z517,Z517⟩,(R u18 Z1308 18),(R u98 Z2145 98),Z3325⟩,⟨⟨Z726,Z4115,Z726,Z726⟩,Z1513,Z2343,Z3632⟩,⟨Z934,Z1777,Z2670,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,Z950,Z1782,Z2680⟩,⟨⟨Z317,Z3965,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),Z1991,Z2965⟩,⟨⟨Z524,Z4041,Z524,Z524⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3337⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4121,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1529,Z2368,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u34 Z1815 34),Z2732⟩,⟨⟨Z350,Z3982,Z350,Z350⟩,Z1189,Z2028,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z572,Z4058,Z572,Z572⟩,(R u95 Z1379 95),(R (R Z2221 u111 111) u123 123),Z3458⟩,⟨⟨Z786,Z4137,Z786,Z786⟩,(R u127 (R u95 Z1589 95) 127),(R (R Z2459 u47 47) u64 64),Z3721⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3926 u76 76),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1053,Z1881,Z2793⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1228,Z2056,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z631,Z4075,Z631,Z631⟩,Z1413,Z2254,Z3519⟩,⟨⟨Z819,Z4154,Z819,Z819⟩,(R u95 Z1635 95),(R u34 (R u18 Z2557 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,(R Z4024 u109 109),Z455,Z455⟩,Z1282,(R (R Z2115 u97 97) u109 109),Z3223⟩,⟨⟨Z701,(R Z4104 u109 109),Z701,Z701⟩,(R u61 Z1467 61),(R u61 Z2296 61),Z3578⟩,⟨(R u82 Z903 82),(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,Z1792,Z2690⟩,⟨⟨Z328,Z3970,Z328,Z328⟩,Z1158,(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨⟨Z532,Z4045,Z532,Z532⟩,Z1337,Z2170,Z3378⟩,⟨⟨(R u95 Z756 95),(R Z4125 u109 109),(R u95 Z756 95),(R u95 Z756 95)⟩,Z1536,Z2374,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z372,Z3986,Z372,Z372⟩,Z1197,Z2041,(R Z3097 u64 64)⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,Z1394,Z2226,Z3464⟩,⟨⟨Z790,Z4141,Z790,Z790⟩,(R u127 (R u95 Z1597 95) 127),Z2479,Z3735⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3931 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R (R Z1900 u97 97) u109 109),Z2804⟩,⟨⟨(R u1 Z417 1),Z4010,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1233,Z2060,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z643,Z4079,Z643,Z643⟩,Z1433,Z2266,Z3539⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4158,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1644,(R u98 (R u82 Z2583 82) 98),Z3789⟩⟩,⟨⟨⟨Z275,Z3952,Z275,Z275⟩,(R u82 Z1109 82),(R u98 Z1949 98),Z2912⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,(R u18 Z1293 18),(R u34 Z2126 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z713,Z4108,Z713,Z713⟩,Z1479,Z2331,Z3614⟩,⟨(R u82 Z910 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1799,Z2696⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,Z1167,Z2014,Z3001⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2195 u47 47) u59 59),Z3417⟩,⟨⟨Z778,(R Z4129 u109 109),Z778,Z778⟩,Z1545,(R Z2378 u109 109),Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3918 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,Z1205,Z2045,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z621,Z4067,Z621,Z621⟩,Z1400,Z2233,Z3489⟩,⟨⟨Z794,Z4145,Z794,Z794⟩,Z1606,(R (R Z2486 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3935 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1072,(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4014,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,Z2068,(R u61 Z3182 61)⟩,⟨⟨(R Z666 u109 109),Z4087,(R Z666 u109 109),(R Z666 u109 109)⟩,(R Z1445 u76 76),(R Z2274 u76 76),Z3547⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4162,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 (R u1 Z1666 1) 34),Z2604,Z3795⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3957,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z1959,Z2946⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4032,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R u18 Z1303 18),(R u34 Z2134 34),Z3318⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,Z1503,Z2339,Z3618⟩,⟨Z917,Z1768,Z2655,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3904,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),(R u34 Z1810 34),(R u61 Z2705 61)⟩,⟨⟨Z344,Z3978,Z344,Z344⟩,Z1182,Z2019,Z3013⟩,⟨⟨(R Z562 u76 76),Z4054,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1369,Z2205,Z3437⟩,⟨⟨Z782,Z4133,Z782,Z782⟩,Z1552,Z2446,Z3688⟩⟩,⟨⟨⟨Z141,(R Z3922 u76 76),Z141,Z141⟩,Z1023,Z1854,Z2782⟩,⟨⟨Z402,(R Z3998 u109 109),Z402,Z402⟩,Z1223,Z2052,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z626,Z4071,Z626,Z626⟩,Z1406,Z2241,Z3496⟩,⟨⟨Z807,Z4149,Z807,Z807⟩,(R (R Z1630 u31 31) u64 64),(R Z2537 u97 97),Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3939 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R u98 Z1932 98),Z2897⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1271,Z2094,Z3195⟩,⟨⟨Z671,Z4097,Z671,Z671⟩,(R u61 Z1456 61),Z2285,Z3561⟩,⟨⟨(R u18 Z894 18),Z4166,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨Z310,Z3961,Z310,Z310⟩,Z1135,(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,Z4036,Z518,Z518⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3327⟩,⟨⟨Z729,Z4117,Z729,Z729⟩,Z1514,Z2344,Z3635⟩,⟨Z935,Z1778,Z2671,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1789,Z2681⟩,⟨⟨Z318,Z3966,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),Z1997,Z2968⟩,⟨⟨Z528,Z4042,Z528,Z528⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3339⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4122,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1530,Z2369,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),(R u98 Z1826 98),Z2733⟩,⟨⟨Z351,Z3983,Z351,Z351⟩,Z1190,Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z575,Z4059,Z575,Z575⟩,Z1381,(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨⟨Z787,Z4138,Z787,Z787⟩,(R u127 (R u95 Z1592 95) 127),(R (R Z2460 u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨Z194,(R Z3928 u76 76),Z194,Z194⟩,Z1057,Z1882,Z2794⟩,⟨⟨(R u1 Z411 1),Z4007,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1229,Z2057,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z632,Z4076,Z632,Z632⟩,Z1424,Z2255,Z3521⟩,⟨⟨Z823,Z4155,Z823,Z823⟩,(R u95 Z1637 95),(R u34 (R u18 Z2560 18) 34),Z3774⟩⟩,⟨⟨⟨Z244,Z3946,Z244,Z244⟩,(R u18 Z1095 18),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,Z1285,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z706,Z4105,Z706,Z706⟩,(R u95 Z1474 95),(R Z2298 u47 47),Z3579⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R Z2644 u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R Z1794 u97 97),Z2691⟩,⟨⟨Z330,(R Z3971 u109 109),Z330,Z330⟩,(R u95 Z1160 95),(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1341,Z2174,Z3395⟩,⟨⟨(R u95 Z758 95),(R Z4126 u109 109),(R u95 Z758 95),(R u95 Z758 95)⟩,Z1539,Z2375,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z377,Z3987,Z377,Z377⟩,Z1199,Z2042,Z3111⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1395,Z2229,Z3465⟩,⟨⟨Z791,Z4142,Z791,Z791⟩,(R u127 (R u95 Z1598 95) 127),(R (R Z2482 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3932 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R (R Z1903 u97 97) u109 109),Z2805⟩,⟨⟨(R u1 Z420 1),Z4011,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2063,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z646,Z4081,Z646,Z646⟩,Z1438,(R Z2271 u76 76),Z3540⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4159,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1646,(R u98 (R u82 Z2586 82) 98),Z3791⟩⟩,⟨⟨⟨Z287,Z3954,Z287,Z287⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R u61 Z2917 61)⟩,⟨⟨(R Z483 u2 2),Z4029,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1296 18),(R u34 Z2128 34),(R Z3228 u125 125)⟩,⟨⟨Z717,Z4109,Z717,Z717⟩,(R u95 Z1484 95),Z2332,Z3615⟩,⟨(R u82 Z912 82),Z1746,Z2652,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3901,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,(R u34 Z1800 34),Z2697⟩,⟨⟨Z336,Z3975,Z336,Z336⟩,(R u95 Z1169 95),Z2016,Z3003⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2196 u47 47) u59 59),Z3418⟩,⟨⟨Z779,(R Z4130 u109 109),Z779,Z779⟩,Z1546,(R Z2379 u109 109),Z3683⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3919 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u98 Z1841 98),Z2753⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,Z1212,Z2046,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,Z1401,Z2235,Z3491⟩,⟨⟨Z795,Z4146,Z795,Z795⟩,Z1617,Z2488,Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3936 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1074,(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4016,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2077,(R u61 Z3183 61)⟩,⟨⟨(R Z667 u109 109),Z4091,(R Z667 u109 109),(R Z667 u109 109)⟩,(R Z1446 u76 76),(R Z2275 u76 76),Z3553⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4163,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨Z300,Z3958,Z300,Z300⟩,(R u82 Z1121 82),Z1965,Z2947⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R u18 Z1305 18),(R u34 Z2135 34),Z3321⟩,⟨⟨Z722,Z4113,Z722,Z722⟩,Z1510,Z2341,Z3619⟩,⟨Z922,Z1769,Z2664,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3906,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u34 Z1811 34),(R u61 Z2708 61)⟩,⟨⟨Z345,Z3979,Z345,Z345⟩,Z1184,Z2020,Z3015⟩,⟨⟨(R Z563 u76 76),(R Z4055 u109 109),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1370,Z2211,Z3439⟩,⟨⟨Z783,Z4134,Z783,Z783⟩,(R u127 (R u95 Z1583 95) 127),Z2453,Z3706⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3923 u76 76),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1037,Z1866,Z2783⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,Z1224,Z2053,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z627,Z4072,Z627,Z627⟩,Z1407,Z2242,Z3500⟩,⟨⟨Z812,Z4150,Z812,Z812⟩,(R (R Z1631 u31 31) u64 64),(R Z2538 u97 97),Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3940,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),(R u98 Z1936 98),Z2898⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,Z2100,Z3220⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,(R u61 Z1457 61),(R u61 Z2286 61),Z3572⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4167,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2623,Z3817⟩⟩,⟨⟨⟨Z314,Z3962,Z314,Z314⟩,Z1141,(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3328⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,Z1515,Z2345,Z3637⟩,⟨Z937,Z1779,Z2673,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
