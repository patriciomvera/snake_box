import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737953443865) (lf 3350935) (lf 16241279082)) (node (lf 12080816274) (lf 869298094524989600) (lf 3490127) (lf 12080816274)) (node (lf 1368227) (lf 104576584825607806998102042) (lf 9664315408) (lf 1368227)) (node (lf 35737416622097) (lf 13577380161131920359472) (lf 12214452278) (lf 35737416622097))) (node (node (lf 13355835527) (lf 103916399648939) (lf 3408159) (lf 13355835527)) (node (lf 3959660571) (lf 4899528713) (lf 3195235) (lf 3959660571)) (node (lf 30239724199943) (lf 6510338127) (lf 917528) (lf 30239724199943)) (node (lf 92487031301390908245950482) (lf 68727329415221) (lf 12483117114) (lf 92487031301390908245950482))) (node (node (lf 9887797121270329483274) (lf 68723839311901) (lf 3408175) (lf 9887797121270329483274)) (node (lf 121508719763613) (lf 15906480269) (lf 3457393) (lf 121508719763613)) (node (lf 1400875) (lf 958565) (lf 12215148598) (lf 1400875)) (node (lf 7852204085) (lf 8255332459) (lf 917571) (lf 7852204085))) (node (node (lf 7674638247921714299016) (lf 139101174472877) (lf 3375425) (lf 7674638247921714299016)) (node (lf 4362346521) (lf 62128917192721) (lf 3416479) (lf 4362346521)) (node (lf 12684992683) (lf 13355992207901063725098) (lf 16912769148) (lf 12684992683)) (node (lf 65424633258023) (lf 1007735) (lf 16241279066) (lf 65424633258023)))) (node (node (node (lf 1204359) (lf 106115288719529) (lf 3547567) (lf 1204359)) (node (lf 3691192343) (lf 811075) (lf 3391835) (lf 3691192343)) (node (lf 368681) (lf 68725987057755) (lf 10469212184) (lf 368681)) (node (lf 62126769446953) (lf 65428660183123) (lf 15369420854) (lf 62126769446953))) (node (node (lf 1138699) (lf 103366643826842) (lf 3522847) (lf 1138699)) (node (lf 3959644179) (lf 58829174300683) (lf 3309929) (lf 3959644179)) (node (lf 1384489) (lf 778319) (lf 100066027552796) (lf 1384489)) (node (lf 102816619585683) (lf 16980549813) (lf 12885540928) (lf 102816619585683))) (node (node (lf 1171471) (lf 106115557187765) (lf 3244337) (lf 1171471)) (node (lf 2214813711) (lf 12322848423588720590862) (lf 3424627) (lf 2214813711)) (node (lf 90067113590792198824411146) (lf 2007269) (lf 639011) (lf 90067113590792198824411146)) (node (lf 12148170901) (lf 8255266875) (lf 786510) (lf 12148170901))) (node (node (lf 1812111379) (lf 9298010295745849426076) (lf 3522881) (lf 1812111379)) (node (lf 6510092321) (lf 12470512450370236071954) (lf 3383707) (lf 6510092321)) (node (lf 15906349229) (lf 62129722712109) (lf 639022) (lf 15906349229)) (node (lf 11437512781245968695318) (lf 8658067553) (lf 868448) (lf 11437512781245968695318)))) (node (node (node (lf 1335443) (lf 12953526441) (lf 3490065) (lf 1335443)) (node (lf 12282159251) (lf 696393) (lf 3318163) (lf 12282159251)) (node (lf 1482921) (lf 68725987057741) (lf 12214255640) (lf 1482921)) (node (lf 106114751733905) (lf 134706483585203) (lf 138550679928886) (lf 106114751733905))) (node (node (lf 2885804043) (lf 35738222026805) (lf 3260709) (lf 2885804043)) (node (lf 6107389979) (lf 5167996941) (lf 3457387) (lf 6107389979)) (node (lf 3825606697) (lf 12987084341976450596896) (lf 10469720092) (lf 3825606697)) (node (lf 6863008549520194945170) (lf 2007273) (lf 12885770304) (lf 6863008549520194945170))) (node (node (lf 3154239499) (lf 103916399665309) (lf 3522871) (lf 3154239499)) (node (lf 1288081172622131214) (lf 62127843434573) (lf 3252619) (lf 1288081172622131214)) (node (lf 3288703019) (lf 1859751) (lf 786467) (lf 3288703019)) (node (lf 16443220149) (lf 114852675792889672658288700) (lf 917582) (lf 16443220149))) (node (node (lf 10403111059) (lf 11806492703664571351088) (lf 3293509) (lf 10403111059)) (node (lf 53330676293657) (lf 7852499029) (lf 3506559) (lf 53330676293657)) (node (lf 1360113478899417102) (lf 138554371768524) (lf 1876014) (lf 1360113478899417102)) (node (lf 101167352135830) (lf 8657838145) (lf 868453) (lf 101167352135830)))) (node (node (node (lf 4764852231) (lf 11585104750433446281258) (lf 3522841) (lf 4764852231)) (node (lf 10330428900450345598996) (lf 1630279) (lf 3490145) (lf 10330428900450345598996)) (node (lf 1876149) (lf 16913244364) (lf 737304) (lf 1876149)) (node (lf 32439284441139) (lf 134156727763122) (lf 12482986042) (lf 32439284441139))) (node (node (lf 11476770955) (lf 68723570860077) (lf 3211559) (lf 11476770955)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 3342701) (lf 85837127663781805736280084)) (node (lf 12416589993) (lf 133056209641634) (lf 138548935098396) (lf 12416589993)) (node (lf 3825639475) (lf 8389615731) (lf 639043) (lf 3825639475))) (node (node (lf 5301985295) (lf 139100906021021) (lf 3506491) (lf 5301985295)) (node (lf 2214830097) (lf 53331750412305) (lf 3187075) (lf 2214830097)) (node (lf 7315267629) (lf 1621353596925313064) (lf 917539) (lf 7315267629)) (node (lf 65424767508531) (lf 139104597278908) (lf 827482) (lf 65424767508531))) (node (node (lf 14161240211) (lf 106115490054320) (lf 3162443) (lf 14161240211)) (node (lf 319523) (lf 14094483606) (lf 9664053264) (lf 319523)) (node (lf 35737416622125) (lf 62129722499121) (lf 16912449582) (lf 35737416622125)) (node (lf 35737953558581) (lf 3227907) (lf 16241279077) (lf 35737953558581))))) (node (node (node (node (lf 548871) (lf 11511025036863824265240) (lf 3449251) (lf 16912449642)) (node (lf 1237015) (lf 581699) (lf 3539279) (lf 1237015)) (node (lf 1400995) (lf 1810525) (lf 9664413712) (lf 1400995)) (node (lf 62126769446959) (lf 1990771) (lf 12214550582) (lf 62126769446959))) (node (node (lf 11208417415) (lf 103916399648923) (lf 3440927) (lf 11208417415)) (node (lf 6107144219) (lf 7047094345) (lf 3342691) (lf 6107144219)) (node (lf 10846928731713944436742) (lf 794719) (lf 16241279000) (lf 10846928731713944436742)) (node (lf 102816619602099) (lf 13724904574675183108148) (lf 12483166266) (lf 102816619602099))) (node (node (lf 9887797121271134789642) (lf 68723570810909) (lf 3457327) (lf 9887797121271134789642)) (node (lf 121508719730829) (lf 44535523139599) (lf 3482023) (lf 121508719730829)) (node (lf 32438747504683) (lf 1876195) (lf 12482723875) (lf 32438747504683)) (node (lf 4094074901) (lf 8255332443) (lf 16241279043) (lf 4094074901))) (node (node (lf 7674638256168252850316) (lf 139101174472861) (lf 3408193) (lf 7674638256168252850316)) (node (lf 6509830169) (lf 1728595) (lf 3506557) (lf 6509830169)) (node (lf 15906218155) (lf 13355992207350703931434) (lf 12214255662) (lf 15906218155)) (node (lf 65424633258007) (lf 974943) (lf 16912449626) (lf 65424633258007)))) (node (node (node (lf 1335431) (lf 12953526455) (lf 3383707) (lf 1335431)) (node (lf 3691175955) (lf 598083) (lf 3473755) (lf 3691175955)) (node (lf 10773348927599370633250) (lf 53332555816989) (lf 286744) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 65428660052019) (lf 12214681654) (lf 62126769446929))) (node (node (lf 2885787659) (lf 103366643761306) (lf 3178789) (lf 2885787659)) (node (lf 6107127827) (lf 99739700883462732043010058) (lf 3342697) (lf 6107127827)) (node (lf 3288670247) (lf 12987084341976450695248) (lf 102265050841116) (lf 3288670247)) (node (lf 133603213631667) (lf 1135041812513980596) (lf 12885639232) (lf 133603213631667))) (node (node (lf 3154255887) (lf 106115557187757) (lf 3162419) (lf 3154255887)) (node (lf 1812127759) (lf 12322848423038629232654) (lf 3342709) (lf 1812127759)) (node (lf 102815948431499) (lf 1908963) (lf 1335374) (lf 102815948431499)) (node (lf 16443154611) (lf 8255135803) (lf 827470) (lf 16443154611))) (node (node (lf 1812127763) (lf 9298023808193998979228) (lf 3547567) (lf 1812127763)) (node (lf 35736342732825) (lf 16309182611) (lf 3408255) (lf 35736342732825)) (node (lf 15906218125) (lf 68726792478765) (lf 737326) (lf 15906218125)) (node (lf 101717107957911) (lf 8658067521) (lf 917600) (lf 101717107957911)))) (node (node (node (lf 89070240874630) (lf 1531963) (lf 3277077) (lf 89070240874630)) (node (lf 12282159239) (lf 11953940565911115726914) (lf 3375457) (lf 12282159239)) (node (lf 1876137) (lf 68725987057693) (lf 12482723864) (lf 1876137)) (node (lf 105564995944616) (lf 133605898215603) (lf 105565599039546) (lf 105564995944616))) (node (node (lf 2885902347) (lf 35738222026797) (lf 3309861) (lf 2885902347)) (node (lf 102814874558611) (lf 6241787981) (lf 3506539) (lf 102814874558611)) (node (lf 7046897705) (lf 12987084341976316379168) (lf 10469769244) (lf 7046897705)) (node (lf 8929061901273753084066) (lf 2007225) (lf 12885819456) (lf 8929061901273753084066))) (node (node (lf 5301723147) (lf 139100906021045) (lf 3211577) (lf 5301723147)) (node (lf 1288081172219478030) (lf 53331750412361) (lf 3309943) (lf 1288081172219478030)) (node (lf 4094009387) (lf 1630375) (lf 1335392) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 114852675792889672121417788) (lf 16241279054) (lf 9002857885867424759956))) (node (node (lf 12013723795) (lf 11806492703664571351072) (lf 3342661) (lf 12013723795)) (node (lf 106113677893777) (lf 6241820693) (lf 3539327) (lf 106113677893777)) (node (lf 1360113478899384334) (lf 138554371768492) (lf 868398) (lf 1360113478899384334)) (node (lf 101167352037526) (lf 3162371) (lf 1876074) (lf 101167352037526)))) (node (node (node (lf 2617434119) (lf 11585104750433446281242) (lf 3391773) (lf 2617434119)) (node (lf 10330428900450345598984) (lf 1468213065706651654) (lf 3514795) (lf 10330428900450345598984)) (node (lf 1026919682631073954) (lf 14832730268) (lf 786456) (lf 1026919682631073954)) (node (lf 63225610018867) (lf 133605831098546) (lf 12483035194) (lf 63225610018867))) (node (node (lf 10403045515) (lf 68723570860061) (lf 3309863) (lf 10403045515)) (node (lf 85837127663781805736280076) (lf 15906513101) (lf 3285391) (lf 85837127663781805736280076)) (node (lf 11879653513) (lf 827491) (lf 376867) (lf 11879653513)) (node (lf 4094074931) (lf 8389615723) (lf 737347) (lf 4094074931))) (node (node (lf 1187857) (lf 106115557138589) (lf 3522875) (lf 1187857)) (node (lf 4362346525) (lf 62127843434513) (lf 3219847) (lf 4362346525)) (node (lf 7315365933) (lf 1908905) (lf 1335408) (lf 7315365933)) (node (lf 31339772698647) (lf 139104060407996) (lf 1876058) (lf 31339772698647))) (node (node (lf 14161436819) (lf 106115490054304) (lf 3359055) (lf 14161436819)) (node (lf 352291) (lf 104576584825608357357961290) (lf 100065222246416) (lf 352291)) (node (lf 62125695688749) (lf 13577380161132188991568) (lf 102266795671606) (lf 62125695688749)) (node (lf 35737953558569) (lf 3260675) (lf 16242221170) (lf 35737953558569))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115288719541) (lf 3482023) (lf 16241279088)) (node (lf 1677910035) (lf 614467) (lf 3277139) (lf 1677910035)) (node (lf 1466531) (lf 53332555817045) (lf 9664462864) (lf 1466531)) (node (lf 62125695688721) (lf 65428794531923) (lf 12214599734) (lf 62125695688721))) (node (node (lf 9740205152083120300038) (lf 103916399583387) (lf 3473695) (lf 9740205152083120300038)) (node (lf 32437539397651) (lf 5436416009) (lf 3178857) (lf 32437539397651)) (node (lf 12282306727) (lf 6376087631) (lf 16912449560) (lf 12282306727)) (node (lf 133602945179827) (lf 16980549875) (lf 138550948364346) (lf 133602945179827))) (node (node (lf 86321394720907) (lf 68723570745373) (lf 3506479) (lf 86321394720907)) (node (lf 6936696433977169445004) (lf 12322848423588720623686) (lf 3506545) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 1908965) (lf 12885426211) (lf 58827831894059)) (node (lf 12416622771) (lf 8255332411) (lf 16912449603) (lf 12416622771))) (node (node (lf 7674638256168252850312) (lf 139100905971869) (lf 3473729) (lf 7674638256168252850312)) (node (lf 4362346513) (lf 63228026200147) (lf 3539325) (lf 4362346513)) (node (lf 12685025453) (lf 1941613) (lf 12885426222) (lf 12685025453)) (node (lf 65424633159703) (lf 1720445434587955294) (lf 827488) (lf 65424633159703)))) (node (node (node (lf 1204363) (lf 12416639145) (lf 3178761) (lf 1204363)) (node (lf 3691175943) (lf 630851) (lf 3490139) (lf 3691175943)) (node (lf 1417379) (lf 68725718605853) (lf 1335320) (lf 1417379)) (node (lf 91882494649641645356941328) (lf 111830139851395719213367346) (lf 12214730806) (lf 91882494649641645356941328))) (node (node (lf 5033271307) (lf 102816283967642) (lf 3195173) (lf 5033271307)) (node (lf 3959644171) (lf 1671371) (lf 3359083) (lf 3959644171)) (node (lf 3825541159) (lf 12987084341976450695200) (lf 105563585773596) (lf 3825541159)) (node (lf 133602945163411) (lf 7986896951) (lf 12885688384) (lf 133602945163411))) (node (node (lf 5301739535) (lf 106115557187741) (lf 3326259) (lf 5301739535)) (node (lf 1288081172622163990) (lf 1712209) (lf 3162487) (lf 1288081172622163990)) (node (lf 94569476931722) (lf 1908903) (lf 737315) (lf 94569476931722)) (node (lf 12685090997) (lf 2072701) (lf 1876046) (lf 12685090997))) (node (node (lf 5570224147) (lf 1581121) (lf 3178821) (lf 5570224147)) (node (lf 53328528777241) (lf 16242073746) (lf 3441023) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 110016824868412175078228012) (lf 786478) (lf 8707709976289488486540)) (node (lf 100617327796375) (lf 8657969249) (lf 16241279072) (lf 100617327796375)))) (node (node (node (lf 1006706695) (lf 33539064487963) (lf 3277079) (lf 1006706695)) (node (lf 100065692762246) (lf 1876173) (lf 3408225) (lf 100065692762246)) (node (lf 1482925) (lf 68725718556701) (lf 12885426200) (lf 1482925)) (node (lf 97318323159184) (lf 134156727894226) (lf 12482797626) (lf 97318323159184))) (node (node (lf 5033385995) (lf 68723839311931) (lf 3326245) (lf 5033385995)) (node (lf 102814874558603) (lf 7315496973) (lf 3539307) (lf 102814874558603)) (node (lf 11879653543) (lf 1859683) (lf 10469851164) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 1908921) (lf 133053792796736) (lf 8929043885775664726162))) (node (node (lf 3154239495) (lf 103916399599773) (lf 3359035) (lf 3154239495)) (node (lf 1318945) (lf 62127843434569) (lf 3342711) (lf 1318945)) (node (lf 7315234859) (lf 127558517047462) (lf 868387) (lf 7315234859)) (node (lf 1499191) (lf 139104597410012) (lf 16912449614) (lf 1499191))) (node (node (lf 14161207443) (lf 11806492703664571285536) (lf 3211591) (lf 14161207443)) (node (lf 10805805200) (lf 1728663) (lf 9663873040) (lf 10805805200)) (node (lf 1360112928808026126) (lf 130307430383788) (lf 917550) (lf 1360112928808026126)) (node (lf 100617260679318) (lf 3187075) (lf 917605) (lf 100617260679318)))) (node (node (node (lf 4764917767) (lf 11585104750433446215706) (lf 3522845) (lf 4764917767)) (node (lf 10330428900450345582600) (lf 1630343) (lf 3539297) (lf 10330428900450345582600)) (node (lf 1368103) (lf 16913244316) (lf 1875992) (lf 1368103)) (node (lf 32439284424723) (lf 2007157) (lf 12483076154) (lf 32439284424723))) (node (node (lf 11476885643) (lf 68723839311925) (lf 3309867) (lf 11476885643)) (node (lf 121506840682651) (lf 15906611405) (lf 3375473) (lf 121506840682651)) (node (lf 15637815465) (lf 860261) (lf 1335342) (lf 15637815465)) (node (lf 7852171315) (lf 8389615707) (lf 786499) (lf 7852171315))) (node (node (lf 82209907429036952849072140) (lf 139101174472885) (lf 3277117) (lf 82209907429036952849072140)) (node (lf 6509830173) (lf 62128917192781) (lf 3375485) (lf 6509830173)) (node (lf 7315234829) (lf 13355992207901063921738) (lf 16241279011) (lf 7315234829)) (node (lf 65424767508519) (lf 1056891) (lf 868442) (lf 65424767508519))) (node (node (lf 1220629) (lf 106115489988768) (lf 3408207) (lf 1220629)) (node (lf 417827) (lf 104576584825608357357961242) (lf 102264245534736) (lf 417827)) (node (lf 35737416622121) (lf 13577380161132188991536) (lf 105565330604086) (lf 35737416622121)) (node (lf 35737953558553) (lf 3293443) (lf 16913309820) (lf 35737953558553))))) (node (node (node (node (lf 1138823) (lf 12416639157) (lf 3514795) (lf 16912449648)) (node (lf 1677910023) (lf 680003) (lf 3359067) (lf 1677910023)) (node (lf 1859747) (lf 53332555817037) (lf 9664593936) (lf 1859747)) (node (lf 62126769446957) (lf 64329148555315) (lf 12214640694) (lf 62126769446957))) (node (node (lf 11275411590) (lf 103366643826858) (lf 3490079) (lf 11275411590)) (node (lf 50031738724379) (lf 58829979639883) (lf 3211625) (lf 50031738724379)) (node (lf 12282290311) (lf 778331) (lf 10469359644) (lf 12282290311)) (node (lf 133603213615283) (lf 16443662517) (lf 12885450816) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 95509714816837451367415836) (lf 3522863) (lf 95118293049483)) (node (lf 8117414155484147122316) (lf 12322848423588720623630) (lf 3539313) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 1941733) (lf 12886237248) (lf 58827026554891)) (node (lf 12685058227) (lf 8255266907) (lf 737358) (lf 12685058227))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 3506497) (lf 7674638256168252833928)) (node (lf 6509830161) (lf 63228026183699) (lf 3359103) (lf 6509830161)) (node (lf 15906250925) (lf 68727060930667) (lf 548910) (lf 15906250925)) (node (lf 11437512781245968695334) (lf 8658067569) (lf 1876064) (lf 11437512781245968695334)))) (node (node (node (lf 1335435) (lf 12953526453) (lf 3244301) (lf 1335435)) (node (lf 10256632912558071889926) (lf 696387) (lf 3539291) (lf 10256632912558071889926)) (node (lf 1417385) (lf 68725987057749) (lf 376856) (lf 1417385)) (node (lf 106114751766673) (lf 134706483716275) (lf 133053121708086) (lf 106114751766673))) (node (node (lf 1812062219) (lf 1548349) (lf 3227941) (lf 1812062219)) (node (lf 6107127819) (lf 1679437) (lf 3391851) (lf 6107127819)) (node (lf 7046766631) (lf 106390194929471084095471648) (lf 10469621788) (lf 7046766631)) (node (lf 133603213598867) (lf 205616661282870) (lf 15369502784) (lf 133603213598867))) (node (node (lf 43433863553039) (lf 139101174472891) (lf 3424567) (lf 43433863553039)) (node (lf 1288081172622163982) (lf 53331750412365) (lf 3211639) (lf 1288081172622163982)) (node (lf 1417261) (lf 15637995687) (lf 1335386) (lf 1417261)) (node (lf 16443187381) (lf 114852675792889672658419772) (lf 868430) (lf 16443187381))) (node (node (lf 5570256915) (lf 35738221944865) (lf 3195205) (lf 5570256915)) (node (lf 53330676293661) (lf 7852433491) (lf 3473791) (lf 53330676293661)) (node (lf 1360113478899417126) (lf 139104127393965) (lf 827438) (lf 1360113478899417126)) (node (lf 101167352135846) (lf 8657969217) (lf 16912449632) (lf 101167352135846)))) (node (node (node (lf 2617368583) (lf 33539064422427) (lf 3490073) (lf 2617368583)) (node (lf 10330320810210796666888) (lf 1867980) (lf 3473761) (lf 10330320810210796666888)) (node (lf 1876141) (lf 139103053652125) (lf 639000) (lf 1876141)) (node (lf 1466419) (lf 134156727894194) (lf 12482887738) (lf 1466419))) (node (node (lf 10403029131) (lf 68723570860085) (lf 3162407) (lf 10403029131)) (node (lf 1286173) (lf 14832738507) (lf 3244397) (lf 1286173)) (node (lf 12416524455) (lf 13060808269526108487714) (lf 10469900316) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 16376463544) (lf 138551351017536) (lf 8929061900174174208146))) (node (node (lf 5301723143) (lf 139100906021037) (lf 3391803) (lf 5301723143)) (node (lf 2214830105) (lf 62128917192783) (lf 3449251) (lf 2214830105)) (node (lf 4094042157) (lf 1908841) (lf 1335402) (lf 4094042157)) (node (lf 31339772796967) (lf 139104597409980) (lf 786522) (lf 31339772796967))) (node (node (lf 12013756563) (lf 11806492703664302850080) (lf 3342663) (lf 12013756563)) (node (lf 12886220956) (lf 1630359) (lf 85771570872336) (lf 12886220956)) (node (lf 1450033) (lf 70926084186161) (lf 16241279022) (lf 1450033)) (node (lf 1515577) (lf 3195139) (lf 1876080) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 11585104749883086422042) (lf 3359007) (lf 10134610055)) (node (lf 1269787) (lf 7047028807) (lf 3162467) (lf 1269787)) (node (lf 30239724216359) (lf 6510338139) (lf 868376) (lf 30239724216359)) (node (lf 63225878470707) (lf 68727329415253) (lf 15369453626) (lf 63225878470707))) (node (node (lf 7453250302387237781643) (lf 68723839311917) (lf 3359023) (lf 7453250302387237781643)) (node (lf 121508719730843) (lf 14832738445) (lf 3408241) (lf 121508719730843)) (node (lf 12416524425) (lf 893029) (lf 12214255651) (lf 12416524425)) (node (lf 4094107701) (lf 8389615675) (lf 868419) (lf 4094107701))) (node (node (lf 7674566190327676371080) (lf 106115557073053) (lf 3350935) (lf 7674566190327676371080)) (node (lf 2214797329) (lf 62128917192777) (lf 3391869) (lf 2214797329)) (node (lf 11879686315) (lf 13355992207901063921706) (lf 16912449571) (lf 11879686315)) (node (lf 65424767508503) (lf 1056887) (lf 917594) (lf 65424767508503))) (node (node (lf 10182981059645553156114) (lf 106115221553312) (lf 3457359) (lf 10182981059645553156114)) (node (lf 811043) (lf 104576584825608357357895706) (lf 105562780467216) (lf 811043)) (node (lf 62125695688745) (lf 13577380161132188794928) (lf 12214362166) (lf 62125695688745)) (node (lf 35737953542169) (lf 3326211) (lf 917610) (lf 35737953542169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x182628281850ad9 0x15921b6c33f06d9 0x13fa0c5c1850316 0x62e0c584f90306) (w 0x13e616b83210589 0x118420fc4e9083d 0x1182306c0cd0c17 0x1024234460f89d2)) (q (w 0x9dc203846688d3 0x27c1144611884e 0x1856058859a8c27 0xcc230bc4e9087d) (w 0x186e07486198646 0x34430ec41f0925 0x102c27383e48c3f 0x188e27484928c43))) (q (q (w 0x189624984e909cd 0x18a6198862787ca 0x10fa22ac4e908a9 0x13a425e462b8c1e) (w 0x18be20484288c5b 0x126c2084631819e 0x18ce0a0822a8823 0x9da31ac6170979)) (q (w 0xc2c29b46378306 0x13c41f246398bbe 0xf9420484f289e3 0x130c21244298852) (w 0xf242cc463b8886 0x2c4067463d878e 0x175a320c0e90c7f 0x5c2321c323064e)))) (q (q (q (w 0x3942824645828a 0x6bc00940e581d2 0x13642254647820a 0x112e08581a10856) (w 0x33a324c23504e1 0x8bc309464b8c76 0x11842128273019e 0x10fc221840b080a)) (q (w 0x38c04480d08c9b 0x5840b183d68c9f 0x194e22a84608ca3 0x195613a860b01a1) (w 0x195e26f84e10929 0x119c32cc49b0931 0x11fa32ec32f0cb7 0x126c240447f8986))) (q (q (w 0x113a32fc4450903 0x187419744038806 0x137c2708462889f 0x198e27484868cc3) (w 0xef42d246658926 0x101c22c46678b32 0x19ae27084568cd3 0x19a4246466d8842)) (q (w 0x164c1f8859a891b 0x19be1f585ee8cd3 0x2d42a7c54f0025 0x1372338c5990166) (w 0x151c00946738cc6 0x154e2a980128a8f 0x110a276c4ed07c9 0x11940b98443880a))))) (q (q (q (q (w 0x102c21f81728ceb 0x10fe0cb821a8817 0x19de1a3834907a9 0x4a201c4030845) (w 0x102422344238a82 0x137e27084de888f 0xcba213c407084d 0xf42203c4070932)) (q (w 0x11b414943b98772 0xd1c1a483d68a83 0x17f42b0811a8cf3 0x42c20084348ac3) (w 0x9e40af82268803 0xd241cb44358496 0x8a233ec3430cf7 0x185c249467f849e))) (q (q (w 0x196c13a468182e6 0x1a161d283968d07 0x11ea343c67504e9 0x1a2e249868989d2) (w 0x1092346c4e10911 0xf2c2ee468f88fe 0x139a31ec63d0b42 0x1a461f282750c1e)) (q (w 0x4a308c61101a1 0x152c009453d8a7a 0xd0c1a483948a97 0x5cc31d80d08d27) (w 0x10a621480d08d2b 0x1a5e12481a3044d 0xd161a28349076d 0x175a34cc4050981)))) (q (q (q (w 0x1a6e29985ef061a 0x872274c4e90959 0x9da34ec23b028a 0x135c264469f8cea) (w 0x12b630784ac8993 0x8a226bc4e909b9 0xfca350c1c5039a 0x1421586a389b2)) (q (w 0xfcc00246a58216 0x137c25f43f387ea 0x115c270844087eb 0x12fe329821c88af) (w 0x1372204c40908b5 0x18b423d445b88aa 0x1304202846488f7 0x12c626184b0880b))) (q (q (w 0x12ba260c14506c1 0x102410c44af89c2 0x18b631a81708987 0xaac23684d908f1) (w 0x93c1ec42ab8526 0x18d60bb837e88f3 0x1a9e2ba81810a0d 0x62c35346a98306)) (q (w 0x1aae1b383d28d4f 0x4a356c36706fd 0x73413e450d8a1a 0x1a8c23646af84fe) (w 0x1a92236c293000a 0x7d20cec199033a 0x6ac11646a38356 0x1ace125822a8d63)))))) (q (q (q (q (q (w 0x1ad613f816504f5 0x1ade1f483f10b6d 0xcc235cc6830659 0x126c26246bb85c2) (w 0x1afe30e832c8d7b 0x6ac1cd46c1819a 0x1b1627084208d87 0x342313c6270659)) (q (w 0xcaa201c1e90806 0x1b1e16b82c70d16 0x1b261dd836706b9 0x1222365c0b10199) (w 0x28c17f44898d8a 0xcc2362c3c7054e 0x1b3e06786cd8c3a 0xbfa368c0a10199))) (q (q (w 0xcb2369c3bd0612 0x1b5e17e86d58cca 0xe5a24cc6bd0931 0x35413946bd8356) (w 0xcc434582c48db3 0x1b3636680cc8db7 0x15d236ec2d706f5 0x98c13d46df85ae)) (q (w 0x13ae27583e48dc3 0x189a371c3130c4d 0x11cc14946e58612 0x1b9e26e83ce88e7) (w 0xcaa372c3bd0dc9 0x1142273c4e70c46 0x7a4279845188d6 0x1264195462387ca)))) (q (q (q (w 0xb5c1bf46e986f6 0x1bb6332832e8dd7 0xf52377c07503e1 0xecc0f846f1874a) (w 0x1bd6058821e8de7 0xa4a37bc0b105fd 0xc9c1f2447188e2 0x139c1f246f9877a)) (q (w 0x121e307848689cf 0xc0c18483d50af1 0x1be4312832e87ab 0x7f413b460f8612) (w 0x6de08281b68c4b 0xce21d5c3490755 0x4140da4339820e 0x536081814c836b))) (q (q (w 0x6c20d9c1050365 0xd1c1ba41b1820a 0xdc61a3837086eb 0x1a9a1a3c34706e5) (w 0xfc430d437384da 0xa6e141829a8c37 0xe8a1acc33d06b1 0x3f40d043a38682)) (q (w 0xba614382e88343 0x48a0a4c0fb0291 0x3fc19b412381f2 0x193e191864e866f) (w 0x1b4a353c3270d95 0xfb435d46cb863e 0x190619186408d77 0x1a72225c0fd0895))))) (q (q (q (q (w 0xfb4363469d877e 0x1ae61f886b88d8f 0x1b92369c3210db5 0xc8c36646db863e) (w 0x1b961f686e88d9b 0x183a36bc31f0dad 0xff4002460f8646 0xffe1ff800487fb)) (q (w 0x121fbc3f70009 0xfec00243f987f2 0xfee215810a800b 0x42a215c42d0215) (w 0x10c4085442d885e 0x42e219810a885f 0xeba149c46f0525 0x134c1d74431899e))) (q (q (w 0x11be26a83ae8867 0xf921d7c4cd075d 0x13bc1f244cd89e6 0x106e270841a87cb) (w 0x106220bc49b082d 0x11ac20e441988d6 0x11ae26c849e883b 0xeba21bc4d9086d)) (q (w 0x136c25043af89b2 0xfde26d83f68937 0xa4a215c4db0855 0x13441fc429389b6) (w 0x10b6268842c87f3 0x10ba002c4bb0009 0x12441fe442f8976 0x11c6248847087fb)))) (q (q (q (w 0xffa226c45f0899 0x40400943ff88be 0x41e08380128203 0x4a081c1030025) (w 0x4340094105820a 0x117e2ad8012821b 0x46a009c5570025 0x3c08d400b8016)) (q (w 0x46008811a801f 0x46e19d8289066d 0x192219bc3430671 0xc84363433987d6) (w 0x127e1f486da8923 0x412250c3e90c1d 0x53225dc00f0016 0x5840a644cf807a))) (q (q (w 0x1e4268c22d0452 0x188423044d3801a 0x85e10b836089ab 0x7ca26cc40506fd) (w 0x1a3c06744db823a 0x13be11f840089c3 0x1b12279c25f04f9 0xcd41cd4557861a)) (q (w 0x136626c82748ab7 0x14f226ac4d504ed 0x14f600780110016 0x65c307c2e30731) (w 0xb6c27082c68c93 0xb8c2ad44e1809a 0x93c1ed455b832e 0x1b1e14e82f88d1f))))))) (q (q (q (q (q (q (w 0x1b6e27884270199 0x18d2374c46904e5 0x9641ec463586ca 0x9ec0b281948df3) (w 0xd9c1bd46fb84fe 0x9dc20283808dfb 0x28c18682fc8dff 0x8601082f88e03)) (q (w 0xa9c0318049058d 0x15cc2b2817706e6 0xb0415d826306fe 0xf541ec852706ca) (w 0x12f419583030616 0x13c431084810cb2 0x14f2160c57505ae 0x6414d43738ae2))) (q (q (w 0xb5c16384f907ab 0x1c0e32c832a8a7b 0x11da273c2d709cd 0xb9c017801907fe) (w 0xbfc27c82c70a7a 0x13e616b83c305f6 0x9ca29ec317052d 0xf54162470581e2)) (q (w 0x11d41748291058e 0x1bc00283f7090a 0xbfc17d802f0032 0x1a2433182c5058e) (w 0x1b1a037c32b0926 0x100425542918126 0xfde32b832c87ab 0x196c196447587a2)))) (q (q (q (w 0x8b412b814c8caf 0x20c31780cc8d8f 0x1c26127822a8e0f 0x9da227c44f0199) (w 0x8d4348470b88c2 0x134e03d84d28e1b 0x1c3e114815f099d 0x132a388c1ab03dd)) (q (w 0x101c27847138802 0x1c561058278880f 0xa5a38bc1f7076d 0x8d413947198572) (w 0x1c7611a82748e37 0x1c7e1d48207076d 0x1c861d4825307b1 0x89c11580770369))) (q (q (w 0x1c960d481f48e47 0x996132826706e5 0x15d20a4c0b10291 0x15dc1e1826789ce) (w 0x1fa393c56b0612 0x32404d8097037e 0x33203fc0830146 0xa8403f40978106)) (q (w 0xbe41dc84130a82 0xb94173800507e6 0x6401782e3070a 0xb1c36582fb0532) (w 0x1a2433184df058a 0x127424984950832 0x14ec2b3856f0656 0x1fe2bb83090786))))) (q (q (q (q (w 0xbf2064c2350d71 0xa9c2b943858162 0x143c36f807f0773 0x15c43938297055e) (w 0x10f40a4407f8ad6 0xb9c1c483fd06c6 0xbfc17d8019005e 0x1a2433184e9058a)) (q (w 0x1b9419583690926 0xf0c29d85670922 0x9941ec401985ae 0x526181830b0a4e) (w 0xd6c2ba85730032 0x15e42b583570762 0xb9e2bb856d00fe 0x198c162829f09f1))) (q (q (w 0xcac00c84930d12 0x1b4a00cc53b0ace 0x49407883550532 0x99613182650aca) (w 0x4941aa82f703e5 0xf641b783b306e6 0xc2c293826507b6 0x143c2b882970606)) (q (w 0x642ba42658e3e 0x1b7c1d6856304ca 0x15ac1738573066e 0x15dc2b6807f0af2) (w 0x1b8200cc56b0772 0x149c16085650766 0xcc418580d501e2 0x143c2ba82d709ce)))) (q (q (q (w 0x15c43108493052e 0x15e42bb856b0786 0x662b6801900fe 0x1ba03fc6f3072d) (w 0xf8429d85670dbe 0x99617a81f080df 0xb9e00c838300dd 0x15e42b98309054e)) (q (w 0xd6c0a443698ada 0x196c198406f80de 0xb5c2b280f104e6 0x149c2ba822f04c6) (w 0x7dc181830b07b2 0x143c03783b705ce 0xe942b982a70706 0x1be2b683690032))) (q (q (w 0x8a2173c0890199 0x1bc2b543698356 0xef4184826680df 0x1bf21b9c06f0ada) (w 0xdcc2b5438985ae 0x52427343738af2 0x1bc2b6835b0aea 0xf1c00c8373074a)) (q (w 0x99c2b643b98ae6 0x1b642b2426780de 0xf6410882c1045e 0x7dc13383030292) (w 0xe942b683b9076e 0x1884230801906e6 0xa5c0378573078e 0x9e200cc56b0ae2)))))) (q (q (q (q (q (w 0x1cc114406f8496 0x99e24c837e8293 0xb060c381890801 0x9ea1b9c0f304f5) (w 0x1c4c1d143b98416 0x10f60e381b08827 0xdec27cc4990661 0x6600c85688a1f)) (q (w 0x872293c4990701 0xfb42ba448d891a 0x224201453b8ada 0x6629d80188807) (w 0xeda29dc16707ad 0x99c35d43ab8756 0x29c17e426785c2 0x8c03a81008adf))) (q (q (w 0x15c61e3858a80eb 0x1c72064c3090191 0x1aaa2b9c3090cba 0x18ac0b845758776) (w 0x9cc0e083d08af3 0x5f41fd462b847a 0xf2c37b465d82f2 0x2ac05783fc8d57)) (q (w 0x5e40be810a8da7 0x8ac0e3822c8db3 0x4400784228dbf 0x162414b44238b12) (w 0x108e00584228dc3 0x1b96196866505f5 0x1c32379c68b058d 0x162421146f7877e)))) (q (q (q (w 0x1bf607185848847 0x8a2279c18f09e5 0x96c13d470d835e 0x97c12d84228e27) (w 0x69c1d383968e3f 0x28c19380ce874f 0x1ca60fe851a8e4f 0x8ec34e845b0ae9)) (q (w 0x6d60e581b488b7 0x18b635681450c59 0x1a9225fc4bf04e9 0x5142f446a582a6) (w 0x1ca639485848e57 0x862396c72b0b35 0x1264199445788ae 0xaf418d43338d5a))) (q (q (w 0x13f2397c3d907ae 0x111c0b744fd830a 0x18960c186248e63 0x1061fc840f0081) (w 0x862363c6c70451 0x1af211bc199046e 0x12c28046bd874a 0xb5c287473380b2)) (q (w 0x164214450f87da 0xb5c37983308e6b 0x39c27f46f387da 0x28429747378b5a) (w 0x184239dc5970e73 0x39439b473d8112 0x1cde16b82c681cb 0xb5c39fc1830b51))))) (q (q (q (q (w 0x1b721bdc37b06fa 0x130c26646dd87da 0x1d0602c85a88987 0x2c00780110a8d) (w 0x73411347438b5e 0xb842e84745838a 0xc2c29c474785b2 0x1a2416345398612)) (q (w 0xb1615382c48e93 0x2a3a5c2a7058d 0x178a3a6c20f0422 0x1d3e29c85310626) (w 0xdd23a8c3a507ad 0xe743074375857a 0x1a6e3a7869a8c1f 0x9ea3a7c21104fd))) (q (q (w 0x1d561248753841e 0xdd61eb837507b1 0x9e23abc2d7065d 0xf2c2b74759849e) (w 0x1d6e15382fe8adf 0x872064c6430191 0x185c22a8171005e 0xd7a017c1450792)) (q (w 0xefc1f2475d828a 0x1d86105806e8ebf 0x19be35b866f0b59 0x3c41f881fd09a9) (w 0x1ade104827e89ab 0x72c1c8807b036d 0x1d8e15386028723 0x7cc0f78073036d)))) (q (q (q (w 0xb9e06b82e68ecb 0x1d3400780110025 0x1d9e108820f0be6 0x10dc14980030245) (w 0x4bc1ac84a5094e 0xb5c2c04003867a 0xe740e942938b1a 0x86c1e8807d032e)) (q (w 0x106c33584df0172 0xbb203ec3bf0476 0xfac38e40b980f2 0x106e19386aa83a7) (w 0x12ea252c3e70d59 0xefc11b44a78022 0x12ee1f38574846f 0x1c022bac3250d89))) (q (q (w 0xc942ab46ab864e 0xc9e193863e8aaf 0x143a31fc6430031 0xfb43ab450f8642) (w 0x1b161e4875c8d5b 0xe22380c3f10e09 0xf9c22d438987da 0x139e1f684e688b7)) (q (w 0x15ca270c32909c1 0xfb41334573863e 0x18ae1f5862a84cf 0xcca1bdc3ed06f5) (w 0xef4355433387ce 0x1c1619087368d57 0x1bca356c3210d59 0xfbc31246f38642)))))))) (q (q (q (q (q (q (q (w 0x139e19084e68c4b 0x1bda2b9c3f10ae5 0xf9c31646f787d6 0x7e00f80208c5b) (w 0x402010c20504f1 0xf541ac471d801e 0x1cde1a8839687ab 0x1d5e28282db0b91)) (q (w 0x1d761db81cb03e1 0xf423b4c2a706c5 0x8a2355c6ab0ce6 0x92408a8697099e) (w 0x3c00881068d2f 0x129a3b5c3430016 0x44080476d8346 0x10bc22e476f801e))) (q (q (w 0x1dc604383fe88bb 0x12923b9c1250ed9 0x1db21fac4bb07ea 0x1dd6116822b04aa) (w 0x1dde0c781910ed9 0xeda3bcc09303e5 0x6ac113477b86b6 0x1dfe079827c8efb)) (q (w 0x7c23c0c09103e1 0x1e0e0d587110046 0x1e023c2c2f706a9 0x1dcc0f947878352) (w 0x183c1e8477383e2 0xd6c1d5460f85fa 0xeda3c5c2110f13 0x83c3b5478d8422)))) (q (q (q (w 0x1daa3c6c3b70f1a 0x8a2103c207041a 0x44286478f84a6 0x1474005851d001e) (w 0x3c00580128a1b 0x40a009c5f30022 0x152a3c8c0110016 0x1734008800f0016)) (q (w 0xc9c05085308f27 0xe941db4795819e 0x172415385d68f2f 0x1e6e1e4821c8f33) (w 0xf5a3cec24f044d 0xf042d043d7849e 0x2c2a943c5878a 0x14aa3cfc00f0022))) (q (q (w 0x1d2c2c047a18146 0x38c282474b8b16 0x18ec19340df81be 0x179c3cf47a382e2) (w 0x1e9612e827a8f3f 0x197e0b8865f058d 0x187a398c7310999 0x1d7a3d3c6ad00b2)) (q (w 0xc4352475f87ce 0xb9a018c17302de 0x60c13a42e78142 0x7f407082728f53) (w 0x1eb609783588f57 0x17223d7c20b03dd 0x16434a47b180b2 0xe8c22684ca8f67))))) (q (q (q (q (w 0x16ca0d0c1bd0342 0x64a0c5c6a90316 0xd9c36241bd8272 0x17c09d8192889b) (w 0xfac355405f80c6 0x4ee12083bd061a 0x9f20c9c1ab0731 0x123417f46a9831e)) (q (w 0x59c03142ff8796 0x12c067406382d6 0x11a4380416b8162 0x1aae1878470891b) (w 0x132a277c23d09dd 0xc3c23942c18582 0xb041d144cb8622 0xc4435541c18382))) (q (q (w 0xe8e22b816e8583 0x5bc0b880170245 0xf8c16f8330802f 0xc3c16b82aa88af) (w 0x129422b83090622 0x137c34c86590976 0x9d4231846508ce 0xfec21b80168557)) (q (w 0xc46258835e861f 0xa6a1afc309065d 0xfca14dc3ff08ee 0xc443af40ad815a) (w 0x183a188c3bf06ce 0xd7a21bc4df0d1a 0xfca1afc3e705c2 0xc242274477811a)))) (q (q (q (w 0xc8e1f483230162 0xf62227c4890ae9 0x76410d460f874a 0x78410c46ab84e6) (w 0xcd4362470182de 0x185c22a87008ebf 0x7640ee83a28e03 0xefc38084610672)) (q (w 0xaf414b41d9846a 0x2a605480ac8747 0x22c23b40ad87f6 0x130e0a284c288ef) (w 0x6c2380c17702e5 0xa8c1ac41b180f6 0x55c0ad837f06fa 0xcde19b83548f6b))) (q (q (w 0x10da3dbc63b02e1 0x10fc1df83090162 0xd8221fc3bf0162 0x5141b3802f0556) (w 0x9d423084e9077e 0xbe1f882350306 0x183a155c1450431 0x7340f747b98a7a)) (q (w 0x60c37b47bb838e 0x1efe02c83268f7b 0x13061e582a70981 0xfa418486bf02d5) (w 0xfe61fc840e82d7 0xad4015815d0081 0x8741e98085010e 0x102426f86d10176)))))) (q (q (q (q (q (w 0x127424a862f083a 0xae050823b077e 0x1061dd83bd0bb9 0x9aa05dc61f0661) (w 0x576114822d02c2 0x344135c63b02e9 0x103e1de8436856b 0xf42123c45d048d)) (q (w 0xfea20ec309077a 0xb5c283443783f2 0x1b0222ec7470a02 0x154369461f8146) (w 0x1b0602684288c77 0x3423a3c3e70bd5 0x60c34847c180b2 0x1e4600787908f87))) (q (q (w 0xf0e1e183c70c01 0x180612b82530f3d 0x17ea30fc30b0c3d 0xf1c2f445fb8d26) (w 0x171c1e385ce8f8b 0x1bae0c186ea8f8f 0x1f2637584990d59 0x1ab23e5c1830e81)) (q (w 0x1b2a293c2d70a4e 0x90430347cd854e 0x28c2ef42418a6e 0x196c31b47cf8a6e) (w 0x113c393465b8d5a 0x1f463178726889f 0x1f4e05883cb0db5 0x1d923eac3bf0bc5)))) (q (q (q (w 0x7dc0f947d7824a 0x1f660b98277023a 0xf0c2ee83c10bc1 0x3c3b6878e8783) (w 0x1e3e058857a8787 0x1eca3eac3cb0fa9 0x102a3edc1dd03be 0x1aaa205c46103ca)) (q (w 0x108420f866b08c2 0x1f0e1f787c28d57 0x1042f183c70c05 0x17fc1e385de8083) (w 0x173c1b385d08fbb 0x2c008845e8fbf 0xc242ee47e1801e 0xe3c1db47e38c06))) (q (q (w 0x1f9e06e852c8fcb 0x15d237ac1450de9 0x57c3c847e98616 0x1f463e8848e8fd7) (w 0x13823f6c7e901ba 0x1e52270c2a70146 0x171c298805901ba 0x9743b547958b32)) (q (w 0x13da3f7c35b04c2 0xdd227bc0dd01ce 0x1e523f8c11504ba 0xfa430347278e4e) (w 0x5142ff47f387da 0x13c31647f58b46 0x1fde2e485050eae 0x175c2abc7d10aad))))) (q (q (q (q (w 0x44408a81948fa3 0x1fee02c85968ff3 0x168a39dc0590e75 0x61428044fd89fa) (w 0x1f5433347fd8ba2 0x1c9e393852a8ccf 0x5aa354c24b0d51 0x3c42d9416b81ce)) (q (w 0x38c28a47d58a42 0x1efc28947ff81d2 0x15ea400c5170a32 0x153a401c5830796) (w 0x153e008800f0016 0x4941ad87970ec9 0x38c06e8508900b 0x1f862fb87e0900f))) (q (q (w 0x16416b80a10d9d 0x142429085170a26 0x1d6e1e3875a8d9f 0x1e722a7c5db0a9d) (w 0x1fec39348098f22 0x14bc18985d48e4f 0x17542a4802a9017 0x127431787bf0a5e)) (q (w 0x1c9c05882fd050e 0x18bc33385391002 0xae2498663093a 0xeaa17ec18f0fc1) (w 0x14e609a813d0e22 0x1c9e0c880f30e9d 0x14e2400c0f304fd 0x13d229cc2090222)))) (q (q (q (w 0x1752073c0e701c6 0x3b4297480d8fbe 0x3b429b480f8a2e 0x1eec3b248118a42) (w 0x17543ef83d29027 0x7c42108096902b 0x31203ec0a100fa 0x1afc35340978102)) (q (w 0x1afe0c7845c818b 0xa0240bc345094d 0x2ea140c0f3031e 0xdca05dc73308ba) (w 0x4443eb437384c6 0x20661a8839a8faf 0xd2c3f2481b8f5e 0xd4e1a982f88fcb))) (q (q (w 0x20640f7481d83e6 0x34439d80cc9033 0x207e16b86288e77 0x12c17081850c59) (w 0x9e40c880f49043 0x43c088826904f6 0x996105826484d3 0xedc17a834d03e5)) (q (w 0x208e10582650722 0x1f941ca83b10f09 0x208c40e881903da 0x97c14047e58416) (w 0xa061a782f884bf 0x9a21a7c391076d 0x312134c1911002 0x1c72062c30901c6))))))) (q (q (q (q (q (q (w 0x97c079827b04b6 0x13ce07984f28723 0x1f940d582651035 0x3d412d802084cb) (w 0x1f9608a86fb032a 0x1754405807d0a5d 0x1c540bb87b30b2e 0x1e043f281d10722)) (q (w 0xd141a683ab076e 0x20063d7811d0416 0x116e18980a108b5 0x38c3d780231001) (w 0x1e52011c08304ca 0xcb424e802b0c5e 0x1f9402d80f30d36 0x6dc0e383b90416))) (q (q (w 0x994071802300e6 0x82c3ae83aa8047 0x82c0f9834d0057 0x6de02c86f280e7) (w 0x1bce2d281450c05 0x8e132802300e5 0x99401182090fad 0x1a5e0d186968047)) (q (w 0x1d763b687770ec1 0x82c34b834d0755 0x14bc05185c68f2b 0x18bc06880cd00b2) (w 0xe4434d832d093a 0x24c048875d0f5e 0x82c1a280830176 0x82c3ca81f28ebb)))) (q (q (q (w 0x1ddc037475d8eba 0x10d438e406f8eda 0x9e238ec06f03de 0x127412684470e02) (w 0x117437d833101ea 0xd1403746fb8e66 0x7c40f9811d0df6 0x994071875c80df)) (q (w 0x4443c540238046 0x8e13280230df7 0x99624982d90e91 0xd2c0f982f50729) (w 0x1c061d28797069a 0xb5c2e3861f0a5d 0x2c42e347498c72 0x34406680590ff6))) (q (q (w 0x8c10587008ebb 0x14ee29d83748e03 0x124c19687490661 0x2ec1b9873b083e) (w 0x8c071820b0106 0x20741a6834e8663 0x82c19881f303e2 0x2ec0c8871c8663)) (q (w 0x1a5c04180930122 0x20740d482ec8177 0x82c38a80bb03e2 0x38c05dc24f0cf2) (w 0x8e38080230662 0x14240d2831300f9 0xee40c780f30a1a 0x96c286407d8e2a))))) (q (q (q (q (w 0x1f422d850904be 0x147c290882109ea 0x1f601185130a4a 0x4600881010f5d) (w 0x1ebc1db838f0f09 0x97e092835b03e6 0xcc6286825b100d 0x3541dc827f02ca)) (q (w 0x8c12f807d04be 0x13d4134833080fb 0x35413d827f02ca 0x1aec0c2868084d3) (w 0x59c0ca43318096 0x1cc383849c82cf 0x5ac0588269065a 0x144c29285190612))) (q (q (w 0x1ce105807d0046 0x1cc131851d0f71 0x474198407d8046 0x13d43fc807d0eca) (w 0x9ec13c837301aa 0x8c03982630a42 0x201c36740738416 0x14c2039c02300e6)) (q (w 0x143203ec6d10d4e 0x6ac12f8697086a 0x99c27a416b8416 0x9ec13c80f302ee) (w 0x14841b3820b049a 0x8c29280730a3e 0x20c37d806e84bf 0x148410585170f4e)))) (q (q (q (w 0x1424189807302d6 0x1be011852504be 0x354403824d0771 0x5c2037c07300de) (w 0x2f4384416b8c96 0x6540b3815f0d1e 0x93c13d80f50eb2 0x9ec06a80ba832b)) (q (w 0x1c44039806f049e 0x1bc3ac8195026a 0x1a5c28640bb80e6 0x1d6405d818f0322) (w 0x82c03780730046 0x1be25d85de8047 0xd1c1b882bb00c5 0x1ce0c882fc80c7))) (q (q (w 0x1eca05dc3250589 0xfbc31b41958652 0x9a618f835e84bf 0xf52155c3c90555) (w 0xfb422b42bb867a 0xbf61e484c2858b 0x1bd2189c3e30fb5 0x3642704331878e)) (q (w 0xc8619087a681b3 0x672084c1090f69 0xfc432d419d81fa 0xd3618f861e868f) (w 0x10fa194c3290e69 0xfa420e431f863e 0xc96192875a869f 0x1baa1afc3ed0a4d)))))) (q (q (q (q (q (w 0xfbc3e4437187de 0xd3606e834c871f 0x202218fc3e9063d 0x1fe401043b7894e) (w 0x57c0a643c984ba 0xf8e0c886b687ab 0x17a220ec2050f49 0x3c008443586ce)) (q (w 0x14e4005c8170016 0x59410583450492 0xb6e16d862c8023 0x14ca082c1a90209) (w 0x19242b740d781ae 0x10fe22a86630436 0x86a16dc18505b5 0x17a222bc23b0142))) (q (q (w 0x1c4a22dc59b0fee 0x409144c3840a 0x3f4215844b0872 0xcec19f86c48003) (w 0x55c0dd812b0002 0x1914198879b02ea 0x19ac2578443028a 0x60588421084a)) (q (w 0xc92010c25d0041 0x1efa091c6ad0cca 0x3da000c0590002 0x1160328061008a) (w 0x1860b787cb02e9 0x1962c980f10a25 0x4ae11582570785 0xf0a0abc3c70b55)))) (q (q (q (w 0xe02095c12b0296 0x24439241bb89f2 0xf0e07487e68703 0x1bba21cc0e90b51) (w 0x1e41cd444b80f6 0x3a42d7407780ee 0x13860d486c680f3 0x13d612f81830ce9)) (q (w 0x9ea16dc04f05b5 0xadc15644f98e9a 0x1be03785dc855b 0xd042428131085d) (w 0xba40e9862b02a2 0xade13983d105de 0x1b02174c6430709 0x96c3a943858112))) (q (q (w 0x39c06f851a885f 0x172419185c681bf 0x10e621c85c881cf 0x12162f480e90b61) (w 0x12ea284c0e90b55 0x1e6411a841b0ce6 0x16b42f585d70bd2 0x14e607185208a4f)) (q (w 0xcca2b7c0db0a61 0x32606485b305ae 0x17d4177836b0825 0xd3c1e981310ab2) (w 0x8d4315871b0976 0x12ec1b3821685df 0xbec06482ef0b66 0x12742348325054e))))) (q (q (q (q (w 0x137c24984e90cc6 0x326321832d092a 0x85e2d5823500dd 0x85c16b870309c5) (w 0xada10bc6430bbe 0xba411a821d00da 0x15542d880b10d4e 0x102433184df0192)) (q (w 0x124c24a84690c5e 0x1b6321832d093a 0xb5c20d86650655 0x190c15380e90b66) (w 0x1b610b806d090a 0x1e4a064c04f0cbd 0x5dc19986bf041e 0x8bc13d827d0272))) (q (q (w 0xcb424a84df102a 0x173c2e885d50fe6 0x1c542c042178c86 0x39c1bf808902ee) (w 0x125c22e85170d32 0x85c19680c101e6 0x1f7c3f9831d0606 0x39e32185d10baa)) (q (w 0x39e07380e30a2d 0x140c2c1804d0c9d 0x117425281770e2a 0x127431780c101e6) (w 0x183210bc4970d32 0xade32187ab0112 0xaac1b1855b05f5 0x198c22a82a7028a)))) (q (q (q (w 0xcba174c64309d2 0x190c16c804f04ca 0x99615382fe809f 0x1efa177c4890649) (w 0x1e7a1b5c461083e 0x10bc3cf44138d5e 0x16a411a881488ab 0x2ee14c80ba89c7)) (q (w 0x84c2ff87f504c9 0x19cc19242658c86 0x19ac18f45038976 0x224062431f8842) (w 0x38c0448320818b 0x1b603685268ab7 0x145c27180f107ed 0x190c33785c90b52))) (q (q (w 0x10d621a85ea87ef 0xe0c181806d07ed 0x1b633782130cce 0x17a400c84350981) (w 0x106c24584b10c86 0x17242f482a70606 0xd9c26043f78bae 0x84c33380e68963)) (q (w 0x1484062858c81cf 0x162a062c64307d2 0x13a4258851f0ab6 0x31416b832b0926) (w 0x31632183e90032 0x314258c0230031 0xfdc1f4830301ce 0x5dc13e40c58c86))))))))) (q (q (q (q (q (q (q (q (w 0xb5c10b822f0666 0x125426f85df00de 0x14642ee80e3065a 0xfdc1f480c50b8e) (w 0x190c036831d0606 0x171c16b85de80db 0x189c273853880df 0xa9c36440c58c86)) (q (w 0x106c07186d481cf 0x178c30182a70606 0x14943f986430baa 0x14ca036c06d0bde) (w 0x85e1e185ad01b6 0xcce1f683f10b65 0x29c17f81450031 0x190c2f485330f32))) (q (q (w 0xba439c821c85ff 0x51424e84930812 0x173c407832d05d3 0xf0e32182130c7a) (w 0xba429a80a7087d 0x190c109863d0926 0xcac16b881085d3 0xf0e32183c3065a)) (q (w 0x174429b80a704c9 0x29e17483c307da 0x62132c35b0f19 0x8bc18182ff014e) (w 0x190c03683a50e5e 0x177c0c18018814f 0x8bc18185ab0d72 0x3b403683a50e5e)))) (q (q (q (w 0x29c2eb85190a62 0xd6c3cb42e98c86 0x1fc4130854f0422 0xe9439780a705d2) (w 0x123424740a780da 0x8bc13182fb0b5e 0x19e417181f7054e 0x1a4c1a285f30a3a)) (q (w 0x14f42f385db0b9a 0x84c181863d014e 0x1d3a036c64300da 0xa9c02740a78322) (w 0xba62d485b109fe 0xbbe32182ef019d 0x1a8a17fc64709a1 0x40a1e1c1270126))) (q (q (w 0x1df41b4803d0166 0x1fe17a807e87ef 0x161428d83850a09 0x37c313864301be) (w 0x2cc08342f58c86 0x106e16b85fe870b 0x12f4356826f0949 0xb5c25984e90cb2)) (q (w 0x39c26b84ba84df 0x10fe2f785e90bd6 0x191c0598103044d 0xb5c13783f4891b) (w 0x166c00c80e70306 0x16842d285930b46 0x1892137c6430b2e 0x160428b80f10cae))))) (q (q (q (q (w 0x190c2e485a90ba2 0x39c256825e87eb 0x17a42d685eb0e52 0x189428f44ad8bde) (w 0x1da42d8858b0bfe 0x124c23484e90983 0x354256832d093a 0x2d411580970282)) (q (w 0x190c19a866f020e 0xe1605a838489af 0xb2c16482a70835 0x156c28f441b8c86) (w 0x17ba271c58b0bfe 0x135c1fa44e7886a 0x8ac08381a70072 0xfdc1c2870d0452))) (q (q (w 0x38425643858cde 0x138a256c5ad0a36 0x5042604325864a 0x13a4192809f0456) (w 0x127424984690cc6 0xfd425687ff065a 0x10400c83850786 0xc7419a826f0cde)) (q (w 0xe16321830300da 0x139423484390f51 0x16a42e88569102a 0x4940f744398cde) (w 0x180a103c1ab040e 0x5041ce876908ea 0x124c274822d0732 0x106a1ccc643065a)))) (q (q (q (w 0xfc17c80490532 0x6bc3238221012a 0x124c344822f0732 0x17fa01fc643065a) (w 0x1b9415385b10f52 0x1274234803f05c6 0x8bc19a87ff065a 0x1ea4303403f8c86)) (q (w 0xfc21f40958b6e 0x19bc156804107ea 0x6406180bf045e 0x954128876b040e) (w 0xc7419a826f070a 0xfe321830300da 0x394399865505d1 0x1c6402f80830316))) (q (q (w 0x10fc1c9801f05f2 0x1c14e843909a2 0x9540608019007e 0xe1411780bf0186) (w 0xc0c19a834304de 0xc74337804100da 0x1941c7401f8c86 0x168c2cd801906ce)) (q (w 0x165c2d085a50b26 0xf0c1fb403f8c86 0xa9c3ab80c880bf 0x190c2f485eb0a0a) (w 0x2fe05a848c80cb 0x190c197868305d1 0x30e05f82fe8183 0x146c0c180590e79)))))) (q (q (q (q (q (w 0x16b42c285eb0e52 0x2243e040c98c86 0x396321858d0a42 0x6fc0ad81dd061d) (w 0xd1c1c787a9067a 0x94607c818306be 0x9441aa80bb0b61 0x39416b8061023a)) (q (w 0x11a4223862f0d12 0x314196849d0926 0x1e44094835b0192 0x25c0a0814b01aa) (w 0x30c05f800d0456 0xfdc00c83f5074e 0x32205dc66f0c86 0x3262d6851b01c2))) (q (q (w 0x1ffc19686650649 0x190c1fa809f0192 0x9be0f2874a84a3 0x190c16b80590642) (w 0xab43198060855b 0x111c317868901ca 0x314196849d0926 0x94404b80d50192)) (q (w 0x241e1801907ea 0xa5433783030176 0x2632183a7057e 0x3943d484bb0b61) (w 0x11a431784df012a 0x1ffc196849d092a 0x10e433780190192 0x1b0a030c6430082)))) (q (q (q (w 0x8bc03081ab00fe 0x7c18c803f0012 0x10418e806d0606 0x15ac284838e8013) (w 0x17742ef83670bae 0x242e385e30b56 0x1fec24840098606 0x166c153863f0b2e)) (q (w 0x7e2cb85a10b46 0x174428087fd04cd 0x190c2e485d50fbe 0x17ac3048064807f) (w 0x5d413787c080c3 0x124c223862f0d12 0x1ccc17a832f093a 0x11743f980658c86))) (q (q (w 0x354079803f00c2 0x50401c81a7012e 0x30c115870d0452 0x1fe31f824d017e) (w 0xfc07986a909f1 0x17242e6851701c6 0x504030403f849a 0x93405e80f30456)) (q (w 0x37c04f82ee80c3 0x1d340af84f30456 0x164030827d04f6 0x93418185e70bd2) (w 0x11740a0806480c3 0x35405e80f30456 0x33a032c24d0606 0x256321873301be))))) (q (q (q (q (w 0xb5c3b384a50ac1 0x1a6404a80730d52 0xc94247848b0c5e 0x1ce107813902ee) (w 0x1cc04f83d50455 0x1fcc032827d04f6 0x1fc003803f00c2 0x17c31f824d0606)) (q (w 0x7e181801f049a 0x14642b5855b0b05 0x177c2eb824d00be 0x2400f85c70b32) (w 0x10418e806d0606 0x3c40fe83468013 0x1fcc3a385ee803f 0x190c36a87e8807f))) (q (q (w 0x1664181852b01de 0x14f433485930b36 0x16842cb859f0012 0x374376405f80da) (w 0x1664181852b0fd2 0x168c16b83ed0b42 0x14f4321806d0b2e 0x1b42cd859f0012)) (q (w 0x14b422785b080c3 0x147c1e3851880cb 0x1fe2b8858280e7 0x17a42f580d90a09) (w 0x16aa04ac5d70a66 0xccc1fa406580ca 0x3042d540978b92 0xccc27b845d0d72)))) (q (q (q (w 0x19c04a86430316 0x1e5c0de813f012e 0x190c07b801906b6 0x1e4c00f850c80cf) (w 0x1d0c30084230fc2 0xafc033825704a6 0xc6c11782570572 0xe9403083030e5e)) (q (w 0x6632180190012 0x93c1eb86790745 0x241d280610032 0x96433c853c8033) (w 0x6600480610032 0x7e1b4803d0ef9 0x94c12b82070ed5 0x1af41e18107003e))) (q (q (w 0x1861d2819305d6 0x168c2cd83ed0961 0x2400c806100be 0x332004c64300da) (w 0x190c06840198c86 0x186321832c80bf 0x34a033c643019d 0x190c17d406d8c86)) (q (w 0x25e321832e812b 0xc0205dc6430655 0x190c16340bd8c86 0x30632182c8817f) (w 0x1952061c6430595 0x190c32640c58c86 0x33632184288193 0x1842067c6430d29))))))) (q (q (q (q (q (q (w 0x190c31340d18c86 0x36632186b881a7 0x188206ec6430c45 0x190c26640ef8c86) (w 0x57e32184ec827f 0x13c20c9c64309d5 0x190c1f241bd8c86 0x94632186da840f)) (q (w 0x18a2133c6430ded 0x190c26a426f8c86 0xae63218406855b 0xb9a163c6430cbd) (w 0x190c18842c98c86 0xb9e32182fc8597 0x1a42174c6430f79 0x190c20742f58c86))) (q (q (w 0xbf6321873085f7 0x100a17fc6430c61 0x190c3e143018c86 0x5ae321816a8623) (w 0xad2011c6430045 0x190c03e42b58c86 0xc66321875c80fb 0x6ea190c6430dc5)) (q (w 0x190c40f41bb8c86 0xcae32187d2864b 0x1b92196c6430f81 0xfb4302432f8c86) (w 0x6960d288168687 0xd1e00c86a70f41 0x1d64127820f0e45 0x97c20580d086ab)))) (q (q (q (w 0x60c18983df0306 0xf7c355431380b2 0x196430d438587c2 0xcb431f439388ce) (w 0xb5c30c849d0c5e 0x174c1ef85ed01c6 0xe6630285230112 0xb1e1538145058d)) (q (w 0x1a7a1ebc7a90c7d 0x2ac2f043e587be 0x16406043f587e6 0xb3c18380968807) (w 0x16d4011863e880f 0x17b41cc858f07be 0x107c24986188817 0x108e0508066881f))) (q (q (w 0x12c214c7b700bd 0x102c07485ec8097 0xcb416b840e8873 0x113e096816e887f) (w 0x1a6179806908d9 0xbce2bb80590ba5 0x10ca236c3df0c31 0xc142f044338732)) (q (w 0xb3c030843308e2 0x17e42e9846d05a6 0x124c2f683df0b86 0x20c179805f083e) (w 0x4b435242cf8872 0x5c403580330036 0x111c02f806702e6 0x80a096c1bf0c5e))))) (q (q (q (q (w 0x10ac1f98453010a 0x15742e185f907f6 0x136c0b742038732 0x15dc1cc858f02a6) (w 0x8042914153859e 0x102c23483df04ee 0xfec1fa86cc859f 0x1440a982cf0406)) (q (w 0x7dc0df812d00aa 0x170c2fc827704ea 0x11a42bb840b0aba 0xf7c30c849d088e) (w 0xa8401241538bda 0x7fc13981c3013a 0x103432e8415011e 0x7401a83f3000a))) (q (q (w 0x100c05f806700d6 0x5f42e98059065a 0x106434481530302 0x127424984690c5e) (w 0x15742e185f90c32 0x102c2f6839907be 0xcc1ff40058aee 0x5cc0b8806b0036)) (q (w 0x107c30b832d00ce 0x74c1b6401b80b2 0xebc1fd4025828a 0x23e09982ba8067) (w 0x174a04ec44f061d 0x18142f6800505ae 0x9dc0968274800b 0x111c3ec412d88d2)))) (q (q (q (w 0x3a4002415388d2 0x148a002c5ed0816 0x64a0c0c5ed01c6 0x72404041c389be) (w 0x8ac1148039018e 0x9ca01cc0b5001a 0x1a2c06041c983fa 0x7ca101c2d70c32)) (q (w 0x1c411642a1841a 0x11ec05f42bb8352 0xbce24480bc859f 0x120a187c1730c7d) (w 0xfbc2d642ff85fe 0x2fa199c3330bd6 0x3842d642ff85fe 0xbcc193436d8ffe))) (q (q (w 0x3bc38542f38162 0x1f41a385988733 0xade07082b680fb 0x17521a3c1830dfd) (w 0xc3417d43f587ce 0xc36374813e85f7 0x62201c30900c1 0x7740b7440b8c16)) (q (w 0xf7c234844704ee 0xf9c07786e683bb 0x15e2206c3bb06ce 0x10560c1825f00b2) (w 0xdd220cc2d70c31 0x89a1bac1150752 0xf4a1d4c229099e 0x4e43f541c38386)))))) (q (q (q (q (q (w 0x70a09cc27d04f6 0xcca0e1c235077e 0x1fe413c442b8d6a 0x90c12283fa8867) (w 0x94c12b87e08487 0x2cc05a845e848b 0x102e20582728167 0x168a21cc56f0b55)) (q (w 0x5ba227c5df0162 0x18bc02f416f8306 0xee4008827e88a7 0x19b403640118416) (w 0xdc2036c4570142 0x2b403340a1880a 0x2340fc81fb0466 0x3341cc82f50c5e))) (q (q (w 0x2b61368333027e 0x11dc10d823107f5 0x2a421b42318196 0x674118825101ba) (w 0x9b4199813f0812 0x7ec029805701bb 0x9d413b80ad0466 0x9b419980ef08c2)) (q (w 0x8c623087a8815b 0x522167c2cf06fd 0x2843d4407180e2 0x7f404480d08143) (w 0x30e02c80c281a3 0x5262f787050ba9 0x9fa202c2f7066d 0xdb428d44378eee)))) (q (q (q (w 0x10dc22bc7ff06db 0x129221bc0d501be 0x24c082446d8306 0x11d6117822a820b) (w 0x10de0f58345086d 0xe2040c081018d 0xe61a28297062e 0xbdc39783b1066d)) (q (w 0x17fc17785de818f 0x17a417785d685ef 0xbbe02c82f706be 0x7b40d58039018d) (w 0x1dd201cc1eb020a 0xeac1a2813d0fd6 0x2d40d181eb0356 0x52c0b640c7820a))) (q (q (w 0x5b61ad84a6827b 0xaf418e80c7027a 0xd140828297057e 0xe40d181eb0756) (w 0x6a404040c78356 0x7ac3c440818346 0x6a60d580390346 0x8c212869906f5)) (q (w 0x17542e480190fbe 0x62a15fc03f0ba2 0x9e409e80f700c6 0x1a6c15f82ef02ee) (w 0x8ac04f803b006e 0xeac0a583570106 0x2d40238080806f 0x31c0d484a7006e))))) (q (q (q (q (w 0xd1408281a30356 0xe421b863f03d6 0xe639f85d0806f 0x17ac29b834d0bbd) (w 0x31406c87b08077 0x1942d440478306 0x85c01d80470e82 0x1a6c01f822f0106)) (q (w 0x5b2023c63f006e 0xd141d580470d66 0x7ac01b82230442 0x16b2023c1ab0346) (w 0xcb421f841f0462 0xd342e340638666 0xec031852f0b92 0x11c12782170666))) (q (q (w 0x18fc01b822f0106 0x9643c487748077 0x88c1a281a30076 0x6ac0f580370442) (w 0xee03c85e6806f 0x11e22e87570bd5 0x17a4031c2a705fd 0x1e6092871080cb)) (q (w 0xa8c0474081841a 0x4dc3508790811f 0xee41278010818f 0x17ac30480ce8023) (w 0x204c0b281a4819f 0x82c1f183b904fe 0xe9429d40f78f5e 0x18fc01185c8820b)))) (q (q (q (w 0x5b60e38374827b 0x62e130818f0e29 0x4f42e883ed0b91 0x8240888804827b) (w 0x68e1fa85d08223 0x96c26180f30865 0xfb42e841a5840a 0x7ae01b81f28353)) (q (w 0x7d2102c20b0f5e 0x5840384209824e 0x1b4c2e342178576 0x20c2a485b90032) (w 0x88e3b5867a8443 0x6ac3588161018e 0x40a063c1cd026e 0x532038c77d00e2))) (q (q (w 0x34081c2bb042e 0x7d40638368842f 0x1da063c1ab03e2 0x85c0fa80c706a2) (w 0xd440fa40778356 0x6ac10442178356 0x175409d852e8413 0x2d412b85c70b52)) (q (w 0x824080876f003e 0x4dc0638077027a 0xe7436182e303ea 0x85c1cb81cf0692) (w 0x171a03bc1ab03e2 0x36c00c842105f6 0xccc2d4852f0baa 0x9540ae809f045e)))))))) (q (q (q (q (q (q (q (w 0x4f408a82570356 0x1cdc3dd40b58106 0x10ec00b40db83a2 0x27c35881410442) (w 0x185c062801900aa 0x145c23080e1083e 0x49438881f704e2 0x16a43c981830252)) (q (w 0x75406d863f0ba2 0x20c0d5813d0666 0x5e03b80b5045e 0x2d600f809300e1) (w 0x1dca00bc077002e 0x43c1ad8125080a 0x7ac0f74077841a 0x36e08a83a8818b))) (q (q (w 0x36e06d82530081 0xf040b080810025 0x20c205410181b6 0x4dc28f86a301d6) (w 0x1ac404f83dd03ee 0x4c29a80790782 0x93c12b82590b62 0x36c1e081010082)) (q (w 0x2d41e04013845e 0x354135806680f3 0x50409e813900b2 0x3ae0b785fe816b) (w 0x3ac06480590b9d 0x16c40fb848507ba 0xda404f85f3016a 0x1e4351811d0282)))) (q (q (q (w 0x36c009863f0efa 0x1c40f840798782 0x4c00f80790f06 0x7c03840138782) (w 0x1b0c0818106803f 0x3a038c3c100ea 0x176c1298257024a 0x7c400f80710082)) (q (w 0xf1c1e087830e22 0x10e420540718026 0x10412783dd0b56 0x27c1098671045e) (w 0xf043be86b10126 0x1c40fb8013078e 0x88c3c840758106 0x7c0e68161041a))) (q (q (w 0x1c41e080750126 0x1d1412b854e803f 0x58c3a840758efa 0x1d401e8225029a) (w 0x1c435181370082 0xf1c1e0801f018e 0x175a009c63d0026 0xf1c242401f8f8a)) (q (w 0x1c600f803d8a12 0x93c3ce870f04f9 0x10431e80d500e2 0x1d61d2839480e3) (w 0x1ea203cc3eb0e35 0xfa4201409387de 0x3261f68418816b 0xbca06dc00d09c1))))) (q (q (q (q (w 0x38406840eb8796 0x3de00880f681a3 0x282080c3ed0375 0x68c40a40a187e2) (w 0x41e1f483208207 0xf5a09bc3ed087d 0xbc174413b87de 0x960aa8024805f)) (q (w 0x1da0a6c3ef068d 0xccc13a40778102 0x107c230808184da 0xfb4101415580be) (w 0x1b61df806c82bb 0xc920b0c3eb0385 0x16431f41a387da 0x55e0ab85b08377))) (q (q (w 0x1d420e1c6590191 0x55a0e6c3d9057a 0xf74117824f056e 0xa5c03981cd0c7a) (w 0x19f4020807f074a 0x18f430983c10026 0x1f74050801e8027 0x1f1c00486f106ca)) (q (w 0x93c0ab822f00e2 0x4c02083c10c7e 0x11240c640138c7a 0x19e41db4071885a) (w 0xd14005418d849e 0x736088800b8416 0x16c07a41cf883a 0x64434b879e83a3)))) (q (q (q (w 0xfc28287590316 0x7461f6820b03a2 0x8413081110f3d 0x7ae1f6803f0e2a) (w 0x166c2f486450ad9 0x109422181eb02ee 0x3541f6859b0846 0x17ba0e8c0b703a2)) (q (w 0x744008842b039e 0x7461f383ed0416 0x7440f5c1bb0279 0x17fc3f685de83a3) (w 0x7440f5813d0bd6 0x7be0bb830e83a3 0x4421581cf007d 0xfe402141f18416))) (q (q (w 0x17405f82b1005a 0x21c04284110902 0x18fc0678445005b 0x4d4005814f03de) (w 0x146c13c804d02ee 0xf2413185050eae 0x16f42a8853306e6 0x82c09e83ed007e)) (q (w 0x7c406a811d03a2 0x111401681948087 0x2c0a781ef0c7e 0x98c13c8177026a) (w 0xfc16c804d0792 0x3cc29085070bd6 0x10c29b85c10ab2 0x4f408e81f101aa)))))) (q (q (q (q (q (w 0x1d42016c1d10416 0x62c3b2827902ce 0x82c08a810f04c2 0x8140e68043840a) (w 0x14cc0d1853680bb 0xf7409e805d034a 0x73c06a81d107be 0xb4102803f0086)) (q (w 0x1c54124800a805b 0x9840e640438ec2 0x82c38a80210eb2 0x16439587a28043) (w 0x5dc20e80d50bae 0x8c2cd813d0042 0x175a02ec02d0c7e 0x17a43ab81eb058e))) (q (q (w 0x166c02e800b0316 0x44431f80230bd6 0x840bb802d027a 0x1c2405c83528017) (w 0x1e7401b824f0efa 0x4d41a286970fd6 0x2c010820b018a 0x141407980f68017)) (q (w 0x1b429985e905b6 0x65c2cd808300b2 0x4f43d7820503e6 0x8c2f785eb0416) (w 0x86005802d0c7e 0x7b40d682810055 0x1e04105844b0016 0x8c01081270aa6)))) (q (q (q (w 0xae016820b0c7e 0x17bc2f5860908b5 0xb4005863f0046 0xc541c381a080bb) (w 0x113425d83cf014a 0x12bc26f869d0556 0x1b611d83bf0cd6 0x1b4220805902e9)) (q (w 0x14cc21a85e9028a 0x7542cd805d0722 0x34003820b068a 0x4f4092811d0056) (w 0x18fc01185ef0bd6 0x176005802d0042 0x17bc09e80590fa1 0x8c2f4801101aa))) (q (q (w 0x174016800b0c7e 0x12f43ab84a48023 0x5cc29986170722 0x17a40bb80590022) (w 0x17ac2f7805d0086 0x474092863f0046 0xac003800d0042 0xd1409e802d0016)) (q (w 0x35c28d40078416 0xc7c320400b900e 0x2242c14011846a 0x2c42cb40218a32) (w 0x1d3c3ff40238b8e 0x1d3c1b6402b81aa 0xe6a015c0d50056 0x178a016c2eb035e))))) (q (q (q (q (w 0x175430381490ec6 0xf6c31a82788087 0x175c03285c880bb 0x172420a85ea80cb) (w 0x296213806680db 0x2d205cc40f00cd 0x1bc2067c41f0926 0x1d5a06bc60f02d2)) (q (w 0x175207bc0bf0e0a 0x1642e8410f8612 0x4961d284788223 0x17ca087c10f0b8d) (w 0x1ca09ac5db078e 0xf74307822f0392 0x4c0d5807f0082 0x11a41e080090c7a))) (q (q (w 0x7c3e380c9093a 0x104092803c8027 0x183a01ec63d0782 0xf0402080738012) (w 0x1f740098157049e 0x18f40208009007a 0x16a2009c01f0782 0x168a00fc5b305ae)) (q (w 0xb4c265403d85ae 0xfea020c0610c32 0x4c41e9862b02b2 0x2fa03fc27504e6) (w 0x2c42954125854e 0x1e3c2c140a38146 0x5260c1837e827b 0x8a411581a70271)))) (q (q (q (w 0x11840eb83388273 0x76407782e705fa 0x1a20abc235028a 0xba42f74069854a) (w 0x4020acc59b0bd6 0xde40b041018306 0xe620b0c2670572 0x1fbc3c641678306)) (q (w 0x62e11a838482d3 0x1d41cb82eb0879 0x2243534195874a 0x6560ca860e8343) (w 0x17b204ac6650129 0x22419441a58686 0x141e085d30302 0x148c003858f0aee))) (q (q (w 0x2241964181834a 0xc141698472834b 0x196420380d304de 0x68c30241a7837a) (w 0x3c400283c10ba6 0x17b40c085b50a46 0x94410a81e8800b 0x3c609f84510112)) (q (w 0x1d7a0c0c0070ac9 0xc1c2a041ab86ca 0xfb429041ad860a 0x13cc217850c835f) (w 0xfb42c241c98e4e 0x6bc28d41cd8b1a 0x177c1f685d6835f 0x1fd41f6872c839f))))))) (q (q (q (q (q (q (w 0xfb428341d18c7e 0x18fc0e8804b0a0a 0x17a41f685fe8097 0x1d441d1860e83af) (w 0x93c1ba86790e46 0x5041998007007e 0x341ea41d183a2 0x14ec1ba8723036a)) (q (w 0x360828333000e 0x1084335821f0ff5 0x28c044816b00fa 0x3cc06a81cf035e) (w 0x6cc10787f904f6 0xf740e68105001a 0x65c0e88333000e 0x1942006c03f02ee))) (q (q (w 0xd540c6807d8766 0x1c10880730366 0x341998279038a 0x9943b5400d807e) (w 0x6cc03d83a500ea 0xfc1278261087a 0x340e38333000e 0x1ce12783a8801b)) (q (w 0x1ee199821104f1 0x168c0a7819900e1 0x1c607e85f50fc2 0xd840ce82a90b91) (w 0x5ec2f285bd0b36 0x12bc03883ed06ee 0x47c090805f0842 0x22418082b50852)))) (q (q (q (w 0xf7c1ee80f500b6 0x75c06a81d104da 0x6bc1998007039a 0xdd403d81f704fa) (w 0x1d4202dc33304f2 0x67c00286850356 0x12c22984fd096a 0x16c07980890602)) (q (w 0x3540fb800d07be 0x1c0e681d704fa 0x12e1998279035e 0x12c3ce807d0751) (w 0x12e006833304f2 0x166a02dc70f0f39 0x14ca038c5a307da 0x73a03dc53707da))) (q (q (w 0x14038819f0662 0x1c0eb81cd020a 0x5dc0b884410cd6 0x34025805b03a2) (w 0x1e5a025c03f0666 0x1e7a02dc6850696 0xb2203ec7e107da 0x67c10c8459084e)) (q (w 0x1f4108805b000a 0x734038807b035e 0x340e8800707ba 0x984131824f045e) (w 0xccc025803f04ba 0x1640d487b1001b 0x24378400d801a 0x36006863e807f))))) (q (q (q (q (w 0x3402c80a50379 0x17541dd85ce8097 0x37c07181c880b7 0x86a038c0d5100e) (w 0x63203dc0b1046a 0x1fec399818f0322 0x28e1ca800480fb 0xbb2052c00d04ed)) (q (w 0x3430c40f58706 0x186006806081fb 0xdfa082c3a50009 0x341be414f801a) (w 0x63600683ce82f7 0x2ea04bc00d012d 0x341e840bb801a 0x67600682728333))) (q (q (w 0x34a066c00d0199 0x1bc400240d3801a 0x6a600686cc833f 0x3ba0d5c00d0dad) (w 0x3409f40ef801a 0x57e006815e827f 0x6f20c9c00d0325 0x3410341af801a)) (q (w 0x6d600682508367 0x120dec00d04dd 0x1a1400241c5874e 0x7263888004838f) (w 0x1bea0e6c7510009 0x1e5c00241cf8706 0x75e00687aa83a3 0x120f5c00d05e9)))) (q (q (q (w 0x3408441ed8c1e 0x7be006834c8213 0x1a1a0f8c00d0651 0x3419541f3801a) (w 0x80e006832e83eb 0x13a102c00d056d 0x24002404f801a 0x81e1e180048013)) (q (w 0x4b2104c3f70009 0xe0c19b412d801a 0x83600683988417 0x120a9c00d02a5) (w 0x34068407580ea 0x83e00682ce81a3 0x1200bc0170009 0xe0c1e040c7818e))) (q (q (w 0x2e600680b88423 0x1206bc0d70009 0x3418641398272 0x85e00684d8842b) (w 0x12020c00d0081 0x3402e402d805a 0x1fe006807e80bb 0x12008c0110009)) (q (w 0x340b34195832a 0x586006816082cf 0x5220d3c00d034d 0x340ab4149801a) (w 0x3c600680f082af 0x12006c00d097d 0x5642d64005807e 0x5660fe8214807f)))))) (q (q (q (q (q (w 0x23e0a7808f02f5 0x124c33185750b15 0x160c185858100c2 0x14a4288858501da) (w 0x86624980fc81db 0x83a110c6fd0a21 0x632107c367054e 0x4e2111c46309be)) (q (w 0x25a09cc0f3049a 0x25a112c4670cb2 0x1a640bd42298926 0x8c6049818308ca) (w 0x91a11dc2d70b19 0x4040ad8133037e 0xb5c1b8825f0126 0x125c34c849d08d2))) (q (q (w 0x8ec2c241338192 0x1efc2c0423b8b02 0x8ec07e849d0c5e 0x1614110857b0b06) (w 0x1a6402e423b8ac6 0x32409984970afa 0x88429f858705ae 0xecc2c085910426)) (q (w 0x16142b1858d0df2 0xc5c11d8259016e 0x176370859101da 0x13ec0e7871f0efd) (w 0x11b40bb81850afa 0x125c2c58699094a 0x16342c082d70192 0x158c2c280ed0442)))) (q (q (q (w 0x54a02ec05d079a 0x137c0c940b78106 0x11fc0d940ed8976 0x5de18186ac8267) (w 0x11b411786790bf9 0x125c23486990126 0x17cc01d80c9093a 0x1d0c2f385cd05ae)) (q (w 0x17dc08b81190226 0x98c18d403b8c7e 0xec14a86790cee 0x34c071851c839f) (w 0x44c0e785610612 0x4d42ed8119022e 0xa9c04a80ba826b 0x176c2f982d70612))) (q (q (w 0xeb42fd82e30b9a 0xec003858907c2 0x45c08981cf0ac2 0x179c2fb81350232) (w 0x129424c82688077 0xec14b409585c2 0x3e01d800e8177 0x129a089c03b0a79)) (q (w 0xec3c841178076 0x4ae01d812a8233 0x4e203bc03b00ed 0x13407b403b8076) (w 0x702026c5c90a0a 0x3b410a81eb05e2 0xaf405d40ed881a 0x26a07bc1ed039a))))) (q (q (q (q (w 0x1a6159809900d2 0x2660f281db0419 0x1c242d384750125 0x4d60a081450b2a) (w 0xd8c09cc3c70b75 0x19c2e2809f026a 0x12bc21384610d92 0xa1422084450c2e)) (q (w 0xa8408b41358512 0x8ac11686df04ae 0x47404180990afe 0x5520e0c7090b4e) (w 0x1c242d381c108ea 0xa1405e85ba82ab 0x19c210868d050e 0x55205ec139013e))) (q (q (w 0x16540b980bd0272 0x4d40b881410c8a 0x5ec0f28002817b 0x18bc25e819300be) (w 0x1b2425a84e9095e 0x2f42e283670776 0xa24142813502e6 0x2f6147828b051a)) (q (w 0xa1414181330185 0xa1414180c28267 0xd741b28004826b 0xa1409a847d095e) (w 0x16fa09cc5b90512 0xa1423e84af0d92 0x16e20aac5c10512 0x4ca09ac155026a)))) (q (q (q (w 0x4e42df41338026 0x16e409983e1075a 0x4ce2b381350b8a 0x169c07481830179) (w 0x16f4099857f000e 0x16fc2dc80590b82 0x2bc03340bd8ace 0x2143b8413380a6)) (q (w 0xd414d4135817a 0x2e4035801d053e 0x1640db813702ba 0x6d201ac0bd05ae) (w 0x292035c51b0112 0x75a09cc0670c16 0x38607081a50c16 0x2fe05f86890431))) (q (q (w 0x3e404c85870259 0x4fc0f8805902e6 0x55605e81b30886 0x2f402f863b0031) (w 0x4cc23b81ac82bb 0x6f4069842705a6 0x812069c0bd035e 0x93c12c85b30f9e)) (q (w 0x81c2c680f7045e 0x38c07241718a42 0x81c290863f0bd6 0x38c05a41938ba2) (w 0x64c20f84930bd6 0x177c29081710c0e 0x64e05a860682e3 0x107c117849301ee)))))))))) (q (q (q (q (w 0x14842ef80e501c2 0x1f542d985d10b1a 0x2cc01d41b38c7e 0x1fb405f8537008e) (w 0xa9c0d9811101c6 0x14840b885df0bfe 0x64a023c5d10c7e 0x107c117849303da)) (q (w 0x163429080e501c2 0x17ac2ef85b301d2 0x1e2059c0090c7e 0x81205fc309044a) (w 0x3862d1844f046a 0x39600c81330269 0x8bc13182050b65 0x2d4181860703da))) (q (q (w 0x107c29b849300c2 0x38c044801903de 0x2f41fe40e98a42 0x6ce05e83fe8327) (w 0x11ca0dbc0bd08e1 0x2f41f941c1817a 0x79605e86d2839f 0xc20f5c0bd0581)) (q (w 0x2f40174031817a 0x2a605e80a8805f 0x6a096c0bd0259 0x2f406e401b817a) (w 0x2b605e80ac81bb 0x69a020c0bd0081 0x2f40d641a7817a 0x1a605e8068835b)))) (w 0x11a40ce81f70ef5 0x18e42d98061093a 0x8bc12c8245049e 0xbd820a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282282671080404632232341659680),(1,3874194599633979097127),(2,16980476018),(3,1581239),(4,1810546),(5,1277985),(6,302077016844076552413734240282),(7,98967590600843),(8,37783138157505163483897870),(9,123),(11,102816619053134),(12,157232310468630),(13,124836680667673518697365536),(15,105559626489920),(16,12214550551),(17,12482887707),(18,60486364449180741304786930597185806368),(21,11812544545),(22,124257364500594),(23,2535581007247792759326507889188896),(24,411077715827796721407849408258558233034758),(25,294664187425371560069514461218),(26,34156028657261350909919264),(27,102816619585687),(28,105558351159343),(29,7121285471904203939954),(30,837722862441324602),(31,76169411023180350794096672),(32,123323420671525002857275424),(33,183635354288142),(34,62871226962398280093360264),(35,842273193527738465),(37,4501537022175023988762),(38,1504281447963033674),(39,29319845682389375690997777),(45,16912441422),(46,12214755382),(47,157232310435854),(48,193520556802080),(49,32342123342444148608417806),(50,432389546840375310),(51,157232310468622),(52,3122240456194974080037490165967386910644060166),(53,4501537031521409695770),(54,3542067626917493030944),(55,6510297169),(56,12952805409),(57,1139516821147631788),(58,139103389237362),(59,12550856873),(60,11806479192865622130720),(61,94905289075256004283162674),(62,76471679344582990785536015),(63,528181378281776873853403463729148384788512),(64,1441187618913386528),(71,911158025053197449290488053794),(73,11806425149670160719904),(74,309519165923789312967666040849),(75,1585320401323032608),(76,36874635822700142472200215),(78,50180385222982426264936842372453842978),(80,279807093454649707523289243680),(81,134155586912370),(82,1441187618644951072),(83,106114214789265),(84,1751932692922064902),(86,20273120507665084499248999551000133664),(89,864791191664590927),(90,1585335794821455904),(91,1072111384775679615552410804238),(92,436893146467745806),(93,204),(94,76471531802120967508729888),(95,309514329630138468605683499040),(96,1504246261309030414),(97,1504245711217672239),(98,102816686727334),(99,842273745968218226),(100,1585329197751590944),(102,549504027872903182),(103,1292601819042373664),(104,292764215570276366),(105,20273120507670525624758029206790864919),(107,139102986281074),(108,3579082717203525926944),(109,1139513522344116371),(110,11145265864738596000707938603086785953202339659782),(111,1179681),(112,6862751806950388195353),(114,1012721393689206735333021138969),(115,109412398870107956041179215),(116,4206362105296464568346),(117,3357676757270472687630),(118,170161456581011569414705721242754954313760),(119,27716960374),(120,302093035148079938796637126681),(122,14161166451),(123,16980082802),(126,193520556703776),(128,34155991763773754454695968),(129,14020660470201740542012),(130,16980549746),(131,4612235522459622965277),(132,1657522582549143597),(133,14905419600110310195234),(134,95117554827398),(135,138544975421518),(136,7516577807),(137,16980353181),(139,98968060395688),(140,98967590625448),(141,23757471843),(145,279806791223253364956077490202),(146,12322906976431257542670),(149,9334894775043940892811),(150,1072086299564922611997169942542),(153,1288079526508888075),(154,1841990940970115082),(155,4169401053256077279254),(156,2398328957551801221134),(157,1441214007528095776),(158,102266795638811),(159,28992028790),(164,13577312604387119996975),(166,34155991687204313848209440),(167,1657386792527724592),(169,1072111387911702669827462397966),(170,450647050891164087756475719712),(171,309521886006739313103517122607),(172,36876591222614550101884953),(174,122414291183444772698456086),(175,28186722422),(176,2535603293493525515472446561935392),(179,36876591438790081061969952),(180,9335151504413634830508),(181,1771099123350495248398),(182,16980025523),(183,11142342363015744405542),(184,102813397827696),(187,12987503185538090393632),(189,1657386792527921200),(192,12281446446),(197,710615365872289090911743508506),(198,14020088513050675347516),(201,1823976541990764550),(202,9335070435771581644914),(204,14020088513050675216444),(206,1441187618913452064),(207,139104060407922),(208,10551947470167238508569),(209,4501537040870077489184),(210,10551893424772149936153),(211,1010195948648250565198126637088),(212,436893146467745814),(213,36875816580977688481890330),(214,14315123814493904920648),(215,28723593334),(216,950361788171845811),(217,1841990940500246534),(218,549504027872935958),(219,1824012830304206920),(221,647183),(222,549504032235454496),(224,1837523629186318408),(225,1932106369059119136),(226,124257364779122),(227,139103388975218),(228,842274297670320242),(230,139104060145778),(231,1751918947952836614),(232,139103791677554),(233,11806479192865622065184),(235,1441187618913443865),(236,309520977762821076142776508458),(238,1072092041962597307233769701408),(242,1824007879146037254),(245,14942425704640249831496),(246,139102986403954),(247,53332421091350),(248,4501537022175023988758),(249,19647258394225192422604814),(250,531474787768467478),(257,36875816580977688482234400),(258,292766964819116057),(260,6936818045460960821362),(261,127556637737075),(263,309519165923762285324668370958),(264,1007731),(267,34156139261156903793066016),(273,11843372712352948256828),(276,1855536378965262368),(280,34156139369243294849949728),(283,11585118260682304167978),(288,1134992875521056829),(289,117270416639030957860732957),(290,1139514622124294256),(303,11806425149669892284448),(328,14094360711),(329,100062068351030),(341,11585037196439035723823),(342,36876591366732486956941337),(346,1734183115005916004366),(354,12987043818376098553888),(357,37783285803524145505853482),(392,36876591438790081330405408),(393,35969712453515984687718432),(396,1288131751163723798),(401,37782510941179011878092822),(403,1288079525166710798),(406,1288072927291637782),(408,11585037213481465954351),(423,14020088509750865256508),(425,14094229654),(428,197919140020264),(437,11843219566322291957792),(442,16980082869),(448,102816619479187),(452,111225787599529900205940815),(455,279807093454708262015361998880),(457,176478126473281),(471,213862998491190),(482,12483256435),(498,294649376460740778028737757198),(509,14315123789751604543522),(512,15089887040847405711394),(516,3547451),(521,7121235940555579719776),(523,3514649),(525,12322861940434916655118),(527,3383583),(531,3514655),(534,14647165183078376472610),(536,215512265932854),(545,3481903),(547,3547439),(551,12483166235),(552,3547447),(554,7121217923957510086752),(555,1572897),(559,80273610948720),(564,3547457),(565,3187043),(567,224308358955062),(575,3481935),(579,2842945),(589,3219811),(591,563014831117656096),(592,4612217496515839131680),(599,3416427),(612,3449203),(617,14161502355),(623,3416445),(627,16912326752),(628,3383659),(631,123617277192009961460531234),(633,106114483200145),(634,34154552733070276633559054),(641,309519165923766794971609792538),(647,4169450606599229530144),(675,864771402066083904),(677,80273610948686),(683,37782879876059934501347342),(685,34155733486838173957218329),(697,309514329630138468605683433504),(768,1139514622124294240),(778,102261024579611),(779,3383599),(781,193520556703809),(782,2892063),(786,96718234826095207838384153),(789,940931148534693687421135396896),(791,3547423),(798,1523835),(799,46),(800,10551974509357860085774),(807,1288082823433101326),(809,2629947),(812,3514721),(816,3121473),(817,3383643),(819,16912957563),(821,3416379),(831,1139516821147631770),(836,3383631),(844,3481969),(851,1288079525166710806),(852,869297544030847121),(868,13356005721448725102666),(869,12765709902292852490266),(876,122105197422654854925770786),(878,13577312604388730871887),(889,1135009369000632363),(907,16376463417),(912,139102986395829),(914,842273746773524627),(915,106114214764689),(919,139104597016732),(921,9664061455),(928,105557411618831),(938,106115422920864),(956,101167352037511),(963,102816686727315),(966,1099005867662516396),(969,98967590600782),(972,7181434955),(975,98967590600800),(982,197919140020263),(984,6442835983),(991,10551947481162623344672),(998,104576695564622343550132250),(1002,105560633253921),(1008,98967590600816),(1009,138545579434077),(1012,12765628837499559862301),(1014,3948040130970779885582),(1016,139104597057717),(1021,102258474082319),(1025,102266796204086),(1030,16912326734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x44c05e81050e5d 0x2f630380bd03da 0x1b641d781df02b9 0x20403f862b033a) (w 0x18fc1de85590bea 0x92c1a5878c840f 0x6641ce82070b66 0x11a0ccc3bd045e)) (q (w 0x2cc2e84047800e 0x16cc10382410412 0xf340b88199008e 0xa9c2ff40b38612) (w 0x14dc01d85b28333 0x128c235824309de 0xd8c08c811b0252 0x15642fa81410296))) (q (q (w 0x141c27485ff0456 0xc241de8199009e 0x8bc365809f0c7e 0xb8c051839d069e) (w 0x117c2e881990406 0x2cc0e2802d02e2 0x11a418483bd093e 0x124c331849d0c5e)) (q (w 0x2f405a849509be 0xee02385ea805b 0x17ac01687d50bd5 0x8a2016c5df0076) (w 0x2bc034403b883e 0x193c03080fd002a 0x109c32c809b0032 0x5604480e3082e)))) (q (q (q (w 0xee184803b064d 0x6ca023c1b3034d 0x3340da80570156 0x14fc2c381a7026a) (w 0x13e0d784270266 0x302034c0850325 0x164a04dc41b00de 0x18fa051c5ab0162)) (q (w 0x13cc20940af8306 0xae015807101aa 0xac0c8818f08a9 0x37c005807101aa) (w 0x1ec4032400b88ae 0x60c096813e8057 0x18fc005813680cb 0x1c2c580890b9e))) (q (q (w 0x6d2038c5ff0a3e 0x8d40ac40b38156 0x1c603885e8817b 0x175a06ac49f0a49) (w 0x3e40ba40df8c2a 0x8d407640e381f6 0x166c3e685a081db 0x12e025863e8233)) (q (w 0x4a60ea80010c7d 0x4de0858305036d 0x5660ff84010081 0x624029805701b9) (w 0x14e05680cd030e 0x2b619e833f0db9 0x17a06ec18b0031 0x5bc2ac4171811a))))) (q (q (q (q (w 0x17641fd416f81f2 0x672054c0b10152 0x21c034418f8446 0xd0419f818c80d3) (w 0x6f406f806a810f 0x4b2035c05d075a 0xcc2096c44701c6 0x1084075866b0716)) (q (w 0x17fc08887bf054e 0x92075c5d10b46 0x7fc047842d096e 0x1a6423081430402) (w 0x109420f816b0272 0x146c19382d10306 0x17242eb80df0bd6 0x1ec42cd85510bca))) (q (q (w 0x3ae075806e82d7 0x2140e781ad00c1 0x15420f86590d4e 0x4e4230846700a2) (w 0x165c2a480230a2e 0xb7c0c1825f0b96 0x50c09b413985ae 0x6aa006c00d01b2)) (q (w 0x10040e082e5060a 0x8040ff800d0466 0x152401185170272 0xb7c0c185cb0b2e) (w 0x12a006c2d705ba 0x3422785d101d6 0x18fc0b5863d00de 0x113c08880b8801b)))) (q (q (q (w 0x27425c80248047 0x1442a48517026a 0x56c09687fb00b2 0x24c0a4833d037e) (w 0x8c0c1810104be 0x1a6418c80bb055e 0x125c23484470c5e 0xaa011c61b093a)) (q (w 0x75431f802301be 0x9431e806a804b 0xdac31f400d801a 0x17bc2f582350276) (w 0x962cd85c90bae 0xea015c1890149 0xe4c09d403b8376 0x7e4054404b846a))) (q (q (w 0xf601e859680d7 0x75431f80010bfd 0xd5c38b409d8ba2 0x18fc11782310272) (w 0x2400281ed06ca 0x1bc01e809d020a 0x175c00085e8813b 0x60ea859b0b92)) (q (w 0x18fc000809d0045 0x81428b400183aa 0xb5c00481ed045e 0x1bc01e80b101d2) (w 0x81428d40238526 0x37c2c280f7045e 0x7f400a84b2813b 0xd94289833506ba)))))) (q (q (q (q (q (w 0x18f40048005032a 0xa9c2bd85430b3a 0x162d085990b2e 0x5440dc85870065) (w 0x86c09881df01f6 0x1024040819d043a 0x186c0d4849d08d2 0x240f6822f037a)) (q (w 0x16002863d0162 0x1464117839303ad 0x142c1800903da 0x6000809d0046) (w 0x181c31f81110021 0x18fc01785ce800b 0x1416b85cb0baa 0x1682008c06f007a))) (q (q (w 0x124c08d84e901ce 0xc2421880970936 0x16942cb85a30942 0xec301402383aa) (w 0x2bc2b9402f8252 0xcc01785d48067 0x177a002c023000a 0x142cc85e30096)) (q (w 0x3400080250022 0x1b2c2438078800b 0x190435382c303be 0xb5c303849f0316) (w 0x198403c40118162 0x62c35381df0206 0x5842ea82350162 0x442e885d5021e)))) (q (q (q (w 0x46149806f007a 0x1fa011c1fb0055 0x73c254810b0212 0x96055862b03ca) (w 0x462015c05702e1 0x4cc011802b004a 0x18bc331869909be 0x124c24b849508d2)) (q (w 0x15ec1848097093a 0x150c2d285970b46 0x140c2c540258b3a 0x16042c682350612) (w 0xc8a017c0b10b22 0xce25080bf03be 0x149201dc0b10351 0xbc019803b0112))) (q (q (w 0x18f40008011004a 0x1e4015806a804b 0x186c24e84690c5e 0x85c0c4818701ba) (w 0x18f402985dd06ce 0x8d42ef85d90a9a 0x178c2c180210b32 0x18f400880250b8e)) (q (w 0x46002800d0002 0x96353818b03e9 0x78c03c865300f5 0x942f480ed03be) (w 0x37c2f785eb0b0a 0x166c2a885e50bae 0x3400080050022 0xdbc3c940018c7a))))) (q (q (q (q (w 0x157a002c37507b6 0x3ec07f85550596 0x8dc11c80a8801b 0x47c021821f0556) (w 0x11fc07c81e10242 0x108421282b50cd6 0x461968059028a 0x9607e80b500dd)) (q (w 0x18f403880110c7d 0x175406786a68023 0x4600885c70b92 0x6540f680d702d1) (w 0x48a017c007020a 0x149429080b10612 0x1c400380210a36 0xbc00880890a2e))) (q (q (w 0xc6431f40118012 0x2d424e862f0067 0x2401785a50b32 0x224289403b8b36) (w 0x109c019403b8076 0x146a019c63d035e 0xcc044802101aa 0x24017803b0022)) (q (w 0x3942884011800e 0x11bc0178591019e 0x4f42c085830012 0x1c2c280070a7e) (w 0x13c28840098022 0x16142c185810012 0x2600380111006 0x6bc21387bf0c7d)))) (q (q (q (w 0x8440038021075a 0xeb401980890a2e 0x2cc02340118012 0x109c09985430b3a) (w 0x165c01580d3035e 0x16742a1859b0b32 0xeb40d784270022 0x2402e80090422)) (q (w 0xa641054009800e 0x2600580088023 0x1d2015c1850129 0xe32017c1c70362) (w 0x75a019c3410676 0x118429281fd01e2 0x60c0bd403b81de 0x240008592807b))) (q (q (w 0x4608e8010808f 0x124c2d680c90b51 0xf1400485b301de 0x12e0058001075a) (w 0x13e1b3823f011d 0x7540e3816d005d 0x5dc0cf402f8096 0x28423383650cb2)) (q (w 0xd941c740538126 0x8bc0f681cd0606 0x12f4047405380a6 0xc4407781f9047e) (w 0x11a02bc18302ce 0x28c05c40478016 0x18fc000801f0e82 0x514036406b8012))))))) (q (q (q (q (q (q (w 0x7dc03585ad0bd2 0x12c004834b03a2 0x2c31f802f008e 0x2d430e81a0805f) (w 0x16dc2d685150b56 0x2c0048047005e 0x199c01d804680d7 0x1f8a01dc02f00d6)) (q (w 0x21c006816101da 0x148411a80ef09ba 0x1ac01d80bd0096 0x360178667008e) (w 0xee03580e10a41 0x77424e80c90ba9 0x1ac0c1802f0de6 0x1772006c00d0c7e))) (q (q (w 0x118420f851f0342 0x60c00681d302ae 0x1ac0178667008e 0xec303400d8c7e) (w 0x762006c00d005e 0x17a42f78183028a 0x18fc00685eb007e 0x1ac01780470012)) (q (w 0x6fc027400d8016 0x24000857c805f 0x44060400d801a 0x18c2d5401182e6) (w 0xee00485a90146 0xea01ac0350a1d 0x16c400f81810e82 0x400680090b5a)))) (q (q (q (w 0x41c2ea40018016 0x2004c5c90a5e 0x934000400d8426 0xfe11380008077) (w 0x2023c22b0001 0x93c000404b84b2 0x18e0a58000809f 0x2035c4d30001)) (q (w 0x714000406d8e42 0x1d6392800080df 0x203cc1c90001 0x1aa4000407b8c02) (w 0x21e095800080ff 0x2047c7870001 0x36c00040938702 0x5e00b8000812b))) (q (q (w 0x203bc0770001 0xdc0004097818a 0x2760638000806f 0x1f2050c67f0001) (w 0x1d54000400d801a 0x1ce039800080fb 0x2051c2450001 0x2b42e54001805a)) (q (w 0x1c9c2798116805b 0x66c0fc81e68153 0x1cc0e587f08157 0x1fc3c94073822a) (w 0x5bc2a2407f814e 0x7e401840a781f6 0x97c18880230132 0x172c2d485d10072))))) (q (q (q (q (w 0x16402a81b50116 0x111c05380ef08c2 0x4240854031827e 0x5742e340998952) (w 0xc4401181f90132 0x172c2d485d104be 0x3bc25e846100b2 0x4fc22380a70c5e)) (q (w 0xc40658211075a 0x8e10883ad0c7e 0x640cb809f0141 0x145c0fb808903d2) (w 0x18bc228800d04f2 0x8c027813f00e6 0xeb4108863f00b2 0x3340448514801b))) (q (q (w 0x17d436c4019875a 0x64c00c81830156 0x11440ba8173028e 0x38c066808d0116) (w 0x18fc1d6813f088e 0x6412f85208047 0x3bc230802303b6 0xeb431f80cd0112)) (q (w 0x1942d840198422 0x38c00c85ff0be2 0x8441d6813f088e 0x34c28d40198c7e) (w 0x65c01980210a2e 0x19c04f80190142 0x18bc264808901c6 0x4fc0af80cd088e)))) (q (q (q (w 0x341d682110c7e 0x1a24008400d80ba 0x53423083570c2e 0x146a008c18304be) (w 0x33404485210346 0x22428b83ad0422 0x6610883ad019a 0x22010c07d00fd)) (q (w 0x15c3a0802101e6 0x4442a485d5101a 0x3400c873300b2 0x17410883ad0c7e) (w 0x4fc05b81f08013 0x7dc1f2400d80b2 0x24403a808f023a 0x8e09285aa8033))) (q (q (w 0xc600385b10906 0xa743bc83b50415 0x2540438547024e 0xc43178067013e) (w 0x16b400f8077000e 0xc600385a90e82 0xfa019c36f07b5 0xbe4086803700c6)) (q (w 0x30c14c80f50522 0x1ec1ba879f0f32 0x120c24e80c90bd2 0x844006801900ee) (w 0x3631f80590306 0x18bc0a980830659 0x18fc0c18059001a 0x14025852e801b)))))) (q (q (q (q (q (w 0x2ec03083030616 0x60c096849d0b8e 0x662e5863f00ee 0x1b40028165001d) (w 0xc0c2a58027008a 0x3f40308291059a 0x172400380bb01ea 0x24a002c00900ee)) (q (w 0x3e048806b06a6 0x2640c9808502b9 0x4ec12f81bf0402 0x125c234862f0d32) (w 0x171c0078005093a 0x124399805100aa 0x15242e485170032 0x24018800d0b96))) (q (q (w 0xcc05d40058c7e 0x123c3f485370226 0x362ef85ff0ba2 0x27c1ed8163008d) (w 0x18bc29b80670226 0x17442ef800d0fda 0x28c1ba87e10bfe 0x18fc088800900ee)) (q (w 0xd2002c0050bd6 0x15142d885ad06ce 0x1112006c0070b6e 0x25c08e81730386) (w 0x16416b801103ee 0xbc27a400f8306 0x63a008c18303e6 0xe7c25581f709de)))) (q (q (q (w 0xc3d6812f012e 0xb541688011023a 0x4b42638149007a 0x179427385e90bde) (w 0x340c1800f0aa2 0xe02c821103aa 0x17542e4849d0049 0x3e32c8024801b)) (q (w 0x4ec12f802f098a 0x17542a4800d08d2 0x18fc00380390b52 0x2400185cf0b92) (w 0x102001c0050c7e 0x177a006c5eb0bea 0x13bc20083a1069e 0x17d424e84e5001a))) (q (q (w 0x5e42f586070ab2 0x18fc00385b302fa 0x26c00e81e48023 0x3424986890bbe) (w 0x19c11e84ef0db2 0x11a4317819d00be 0x17442ac85f50022 0x16cc0be85eb0c0e)) (q (w 0x17a008c63f000e 0x1b6424e862f00d2 0xa429081ff02b2 0x25c047812708be) (w 0x5e40be801103ee 0x17442ac85f50c7e 0x17ac00385b30c0e 0x13bc10085208023))))) (q (q (q (q (w 0x6c2308081014a 0x44096849d001a 0x17442ac85f50c7e 0x44400385b30c0e) (w 0x18fc00480050006 0x27c04e40038016 0x18fc19680670106 0x18fc02c8003002e)) (q (w 0x1602002c003002e 0x8a004c51703fa 0x1d04006c5b1003e 0x15f40d2842508fe) (w 0x16b431f85150b52 0x3442c2401188ae 0x40c180530a36 0x6631f80590006))) (q (q (w 0x189423380150b8d 0x172428b85810012 0x400c85cb0a92 0x4422b80030c7e) (w 0x18fc00981548013 0x160402d82ac802b 0x5600a85c90a2e 0xc00a81830001)) (q (w 0x83c2c140158c7e 0x162c2c885850526 0xc00081830626 0x5600a863f00b2) (w 0x4312800f08cd 0x4422b80030c7e 0x160428b85d50b92 0x240088457002a)))) (q (q (q (w 0x7dc08e80788013 0x18fc0c1825f02e6 0x342d6400f8006 0xc00b863f00b2) (w 0x115c002842508fe 0x3c000400d8012 0x5c31f8059001a 0x118421284430006)) (q (w 0x2422b8005083e 0x13c00180f6800b 0x5fc1ac4009800a 0xb140f5814f0952) (w 0x156c01682d70712 0x107c24984250d32 0x361b38089065a 0x1bc01d80a9007d))) (q (q (w 0x155c19a81410a66 0x175c02686c906c2 0x10c1b3800d0f32 0x240008013027e) (w 0x12bc31780590006 0xcb4212847f0842 0x1403880890c7e 0x3cc0f7852e8003)) (q (w 0x171c01585010042 0x17242ea80890c7e 0x174400485cf000a 0x142c01a40018002) (w 0x14841b3851b0c7e 0x428b85250a3e 0xd431f40018012 0x16341b385850a7e)))))))) (q (w 0x42c085910b16 0x2c0028009000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h79 h95 h97 h107 h108 h109 h115 h119 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1411,Z3328,(R Z4159 u117 117)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R Z1658 u128 128),Z3686,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2302,(R Z3906 u103 103),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1190,(R Z2884 u55 55),(R Z4038 u103 103),Z1190⟩⟩,⟨⟨(R u65 Z127 65),Z1478,Z3462,(R u65 Z127 65)⟩,⟨(R u15 Z621 15),(R u34 Z1803 34),Z3767,(R u15 Z621 15)⟩,⟨Z934,(R u63 Z2390 63),(R (R Z3936 u76 76) u120 120),Z934⟩,⟨Z1259,Z2972,(R Z4060 u117 117),Z1259⟩⟩,⟨⟨(R Z270 u2 2),Z1516,Z3538,(R Z270 u2 2)⟩,⟨Z713,(R u98 Z1950 98),Z3829,Z713⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),Z3984,Z1023⟩,⟨(R u18 Z1303 18),(R u63 Z3135 63),(R Z4095 u120 120),(R u18 Z1303 18)⟩⟩,⟨⟨Z402,Z1541,Z3614,Z402⟩,⟨(R u15 Z783 15),Z2031,Z3875,(R u15 Z783 15)⟩,⟨(R u82 Z1107 82),(R Z2724 u55 55),Z4016,(R u82 Z1107 82)⟩,⟨Z1356,(R u63 Z3237 63),(R Z4130 u109 109),Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1425,Z3339,(R u65 Z25 65)⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1669 1) 34),Z3735,(R u15 Z518 15)⟩,⟨(R u18 Z890 18),Z2332,(R Z3918 u76 76),(R u18 Z890 18)⟩,⟨Z1200,Z2926,Z4043,Z1200⟩⟩,⟨⟨Z194,(R (R Z1496 u95 95) u125 125),Z3467,Z194⟩,⟨(R u15 Z630 15),Z1868,Z3799,(R u15 Z630 15)⟩,⟨Z970,(R u63 (R u15 Z2402 15) 63),Z3944,Z970⟩,⟨Z1273,(R u124 Z3004 124),(R Z4067 u103 103),Z1273⟩⟩,⟨⟨Z300,Z1527,Z3547,Z300⟩,⟨(R u15 Z726 15),(R Z1983 u55 55),Z3837,(R u15 Z726 15)⟩,⟨Z1044,(R u98 (R u82 Z2587 82) 98),(R Z3993 u103 103),Z1044⟩,⟨(R u82 Z1322 82),(R u63 Z3139 63),(R (R Z4105 u103 103) u112 112),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1551,Z3619,(R u1 Z411 1)⟩,⟨(R u15 Z787 15),(R Z2088 u43 43),Z3881,(R u15 Z787 15)⟩,⟨(R u82 Z1120 82),Z2757,(R (R Z4022 u87 87) u103 103),(R u82 Z1120 82)⟩,⟨(R Z1364 u31 31),(R u63 Z3267 63),(R (R Z4136 u112 112) u117 117),(R Z1364 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z1438 124),Z3397,(R u65 Z31 65)⟩,⟨(R u107 Z554 107),(R u34 Z1720 34),Z3756,(R u107 Z554 107)⟩,⟨(R u82 Z907 82),Z2343,(R Z3923 u76 76),(R u82 Z907 82)⟩,⟨Z1225,Z2948,Z4049,Z1225⟩⟩,⟨⟨(R u1 Z206 1),Z1501,Z3493,(R u1 Z206 1)⟩,⟨(R u15 Z634 15),(R u34 Z1912 34),Z3806,(R u15 Z634 15)⟩,⟨(R u18 Z981 18),(R Z2460 u44 44),(R Z3951 u109 109),(R u18 Z981 18)⟩,⟨Z1282,(R u124 (R u108 Z3111 108) 124),(R Z4074 u117 117),Z1282⟩⟩,⟨⟨(R u15 Z314 15),Z1532,Z3579,(R u15 Z314 15)⟩,⟨(R (R u15 Z749 15) u31 31),Z2014,Z3854,(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1077 18),(R u119 (R u115 Z2633 115) 119),(R Z3999 u112 112),(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z3200,(R (R Z4110 u103 103) u120 120),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1628 u31 31),Z3639,(R u65 Z443 65)⟩,⟨Z796,(R u34 Z2134 34),Z3885,Z796⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2800 u117 117) u120 120),(R Z4027 u87 87),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3274 63),(R Z4143 u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1469 u31 31),Z3439,(R u1 Z101 1)⟩,⟨(R Z588 u44 44),Z1746,Z3762,(R Z588 u44 44)⟩,⟨(R u82 Z914 82),(R (R (R Z2376 u106 106) u109 109) u112 112),(R (R Z3930 u76 76) u109 109),(R u82 Z914 82)⟩,⟨Z1236,(R (R Z2961 u123 123) u125 125),(R Z4055 u109 109),Z1236⟩⟩,⟨⟨(R u65 Z226 65),Z1509,Z3500,(R u65 Z226 65)⟩,⟨Z694,(R u98 Z1942 98),Z3817,Z694⟩,⟨(R u82 Z1007 82),(R (R Z2539 u97 97) u117 117),Z3960,(R u82 Z1007 82)⟩,⟨(R u18 Z1290 18),(R u63 Z3125 63),(R Z4079 u103 103),(R u18 Z1290 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1536,Z3595,(R u15 Z320 15)⟩,⟨(R u15 Z779 15),Z2020,Z3866,(R u15 Z779 15)⟩,⟨(R u18 Z1089 18),(R (R Z2671 u51 51) u60 60),(R Z4009 u120 120),(R u18 Z1089 18)⟩,⟨Z1345,(R (R Z3226 u125 125) u128 128),(R Z4125 u109 109),Z1345⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),Z3661,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3900 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,Z2875,(R Z4033 u87 87),Z1184⟩,⟨Z1395,Z3321,Z4147,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1418 u60 60),Z3333,(R Z4161 u117 117)⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),Z3688,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2329,(R Z3908 u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1191,Z2912,(R Z4040 u109 109),Z1191⟩⟩,⟨⟨(R u65 Z128 65),Z1479,Z3463,(R u65 Z128 65)⟩,⟨(R u15 Z622 15),(R u34 Z1811 34),Z3774,(R u15 Z622 15)⟩,⟨(R Z941 u51 51),(R u63 (R u15 Z2392 15) 63),(R Z3937 u76 76),(R Z941 u51 51)⟩,⟨Z1262,(R Z2989 u60 60),(R Z4061 u120 120),Z1262⟩⟩,⟨⟨(R Z272 u2 2),Z1519,Z3540,(R Z272 u2 2)⟩,⟨Z717,Z1962,Z3830,Z717⟩,⟨Z1025,(R u98 (R u82 Z2577 82) 98),Z3985,Z1025⟩,⟨(R u18 Z1305 18),(R u63 Z3136 63),Z4097,(R u18 Z1305 18)⟩⟩,⟨⟨Z403,Z1542,Z3615,Z403⟩,⟨(R u15 Z784 15),Z2064,Z3878,(R u15 Z784 15)⟩,⟨(R u82 Z1109 82),(R Z2726 u55 55),(R Z4017 u87 87),(R u82 Z1109 82)⟩,⟨Z1357,(R u63 Z3242 63),(R Z4132 u109 109),Z1357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z1427 124),Z3341,(R u65 Z26 65)⟩,⟨(R u15 Z524 15),(R u34 Z1714 34),Z3738,(R u15 Z524 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2333,(R Z3920 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2928,(R Z4045 u117 117),Z1202⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1497 u95 95) u125 125),Z3488,(R u1 Z200 1)⟩,⟨(R u15 Z631 15),Z1874,Z3800,(R u15 Z631 15)⟩,⟨(R u18 Z971 18),(R Z2456 u44 44),Z3945,(R u18 Z971 18)⟩,⟨Z1274,(R Z3016 u106 106),(R Z4069 u109 109),Z1274⟩⟩,⟨⟨(R u15 Z308 15),Z1528,Z3553,(R u15 Z308 15)⟩,⟨(R u15 Z735 15),(R Z1984 u55 55),Z3849,(R u15 Z735 15)⟩,⟨Z1057,(R u119 (R u115 Z2621 115) 119),(R Z3994 u103 103),Z1057⟩,⟨(R u82 Z1323 82),(R u63 Z3140 63),(R Z4106 u103 103),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1552,Z3620,(R u1 Z417 1)⟩,⟨Z789,(R u107 Z2106 107),Z3882,Z789⟩,⟨(R u82 Z1121 82),Z2762,(R (R Z4024 u87 87) u109 109),(R u82 Z1121 82)⟩,⟨Z1370,(R u63 Z3268 63),(R (R Z4137 u112 112) u120 120),Z1370⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1447,Z3417,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u107 Z558 107),(R u34 (R Z1729 u2 2) 34),Z3758,(R u107 Z558 107)⟩,⟨(R u82 Z909 82),Z2345,(R Z3924 u76 76),(R u82 Z909 82)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2958,Z4050,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z1502,Z3495,(R u1 Z211 1)⟩,⟨Z650,(R u34 Z1916 34),Z3808,Z650⟩,⟨(R u18 Z985 18),(R Z2461 u44 44),(R Z3952 u112 112),(R u18 Z985 18)⟩,⟨Z1283,(R u124 (R u108 Z3113 108) 124),(R Z4075 u120 120),Z1283⟩⟩,⟨⟨(R u15 Z315 15),Z1533,Z3582,(R u15 Z315 15)⟩,⟨(R (R u15 Z750 15) u31 31),Z2016,Z3856,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1081 18),(R u119 (R u115 Z2639 115) 119),(R Z4000 u112 112),(R u18 Z1081 18)⟩,⟨Z1337,Z3201,(R Z4111 u103 103),Z1337⟩⟩,⟨⟨(R u65 Z446 65),(R Z1629 u31 31),Z3641,(R u65 Z446 65)⟩,⟨Z817,(R u34 Z2135 34),Z3886,Z817⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2801 u117 117) u120 120),(R (R Z4029 u87 87) u117 117),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3317,(R Z4144 u117 117),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1470 u31 31),Z3452,(R u1 Z102 1)⟩,⟨(R Z590 u44 44),(R (R Z1770 u43 43) u51 51),Z3763,(R Z590 u44 44)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2377 u106 106) u109 109) u112 112),(R (R Z3931 u76 76) u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1239,(R (R Z2964 u123 123) u125 125),(R Z4056 u112 112),Z1239⟩⟩,⟨⟨(R u65 Z231 65),Z1510,Z3505,(R u65 Z231 65)⟩,⟨Z695,(R u98 Z1943 98),Z3823,Z695⟩,⟨(R u82 Z1008 82),(R u34 (R u18 Z2551 18) 34),(R Z3981 u87 87),(R u82 Z1008 82)⟩,⟨(R u18 Z1293 18),(R u63 Z3126 63),(R Z4083 u109 109),(R u18 Z1293 18)⟩⟩,⟨⟨Z353,Z1538,Z3596,Z353⟩,⟨(R u15 Z780 15),Z2021,Z3868,(R u15 Z780 15)⟩,⟨(R u18 Z1094 18),(R u124 (R u115 Z2682 115) 124),(R Z4010 u120 120),(R u18 Z1094 18)⟩,⟨Z1349,(R (R Z3227 u125 125) u128 128),(R Z4126 u109 109),Z1349⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),Z3680,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2297,Z3901,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1186,(R Z2880 u55 55),Z4034,Z1186⟩,⟨Z1399,Z3323,Z4148,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1421,Z3335,(R Z4162 u120 120)⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1666 1) 34),Z3703,(R u15 Z513 15)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2330,(R Z3909 u112 112),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1192,Z2915,(R Z4041 u112 112),Z1192⟩⟩,⟨⟨(R Z164 u2 2),Z1481,Z3464,(R Z164 u2 2)⟩,⟨Z624,(R u34 Z1812 34),Z3793,Z624⟩,⟨(R u115 Z952 115),(R u63 Z2396 63),(R Z3939 u76 76),(R u115 Z952 115)⟩,⟨Z1265,(R u124 Z2992 124),Z4064,Z1265⟩⟩,⟨⟨Z275,Z1520,Z3542,Z275⟩,⟨Z718,(R Z1979 u55 55),Z3831,Z718⟩,⟨Z1038,(R u98 (R u82 Z2583 82) 98),Z3987,Z1038⟩,⟨(R u82 Z1316 82),(R u63 Z3137 63),Z4101,(R u82 Z1316 82)⟩⟩,⟨⟨Z404,Z1545,Z3617,Z404⟩,⟨(R u15 Z785 15),Z2070,Z3879,(R u15 Z785 15)⟩,⟨(R u82 Z1113 82),Z2753,(R Z4019 u87 87),(R u82 Z1113 82)⟩,⟨Z1361,(R u63 (R (R Z3247 u31 31) u55 55) 63),(R Z4133 u112 112),Z1361⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z1429 124),Z3351,(R u65 Z28 65)⟩,⟨(R u15 Z529 15),(R u34 Z1715 34),Z3739,(R u15 Z529 15)⟩,⟨(R u82 Z902 82),Z2339,(R Z3921 u76 76),(R u82 Z902 82)⟩,⟨Z1208,Z2934,(R Z4046 u120 120),Z1208⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1499 u95 95) u125 125),Z3489,(R u1 Z201 1)⟩,⟨(R u15 Z632 15),(R (R (R (R Z1899 u97 97) u103 103) u109 109) u117 117),Z3801,(R u15 Z632 15)⟩,⟨(R u18 Z972 18),(R Z2458 u44 44),Z3946,(R u18 Z972 18)⟩,⟨Z1277,(R u63 Z3031 63),(R Z4070 u112 112),Z1277⟩⟩,⟨⟨(R u15 Z309 15),Z1529,Z3561,(R u15 Z309 15)⟩,⟨(R (R u15 Z747 15) u31 31),Z2011,Z3850,(R (R u15 Z747 15) u31 31)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u119 (R u115 Z2627 115) 119),(R Z3997 u109 109),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u82 Z1325 82),Z3177,(R Z4107 u103 103),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1606,Z3632,(R u1 Z421 1)⟩,⟨Z790,(R (R (R Z2115 u97 97) u106 106) u109 109),Z3883,Z790⟩,⟨Z1126,Z2778,(R (R Z4025 u87 87) u112 112),Z1126⟩,⟨Z1381,(R u63 Z3272 63),(R Z4138 u112 112),Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1453,Z3427,(R u1 Z89 1)⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1740 98),Z3759,(R (R Z559 u76 76) u79 79)⟩,⟨(R u82 Z910 82),Z2348,(R Z3925 u76 76),(R u82 Z910 82)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z2959 u123 123) u125 125),Z4051,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z1504,Z3496,(R u1 Z212 1)⟩,⟨Z652,(R u34 Z1924 34),Z3809,Z652⟩,⟨(R u82 Z997 82),Z2488,(R Z3956 u117 117),(R u82 Z997 82)⟩,⟨Z1285,(R u124 (R u108 Z3117 108) 124),Z4076,Z1285⟩⟩,⟨⟨(R u15 Z317 15),Z1534,Z3589,(R u15 Z317 15)⟩,⟨Z777,Z2017,Z3857,Z777⟩,⟨(R u18 Z1083 18),(R (R u115 Z2644 115) u123 123),(R Z4007 u117 117),(R u18 Z1083 18)⟩,⟨Z1341,(R (R Z3224 u125 125) u128 128),(R Z4113 u103 103),Z1341⟩⟩,⟨⟨(R u65 Z447 65),(R Z1630 u31 31),Z3644,(R u65 Z447 65)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u108 (R u107 Z2200 107) 108),(R Z3895 u76 76),(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2802 u117 117) u120 120),(R (R Z4030 u87 87) u120 120),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3318,(R Z4145 u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1471 u31 31),Z3458,(R u1 Z103 1)⟩,⟨(R Z591 u44 44),(R u115 (R u107 Z1792 107) 115),Z3764,(R Z591 u44 44)⟩,⟨Z917,(R (R (R Z2378 u106 106) u109 109) u112 112),(R Z3933 u76 76),Z917⟩,⟨Z1247,Z2965,Z4057,Z1247⟩⟩,⟨⟨(R u65 Z237 65),Z1513,Z3524,(R u65 Z237 65)⟩,⟨Z701,(R u98 Z1948 98),Z3826,Z701⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2557 18) 34),(R Z3982 u87 87),(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R u63 Z3127 63),(R Z4085 u112 112),(R u18 Z1297 18)⟩⟩,⟨⟨Z377,Z1539,Z3602,Z377⟩,⟨(R u15 Z781 15),Z2025,Z3873,(R u15 Z781 15)⟩,⟨(R u18 Z1095 18),(R Z2721 u55 55),Z4011,(R u18 Z1095 18)⟩,⟨Z1350,(R u63 Z3232 63),(R (R Z4128 u109 109) u117 117),Z1350⟩⟩,⟨⟨Z459,(R (R Z1656 u95 95) u128 128),Z3682,Z459⟩,⟨(R u18 (R u1 Z838 1) 18),Z2299,Z3902,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1187,(R Z2881 u55 55),Z4035,Z1187⟩,⟨Z1400,Z3325,Z4152,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z1424 124),Z3337,(R Z4164 u120 120)⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1668 1) 34),Z3733,(R u15 Z517 15)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2331,(R Z3914 u120 120),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1197,Z2921,Z4042,Z1197⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z1495 u95 95) u125 125),Z3465,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z628,Z1866,Z3794,Z628⟩,⟨(R u115 Z963 115),(R u63 (R u15 Z2398 15) 63),(R Z3943 u87 87),(R u115 Z963 115)⟩,⟨Z1268,(R u124 Z2995 124),Z4065,Z1268⟩⟩,⟨⟨Z281,Z1525,Z3543,Z281⟩,⟨Z722,(R Z1982 u55 55),Z3832,Z722⟩,⟨Z1039,(R u98 (R u82 Z2586 82) 98),Z3988,Z1039⟩,⟨(R u82 Z1319 82),(R u63 Z3138 63),(R (R Z4104 u103 103) u109 109),(R u82 Z1319 82)⟩⟩,⟨⟨Z405,Z1546,Z3618,Z405⟩,⟨(R u15 Z786 15),Z2083,Z3880,(R u15 Z786 15)⟩,⟨(R u82 Z1115 82),Z2755,(R Z4020 u87 87),(R u82 Z1115 82)⟩,⟨(R Z1363 u31 31),(R u63 Z3266 63),(R Z4134 u112 112),(R Z1363 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z1433 124),Z3375,(R u65 Z29 65)⟩,⟨(R Z536 u43 43),(R u34 Z1716 34),Z3741,(R Z536 u43 43)⟩,⟨(R u82 Z906 82),Z2341,(R (R Z3922 u76 76) u87 87),(R u82 Z906 82)⟩,⟨Z1222,Z2947,Z4047,Z1222⟩⟩,⟨⟨(R u1 Z205 1),Z1500,Z3491,(R u1 Z205 1)⟩,⟨(R u15 Z633 15),Z1905,Z3803,(R u15 Z633 15)⟩,⟨(R u18 Z974 18),Z2459,(R Z3949 u103 103),(R u18 Z974 18)⟩,⟨Z1280,(R (R (R Z3042 u43 43) u51 51) u60 60),Z4072,Z1280⟩⟩,⟨⟨Z310,Z1530,Z3575,Z310⟩,⟨(R (R u15 Z748 15) u31 31),Z2013,Z3852,(R (R u15 Z748 15) u31 31)⟩,⟨Z1076,(R u115 Z2630 115),(R Z3998 u109 109),Z1076⟩,⟨(R u82 Z1329 82),Z3199,(R (R Z4109 u103 103) u117 117),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1620,Z3633,(R u1 Z424 1)⟩,⟨Z793,(R u34 Z2125 34),Z3884,Z793⟩,⟨(R (R Z1151 u31 31) u55 55),Z2799,(R Z4026 u87 87),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3273 63),(R Z4140 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1455,Z3437,(R u1 Z100 1)⟩,⟨(R Z587 u44 44),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106),Z3761,(R Z587 u44 44)⟩,⟨(R u82 Z912 82),Z2375,(R (R Z3928 u76 76) u103 103),(R u82 Z912 82)⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),(R Z4053 u103 103),Z1235⟩⟩,⟨⟨(R u65 Z225 65),Z1507,Z3498,(R u65 Z225 65)⟩,⟨Z671,(R u98 Z1936 98),Z3813,Z671⟩,⟨(R u82 Z998 82),(R Z2512 u51 51),(R Z3957 u120 120),(R u82 Z998 82)⟩,⟨Z1286,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4078,Z1286⟩⟩,⟨⟨(R u15 Z318 15),Z1535,Z3591,(R u15 Z318 15)⟩,⟨(R u15 Z778 15),Z2019,Z3861,(R u15 Z778 15)⟩,⟨(R u18 Z1087 18),Z2647,(R Z4008 u117 117),(R u18 Z1087 18)⟩,⟨Z1343,(R (R Z3225 u125 125) u128 128),(R (R Z4124 u109 109) u112 112),Z1343⟩⟩,⟨⟨(R u65 Z449 65),(R Z1631 u31 31),Z3651,(R u65 Z449 65)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u108 (R u107 Z2205 107) 108),Z3896,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨Z1182,Z2874,(R Z4031 u87 87),Z1182⟩,⟨Z1394,Z3319,(R Z4146 u120 120),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1473 u31 31),Z3460,(R u65 Z125 65)⟩,⟨Z618,(R u34 Z1802 34),Z3765,Z618⟩,⟨Z922,(R u63 Z2385 63),(R (R Z3935 u76 76) u117 117),Z922⟩,⟨Z1248,Z2971,Z4058,Z1248⟩⟩,⟨⟨Z244,Z1515,Z3536,Z244⟩,⟨Z707,(R u98 Z1949 98),Z3827,Z707⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2560 18) 34),Z3983,(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),(R u63 Z3128 63),(R Z4093 u117 117),(R u18 Z1299 18)⟩⟩,⟨⟨Z401,Z1540,Z3613,Z401⟩,⟨(R u15 Z782 15),Z2028,Z3874,(R u15 Z782 15)⟩,⟨(R u82 Z1103 82),(R Z2722 u55 55),Z4015,(R u82 Z1103 82)⟩,⟨Z1351,(R u63 Z3233 63),(R (R Z4129 u109 109) u120 120),Z1351⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1657 u95 95) u128 128),Z3684,(R Z484 u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2300,Z3903,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1189,(R Z2883 u55 55),Z4036,Z1189⟩,⟨Z1406,Z3327,(R (R Z4158 u117 117) u120 120),Z1406⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
