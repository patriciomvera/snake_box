import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 81605370651179753903570950) (lf 10469769244) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1360121175480811534) (lf 132505178579089) (lf 13872528070709319761976)) (node (node (lf 47830433718279) (lf 15369355310) (lf 47830433718279) (lf 47830433718279)) (lf 101167352135846) (lf 1777753) (lf 3244315)) (node (node (lf 120409073868947) (lf 131955220676686) (lf 120409073868947) (lf 120409073868947)) (lf 21475885112) (lf 6375989279) (lf 3359063))) (node (node (node (lf 11208302727) (lf 9663963152) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 6241787981) (lf 1974385)) (node (node (lf 113811198697607) (lf 117658348077086) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833297) (lf 118211795902611) (lf 1925307)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 15369715802) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1745101) (lf 1876069) (lf 3473761))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 58827831861259) (lf 12322785372643846045710) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 12483584058) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 7852499029) (lf 1056863)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648923) (lf 120410684874907) (lf 3473719)) (node (node (lf 88521357631641) (lf 15436914790) (lf 88521357631641) (lf 88521357631641)) (lf 127008023060679) (lf 127008828350631) (lf 3506539))) (node (node (node (lf 918820095555379338) (lf 15369175064) (lf 918820095555379338) (lf 918820095555379338)) (lf 1417261) (lf 62127843434569) (lf 112434528969722038816768052)) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 52232775720983) (lf 3195139)) (node (node (lf 85231410240267290920763402) (lf 15704342595) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1135011022027194524) (lf 139103053766861) (lf 3522881)) (node (node (lf 434221) (lf 133056611369066) (lf 434221) (lf 434221)) (lf 13490512009) (lf 136905372803273) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 113809185431691) (lf 131951865233436) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 1728595) (lf 136905574121688)) (node (node (lf 47832447049751) (lf 133052584837166) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 53332287348761) (lf 3490077)) (node (node (lf 8043618172539944263818) (lf 119861129461846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 680003) (lf 106390194929471084095537232) (lf 3490135))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 7315496973) (lf 1657395039200673872)) (node (node (lf 1187857) (lf 15369224222) (lf 1187857) (lf 1187857)) (lf 1080961229026295952) (lf 133605361344659) (lf 68727329366109)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 1794139) (lf 3326251)) (node (node (lf 10551960982613777399830) (lf 133055537627226) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1630279) (lf 958565) (lf 3342691))) (node (node (node (lf 11476787339) (lf 10200834072) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 114912858300615) (lf 16443662515)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 8929043885775664726162) (lf 16443416787) (lf 8658067577)) (node (node (lf 7969822190145161560200) (lf 13825065027) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824107) (lf 1810525) (lf 3359035)) (node (node (lf 88521290514576) (lf 16241279077) (lf 88521290514576) (lf 88521290514576)) (lf 127008023044231) (lf 127008761233574) (lf 3309933))) (node (node (node (lf 25839664226315) (lf 133051108442136) (lf 25839664226315) (lf 25839664226315)) (lf 11879686315) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 16644333688) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 12617996333166656897046) (lf 3326211)) (node (node (lf 102815008792731) (lf 16241279043) (lf 102815008792731) (lf 102815008792731)) (lf 516127) (lf 1135028616763703452) (lf 3293509)) (node (node (lf 1482915) (lf 136355548954736) (lf 1482915) (lf 1482915)) (lf 15638143177) (lf 9150666052578913616040) (lf 3228021)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 8043708269824413548682) (lf 132507057873069)) (node (node (lf 96217938927759) (lf 10603487262) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 63228026216531) (lf 2072819)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 3825655833) (lf 66526963769417) (lf 3440927)) (node (node (lf 1279072873654468628) (lf 126458199326806) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1728707) (lf 12987084341976316444752) (lf 3440987))) (node (node (node (lf 900812294115631238) (lf 117657408552976) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 13758980237) (lf 132506789224625)) (node (node (lf 88520417992841) (lf 133051511095326) (lf 88520417992841) (lf 88520417992841)) (lf 63225878454323) (lf 8929206032956583854226) (lf 1711438235534458972)) (node (node (lf 1253401) (lf 113262180548666) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 12765570287955625001034) (lf 3457327)) (node (node (lf 88521357615247) (lf 1876064) (lf 88521357615247) (lf 88521357615247)) (lf 56630687948871) (lf 2007269) (lf 3457383))) (node (node (node (lf 13624500363) (lf 102264782405656) (lf 13624500363) (lf 13624500363)) (lf 129205167055019) (lf 936862535504150670) (lf 1099011914909499570)) (node (node (lf 10403111059) (lf 786467) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 14564368533) (lf 8658034801)) (node (node (lf 50029725442067) (lf 14630469699) (lf 50029725442067) (lf 50029725442067)) (lf 103916399665309) (lf 53332555816989) (lf 3506491)) (node (node (lf 319523) (lf 16912449637) (lf 319523) (lf 319523)) (lf 5436416071) (lf 62129454243881) (lf 3408241))) (node (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 53331750363153) (lf 9298262528114529304756)) (node (node (lf 954862087250813074) (lf 102266258800686) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835947542) (lf 119311441748119) (lf 3482023)) (node (node (lf 102814874558603) (lf 16912449603) (lf 102814874558603) (lf 102814874558603)) (lf 4228309039) (lf 6510338135) (lf 3244363)) (node (node (lf 1482925) (lf 138555109113976) (lf 1482925) (lf 1482925)) (lf 58829174317131) (lf 1630362445917470762) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 1679437) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 102265185058846) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 1990891)) (node (node (lf 100615582834823) (lf 119858981978166) (lf 100615582834823) (lf 100615582834823)) (lf 3825541145) (lf 119311441764505) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 136353804124246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1745091) (lf 133606435250403) (lf 3318163))) (node (node (node (lf 2885804043) (lf 126453501706256) (lf 2885804043) (lf 2885804043)) (lf 58827026571307) (lf 15906611405) (lf 132506990543024)) (node (node (lf 114909770817673) (lf 11678277678) (lf 114909770817673) (lf 114909770817673)) (lf 92484965266054652776169490) (lf 6241820755) (lf 16980484317)) (node (node (lf 101715631349911) (lf 12483076154) (lf 101715631349911) (lf 101715631349911)) (lf 1414164371814629418) (lf 14832853203) (lf 3326259)) (node (node (lf 87971601793174) (lf 16241279072) (lf 87971601793174) (lf 87971601793174)) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3359083))) (node (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (lf 8633913991695816810658) (lf 1712209) (lf 66528306159669)) (node (node (lf 14161240211) (lf 15435874339) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 9003002018649834406036) (lf 1056881)) (node (node (lf 50029859659787) (lf 1876035) (lf 50029859659787) (lf 50029859659787)) (lf 139100905971869) (lf 68725987057741) (lf 3408193)) (node (node (lf 1368227) (lf 133056342933606) (lf 1368227) (lf 1368227)) (lf 7047094345) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 43432789794827) (lf 13087506460) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 114912858316945) (lf 66528305946681)) (node (node (lf 47830433718291) (lf 117659421818926) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 972895731106496662) (lf 3211535)) (node (node (lf 120407194820755) (lf 13825212494) (lf 120407194820755) (lf 120407194820755)) (lf 175930450886712) (lf 6376087631) (lf 3457359)) (node (lf 1368103) (lf 58829174300683) (lf 1062978719843958954) (lf 3473785))))) (node (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 129206509478091) (lf 68726792478797)) (node (node (lf 81605370723237347941498886) (lf 15369207836) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360121175480778766) (lf 132505178546321) (lf 136905641238745)) (node (node (lf 47832447000599) (lf 126455514972206) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135830) (lf 48934106603545) (lf 3277083)) (node (node (lf 120409073868939) (lf 133054732320846) (lf 120409073868939) (lf 120409073868939)) (lf 1597507) (lf 53332690018385) (lf 3408215))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 7315529805) (lf 13577380161132188991568)) (node (node (lf 113811198828687) (lf 119857371365406) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 133605361377491) (lf 1794235)) (node (node (lf 118209782145171) (lf 128655075131446) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 136903761928345) (lf 3162411)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (lf 1876173) (lf 827491) (lf 3490145))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 1666395641519816754)) (node (node (lf 3422773267) (lf 1597475) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 7852433429) (lf 1056831)) (node (node (lf 7969822190145161576596) (lf 133053390143546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107379) (lf 14698569883) (lf 3506487)) (node (node (lf 88521357631633) (lf 15704342629) (lf 88521357631633) (lf 88521357631633)) (lf 127008023109831) (lf 127558852821190) (lf 3539307))) (node (node (node (lf 918828891648401546) (lf 126454038577176) (lf 918828891648401546) (lf 918828891648401546)) (lf 3020251149) (lf 44535523123217) (lf 112434676543674628493180980)) (node (node (lf 29139004497941) (lf 16241279011) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 52232641470487) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 15705071722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 516155) (lf 121510733389981) (lf 3547567)) (node (node (lf 10773348927599370633250) (lf 136355146301546) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 14564335817) (lf 136905372803241) (lf 3473779)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 120410416439435) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 133051376877596) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 84022336846697872777953286) (lf 136351119769646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1515577) (lf 48934106505241) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 14362083414) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 811075) (lf 12987084341976450695256) (lf 3539287))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14027432139) (lf 132507057856721)) (node (node (lf 88520417992845) (lf 126454441230366) (lf 88520417992845) (lf 88520417992845)) (lf 1080961228892078224) (lf 8929206034056162730178) (lf 14020102025498824900700)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297241) (lf 52233044189211) (lf 3359023)) (node (node (lf 10551960982613777399822) (lf 136354072559706) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 47834058006599) (lf 1876195) (lf 3359079))) (node (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 114912858267791) (lf 16309313747)) (node (node (lf 10403094675) (lf 14362632278) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 14295916693) (lf 8658067569)) (node (node (lf 1269787) (lf 13826023502) (lf 1269787) (lf 1269787)) (lf 12550824091) (lf 53332555817045) (lf 3391803)) (node (node (lf 88521290481808) (lf 16242221170) (lf 88521290481808) (lf 88521290481808)) (lf 7896134315035445444742) (lf 1908841) (lf 3342701))) (node (node (node (lf 43431850270731) (lf 136349643374616) (lf 43431850270731) (lf 43431850270731)) (lf 12684992683) (lf 62128917192781) (lf 139104933028053)) (node (node (lf 117108525670547) (lf 16912449571) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 12617996333166656798742) (lf 3350935)) (node (node (lf 120407194837147) (lf 16241942642) (lf 120407194837147) (lf 120407194837147)) (lf 4228341815) (lf 1135028616763637916) (lf 3342661)) (node (node (lf 1417385) (lf 138554572243056) (lf 1417385) (lf 1417385)) (lf 15638012041) (lf 1925227) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 8634004080183119200394) (lf 139104127639725)) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (lf 96768768655502) (lf 50033618214931) (lf 2072811)) (node (node (lf 87421443301511) (lf 13087719478) (lf 87421443301511) (lf 87421443301511)) (lf 8120639543) (lf 66526963769369) (lf 3473695)) (node (node (lf 1279072873654468620) (lf 128657222615126) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1859779) (lf 1859683) (lf 3473755))) (node (node (node (lf 900812294652502150) (lf 119856431841296) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 14832771277) (lf 132506990739664)) (node (node (lf 114909770817679) (lf 136350046027806) (lf 114909770817679) (lf 114909770817679)) (lf 32439284424723) (lf 8929206034056095482002) (lf 16980549869)) (node (node (lf 31337759301653) (lf 117660227125306) (lf 31337759301653) (lf 31337759301653)) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3506479)) (node (node (lf 88521357582479) (lf 15435874400) (lf 88521357582479) (lf 88521357582479)) (lf 47834057990151) (lf 1892455) (lf 3506535))) (node (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204361715851) (lf 114363102478478) (lf 2007157)) (node (node (lf 12013723795) (lf 1335392) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 16443482325) (lf 8658034785)) (node (node (lf 50029725442059) (lf 14631329882) (lf 50029725442059) (lf 50029725442059)) (lf 103916399599773) (lf 68725718605909) (lf 3522875)) (node (node (lf 352291) (lf 16913309820) (lf 352291) (lf 352291)) (lf 5973286983) (lf 66527500755017) (lf 3441009))) (node (node (node (lf 43432789811215) (lf 95667980976156) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 62127843385361) (lf 9298276040562678857908)) (node (node (lf 954862087519248530) (lf 11677491246) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835849238) (lf 119311441649815) (lf 3514795)) (node (node (lf 120407060603019) (lf 16913031292) (lf 120407060603019) (lf 120407060603019)) (lf 4228309023) (lf 6510338127) (lf 3359055)) (node (lf 1876141) (lf 58829979623499) (lf 1630361895557480490) (lf 3408249)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 5436448843) (lf 9298240007368016167116)) (node (node (lf 113811198697611) (lf 10603749406) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 1990875)) (node (node (lf 118207768879239) (lf 12214599734) (lf 118207768879239) (lf 118207768879239)) (lf 8120639529) (lf 136903762043081) (lf 3195173)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1679561) (lf 8634112179769926238370) (lf 3375457))) (node (node (node (lf 5033287691) (lf 128652524994576) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 8707854109071898132620) (lf 132506722107568)) (node (node (lf 114910844690577) (lf 12214255651) (lf 114910844690577) (lf 114910844690577)) (lf 102816619602099) (lf 7852433491) (lf 16980484285)) (node (node (lf 119307817394327) (lf 15369453626) (lf 119307817394327) (lf 119307817394327)) (lf 1414164371814629402) (lf 14832853195) (lf 3359031)) (node (node (lf 87971601793166) (lf 16643981408) (lf 87971601793166) (lf 87971601793166)) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3391851))) (node (node (node (lf 112711552835723) (lf 119856968712216) (lf 112711552835723) (lf 112711552835723)) (lf 8633859947400709554314) (lf 53331750412365) (lf 68727329415253)) (node (node (lf 14161436819) (lf 15436374118) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 1761367) (lf 1056865)) (node (node (lf 50031738740763) (lf 1876163) (lf 50031738740763) (lf 50031738740763)) (lf 139100905906333) (lf 68725987057693) (lf 3440961)) (node (node (lf 1400995) (lf 136354877866086) (lf 1400995) (lf 1400995)) (lf 14027399367) (lf 132506789404873) (lf 3539313))) (node (node (node (lf 25840603750407) (lf 113260167282716) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 132505178595529) (lf 13872528070710125199448)) (node (node (lf 30238650343447) (lf 119858445107246) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 118761685926038) (lf 3244303)) (node (node (lf 102815008776331) (lf 15369617486) (lf 102815008776331) (lf 102815008776331)) (lf 175930450886712) (lf 6376087583) (lf 3490127)) (node (lf 56628003282983) (lf 58829979607051) (lf 1941613) (lf 3539321))))) (node (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 113813212455051) (lf 68726792478765)) (node (node (lf 87420906365067) (lf 126454307012636) (lf 87420906365067) (lf 87420906365067)) (lf 11142112669538808283150) (lf 941365585509941392) (lf 136905641238713)) (node (node (lf 47830836371475) (lf 128654538260526) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 53332287348809) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 136353267253326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 581699) (lf 53332555800657) (lf 3424599))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 5436448781) (lf 1657395039200706664)) (node (node (lf 6420178585566483398790) (lf 10603986974) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 797232803100295312) (lf 120410953375891) (lf 1135040162709586106)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297269) (lf 977398781112287384) (lf 3244331)) (node (node (lf 17044242358287) (lf 128657491050586) (lf 17044242358287) (lf 17044242358287)) (lf 1876181) (lf 860261) (lf 3514795))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 12322848423588720590862) (lf 1666395641519685682)) (node (node (lf 5570256915) (lf 1597603) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 14564368595) (lf 778303)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107355) (lf 14698504347) (lf 3522871)) (node (node (lf 88521357598865) (lf 15705350250) (lf 88521357598865) (lf 88521357598865)) (lf 118211393151111) (lf 127558852821158) (lf 3178861))) (node (node (node (lf 918828892453707914) (lf 128653061865496) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 62128917192783) (lf 112434676557187076642734132)) (node (node (lf 46731190542357) (lf 16241680498) (lf 46731190542357) (lf 46731190542357)) (lf 12685058197) (lf 47834326425623) (lf 3260675)) (node (node (lf 87421711769747) (lf 16107044931) (lf 87421711769747) (lf 87421711769747)) (lf 516151) (lf 139103053717661) (lf 3178821)) (node (node (lf 1384611) (lf 138554169589866) (lf 1384611) (lf 1384611)) (lf 15638077641) (lf 8855486620552901755048) (lf 3506547)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 127005875314855) (lf 129206509461643) (lf 110016824881924623227781164)) (node (node (lf 96216999387271) (lf 136349911810076) (lf 96216999387271) (lf 96216999387271)) (lf 792729753094504590) (lf 63227757764691) (lf 136905573990584)) (node (node (lf 87421443301523) (lf 138550143057966) (lf 87421443301523) (lf 87421443301523)) (lf 3825655861) (lf 66526426882073) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1630403) (lf 12987084341976450695248) (lf 3359067))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 14832738507) (lf 132507057856689)) (node (node (lf 97316511015053) (lf 128653464518686) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 8043744303020015894674) (lf 1711438235534524524)) (node (node (lf 7895918115861830975622) (lf 12482797626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280857) (lf 51133398278219) (lf 3408175)) (node (node (lf 10551960982613777367054) (lf 138553095848026) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 56630151028807) (lf 1908965) (lf 3408231))) (node (node (node (lf 11476885643) (lf 95667712540696) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 113813078204559) (lf 16309313715)) (node (node (lf 12013707411) (lf 14630469667) (lf 12013707411) (lf 12013707411)) (lf 8929061901273685835922) (lf 14832836821) (lf 8658067553)) (node (node (lf 32437673631771) (lf 14362001475) (lf 32437673631771) (lf 32437673631771)) (lf 12550758555) (lf 53332555817037) (lf 3440955)) (node (node (lf 88521156264080) (lf 16643981413) (lf 88521156264080) (lf 88521156264080)) (lf 8486430125394151096454) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 25839664226311) (lf 138548666662936) (lf 25839664226311) (lf 25839664226311)) (lf 11611234445) (lf 62127843418129) (lf 139104933028021)) (node (node (lf 117110136316053) (lf 16912769148) (lf 117110136316053) (lf 117110136316053)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 102814874558611) (lf 16643981379) (lf 102814874558611) (lf 102814874558611)) (lf 4228341807) (lf 1135028616360984732) (lf 3162439)) (node (node (lf 1482921) (lf 136355683172466) (lf 1482921) (lf 1482921)) (lf 1663051) (lf 59930565173323) (lf 3342709)))) (node (node (node (node (lf 873787397950750854) (lf 3473791) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875298439) (lf 8634058123378647646346) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 95668115193886) (lf 113811198713999) (lf 113811198713999)) (lf 96218677297294) (lf 63227757748243) (lf 2072795)) (node (node (lf 100615985504407) (lf 113261912113206) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 66526426767385) (lf 3490079)) (node (node (lf 103914654638221) (lf 131955757547606) (lf 103914654638221) (lf 103914654638221)) (lf 11953940565911115726914) (lf 63229100089443) (lf 3490139))) (node (node (node (lf 1138699) (lf 9664462864) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 15906513101) (lf 132506990739632)) (node (node (lf 88520417976457) (lf 138549069316126) (lf 88520417976457) (lf 88520417976457)) (lf 63225878470707) (lf 1744981) (lf 16980549853)) (node (node (lf 48929945346069) (lf 119859250413626) (lf 48929945346069) (lf 48929945346069)) (lf 1531963) (lf 12765570287955624935450) (lf 3522863)) (node (node (lf 87421577519247) (lf 15704342624) (lf 87421577519247) (lf 87421577519247)) (lf 56630151012359) (lf 57731273482279) (lf 3539303))) (node (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (lf 129205167022219) (lf 114363102445710) (lf 68727597867123)) (node (node (lf 14161207443) (lf 1876003) (lf 14161207443) (lf 14161207443)) (lf 7852171285) (lf 14832803989) (lf 1056889)) (node (node (lf 50031738724379) (lf 786499) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 68725718605901) (lf 3350935)) (node (node (lf 417827) (lf 128658296356966) (lf 417827) (lf 417827)) (lf 7047028807) (lf 66527500754985) (lf 3457393))) (node (node (node (lf 43433863553039) (lf 100066027552796) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 62128917192721) (lf 2039929)) (node (node (lf 954862087519273109) (lf 13087653934) (lf 954862087519273109) (lf 954862087519273109)) (lf 11437260579116744491030) (lf 118211661586583) (lf 3547567)) (node (node (lf 120409073885339) (lf 117661569302606) (lf 120409073885339) (lf 120409073885339)) (lf 4228243487) (lf 6510338079) (lf 3408207)) (node (lf 1876149) (lf 58829979639883) (lf 15772442795) (lf 3424633)))) (node (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849705) (lf 120410953392339) (lf 1990843)) (node (node (lf 118209782161559) (lf 12214640694) (lf 118209782161559) (lf 118209782161559)) (lf 8120639513) (lf 119311441666201) (lf 3227941)) (node (node (lf 8117414157133615939724) (lf 14630518874) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1745097) (lf 8929260084949279064226) (lf 3408225))) (node (node (node (lf 2885902347) (lf 131951059927056) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 1695823) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 12215148598) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 5704933397) (lf 16980353213)) (node (node (lf 119309428007061) (lf 126456320278586) (lf 119309428007061) (lf 119309428007061)) (lf 1414164371814563866) (lf 14832853147) (lf 3408183)) (node (node (lf 87971601760398) (lf 16912449632) (lf 87971601760398) (lf 87971601760398)) (lf 118211393167559) (lf 1612345298024710182) (lf 3441003))) (node (node (node (lf 112711552966797) (lf 10201333784) (lf 112711552966797) (lf 112711552966797)) (lf 8633913990596238000266) (lf 62127843434573) (lf 68727329415221)) (node (node (lf 7748434236364146507923) (lf 15704342563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 52232775721043) (lf 3162371)) (node (node (lf 50031738707987) (lf 15435874371) (lf 50031738707987) (lf 50031738707987)) (lf 1135011022429913244) (lf 139103053766869) (lf 3473729)) (node (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 14564270279) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 43433863667727) (lf 117658213859356) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 114912858284177) (lf 13872528070710125199416)) (node (node (lf 47830836387863) (lf 11677728814) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 118761685827734) (lf 3162391)) (node (node (lf 120407194820747) (lf 126457662455886) (lf 120407194820747) (lf 120407194820747)) (lf 21475885118) (lf 6376054863) (lf 3539279)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 68727060930667) (lf 3187075))))) (node (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 96216999387275) (lf 128653330300956) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 1080978823225868432) (lf 136904835801273)) (node (node (lf 47830836371463) (lf 131953073193006) (lf 47830836371463) (lf 47830836371463)) (lf 101167352037526) (lf 66526963769431) (lf 3391773)) (node (node (lf 8043618172539944263826) (lf 138552290541646) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 614467) (lf 70925010313297) (lf 3473751))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 7315628109) (lf 1657395039200706640)) (node (node (lf 7600842263877932630150) (lf 10604027934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1080961229026328720) (lf 133605092909203) (lf 2072701)) (node (node (lf 118208171532423) (lf 133053121708086) (lf 118208171532423) (lf 118208171532423)) (lf 101717107875993) (lf 1117012018828214424) (lf 3309867)) (node (node (lf 10551816850382935736334) (lf 131956025983066) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1026937276964864194) (lf 893029) (lf 3539297))) (node (node (node (lf 10403045515) (lf 86871619387416) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (node (lf 5570453523) (lf 13825761358) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 14832804051) (lf 210015311609918)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 102816351084699) (lf 990912328639266970) (lf 3211577)) (node (node (lf 88521223381137) (lf 16108003440) (lf 88521223381137) (lf 88521223381137)) (lf 127007486173319) (lf 127558852591782) (lf 3244397))) (node (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 53331750412305) (lf 139104933028083)) (node (node (lf 46732801187861) (lf 16643981347) (lf 46732801187861) (lf 46732801187861)) (lf 16443220149) (lf 12617996333166656897094) (lf 3293443)) (node (node (lf 87421711769739) (lf 16107724912) (lf 87421711769739) (lf 87421711769739)) (lf 516143) (lf 139103053652125) (lf 3227973)) (node (node (lf 1417379) (lf 133057014022256) (lf 1417379) (lf 1417379)) (lf 14027399305) (lf 9150634525732254580904) (lf 3539315)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (lf 100617059360903) (lf 8634058124478226456770) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688294) (lf 63228026200147) (lf 136904768684216)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 3825655849) (lf 66526963769429) (lf 3408159)) (node (node (lf 1286173) (lf 15369683030) (lf 1286173) (lf 1286173)) (lf 1663171) (lf 12987084341976450662480) (lf 3391835))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 15906480331) (lf 132507057660081)) (node (node (lf 114908697059469) (lf 131951999451166) (lf 114908697059469) (lf 114908697059469)) (lf 32439284441139) (lf 8929188018558074372242) (lf 1711438235534524508)) (node (node (lf 7896026202252887867526) (lf 13087752250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614182553) (lf 51133398278171) (lf 3440943)) (node (node (lf 88521357615255) (lf 827488) (lf 88521357615255) (lf 88521357615255)) (lf 56630687899719) (lf 1941733) (lf 3424615))) (node (node (node (lf 13624369291) (lf 100065759117336) (lf 13624369291) (lf 13624369291)) (lf 102816082649227) (lf 114363102478534) (lf 16309182643)) (node (node (lf 14161191059) (lf 14631067738) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 16443449557) (lf 1056893)) (node (node (lf 50029859676187) (lf 14362894422) (lf 50029859676187) (lf 50029859676187)) (lf 846779546229620890) (lf 68725987057755) (lf 3473723)) (node (node (lf 1335331) (lf 16644874360) (lf 1335331) (lf 1335331)) (lf 8486466154191170060422) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 43431850270727) (lf 86871887822876) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 62128917192777) (lf 136905641074869)) (node (node (lf 810733705035423890) (lf 100067235512366) (lf 810733705035423890) (lf 810733705035423890)) (lf 11437260579666835947558) (lf 119311441748167) (lf 3449251)) (node (node (lf 120407060603027) (lf 16644595832) (lf 120407060603027) (lf 120407060603027)) (lf 4228341791) (lf 6510338139) (lf 3162443)) (node (node (lf 1876137) (lf 138554706460786) (lf 1876137) (lf 1876137)) (lf 50033081294923) (lf 1630362445917470794) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 8634058124478159274122) (lf 139104396091565)) (node (node (lf 96217938911371) (lf 100066161770526) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 63228026183699) (lf 2072763)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 3825639449) (lf 136903762043093) (lf 3522847)) (node (node (lf 121506840682637) (lf 133055269191766) (lf 121506840682637) (lf 121506840682637)) (lf 1646787) (lf 106994141370980030466244642) (lf 3539291))) (node (node (node (lf 1812062219) (lf 15369109520) (lf 1812062219) (lf 1812062219)) (lf 32438747504683) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 97317584773257) (lf 11677319203) (lf 97317584773257) (lf 97317584773257)) (lf 63225878437907) (lf 5973385299) (lf 16980549821)) (node (node (lf 101715094462613) (lf 12483035194) (lf 101715094462613) (lf 101715094462613)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3277107)) (node (node (lf 720663361889681550) (lf 16107044960) (lf 720663361889681550) (lf 720663361889681550)) (lf 56630687883271) (lf 1612345848116297798) (lf 3309929))) (node (node (node (lf 95117487743115) (lf 113259898847256) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 113813011087502) (lf 66528306159701)) (node (node (lf 12013756563) (lf 1876131) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 16443416725) (lf 8657969249)) (node (node (lf 50029859659795) (lf 1597536) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021021) (lf 68725718605853) (lf 3375425)) (node (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 5973352521) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 25840603750411) (lf 102265050841116) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 132505178595533) (lf 66528306077785)) (node (node (lf 1237015) (lf 113261375242286) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 118761685926086) (lf 3383707)) (node (node (lf 102815008776339) (lf 119860592590926) (lf 102815008776339) (lf 102815008776339)) (lf 21475344440) (lf 6376087639) (lf 3440975)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 15772246187) (lf 3449251)))) (node (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 5167996941) (lf 9298240007367613317292)) (node (node (lf 113810124955783) (lf 113260301500446) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849681) (lf 133605092925651) (lf 1925339)) (node (node (lf 100615985488019) (lf 15369420854) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 136903762043033) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 14630559834) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1876169) (lf 8929278099347788546210) (lf 3440993))) (node (node (node (lf 5033517067) (lf 133050571571216) (lf 5033517067) (lf 5033517067)) (lf 58827831894059) (lf 12322848423588720623686) (lf 64329148555315)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 7852466261) (lf 1139544861982818492)) (node (node (lf 119309428072601) (lf 128655343566906) (lf 119309428072601) (lf 119309428072601)) (lf 11584834533905444192282) (lf 14698569931) (lf 3424567)) (node (node (lf 87421510402190) (lf 15435874405) (lf 87421510402190) (lf 87421510402190)) (lf 127007486189767) (lf 128108608413863) (lf 3457387))) (node (node (node (lf 774704907479523466) (lf 10201374744) (lf 774704907479523466) (lf 774704907479523466)) (lf 8633913991695749628042) (lf 53331750412361) (lf 68727597867093)) (node (node (lf 1220629) (lf 15704809578) (lf 1220629) (lf 1220629)) (lf 12685090997) (lf 48934106587159) (lf 3187075)) (node (node (lf 50031738707979) (lf 15436636262) (lf 50031738707979) (lf 50031738707979)) (lf 1135011022429847708) (lf 121510733455517) (lf 3506497)) (node (node (lf 1859747) (lf 131957099724906) (lf 1859747) (lf 1859747)) (lf 15638012103) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 81604190059559036492267526) (lf 119857237147676) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1360121175480811558) (lf 132505178595473) (lf 13872528070710125068344)) (node (node (lf 30238247673863) (lf 11677769774) (lf 30238247673863) (lf 30238247673863)) (lf 828762948696850582) (lf 118211594469526) (lf 3277079)) (node (node (lf 120409073901723) (lf 128656685744206) (lf 120409073901723) (lf 120409073901723)) (lf 175930450886712) (lf 6376054815) (lf 3162451)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 62129722712141) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ce1c2838b0b6d 0x27d60e881d70b71 0x114a4fbc3e3074d 0x1eaa4fcc45707b6) (w 0x27f63ab89fb901e 0x1d5c386c80f0e19 0x28063fb872e93ff 0x280e2de827f0f5e)) (q (w 0x28164d985cd1375 0xdf2503c51310c5 0x56c4ffc1a913fe 0x26dc28988669413) (w 0x56c0d44a0b93d2 0x11e42294a0d86d2 0x1bc43fc4a0f812a 0x1d823fcc7b10cfa))) (q (q (w 0x281c4d947618dea 0x1fdc3fa4a0793b6 0x1f4a3adc75b1423 0x18a4509c7f50fee) (w 0xe9a50bc67d142b 0x203c3954a198a3a 0xd9c1b288ee9437 0x287e3fb879e943b)) (q (w 0x28862c787f58fea 0x15d42c74a238cfe 0x289e2e6867a944b 0x1bcc514c8170d8d) (w 0x1b1a515c1ad0e2a 0x28be37b8a2d901a 0x203c3f84a318fe2 0x1e6c407880c9467)))) (q (q (q (w 0x28de2c78a358d8e 0x16dc51cc9fb0fe1 0x1d2251dc5cd144e 0x28fe3cd8a3d901e) (w 0xdfa520ca310cfd 0x290e33f875b8eb6 0x16f4522c6f10f61 0x29265188a26948f)) (q (w 0xce2519ca330e75 0x1b1c40886ed0e96 0x1fe63fc85b89497 0x17a2526c30b0605) (w 0x9422a4a4f8452 0x294e21589f694a3 0x203c3e74a5588aa 0x28b252cc80d14af))) (q (q (w 0x1c5a516c6f706c6 0x1d5c1be47178dea 0x1b1c40686f714b7 0xa5252fc36314bb) (w 0x286c52d4a6184a2 0x289a531c28114b7 0x28562e68475142a 0x299608c820f060d)) (q (w 0x1c4a533ca1b0f9d 0x1152534c7310fae 0x11d42c74a6b8752 0xd8c1b2890e94db) (w 0x15bc2b8898894df 0x262c2bb899c94e3 0x56c0d54a7394e2 0x23c4051889894eb))))) (q (q (q (q (w 0x29de1b3836906c6 0x228a52aca5508ad 0x229253cc56f0aea 0x29ee53c899d0af6) (w 0x226453ec23f0501 0xd8c4784a7f912a 0x21f2541c3671503 0x262442c85510382)) (q (w 0x163c2c685070a26 0x26241e189a2950b 0x2a2609481be950f 0x2a2e1ef85bf0bcd) (w 0x2a3623b8405089d 0x18d2339c2e30ce5 0xca547c63b086a 0xf8c27e40218042))) (q (q (w 0x295c3d54a9187b6 0x16ec549c6230f57 0x2a5636485fd0b9a 0x17343408a130c49) (w 0xe9a54bc6c90bfa 0xf6c1e68a9988ee 0x2a7653481aa9537 0x1bdc54fc75706f5)) (q (w 0x2a8e51e87569543 0xdda552c60f0c65 0x1712553c6f70eae 0x1b041be4aa98422) (w 0x200c402879c9557 0x2abe08b81b8955b 0x52558c0a30375 0x2452559c94f1196)))) (q (q (q (w 0x5255ac8ef0146 0x244c45e8ab7812e 0x2adc4864ab991de 0x200255bc8ed12e6) (w 0x1cac1414abb8dee 0x2af61b1837c8e57 0x16343d186f30ebe 0x2b063d287a2957f)) (q (w 0x2b162c68ac38ebe 0x1caa3bcc7d70ef1 0x2af4395c7570dee 0x1bdc3b98444958f) (w 0x1b6c4524ac98f36 0x2b3636d885c9597 0x1ccc3bdc7a50ef5 0x1bbe377873e959f))) (q (q (w 0x2b4640188050eb1 0xdac44c4ad386fa 0x5bc0b9801495ab 0x2b66407878c95af) (w 0x1bcc3a84adb8f36 0x2b7e402874a95bb 0x2b743ca4ae18e1e 0x2b8e36d893695bb)) (q (w 0x2b9636d86cf1379 0x24d2573c6db1339 0x2b5e49788c115ae 0x233e4a988cf0029) (w 0x2b5c0ba816d02e2 0x2abe5578a7295af 0xdf2574cad91001 0x2b141be4aeb86ce)))))) (q (q (q (q (q (w 0x23b44b9801495db 0x234c4ab801495df 0x24bc460801495e3 0xe54375876a9183) (w 0xf0c2274af38e42 0x204e40986c695eb 0x25da50cc5191431 0x1aba57bc8fb0146)) (q (w 0x2644bb4af99006 0x1bc43984afb919e 0x2bc404c89788e63 0x25d404c801495fb) (w 0x2bf42b8894f1196 0x15cc2be898a95ff 0x23f257fcaff1603 0x23e2581c9790146))) (q (q (w 0x2c0c2b889750146 0x23e42b888fc960b 0x6240058186960f 0x6263ab8abc830f) (w 0x268246bc8d70029 0x26b2584c9b10ade 0x1cea585c9bd0ade 0x1d8455e4b0d901e)) (q (w 0xbcc5868756961f 0x2c4e37987429623 0x1e0258ac7f70f09 0x2c5e3f88781901e) (w 0x1f6a58cc6ef0e21 0x1d5a58dc6290dea 0x22f400a4b1d945e 0x1bd439a4b1f9226)))) (q (q (q (w 0x1dda591c2831643 0xc4c4cc4b25962a 0x2ca61088308964f 0x24a22b0c561074d) (w 0x2cae48d89170a0e 0x200a596c7810f35 0x1bcc38a4b2f900a 0x1c5628f868c8de7)) (q (w 0x1d5c37b87490675 0x26ea599cabd1663 0x2cde48d8b358626 0x78c3a387ff0e35) (w 0x1d1e05181be8e37 0x7da59cc0a30521 0xe52465c98f1196 0x23b40fb498f8eca))) (q (q (w 0x1d641be48ed93a6 0x78c37587209677 0x93c04d82948dd7 0x2cf602382948e43) (w 0x6ea59fc365112d 0x4340dc4b41812e 0x199c3464b4382ee 0x15fc2b888a4968b)) (q (w 0x2d2627a8456968f 0x2d2e578856f119d 0xdf25a6cac306f9 0x5fc0df4b4f8ebe) (w 0x24dc2b8893296a3 0x23f41278af096a7 0x2d5e25284fa96ab 0x2d6604c809711ed))))) (q (q (q (q (w 0x2d6e0ec81dd0611 0x5fc0bd8177119d 0x2d7e04b81be96bb 0xe4427f4b6182f6) (w 0xd9455a4b63871a 0xd9458f4b6586ce 0x2da60bd817716cf 0x52562cac50701)) (q (w 0xe025b5c17b02ee 0xd9448d4b119622 0xcec56f873c96db 0x2ab42c84b6f85ea) (w 0x2dc60bc81b8955b 0x1dca5b9c1790029 0x2dde3cd8b75901e 0x1e0c5bcc8050f1d))) (q (q (w 0x1cea5bec53316f7 0x1a22553c2f3154e 0x1de43894b7f8cce 0x26542ec89909703) (w 0x1b3436489ba9707 0x22c424888a2970b 0x1b6c36a89ba970f 0x2e2e36d898a9713)) (q (w 0x16ec5c6ca450f0d 0x2a9c48d4b8f89d6 0x2e460888144954f 0x1a3239fca010e7d) (w 0xe341e74a018616 0x241454a89029727 0x2a564858907121a 0x2e5644a836f11e1)))) (q (q (q (w 0x2e541ba836d1131 0x2e5e3fb8776972b 0xa525ccc2110b8d 0xf3c0288b9b8422) (w 0x2e7604d845508a6 0x2e7e4ec84911345 0x227444c87210029 0x1a8c34e8b868e43)) (q (w 0xda41b38894970f 0xe341c985c89743 0xc8638d83209747 0x1c6e45c88f50029) (w 0x2d8c45ccb5b0029 0x252c463801496b7 0x262c2ba88a0918f 0x15d44554ba5968e))) (q (q (w 0x16544564ba79366 0x16544da4ba99162 0x2ea42ba89b91757 0x2ebe16d80f2975b) (w 0x2ec645485751361 0x2ece46985751125 0x2ed6440814f1339 0x26c5dbc24f0521)) (q (w 0x2eee54d863a9773 0x2ef62b3835b033d 0x2efe28c84a109f5 0x179a10cc1d90431) (w 0x2f0631c863507ca 0x192616e86490595 0x1a2a40bc7a5102d 0xc0a5e1c5ad0b62))))))) (q (q (q (q (q (q (w 0x2f1e0878bc58586 0x2f261f183e90c75 0x242a5e5c6f10fa9 0x26725e6c8f90a0e) (w 0x2f3e44089bd0aae 0x2f461ce83a1090d 0x1fc43dcc80f0f71 0x188c509868097a7)) (q (w 0x2f5e1e3845497ab 0x2be25ecc23f0679 0x2be633f87f30dda 0x2f6e36286c10eb5) (w 0x1b14360872b06fd 0x18925eec1ff0e57 0x1fdc3f04bdf94ce 0x1b14360837897c3))) (q (q (w 0x203e40787dc97c7 0x2bda5f2c22b0549 0x19c2b9856f17ba 0x2f7604f801495ef) (w 0x1abc5f3cad106f5 0x1b14360855b17d3 0x2fb63dc880097d7 0x203c3e74bef8bde)) (q (w 0x1f7c402873c97e3 0x1abc55d87dc97e7 0x2aee36082b50c86 0x18725fac7f10d01) (w 0x17345ea4bf78b5e 0x16425eac6c10bfa 0x2cbc3f94a3f947e 0x2cc6598837a97f3)))) (q (q (q (w 0x8fc142873f05dd 0x26725fdc6c5056a 0x1b725fec9790af2 0x438c8bff8ffa) (w 0x27c57e4c0183c6 0x301632a88b29807 0x1aba603cbeb10dd 0x302e37b8c099002)) (q (w 0x1fc2606c8050fbd 0x2fcc1784c0f901e 0xbc2608c6c50c86 0x1fc439e867f09c2) (w 0x1f743ef86f70dda 0x19fa270c6c50d82 0x138c26e82f11466 0x1b1436084e10c8a))) (q (q (w 0x1b143608a9e89bb 0x138e0fc85bc89c3 0xbd23eec6c51555 0x2a7e362864317e6) (w 0x1f7e3ef88050f59 0x22d2555c6470b7a 0x1b045314bf3980a 0x301611f8a638d8a)) (q (w 0x1b7636f86dd0001 0x164236fc3db1725 0x2b7c3d64c138a26 0x1bb4396827e982b) (w 0x2cbc3e84c178e96 0x306e398827e9833 0x1a0260ec17915e1 0x1382519c2f31466))))) (q (q (q (q (w 0x1386179873b0dee 0x3dc60fc6c50622 0x115c36f84529843 0x308e551837c8dbf) (w 0x972612caa10e75 0x20143964c2784d2 0x1aba615c74b1853 0x30941784ad395a6)) (q (w 0x30b60fc8b10984b 0x30be188831310d5 0xdec618caa30679 0x242a619c6c50d82) (w 0x2faa61ac945047e 0x19542b9887b0626 0x26e42b9898297d7 0x246c2b98914986f))) (q (q (w 0x26ec2b989849873 0x261c2b989bc9877 0x30fe15a8c10987b 0x2ff42b7857312ed) (w 0x31062a486ae97fb 0xe9a621c55b0d5d 0xad419f4c4588f6 0x7fc1424c478d8a)) (q (w 0x1bd637a87529893 0x1ab23a9c6550d5d 0x1b046214c4b8bf6 0x313607b81be9887) (w 0x16760ef85ab0b39 0xcec627ca3d1001 0x314e378874098a3 0x5945e78c510d5d)))) (q (q (q (w 0x2dac49b82b515e2 0x234c4ab86c50d82 0x234e0a58a7b137a 0x25d226ec65509b9) (w 0x10245b5c9790ae2 0x1a02628cb0114e6 0x18a262ac5910fea 0x31663608c5788ea)) (q (w 0x1dca62dc5cd0d01 0x1bc43ae477394ae 0x15cc2ba889e94af 0x25e42c088a498bb) (w 0x29ec2048c5d98ba 0x1b143608b3098bf 0x295e52b87d49663 0x217262bc5cd18ad))) (q (q (w 0xdf2630c8470aea 0x15d444b4c638eba 0x2fc43234c659236 0x15762ae856098cf) (w 0x15864ab85731295 0xa025b5cb0116d5 0x1b1436088fd17be 0x31263628c4897bf)) (q (w 0x5457885751139 0x44427c4bb39766 0x1c6227cc0131432 0x31a60f1877f0ffa) (w 0x225647e85751129 0x31ae4da85751159 0x1d3c636c7d70f7d 0xa42638c5f318df)))))) (q (q (q (q (q (w 0xa42639c26b04e2 0x314c3d84c758446 0x16f460a8c468f63 0x314e2ca81ff047e) (w 0x1cf463bc8050f75 0x2bc42b988c698f3 0xcf463785f098f7 0x31f623f81cc98df)) (q (w 0xcf263fc4c9095d 0x1fdc3de4c818d8a 0x19042f787e18fc2 0x299e53382809907) (w 0x17cc1408c290f75 0x19c53147bb8d8a 0x30e404c8bdc9853 0x24da45ec913117a))) (q (q (w 0x2bea5eec9310ae6 0x10f404f8afd0ade 0x15bc49b4afb97fa 0x5e40bb8c85926a) (w 0x26cc2b789a2990f 0x26d42b789a49913 0x26cc2b9897c9917 0x1d943fe877e991b)) (q (w 0x323e1ca84990eff 0x315623a85cd18a9 0x1dba648c6530cfd 0xad419c476f8ffa) (w 0x325632a89869927 0x2dce4d5896f16e5 0x325e04f80a30e35 0x316a64cc1791181)))) (q (q (q (w 0x17f43584c5b8d82 0xb8426880f49937 0x17f431340f581ba 0x1fde3fb87ae993b) (w 0x13fa64fc3c308ad 0xe9a650c02b005e 0x2a4427d8ca3899a 0x28c2294ca58866)) (q (w 0x32a61de844e994f 0x18cc31c822d0bcd 0x32b61e284fe9957 0xe9a657c2ad0611) (w 0xb8c3384cb1898e 0x17c2659c6890d1e 0x1efc312827f0b6a 0x1bb437887cf0e5a))) (q (q (w 0x1d243a5874f0dee 0x1b1436085fd067a 0x143433f45b5847e 0xaa40f582a68ddb) (w 0xaa63628c6e854f 0x1a22378cb490a8d 0x1aac2e58b498ca6 0x1b043e788010c4a)) (q (w 0x32d62e5868e98df 0x1a2434682310bc9 0x18a43d585ba996f 0x1a3a65cc6c10f57) (w 0x94c14a4cbb845a 0x1b045f786b0997b 0x8fc533862697df 0x1cc41404a678bfa))))) (q (q (q (q (w 0x33060518456997f 0x86239acb1b0e69 0xc2458dc303044a 0x215442580149987) (w 0x1bdc40086b09097 0x33163e7862690ab 0x2ffc3b24cc78dee 0x523b2c3950002)) (q (w 0x2140dd41e583ca 0x332611f82a897ff 0x1a2a665c2c50611 0x333e1858ccd8b96) (w 0x78a668cc2b188d 0x7fc4844af395e6 0xbc417982b513b2 0xdfc3ab86f70e76))) (q (q (w 0x166a37bc6c50d82 0x15cc4da459b8b56 0x15cc47e473b92fe 0xf741e54cd391ee) (w 0x2d365a6858a99ab 0x15a62b483a10ad5 0x1a322b5c7a50fb1 0x6a266bc6890462)) (q (w 0x167207ec57f01fa 0xaf418145c18b82 0x336e402870e99b3 0x204266ec6551481) (w 0x337e363853116f2 0x33862b786cd0a9e 0xfbe1f783f70ec9 0x53407e8ae10679)))) (q (q (q (w 0x338e367837a95c3 0x1872521c6d51485 0xcdc323461d8872 0x21543c64ce58be6) (w 0x13cc26c478d8a62 0x17f42f7485589ea 0x8c1f0803299cf 0x18ea117c22f0047)) (q (w 0x2cb42c74ce98bb2 0x336c3c74ceb89d6 0x124c24587648f1f 0x33b618e837e99b7) (w 0x18ec31982750c39 0x1efc3eb879299df 0x1efe1fa85f30a62 0x294c1d384350bf1))) (q (q (w 0x5340d44cf187c6 0x28843404cf386de 0x13fa510c5cd0a26 0x153c29a4cf58786) (w 0x31d663a829499ef 0x33e6027804708a5 0x162a408c8110d8d 0x33f62998cfb95b6)) (q (w 0x1e5432087a50fc9 0x1b1c550880c99ff 0x34060e281bc9543 0x6da2b5c56b0f45) (w 0x10fa681c085038a 0x1e22682c58f16ee 0x1b1a589c2f11626 0x1cc5154815902a)))))))) (q (q (q (q (q (q (q (w 0x342658c82f09a0f 0x1e163c28a1f0b15 0x209250fc4650c45 0x205c3c44d0b88ce) (w 0x1e742c548178d8e 0x2d32686c803100a 0xd5c4394d0f8ab6 0xd5e2a78551121a)) (q (w 0x2042688c30b1485 0x1aac4018d13900a 0x34562a78b4c9007 0x6fa3b5c76b0729) (w 0x2b443584d178132 0x2a4c2db4d1986f6 0x346e31586889527 0x1e8c3d288090d61))) (q (q (w 0x1b1c663880c9a3b 0x1e263d28788901b 0x1b1c19f86f51031 0x313e62786b0998f) (w 0x284c3114d1f8676 0x1d12690c5cd144e 0xb427d47458ec6 0xa42274d2389ee)) (q (w 0x9422b4d2588a6 0x162a693ccad078a 0xb422b4d299a3a 0x1d6e3ad86809a57) (w 0x34b669183cd09ed 0x34be1d4850109ed 0xf3e2278d25079d 0x862698c4650b19)))) (q (q (q (w 0x34ce18083030056 0x163269ac7f70b6d 0x2b6c2c64d3788ea 0x1f5c3d0858c9a73) (w 0x4240d447d58faa 0x1f5e52c86c68353 0x13a252cc22b060d 0x1a3a69dc79f162a)) (q (w 0x34f62ef85c5044a 0x177c69fc20d0b89 0x1d9e3b383949a83 0xf2a67dccfb0a61) (w 0x350e2e185c5005e 0x293e2e18a4f0b91 0x1d2e19e8d130e95 0x1aba689c5d90d11))) (q (q (w 0x35163d187a51012 0xf3a68ac56f1a29 0x8a42f24d478806 0x2e840bf8a829a93) (w 0x13fc08e85269a97 0x1da41ca4d4d89ee 0x1e943ec86288ed3 0x4c408547a38f46)) (q (w 0x353e3fa867a8fb3 0x16dc2de821f0bad 0x110c5bb858c8baf 0x354e23380731aa3) (w 0x163a1cac77f0729 0x1e943ca477f9592 0x2b262e585b68f2b 0x35565d081291439))))) (q (q (q (q (w 0x10fa3d7cb970f5d 0x308c19f4b978762 0x1d266058748867f 0x18ca605c3c309ed) (w 0x7e42dc4c238bb2 0x35661d484449aaf 0x16726adc31106fd 0x89c010459d8726)) (q (w 0x2ebe0668bae8043 0x166a2e0c38d0b81 0x774165459b83be 0x85e0ec82168597) (w 0x12b210ec1d90439 0x16c433844ad8722 0x167e0ef859e8ce3 0xb221e5c38d0795))) (q (q (w 0xe4425842c983ba 0x95e0ed82568963 0x97212cc1db04b1 0x76c12d425d83b6) (w 0x10461c7841084b7 0x12ba255c3910955 0xe4425944af8722 0x86e0ec821a8967)) (q (w 0x2a2a166c1dd0599 0xe341e64a8b8b5a 0x19ce2d88672879b 0x105212fc1db04bd) (w 0xe3c2094415871e 0x103e1c7840e8827 0x294a20bc38f082d 0x16b42f24a53871e)))) (q (q (q (w 0x17a62d685e88bcb 0x186a30fc5af0c3d 0x16b42f3461b8b5e 0x19260ee86488bcf) (w 0x325a57dcafb14f5 0xe4463f4c978132 0x309e0ed8c2698ff 0x289a66ac38d19a9)) (q (w 0x16a43314a278da2 0x289636d8a248cc7 0xffa1ddc3850775 0xe1c1fe43ff870e) (w 0x19962d4866487fb 0xae2330c5a90cc1 0x169c30642b983aa 0x182e2d3860a8c1b))) (q (q (w 0x126a24cc3890931 0x74c121449b8712 0xee61c283b88487 0x2e922cbc1d70b2d) (w 0x2bfc5d24b05960a 0x4460888bbe95ff 0x31925dec05d1779 0x15ec50648bd917a)) (q (w 0x2efe04b8cbc941b 0x29b265ec56f19ed 0xe3454d4a6d8dae 0xde61b183789537) (w 0x29ea51dc6d11475 0x23a45b94aaf955e 0x6a61b981a896e7 0x329250ac6d51429)))))) (q (q (q (q (q (w 0x2e5453f4ca596c6 0x29c65388a8494ff 0x2e72390c8930e41 0xdac5b74a85801e) (w 0x29e657b8a7886d7 0xfba57bc57119d5 0xdbc57043ef870e 0x2dbe36d8b4c95c3)) (q (w 0x336a5cec5731a09 0x15bc67e4cdb8712 0x2eee1c68bba99d7 0x288267bc6cf14b9) (w 0xd8c68c4a218da6 0x2a9e5b68aa699fb 0x262ac6d718a9 0x1ba400046e78dce))) (q (q (w 0x1b8637080008dd3 0x2371c6e30001 0x1c640f140018dca 0x1c6638e81e28dcb) (w 0x1b1a0f1c71f03c5 0x201438346c79032 0x1c263d287088e0f 0x1db2385c7630e15)) (q (w 0x1ff437e471d8ffa 0x1c7e3fe87228dfb 0x1fa2370c7ff0dc1 0x1fbc37147238fde) (w 0x1c663f787188dc7 0x23b1c7ef0ecd 0x1e6437340018f9a 0x1d9e3cc87688dcf)))) (q (q (q (w 0x1ca2382c7550e09 0x1d5439c47298eaa 0x1ba63aa86e88e73 0x520ecc1d90029) (w 0x77c00a41e983d2 0x73e0e7801483bf 0x520edc1db0029 0x79c00a41dd83ba)) (q (w 0x1d56449801483cf 0x523b4c8db0029 0x238400a476d91ca 0x1e9643880148f33) (w 0x523e6c8e90029 0x208c00a47e991be 0x1e00381f6802b 0x7da006c00d03ed))) (q (q (w 0x23140fb40118022 0x168c1c5859683ef 0x1fbe4ad88d68b2f 0x167a3fec3930b35) (w 0x8a4545459f8b56 0x77e1c981de8fff 0x7da0e7c8c3039d 0x2c0458241f792b6)) (q (w 0x1d5644e8754900b 0x1db23b4c95f0ed1 0x259c3cc476d92d6 0x1e9643c87a48f33) (w 0x1fa23e6c96f0f99 0x20b400a47e992c6 0xde63678378802b 0x2f620d4c57f0351))))) (q (q (q (q (w 0x1b4c538436d86da 0x208e0018a849033 0x113a438c6cd1a29 0xfd45cb48798752) (w 0x230e5bc87749127 0x9d40f585e70c75 0x235e65588c597ee 0x2a0a46dc1550675)) (q (w 0x1c0ee48df8d3a 0xfd466f48e1801a 0x23a63b0837c91cb 0x256e2e985d515e5) (w 0x330a4b7cb2f0d59 0x3022538c00501aa 0x2c942234a85945e 0x2c160a781a89517))) (q (q (w 0x6aa5cbc6151955 0x14da5ecc4471702 0x12c20a4c0996f6 0x2fda66fc455089e) (w 0x3416319863b04ea 0x1f42406c5fd1019 0x47c0ef47d192de 0x295c55e496f824a)) (q (w 0x1f5e3eb86229a2b 0x1ea2256c0d50959 0x172c3ad47a98dd2 0x1c38d4d198c66) (w 0x1f0a6aec00d0022 0x140c54d5f91d2 0x3f60a780fc9ac3 0x358e163811f0605)))) (q (q (q (w 0x17ba6b2c5d919dd 0x47427d4d6798ee 0x35ae1e484fe9ad3 0x11126b6c12103b5) (w 0x14c26b7c06f076a 0x2cbc3d648c39186 0x2ba657485329ae3 0x35ce2fe83f50f19)) (q (w 0x14c46bac7950f65 0x35de1fa83b10b6e 0x14c432085ed0d55 0x1de422346ab965e) (w 0x35ee3b083809af3 0x2e4c22a4d7d9016 0x10546bfc04b0006 0x47c38d4d81879e))) (q (q (w 0x155c5694d83824a 0x40c2744ad38caa 0x361e01381d89b0b 0x362632a855715f1) (w 0x290a6c5cc0d0c81 0x1d9c3e44a438caa 0x31b43c3460b8c16 0xec42ca84e70bde)) (q (w 0x6f26c6c49107ea 0x2f4c6734d8f8116 0x2f4e32a8595144e 0x24326c8c1250379) (w 0x2a0c52e4d938d2e 0x365e32a890c9b2b 0x181c5794d998d2e 0x5e438d46078c12))))))) (q (q (q (q (q (q (w 0x1a8c47d4d9b82fa 0x367e2fe86229b3b 0x13ea6d0c30b06f5 0x194c3464da38912) (w 0x369e1d885b69b4b 0x12c46d4c0db14e1 0x36b65f087909b57 0x13fa67fccff0a61)) (q (w 0x172c3194daf8052 0x36ce32a8a849b63 0x126a6aec9011ab9 0x6c1dd4395872a) (w 0x126e08b84fa8777 0x15962b28567074d 0x12c26dac6eb0f95 0x36de27e84f701aa))) (q (q (w 0x176e1e085db0b85 0x170a6dcc60503c5 0xf042e14dbb8b3e 0xf7c1ed86329b7b) (w 0x370608b84fc9b7f 0xeee22183bb087d 0x198e34082d30cc5 0x19ea6e1c465146d)) (q (w 0x31c24c46638cc6 0xffa063c6430c82 0xffe222843f0076 0x35aa24cc4650b1d) (w 0x17b43564d6b8256 0x37161d484fc8bdb 0x19e41bd4dc78b6e 0x109c20e85ee9b93)))) (q (q (q (w 0x372e68686ae883b 0x2b0e1bd8ac30b15 0x37362e483df0b89 0x16da69dcd3b0b15) (w 0xf2427e4db19b62 0xf8c1f48aa49b9f 0x374e06b83029ba3 0x139a6eac3e91a09)) (q (w 0x19e43574dd78762 0xf6c6db4dd999c6 0x11a43144ddb873a 0x377e16283009bbb) (w 0x51c0a480c901e5 0x37866d0868c8293 0x158e2b1855f074d 0x17142e1802f042d))) (q (q (w 0xc1c16b82ca9bc7 0x49410a8de58612 0x37a6280868c9bcf 0x6fc27e80671ab1) (w 0x37ae2628a529ab3 0xe9a6f6c30b0d15 0x145c1d34def8bc2 0x17742e14df18a36)) (q (w 0x17762ee8dbc9be7 0x36f62e183dd1a85 0x148e2918521074d 0x37d618182dd0ce1) (w 0x27da6fbc4d31965 0x32ca4fbc4cd0866 0x1a2a6fcc39d0bc2 0x32ca6fdc66d064a))))) (q (q (q (q (w 0x90a6fec39d07ca 0x190238fc6e50e3e 0x170a6ffc81317c2 0xb0c1844e018b96) (w 0x3816192868c9c07 0x2a82703cda50d5d 0xca43474e098616 0x18d4115868e9c17)) (q (w 0xa92706c60f0bc6 0x34543144e0f84d2 0x17940f686709a2b 0x162c56d85349c23) (w 0x384e606881095b7 0x12446eb4e158c8e 0x381240bc8171c2f 0x34f46f14e058cd2))) (q (q (w 0x367e2328d9e9c33 0x170a70dc22d0bc9 0xf741e74e1d8786 0x16542db4e1f889e) (w 0x113c57a83a91206 0xf1452884fc9c43 0x388e26483a694a3 0x190432382d10cc9)) (q (w 0x36162848d849c4b 0x2dba713c04908a5 0x19546e54e298a02 0x38b63c084e69c57) (w 0x6b23fac7f50b15 0x17f468e4e2f8212 0x1d9c3f586609a3b 0x328e2168ca28cc3)))) (q (q (q (w 0x13ea718c06708a5 0x18ca719c4a70246 0x176457a8e35885e 0x100c2274e3788ee) (w 0x38ee23b8c449c73 0x351a71ec47b1951 0x13c0dd4d478736 0xef466f4e3f88ae)) (q (w 0x231621788c49c83 0x32aa721ce351a09 0x45418148c5918a 0x32c62168cb09c8b) (w 0xae2518ca310d01 0x1d9c3f547378e6e 0x3926283858e9c8f 0x10042db85cb1a09))) (q (q (w 0x392e22a84530752 0x393627f844d0a8d 0x3312727c3d90b6d 0x13142584cc58bfa) (w 0x13f406a8c0a9ca3 0x34467a4e538786 0xfa45274e5581b2 0x353c2c74e578b86)) (q (w 0x39663c487e49a9f 0x190472dc8e90fcd 0xefe1df8df29cbb 0x37ce23a87a314d9) (w 0x370272fc49109d1 0x139a6e0c3c31432 0x47c0dc4e618922 0x14c45bd84ec9cc7)))))) (q (q (q (q (q (w 0x399e286890a9ccb 0xe6c1ee8dd119bd 0x1ce639c876a9ba3 0x39ae1688e698572) (w 0x1f02736c66d0d19 0x362c3c14e6f8ef6 0x39c636c8a5c9b17 0x16da739c74505e5)) (q (w 0x39d617887b18f62 0x23f473bc6db14b9 0x39ee2ec85c29cf3 0x1faa73ec69b1965) (w 0x156c6944e7f8dce 0x3a0626786709a53 0x156c6e54e838d16 0x3a1608a81bc9b97))) (q (q (w 0x1d4a743c43100c5 0x3a263ce8b2f0d86 0x23e2745c1550a65 0x3540ec4e8d8a12) (w 0xf1427e4e8f8056 0x3a4e18e89289d23 0x213a313c4690c4d 0x153c55f4e95822e)) (q (w 0x2cac2898e94957f 0x15445b74e959252 0x3a5e2a0845696df 0x295274cccad078a) (w 0x32b41e284fd098a 0x1d8418e83809d37 0x295e52b8c9c9d3b 0x2b0a74fc09b08a5)))) (q (q (q (w 0x2af2561c513063a 0x5643734c319862 0x100c507415782ae 0x440068b1e9d43) (w 0x119c4134ea3923e 0xe8434d8cde9d4b 0x3aa62a88cea9d4f 0x3802751c0071d45)) (q (w 0x2341494e018b26 0x3ab631782909d57 0x2c7a757c2990521 0x167a758c1270242) (w 0x26c22b4eb38d36 0x31d410d82949d6b 0x39842488b7c9d6f 0xa4c613829496fb))) (q (q (w 0x351632a8d449d73 0x12b275dc0a308a9 0x1e045fa44ad898a 0x3af6215841497eb) (w 0x385a75fc4671739 0x385a545c3b11516 0x139a604c4911812 0x2c7a5bdc53716f6)) (q (w 0x16e2760c17b02ee 0x198a4fec38113fa 0x247c7514e479c8e 0xda436d8a289d47) (w 0x1d6e2e6875a9d87 0x17343408a390b75 0x32c0d04a39863a 0x8a410d41a1833a))))) (q (q (q (q (w 0x3b1e13886389d8b 0x23bc55a80911d49 0x66c13b80629d4b 0x5541b640638332) (w 0x53c2bd81aa8333 0x2cdc28f885c8337 0x38c40d342778622 0x1b1419d87510de6)) (q (w 0x309c14941a798ba 0x3b2e14a88949d93 0x11c5d985431a4d 0x2e9472a83c308ae) (w 0x3192766ca7b18ba 0x2f2c64e4ecf995e 0x3b4e1848c649da3 0xa0c32381ff1d9d))) (q (q (w 0x1f6c3e78b21101e 0x3b444034ed58d8a 0x2e9a76bcc9b1da3 0x37c44598a4f17a6) (w 0xfb422484f70a02 0xe9c24e88af18ba 0x1a5445a8ba51762 0x1a6c2cf88b118d6)) (q (w 0x293e44e8a7b0d3e 0x2fcc7668d21174d 0x27dc6f885471166 0x2e945d886c10a02) (w 0x348622c889d14f6 0x3445d98173180d 0x194c269830b0a8e 0x17344598cb70d1e)))) (q (q (q (w 0x2e9c5d68a930b96 0x13dc27d8c0b0752 0x17f45278d271a42 0x1a6c45a8c6b1162) (w 0x22bc24e86950d3e 0x11e423e847f074e 0x2e945d886c108b2 0x229444e8a7b18ba)) (q (w 0x151c0688bb288fb 0x114c2698089149f 0x2bd453d8bb1196e 0x2e9427d8d2318ba) (w 0x28ec2c18a92980f 0x1734360859517e6 0x1a6c45845839166 0x1a9c2fe85831a43))) (q (q (w 0x348c34f8c6a9a47 0x2bd45d388a514f6 0x22bc5d2847d18ba 0x2e9427b8c070752) (w 0x29ec34a88b508fa 0x301e44e8bb1074e 0x1a7c63588791a45 0x2e9c4528c071be2)) (q (w 0x2e9423e8c5d15ea 0x227434a88b5115e 0x332243ccbb114f6 0x52c44c8bad0bfa) (w 0x151c351869b18d6 0x2bd45d38a7b0d3e 0x17c2603cba518ba 0x17f411f8c9b17da))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c44c8c6b175a 0x29ec36086a30d3e 0x2254603854917db 0x1a5445a8879141e) (w 0x22bc57a8ba714f6 0x32a45d28c5d08fa 0x21e623e8c5d174a 0x11f462e808908a5)) (q (w 0xf140478450980f 0x1ed459082809953 0x172c11f8d238b6e 0x33bc44c8c6b175a) (w 0x1a6c2a386a30d3e 0xea457a8ba70d8a 0x113c34a845300ce 0x2ec453d8ba518ba))) (q (q (w 0x36c65228db09db3 0xdb4664874f0bf6 0x1a7c34d8c6b175a 0x32fc3a74edb94f6) (w 0x310a65fc23f06da 0x226276eca3d1002 0x3b640a581811db6 0x114c1d48095112a)) (q (w 0x29ec2528879089e 0x11f462e8af5174e 0x301c5d94879974a 0x31745d28ca910f2) (w 0x23c22a487988fa 0x8fc7654c07878a 0x48c2f98ec5046a 0x145c3d684fb18ee)))) (q (q (q (w 0x23146828e4b1132 0x1a6c5d686950d46 0xf0c1de8ba7074e 0xfb444e8bb108aa) (w 0x129462f8c6b0802 0x102c23e8c071766 0x2e9453d8c5d10f2 0x2fec0fc85c89953)) (q (w 0x167c3518899118a 0x22741d38ea71162 0x317c6358dd50802 0xc5404a889500ce) (w 0x227427b8df11166 0x2ec420084f918c2 0x113427f812318ca 0x301c5d984a51952))) (q (q (w 0x21e42058ba508fa 0x29ec34a8c5d14f6 0x48c0958bb2812b 0x1a5453d44f9974a) (w 0x1a8c7648eb697f7 0x31940fc81ff112a 0x13ec3fb84f90b7a 0x160c67385170f7a)) (q (w 0x129434d88b1175a 0x11345d38bb3074e 0xea41e183c5077a 0x229444e8ba51762) (w 0x29ec205840107da 0x2fec45a85fd18ba 0x317c6358095115e 0x2f4c690458390f2))))) (q (q (q (q (w 0x13dc2808df11166 0x16e25e9c89d094a 0x2eca654c7bd0fee 0x2e945d88bd3180e) (w 0x102c20083ed08fa 0x317c6358c5d14f6 0x22d404a88af10f2 0x395a5e9c58317f6)) (q (w 0x2ecc7298df11d66 0x31745d28bb1180e 0x2f4c5d34c0794f6 0x102c04a8583180e) (w 0x11f443c8c5f0802 0x25644e8a7b18ba 0x31745d28d27149d 0x2fcc61f447d94f6))) (q (q (w 0x1a8c4588bad1132 0x13e463283150d36 0x22cc27f80f714f6 0x13dc50c8c611be2) (w 0x160e44e8bb1174a 0x115c4fb80470a8d 0x160c43cc40b089e 0x227453d8c5d1762)) (q (w 0x11f22c1cba509ee 0x113c43c8a4f93ee 0x13dc27f85830802 0x29ec62e8ba51762) (w 0x34744574583913a 0x2f4e22c84770b22 0x11d4556caad1935 0x1542fd843a980f)))) (q (q (q (w 0x1c2c59781930d62 0x15636087a70f3a 0x18e421d827300bd 0x39c10f871880bf) (w 0x6442de85b70ec6 0xff438589fb0ee2 0x90411d880b1002 0x17ec5f782a90d62)) (q (w 0x1542c8847100be 0x224421e841917a6 0x301c45788a71136 0x1b0440f886f0ab6) (w 0xc244fd84e280ab 0x2aec6218c651002 0x156c02a8df117e6 0x22644588bad10de))) (q (q (w 0x1a6c0a580d702de 0x14a45d885470d46 0x254452889d14f6 0x2ecc1d48c6b116a) (w 0x13cc2808c5d078a 0x1ed202acba50b06 0x172c2db805f961e 0x226460388af0c66)) (q (w 0x10e434d8bad0d46 0x152465284cd074e 0x1b0428084f300aa 0x229444e8a7b1762) (w 0x31ac45a8095103e 0x2e942c183bd0752 0xc2c73a405598ba 0x2fcc344868d0b96)))))) (q (q (q (q (q (w 0x226415a8abb0ca6 0x1a6c4588bad0d46 0x13e423e8c650a92 0x1b1402a84fb01ee) (w 0x160c1d488b514f6 0x37845f94055974a 0x1d845978c430ca6 0x1b1436087b50f5a)) (q (w 0x37dc34440e7916a 0x11646098c60843f 0x2024677811d1582 0x2aec62188af18ca) (w 0x87c4598bf30b9a 0x13cc07385b70b96 0x15241d488b50d82 0x31741de856310de))) (q (q (w 0x22745d88a7b174a 0x11f65d688b1114a 0x26c4578ed91129 0x32942808453180e) (w 0x1a8c44c847d09f6 0x31ac45a86c10d36 0x31742c1854900aa 0x22945d88a7b174a)) (q (w 0x29ec29e8095103e 0x138e329885488fb 0x20040c88c4301be 0x1d4451e8a9b0e12) (w 0x22545f6836d115e 0x39c2de81f9052a 0xea42d98bb109e6 0x22c462e8ba5078a)))) (q (q (q (w 0x29ec35188990d36 0x37e45288b50ab6 0x37c45978bf31885 0x14042c88bd30f3a) (w 0x11642ad80df09f6 0x11c4588bad10de 0x52c0b98cf9009a 0x15423e85470d36)) (q (w 0x31745d28bb10d82 0x22d4452889d14f6 0x310a02ac58318d6 0x13ec59780c909c6) (w 0x23147258df10f5a 0x156c5f785fd115e 0x11241f688b50b66 0xef420083a7089a))) (q (q (w 0x72c03140df913a 0x2eb406f886f01d6 0x44434d85450a76 0x100420583a71766) (w 0x160c1e283bd00aa 0x29ec62e8ba51762 0x31ac04a88a5113a 0x32cc7088cb680ab)) (q (w 0x19045f8862280c7 0x1b044598bf30b9a 0xab415a8ed281bf 0x203c2dc864703f2) (w 0x1b0431187cf13f6 0x197432d8af281cf 0x17c4320823b01d7 0x2eca23ec7b9101e))))) (q (q (q (q (w 0x3312271c09b0142 0x39c2e885cf08fa 0xe9c20c806309e2 0x224444e8bb10d82) (w 0x12742d988a71136 0x17f406f86a31132 0x207c23a8c6b116a 0x2eb445788a5012a)) (q (w 0x2e9453d84a31162 0x113a23ec0550912 0x11f41de851b1bfa 0x22bc23a85fd01be) (w 0x207c4528c5d1762 0x122463588b5012a 0x2e942518bad1162 0x37e02a8a7b0a7e))) (q (q (w 0x11f63e18b2114fd 0x8fc23e85fb0be1 0x26c02088950876 0x114c69280671766) (w 0x37c71e83a708ee 0x1a8c29c853f1132 0x31ac44e8c5d1762 0x128c5d6849d094a)) (q (w 0x1565d28a7b00aa 0x37e2de87df0c81 0x15223ec69f14f5 0xb2202aca7b0d3e) (w 0x1c643b842c985ba 0x17fc30083fd05a2 0x17cc320864703f6 0x1ee4407827f0be2)))) (q (q (q (w 0x1b143ed87cf1642 0x29ec34a80548a7b 0xe9c2ed8e5680ab 0x317c200859f1be2) (w 0x22ac1e1889d1762 0x12742518c5d00aa 0x13f22c1ca7b174a 0x39ca2edc4f71d1e)) (q (w 0x19ec63287fb062a 0x2fcc63080f709f2 0x37c450c8cf51166 0x7e42ed85010b06) (w 0x167c2e185c90b96 0x2ec436286c11162 0x15445583c3113a 0x100462f8bfb174a))) (q (q (w 0x1a6c62e8a7b0816 0x12942a3458394f6 0x176c01389f71766 0x2bd444e8a7b1762) (w 0x31745d283c308ae 0x15445585831d9a 0x172434f859e8bff 0xf0c44e85ff0c03)) (q (w 0x154455869b18ba 0x18022ffcba514f6 0xf0c53d869b113a 0x317402a88ab174a) (w 0x2a3462c88ae8c03 0xf9450d83a70f9e 0x8fc2e182850b96 0x1a7c44c8c6b0b3e))))))) (q (q (q (q (q (q (w 0x22745d886c50d46 0x19c57a8095103e 0x225453d88a50d36 0x160c22b85ff0136) (w 0x1544558ba50786 0x25630081f918ba 0x25424e88791815 0x15445583c30bfe)) (q (w 0x31745d28bb1113a 0x7e4519405594f6 0x3acc2e185c90b96 0x145c63089bb062a) (w 0x1a7c36286c10a32 0x13e4632850101ee 0x255c1e18c0b10f2 0x2ec453d80550aea))) (q (q (w 0x25662e8ba519ea 0x2bd22c1c69b14f5 0xfa41d38401149e 0x2542c1859f0b86) (w 0x33d4605869f10f2 0x31745d28bb10786 0x1542ba895714f6 0x13fc527844e812b)) (q (w 0x255c5d284f710f2 0x317453d80550aea 0x1a8c49b45ff9762 0xbc4311c2b50c03) (w 0x26ec18a80f70d8a 0x21e427c8c651be2 0x100450c8c6109fe 0x2ec453d8c5d0bfe)))) (q (q (q (w 0x13dc02a857512ae 0x1a544de4719974a 0x2c343f8867f0caa 0x1542ba8a7b0d82) (w 0x26ec18a87190a02 0x21e427c8c651be2 0x100450c8c6109fe 0x255c4dc84f70bfe)) (q (w 0x317453d80550aea 0x29ec34d8bb1174a 0x1c660388a628bff 0x52c76d847f106a) (w 0x1a8c49b823f18ba 0x1dc602a857514f6 0xa423edc4491189 0x1fee5fb862f04de))) (q (q (w 0x21560f582991781 0x97475b8d110605 0x235c22587fb10aa 0x151c06b8771112a) (w 0x195451d89b70fb6 0x14046f884cd1376 0x255c5d886c509f6 0xe844dc83bd0752)) (q (w 0x2e9c2c18bad18d6 0x17fc1e28bb3012a 0x1a544de8ba518ba 0x1542ba8a7b0d46) (w 0x195418a8c108ee3 0x1a245228ac88fb7 0x304417886530e82 0x1f7c32147fb8d8a))))) (q (q (q (q (w 0x172c32985b70fbf 0x1fec185868f0d1a 0x319415a87db1376 0x1dc407b84f309f2) (w 0x1a5435189bd126e 0x29ec5d9811118c2 0x2e942ff83c50752 0x1542ba89b918ba)) (q (w 0x2545d38583175a 0x21e631882908ee3 0xc041148d490432 0x151c023804d19f2) (w 0xab415a8c651882 0x26e41e286c10c86 0x1dc42058695137a 0x29ec5d28c5d077a))) (q (q (w 0x303402a85751762 0x172c2db87ad165e 0x17fc1d48583175a 0x1a3c6d28095174e) (w 0x2252448cba50a2e 0x231611a823f0522 0x5342a3855f1101 0x1bd4640455f8296)) (q (w 0x18c44624a338f6a 0x8fc44a809b08a6 0x172c2db8cb71466 0x29ec2058ba71762) (w 0x1ab2462c65318ba 0x28ce36085fd1da2 0x28ee36286c117cd 0xa6444a823f0e31)))) (q (q (q (w 0x17ec31a822b001a 0x11fc41a8a3b0d5a 0x33e422c8a33136e 0x87c329866f0a8e) (w 0x26f42c186c10d12 0x1a54448830b0a2e 0x15d45d28c5d0816 0x1dc45d88a7b00aa)) (q (w 0x4dc077471998d6 0x151c26c817305c2 0x16dc3d68b2f1882 0x1c642e58685118a) (w 0xea436088910abe 0x2e9c2c18bad18d6 0x1a544de800b012a 0x17fc1de87710816))) (q (q (w 0x1542ba8a7b18ba 0x1c665d2851709f6 0x8ec15885d518d1 0xcf419d85b7018e) (w 0x200437a89fb101e 0x1b143608c411016 0x26bc53d8529168e 0x12d402a857511a2)) (q (w 0x7e414a40c78caa 0x27ec1b685bd112a 0x175640588010dea 0xff411f80710f75) (w 0x263c14a876f112a 0x16dc2de85d303f2 0x29ec2948c5d087a 0x1542ba89af12aa)))))) (q (q (q (q (q (w 0x1abc356842700be 0x26dc23f88350baa 0x13467c84591466 0x19540638547008e) (w 0x24dc2af87191376 0x102c34a89bd0d46 0x31ac5d68771006a 0x2545d38a7b0d82)) (q (w 0x26e462e85ff0752 0x12d402a85750b06 0x2f8a02fca7b0d3e 0xc2c2de87b50ec2) (w 0x31e184830303f2 0x28f42a488011935 0xab406b833b0a8e 0x16da1fec6c50d82))) (q (q (w 0x2174522851f140a 0x69c19d80fb0e9e 0xff40638c65056a 0x1b14229809b1766) (w 0x31ac4dc83c50752 0x2e9c2c1869f175a 0x1a8c49b84fb012a 0xe9c2008695137a)) (q (w 0x2e942ff83bd00be 0x317453d89571762 0x3aa063c0550aea 0x2a4c51985d10b9e) (w 0xaa411d80c708b2 0x23444d789550d82 0x2eb420c89b90752 0x17f43518937174e)))) (q (q (q (w 0x1a5434f8c6b137a 0x17fc1de805f074e 0x15d44ab8bb1174a 0x29ec04a858300aa) (w 0x5bc5d940c798ba 0xf142b1854702e6 0xef402f83a70802 0x255c5d88ba50bfe)) (q (w 0x29ec62e80550aea 0x16dc6b886ac81d7 0x18c4dd8a050caa 0x332444a80c709e6) (w 0xea436089b70bfa 0x1a7c5d68c6b1372 0x53404a8ba70b06 0x1a8c49b80eb1102))) (q (q (w 0xef402f8695137a 0x29ec5d28c5d0bfe 0x31e02a85751762 0x13e463282b5034d) (w 0x26ea0b7c05501ee 0x2f8428f86430caa 0xcec07d874d10ba 0x2e9436282b5034e)) (q (w 0x151a0d3c0550aea 0x7e4677830901ae 0xaa62db85bd0b96 0xa2454786870bcd) (w 0xab41848303040a 0xaa43da86f50676 0x5bc27d81a718ca 0x3b6c44a809b1766))))) (q (q (q (q (w 0x534063847708a6 0x1a8c49b80eb1102 0x1a544de869f175a 0x26e402f83a70802) (w 0xea41e283bd0b06 0x2e945d886c50bfe 0x15d44ab8a7b18ba 0x17e04a8ba700aa)) (q (w 0x2565138c0f0c81 0x1b1436087350505 0x31c04d8894818f 0x2ecc200844f08b2) (w 0x172c0fc80271be2 0x19c2e185c91cae 0x255c62e8bb114aa 0x127425280550aea))) (q (q (w 0x17c5d284ef14f6 0x138c52a40c78c42 0x15d44ab8c5d1762 0x29ec24e84a500aa) (w 0x3ae02f8ba509de 0x24dc64e823f0a79 0x1a543518459137a 0x1b0401a840b089e)) (q (w 0x26bc2948c5d087a 0x13bc4dc848911a2 0x2eb463580eb112a 0x255c2cf80c7174e) (w 0x17c25180550aea 0x5be23e8ba514f6 0x1a544de8ed51939 0x13c44dc84890d82)))) (q (q (q (w 0x2e9c5d68c6b112a 0x128c4ab859f018e 0x11f45d28a7b00be 0x69e02a857501d6) (w 0x1dac375831f0eb5 0x26ec04a86570cb2 0x28646f8823918c2 0x113c1f684010f76)) (q (w 0x69c22c846d08e6 0x2ecc013808f106a 0x2ec436286c102de 0x23444d7895518ba) (w 0x14044dc84a50912 0x31ac075889509de 0x167c0638ba7175a 0x128c02a857512ae))) (q (q (w 0x11f45d28a7b00be 0x7e4654409580ce 0x2ec404a8a54818f 0x1542ba895718ba) (w 0x2e942778a7b093a 0x14fc53d409580be 0x38f454c40eb80be 0x2544db80eb089e)) (q (w 0x255c62e8bb109de 0x17c24e80550aea 0x24da04aca7b174a 0x31ac35189bd14ce) (w 0x26c23e8695112a 0x115c03380251766 0x129436286c109fa 0x2545d28a7b00be)))))))) (q (q (q (q (q (q (q (w 0x317423b89b708b2 0x39a075c0550aea 0x26f449b8a050bfa 0x2ec434a86a300c6) (w 0x128c4dc849d0912 0x26dc5d28a7b00be 0x2eb45d380550aea 0x13d45d3847d18d6)) (q (w 0x116423b80eb0786 0xe9c04a84a318ba 0x29ec5d2805f093a 0x1542ba89571762) (w 0x191c0fc8ece81cf 0x2c845f082851892 0x8fc2f887c30f7a 0x2eb435185fb126e))) (q (q (w 0x11f444a843b18d6 0x2e9c033809b0082 0x2bd42298bb309ea 0xe9c0738a51089e) (w 0x255c62e8bb10d8a 0x26e424e84a50912 0x2e9453d805f0946 0x39e04a80550aea)) (q (w 0x28142fe823f17bd 0x39f470e89bd126e 0x31ac2cf86950d46 0x2ecc04d847d112a) (w 0x26dc033802507ca 0x38f427e8457089e 0x31745d880e7077a 0x129402a857512ae)))) (q (q (q (w 0x2e9402f849d0946 0x17a02ac09514f6 0x15653d80550a7e 0x16f404acb230f69) (w 0x17c29c805481cf 0x11a476b405594f6 0x24441a8b030d82 0x30f434f873b0a92)) (q (w 0x12940bc85470d2a 0x201404e809718f6 0x1540518bfd04fa 0x34641838b3680bf) (w 0x16fc61d8527027e 0x17c4db86331aca 0x329426683a70872 0x1b1436085470d3e))) (q (q (w 0x5e434a81b90a02 0xf741e689b112ae 0x129409084ff09f6 0x28c5fe809718f6) (w 0x15404e827d100a 0x2cd45ed868080bf 0x1b042e585d91876 0x13fc1ee83cd0a02)) (q (w 0x31ec252812109f6 0x9f4402809d012e 0x3ae02a80a317fa 0x5be31d8a8f0909) (w 0x104a0d3c42b0909 0x4fc18342398d3e 0x16fc07585271872 0xf340dc8e351846))))) (q (q (q (q (w 0x10bc1d08091034e 0x13ec27f83dd0472 0x31ec25281790242 0x2ff413e8805013a) (w 0x17c02a80970146 0x11045ba8cc481d7 0x1cec07589b708d2 0x17c1f68239080e)) (q (w 0x13fc1d48695187a 0x20d45fe8121094a 0x274051880518f6 0x19c04b8b030122) (w 0x17e02a827d0d82 0x3ae0908179037d 0x69e14a82351861 0x52c36286c11942))) (q (q (w 0x5f463d817f126e 0x1545b58bfd01d6 0x1b040d3423980be 0x1b0459942858d8a) (w 0xc7e15a82a98d8a 0x30dc142820f1872 0x24dc63d82390946 0x3ac0a5817f02fa)) (q (w 0x15402f8bfd16d6 0x1b041888c248473 0x101e15a83fd8d8a 0x45c42e80f707f9) (w 0x2ff434d8c37056a 0x2dac02a81291872 0x17c02a8239037e 0xa5211ccbfd0c02)))) (q (q (q (w 0x2d54213c311185a 0x45c090891b10ba 0x1b0407b8129024e 0x17c02a827d0d8a) (w 0x11b672884fc8883 0x5ec57883c5195a 0x29cc22081bf190e 0x17c02a86a30d3a)) (q (w 0x121a220c9370472 0x34c0ee4473880a 0x4bc0e2848688fb 0x16fc1088bf70c6a) (w 0x2e4c1488293048e 0x2cdc55344e387b6 0x18c42e281f90422 0x138c05d8bd11a26))) (q (q (w 0x2e4c63f83a1098a 0x17c02a84f5095e 0x167c1ed8af101ee 0xb3417444ef92ae) (w 0x341af81150272 0x2f4414e8299039a 0x1f6c4dd42cd8176 0x3b1415a85950d12)) (q (w 0xf0c42e891b1366 0xa4c27181170252 0x15b426984d5059a 0x151c21989f70ac6) (w 0x26d44dc89bd09de 0xf6c34f869b0d2a 0x5f46608ca70376 0x26c402a8af10816)))))) (q (q (q (q (q (w 0xcd411c805f12ae 0x3ae2166c0f70882 0xb40158cc118a2 0x138e02a8003024e) (w 0x3adc10d81eb04b9 0x2c340c444ef9d72 0x1a6c4dc82b505ea 0x1b046288eb903f2)) (q (w 0x48400580f70d8a 0x138c166811f1236 0x15411c8441066a 0x2cd426e44f980be) (w 0x16fc15a821f1376 0x2e4c75c89b9137a 0x1a7c34d869513ee 0x3304653854707b6))) (q (q (w 0x47c4c5891b09f2 0x2c09080d101aa 0x26c402a84e3059a 0xcd411c805f12ae) (w 0x151466042cd8882 0x2bc426ec285005e 0x6fc0a5817d02f2 0x8e402f8055059a)) (q (w 0x13427742cd8882 0xcac18144f99d6e 0x14f675e84548a73 0x283c0e6453f9982) (w 0x31f44db455f827e 0x16f44fd87f118b6 0x26ec32889b90b2a 0x157c1d38df1099e)))) (q (q (q (w 0x7e44ab89b10892 0xf0c64483bd0752 0xc2c1668a730472 0x2f22c1c501027e) (w 0xc940e68011052e 0x10541d084310a4e 0x4fc011858308a6 0x364102830309f6)) (q (w 0x166c27c816501ae 0xf141e183bd03b2 0x8e44ab89b10a7e 0xb345398441066a) (w 0x17c02a81bd037e 0xcac0e64023936a 0xc0c324868a8a7f 0x179465c8a050a7e))) (q (q (w 0xc8c0a24583936e 0x734006851901da 0xc42c18a9b0532 0xf0c05d821b1912) (w 0x33041488c750752 0x13c02684591522 0xc005816719f2 0x8e44d881f90046)) (q (w 0xb345398441066a 0x17c02a81bd037e 0xa540268eb88047 0x110419a802301db) (w 0x8e02f8055037e 0x160c2e0862f0bf1 0xea40fc84590d32 0xf0c10d8c890176))))) (q (q (q (q (w 0x2a44660829118ea 0x33e4027804d177e 0x8e4001800b02ce 0xb345398441066a) (w 0x17c02a81bd037e 0x28e44dd45838046 0xa7c75089b71be2 0x140409f885d039a)) (q (w 0xc0c27f84fb0752 0x35c06c8c891d6e 0x1b040ec8e5502ca 0x29cc11c89571362) (w 0x8c0de81bf059a 0x15414881f90b06 0x37ac27e45c180be 0x32b466084550bab))) (q (q (w 0x28e44db45ff878a 0x26ec0e686c108fe 0x7e4088851710ba 0x32e2300c5010752) (w 0x3a840e6851f140a 0x180454d83a7136e 0x7e401181bd08b2 0x13ec72a8c8902ca)) (q (w 0x36427f83bd0752 0x160c4d885ff03b2 0x17c02a81bf12ae 0x18061668a730472) (w 0x84324c0bd0399 0x114c2018a1900ca 0x13fc27d83bd0c02 0x59406c82870492)))) (q (q (q (w 0x6fc4ab81d90b82 0x17fc2c18023037a 0x17c11c82cd14e6 0x52c0d380551362) (w 0x15436286c1037e 0x1ab2010c44100be 0x1a443298b0b0c0a 0x26e436e86510dca)) (q (w 0xab415a82af0566 0xbcc17881fd0406 0x1d5c3ac8b0d165e 0x32242cd831106fe) (w 0x26d466083c309ea 0x1b0414a8bbf00a2 0x26bc4ab89550d8a 0x45c42e80f711a2))) (q (q (w 0x2bc401a81291236 0xb3453980550242 0x110419a802109c6 0x2c42011c05f0472) (w 0x308442e405f8622 0x154094891b022e 0x7e401082cd14e6 0x5f463d40218046)) (q (w 0x3ac0de81bb024e 0x8e5b58bfd00aa 0x31ec032c12116e1 0x1540118097013a) (w 0xf320d3cb6b17fa 0x13fc27d823987ba 0xab41858b30859b 0x30da201c309060e))))))) (q (q (q (q (q (q (w 0xa1465084a3063e 0x6fc0bf89310296 0x2742b88975024e 0x842b9805517fa) (w 0x62651e8188863f 0x3dc08b83fd10ad 0xa54463804d037e 0x15cc4ba805501d6)) (q (w 0xc7c5fe80210ae2 0x2fac28f8c3a8883 0x15c42b98975039a 0x260423a8d148b07) (w 0x30ec2e28c230b96 0x10ac2178a430b3e 0x151c188869f0826 0x160c0e0856310ae))) (q (q (w 0x30dc02a86c50d82 0x1a5461e8501105e 0x15cc4bd8bfd0ac2 0x13fc27d83dd079a) (w 0x6c40d98c7b094a 0xad422080970122 0x15c42b9897500aa 0xc7c0d38bfd0042)) (q (w 0x1a8c4984441986e 0x2ff401085730882 0x31ea220cbfd0d36 0x2ff402a817d02f2) (w 0x170652b8abc8b07 0x2602300c6c108ea 0x24c439d860102de 0x16fc61e86a30d3e)))) (q (q (q (w 0xf7441783cd0d2a 0x13fc27d80910512 0x76409084a501d6 0x15c42b9897500aa) (w 0x11042b08bfd0042 0x7e460f416f863e 0x45c42b80f70882 0x160c0b78097037e)) (q (w 0x1542b88975063e 0xa120b7c0210ae6 0x6c42c18931041e 0x15cc02a814b02fe) (w 0x30e40d38bfd0042 0x104c2a3428582de 0x1a1c29383a1099a 0xf3410883070b8a))) (q (q (w 0x129427f84fb07ba 0x6fc04b809d16b6 0x1540b78c390252 0x842b8857312ea) (w 0x2ff434f869b0b3e 0x844183431f8ac2 0xf7409f83cd0827 0x2d6c25284ff09f6)) (q (w 0x6fc18f8097013a 0x5bc61c8129050a 0x1544ba8bfd034e 0x5be01085730ae2) (w 0x121c25784330a8d 0x2ec2e2863117a2 0x1a7c34d82930b3e 0x329c1ed8b930422))))) (q (q (q (q (w 0x253c559840b1982 0x15c4094811f024a 0x28c0df81bb0042 0x26520d3c05502de) (w 0x266c2e085c50c62 0x2d4c34d86950b3e 0x15c43608b931326 0xf6c22c800f0042)) (q (w 0x329c1498bbf1982 0x28c14a824f0816 0x24ea142c05502de 0x272c430891f080e) (w 0x13d42a381cd0ac6 0x93c14281170d36 0x6ec14982950176 0x69c05181bf01ee))) (q (q (w 0x330465383db001e 0xa1602a816f0816 0x1b143608c2f1621 0x249418e8bd4863f) (w 0x3a54491884f1242 0x18d418f892b1252 0x7bc34a861d043e 0x151c1298247050e)) (q (w 0x13cc75b8ec50436 0x45c34d83c309ea 0x116405181bf01ee 0x7e42058cc1194e) (w 0x2c9c32a8be8863f 0x265c4cd855b1332 0x1a6c34a887d0d1e 0x70409d81390b7e)))) (q (q (q (w 0xc7c48b812f1726 0x330465383db050a 0x1b14360800b0816 0x6ec0df80210ae2) (w 0x69c02a816f0146 0xad43518932850b 0x69c48b80f707fa 0xa14559810d10b2)) (q (w 0x1540b780a3037e 0x1a6c0108571132e 0x76c0ec8294834f 0xe341c78cc0863f) (w 0x69c075831e8883 0x5bc22080a3050a 0x1a8c27141a780aa 0x15405181bf034e))) (q (q (w 0x13745a941a782de 0x11040bc831f0296 0x28c0d3817f02fa 0x3302142c05502de) (w 0xa141e28cad0a82 0x5f40bc831f09c6 0x110405181a702fe 0x17fa0d3c05502de)) (q (w 0x1922142c0a3024e 0xc0c218813f045e 0x17dc2778415184e 0xc945b944318892) (w 0xa5c4d380111472 0x4fc0e6885b053e 0x3adc14881f90606 0x1404218829518ea)))))) (q (w 0x322427f84fb0752 0x39540b280d701b2 0x6f4360804f119e 0xa1405181bf16ba) (w 0x69c4d085711312 0x1540b780210ade 0x863 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,11744837727),(17,113260436242527),(42,1294431),(47,4722645736285662289942),(49,5111783787408652626005325860470984),(50,986406526632845459),(74,1616826354240897038),(99,1634898480936575074),(111,35063091983885842455773222),(115,31133455732201210251624462),(117,986406526565638286),(118,8633913992245169840270),(122,4401802874728299242425065558687891),(126,86441553801714655652192281),(136,118211795427475),(164,534854176828936409132123234440),(171,122407096840658888262115334),(183,13825859679),(195,981886983952629915),(196,21140340795),(204,11585037213481465929757),(205,10551947471814895312910),(208,8117414157133615882380),(211,14698274911),(212,1288077325875011610),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(267,819750800968704134),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(271,76171514204269013838307544),(279,109413823348873),(284,1035947225132884102),(289,10994520702001000833034),(299,837765199746654346),(300,1053944579064430763),(301,1053937981860438154),(302,1053944578930204810),(303,1053944579064422538),(315,8006855301971831103543),(322,8412683685342639022215),(339,131953275027600),(340,52230762151962),(348,11289668611578937106450),(356,1103514961828012178),(357,1089973376486105234),(358,8486470663288824971398),(399,7158124910807975280774),(400,2434136757675242939008448914014232),(415,4722645738485490991130),(427,57128644842754463595454510),(437,2176963526167573512214),(438,1414189110826229786),(444,175930249535544),(458,2312442308819152052944432278290450),(476,12027664488512367419398),(477,6775131975356348764950071230414920),(479,1121523315976560841),(485,963883583378350214),(486,1035941177416278150),(487,69521130771167260737863874),(503,2028466290842674116885172300431366),(510,427872204525608982),(511,6775141880085588885621298107613254),(513,6752256010985587302426),(515,4243179011357081280534),(519,1053962173398221003),(520,981897982156300426),(521,1040432681274695830),(522,1053962173263995018),(523,1053962173398212746),(526,1630361895557636173),(531,433330398336668529728986226710),(536,111612175499359),(544,113812541137055),(566,73148055835491134084399250),(569,72543260848257297793810571),(574,873796744135131270),(588,106390195001530327535124559),(589,972895731106177177),(597,1089990970954121427),(598,981904030141407383),(600,1089990970819895442),(601,1089990970954113170),(624,3505160627971728654358),(636,579425458483194356600140841094),(657,9187505488733100589209),(668,1121496924475826326),(670,70730204160228680669446282),(671,9187311815254539993232),(686,9335079443522806939842),(687,537328546525094995428226900124),(689,8412710713539151020189),(690,9335079443521531822237),(692,138553297944732),(693,3023201),(705,113260100632671),(715,194621209395299),(717,128658297348290),(718,16242229475),(719,133056612294850),(730,309519165923816336765191839770),(746,68916704768359992030445718),(747,7302553858654636807934968194465862),(749,7969961822627082592394),(750,1121523315976626377),(754,1080992019110232232),(755,1117020816129196200),(756,1117024664621220008),(758,114852675792886373519482955),(771,20771479616325677961960456857401491490),(773,2271899778577775247328590166507564),(774,13429788193594314162220),(781,1135039063399416012),(783,1135039063399170220),(785,986351546755637299),(787,13577380161132188786705),(816,2434178864865468816033824912195636),(817,7627107077052457967525339046019156),(818,13724936103172250435636),(824,1135041812513849524),(825,1135043461982617785),(853,4650209049288385189583074884517069763633700946),(867,237503102304318),(878,14351864145614343323654),(879,8486466158039661658246),(880,14499438098204019736582),(881,14647012050793696149510),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,113643749955257344492765209),(887,3449143),(888,544759813907223529781913116814),(889,3514655),(890,3547451),(891,599232498668646706283597455382),(894,3186967),(898,3350811),(899,3416349),(900,3514653),(901,3547421),(902,3383583),(906,1121530462063755417),(907,3547423),(909,783706608773414958),(910,3187015),(911,2028384577127457100133599765872650),(912,512560072893786255320668389406),(913,3252597),(916,3350827),(917,427872754080202766),(920,3481903),(923,14757656497436332810258),(924,11326751267404990971970),(925,128656685744223),(927,2548015),(930,3547447),(931,932341340804694166),(932,1418704259755442268),(933,4722789855323438268442),(937,14020102025499160502364),(938,711649014735487006),(944,3547457),(945,14647165200672710262850),(946,2028448957264014187361744988487686),(947,14942313105852063088706),(948,1035908187906162790),(949,15052993570294320398402),(950,1089951383434608754),(951,3187019),(953,3023183),(956,3481935),(957,3514703),(959,316941969976567251742034018318),(960,3383639),(962,12655042948649678766168),(964,3514711),(966,316950432973840416405763801162),(967,2842911),(970,3514715),(972,1080944184179867760),(977,1589841044790116432),(978,702641815480746012),(980,13097485548602093813766),(981,38689795660259783413907494),(983,2941263),(984,1400676665629884486),(988,3383659),(991,264948790558054204299589312554),(998,1116972981198831736),(1000,1661898639633449068),(1002,13614273640482575450192),(1003,38689795678274732618809406),(1004,84025989410114156860948486),(1005,2535600816706199168651172369342486),(1006,2621535),(1007,1616856045618741298),(1008,3039595),(1012,1053922586415644778),(1015,125903880405126),(1018,13909421545661928276056),(1019,3449191),(1020,316949224343213748999999127590),(1021,338957128941873052028312176098415353413654),(1022,15705358563),(1023,136355079839911),(1025,38690238436163497690366014),(1030,38690238422652149052342334),(1031,3383667),(1032,228707009282110),(1033,230906032537662),(1034,233105055793214),(1035,2596433186609757704566984049025086),(1036,871575682010008341325995057232),(1041,64685206127272410331078795),(1061,684627416971264024),(1066,74962293209726508034547885),(1080,563003285842886718),(1084,8892380097151891751054),(1097,826976288808761382545797021775),(1116,7158160941804285935750),(1118,819735406127603766),(1120,837749804301860922),(1121,12359741918334014865482),(1123,927821796849270862),(1125,963869287847886934),(1127,981864992377716826),(1129,41875103816321571124116825364163715127),(1131,5111781311226121239412233716990152),(1133,11584965139944509423645),(1135,16308879423),(1136,68915929865480813025755282),(1138,316944992291134308760995618878),(1140,29059186750),(1142,1135006073687965820),(1197,20106703344301110340738612848971055138),(1207,1022417731398590602),(1223,14315123807345938333762),(1273,196819561537603),(1274,196819561537571),(1275,1026942225639678146),(1276,113813011112078),(1277,3383655),(1278,4722834913862317703206),(1279,4722789855321559089174),(1280,136905573990457),(1281,31133455732201210251657254),(1282,1117019159009239136),(1283,1117019161626460249),(1284,38689094625415645897154582),(1285,1117024659184681049),(1286,1288079525166702614),(1288,3449209),(1289,3088753),(1290,36574286196931022402813969),(1291,38690090862213657464012856),(1292,8412692696941886718105),(1293,3383599),(1294,12215238719),(1295,111225898279994892219064399),(1296,299615645461932319830211756057),(1297,316949224343182218854134317112),(1298,1585320401054597151),(1299,13872496542763753201752),(1300,235304079048766),(1301,4722789855321559056398),(1302,227057741840443),(1303,227057741840446),(1304,38690090808160015501213752),(1306,194072393007166),(1307,4722803383716452892734),(1308,316949224232528772709898043417),(1310,3383611),(1311,11622025280521809625168),(1312,38690090862203211029659704),(1314,3481959),(1315,1914086473058533414),(1316,316949224343254281396377288766),(1317,4722789855323438333994),(1318,100617260548153),(1320,972895730972352647),(1321,1026940026280878283),(1322,68916778559838786648817806),(1324,824256049930616982),(1325,20335034430),(1326,8590704702),(1327,8590704699),(1328,1058448728514674830),(1329,52229956780046),(1330,828762948495417479),(1332,2482463),(1333,114363101986887),(1334,12987016787982040104977),(1335,12483739711),(1336,8486452634045029662867),(1337,14631485535),(1338,86441664500193498298048526),(1339,113811936895039),(1340,65891733401726465262157879),(1342,11142315339769518088206),(1344,102266258841646),(1345,12483674175),(1346,4722929496601049923646),(1347,8043712770668483002454),(1348,968374535870169230),(1349,2332732148481149351820365128089614),(1350,1085481323408703627),(1351,132506722082992),(1352,118211527385238),(1354,41875712499088505114450993302169042982),(1355,37783396483988588098945080),(1357,72846267160992591470190726),(1358,11179150281119902154766),(1359,287236849347511855016967454742),(1360,70375052918840),(1361,2629947),(1362,1139543212648366288),(1364,1044962122311065775),(1365,34760417784597621097512998),(1366,316950433158366406686861361232),(1367,981872690033008735),(1368,932341340871843994),(1369,963850593868234838),(1370,6715330993791345016878),(1371,76168193357941247314985006),(1372,55011991514685236757053486),(1373,309520072913306434920503533623),(1374,21475885115),(1375,38690238350587407987507259),(1376,3514721),(1377,38690090776634818378055705),(1378,4722803383716721328184),(1379,4722645738485289631758),(1381,10604257310),(1382,10201604120),(1383,2744623),(1384,3121473),(1385,38690238458685343916343325),(1386,837756396337815582),(1387,707150362641645626),(1388,3383643),(1389,316941969976585272188461465626),(1390,2842939),(1391,3416379),(1392,3209999204295301636121),(1393,12483305530),(1394,2064513),(1395,14630789210),(1396,14056842373115293614106),(1397,21475885103),(1398,4722803383716721328190),(1399,1134987379708313724),(1400,80273610948704),(1401,2028448957264014187371642338213922),(1403,38689205292383034577305622),(1404,38690238458685893739479096),(1405,119856566493279),(1406,5866722219609308266574),(1407,963850594203779167),(1408,14362075215),(1409,716150962276384814),(1410,10551947485560401289245),(1411,117659421892654),(1412,15369715807),(1413,138553095848031),(1414,3383607),(1417,12654745688531666354198),(1418,3449175),(1419,3088727),(1420,2547999),(1421,69519986937908557633470598),(1422,176480206962750),(1423,819735405792378934),(1424,3547439),(1426,2810191),(1428,1040432131183337622),(1429,1117010367546597430),(1430,2892119),(1431,3416445),(1434,136345884762167),(1436,932341891634380959),(1437,27918336062),(1438,788223404419539083),(1439,100066161844254),(1440,788217906391629963),(1441,842261101920067731),(1442,1139547611231617208),(1444,136904768684149),(1445,981864992377716831),(1446,4722803383716721393726),(1447,28723642430),(1448,986391133402873998),(1449,117660227199034),(1451,986407080079573139),(1452,716150965162065966),(1453,7932924192900087103622),(1454,842260551895662682),(1455,788217356300238987),(1456,842269348257251467),(1457,14430003350),(1458,819742552953045055),(1459,819735405792378943),(1460,6899902026121131114559),(1461,14362984543),(1462,12214599743),(1463,3579091738698310991901),(1465,74959267578856266007511130),(1466,3383631),(1467,2892111),(1468,3416411),(1469,232760233695066539720165605402),(1470,284754622187009192525403045914),(1471,1139547611231748312),(1472,2744607),(1473,9187528005075795230806),(1474,16644055165),(1475,842259997576028190),(1476,2031745),(1477,14362353750),(1478,2941271),(1479,257522661479598424338324570134),(1480,65289927187888124550340744),(1481,1035945575462789254),(1482,102266259619903),(1483,626472622171585122908373622984),(1484,1044962120432017583),(1485,1040432130981970062),(1486,38689205292379186219532358),(1487,8929260079443331440723),(1488,11678236735),(1489,15503745190),(1492,8929278060856559296542),(1493,1053905541636317280),(1495,116560246309013),(1498,981870487116439579),(1499,842269899086741643),(1500,932347939015483531),(1501,596757225119620152176533700742),(1502,9334975834338937225364),(1503,1058442130840871051),(1504,74962293209726508034556072),(1505,16711983288),(1506,842274297670189203),(1507,842274297670213779),(1508,132505715417264),(1509,3481969),(1510,9150548926544216793134),(1511,1135026963334561885),(1515,1040445877024571527),(1516,232756606401022289577106423822),(1518,113262180687930),(1520,3449203),(1522,833263249520951440),(1528,3039601),(1529,9298275992726473170974),(1530,12655042961844489355320),(1531,1135037413930401964),(1532,3121529),(1534,14631419999),(1535,720663361889640587),(1536,2028404384168011861222355525255174),(1537,7637668199130452459598),(1538,481937390890770446),(1539,316950433158366406686861361169),(1540,2332732148481149351820365128089626),(1541,1040450275608510671),(1542,3416435),(1545,106390195037559124419805209),(1546,2941243),(1547,1418667970636628006),(1548,3121521),(1549,1914063929647382566),(1550,8080390061846948790368),(1551,427872203720302614),(1552,680095774226563097),(1553,1121528814205984976),(1556,78621457113130),(1557,2580783),(1559,136349642858551),(1560,576494841123651610),(1561,427874403951656986),(1562,9150422825756194070571),(1563,133054732320863),(1564,113261912252470),(1568,1711489363026616436),(1569,14020088509750865289245),(1570,72846193301957053192437954),(1571,94904920018759747295854618),(1572,91277699838055891182370830),(1573,1711498159119638644),(1574,87421510336535),(1575,1418704259755376732),(1577,2332742054721694221867881574293530),(1578,299615645461932318731236999185),(1579,111225898316026437949988881),(1585,28455206974),(1587,1661891490995650610),(1590,3481963),(1591,1020137855972980809108606935132),(1592,1418692713071067178),(1593,103915594293390),(1594,96218677321870),(1595,3416427),(1596,2974007),(1601,35063092006408789468790858),(1602,119859250454586),(1603,716157562768842810),(1604,126458467762271),(1605,128657491050591),(1606,126457662455903),(1607,2028463815567242959403672777801746),(1608,13873054995715153657912),(1609,11585073226335566356522),(1610,9298086821201158496334),(1611,932332543839166510),(1612,66195551528853929433546810),(1613,14020102025498623565916),(1614,13577380167729594327120),(1615,1040449725315760270),(1616,118211594215559),(1617,8412710712439840768194),(1619,936862535503962271),(1621,74962293209726508034818248),(1623,100616455241779),(1624,8412710709141305884866),(1626,136903694680169),(1628,34155991790803599562948646),(1629,1121515066820534441),(1630,12765709902292852490266),(1631,3947882487389488365582),(1632,932356186829086879),(1633,8486326530506415587462),(1635,38689094494809606832078874),(1637,1094477526070509718),(1638,136905573728361),(1639,136905573081145),(1640,91580374014819517065412634),(1641,113261375381550),(1642,977398780709625990),(1643,136905573990569),(1644,828762948898046099),(1645,2028466291749516060052333485178886),(1646,316950433453550339013697060920),(1647,8634058125577939419334),(1648,4612122917624525439038),(1649,175930249560120),(1650,7505387856700126030729720984199195),(1651,13356005721448725102666),(1652,1121528813870252208),(1653,38689205310399632647012378),(1654,1441222257623416857),(1655,76171219020335037466517712),(1656,581900735574752482063663251626),(1657,10551960980964509982742),(1658,1040449725517127830),(1659,8389378110),(1660,114363102093451),(1661,316941969976585272188461531210),(1662,4722929492202868924472),(1663,287236849347507371761057022026),(1664,716156463458951310),(1665,5866758253904959512715),(1667,38689094571372448489586705),(1668,10588710352276196573206),(1669,6420115509329015726126),(1670,14056995498251604688984),(1671,38690238350587407786033181),(1673,1121530463808970968),(1675,932332544376094859),(1677,9187577559523492823249),(1679,316950432973831392711686897690),(1681,257522661627091298389269495822),(1684,38690238400128653357416477),(1685,932356183674699911),(1686,69521204589670402503540930),(1687,118211593576519),(1688,106390195001530327535157327),(1689,8486331036855090659496),(1690,1896072624640639046),(1691,106390195001530327535157265),(1692,12802616901239355179088),(1693,316941969976585270539126980630),(1694,1121523315976634537),(1695,1044962122311065769),(1696,1121523315976364201),(1697,70126220951341723301773506),(1698,13023977845518844715100),(1699,71032878368518053767520450),(1700,8855486620552901755047),(1701,120408201453631),(1702,74961333870937287085834423),(1703,316949224343213745701196070992),(1704,316941969976585266140543533070),(1705,316941969976585265590451822609),(1706,118209178165311),(1707,1612380482799722594),(1708,6774859662702258768415708425093199),(1709,1441222253663936537),(1710,810743601982406702),(1711,24361566270),(1712,8043618171440365387911),(1713,1094475876803010707),(1715,1878060425422848074),(1716,972895731106373785),(1717,1040449725516931207),(1718,64986920911189875035816070),(1719,100949106390483070995275783),(1720,3121511),(1721,2596457948433337590067969590444111),(1722,2941275),(1723,17780534069267299817583672046115242063),(1724,15680155844453767626766),(1725,29059186744),(1726,25569525816),(1727,69521130771167260804972683),(1728,4746653365566915466453483746033858),(1729,6752292044734167334958),(1730,103366736668787293322403865),(1731,873790146729861258),(1732,316950433453550337364429570077),(1733,1544798451580813394),(1734,2332744531810993868252225357930575),(1735,720663361621205127),(1736,824246703410495623),(1737,102816015155246),(1738,102266259374174),(1739,9297942706013082640430),(1740,6899865976430840930350),(1741,8080457618041523453998),(1742,102816014876718),(1743,911162559152462534475478999119),(1744,175934276632638),(1745,118761685434451),(1746,136903694680181),(1747,13208337187768711700559),(1748,1035943925054292115),(1749,73148498570860252624249006),(1750,3039579),(1751,968389378673074311),(1752,128457260727661745998151750),(1753,38690238458685344117915710),(1754,13466573562360965169186),(1755,8929206035155875692742),(1756,1000293334696322367488084213794),(1757,8929278101547080270018),(1758,70126220951343373106135234),(1759,132506990485703),(1760,571997214854596029847532986521),(1761,38689795628729638756933694),(1762,118761685434439),(1763,108206830817305543899406434),(1764,11806492734454722404414),(1765,38690238436157450376380445),(1766,127008761258150),(1767,1040450275608019079),(1768,76473450403172853042766025),(1769,828762947153215635),(1771,103366958029716727928602703),(1772,940931148645387678607005655102),(1773,8929206035155875668169),(1774,13577380161131920351249),(1775,1094477526137757862),(1777,8560329705972183711912),(1778,8929061901822569136274),(1779,73148535320217265558929543),(1780,136905573728345),(1782,136905574121529),(1783,75264524651118265860980930),(1784,9187505488733838868674),(1785,38689795660256485818695697),(1786,76171366630305426092515478),(1788,76171514204273961640591561),(1789,1139547610493149365),(1791,38689906390261073732845630),(1792,127006881423459),(1793,842273746773524627),(1794,1121529912375042229),(1795,114857140314817162126532700),(1796,101713416273982),(1797,1121523865061089449),(1798,9335174030111171870889),(1799,797232803033186448),(1801,203967997657150),(1802,38689869420209532819718194),(1803,846785747288966696202599587919),(1804,75264192600716640590938286),(1805,1080992019110232241),(1806,1044962122311327951),(1807,69521241478653850850771138),(1808,59487314044485396128738061367320051758),(1809,9039931532844889342146),(1810,921139219441970303187357958226),(1811,936862535503929483),(1812,977334451762331710),(1813,316950433453550340663367401560),(1814,15237433991633413226566),(1815,86441664482179099520131086),(1816,114363102478351),(1817,1094493471136735379),(1818,1085495067505434827),(1819,9187564043225576104141),(1820,1058460275534569670),(1821,8892357580805304344770),(1823,7637843847213575422091),(1824,70730204196260227071967433),(1825,9298244509318241714379),(1826,828762948696793241),(1827,4192714342501109059612010883309064809450373186),(1828,106390195037559124554080336),(1830,544759813907237043329574289551),(1831,13208332681419164295238),(1832,1089990971155439762),(1833,1040450275608486035),(1834,1040449725315375251),(1836,3039575),(1837,24898437182),(1838,4722888963654916128830),(1839,103367400751576146292432918),(1840,103367400751576146292432966),(1841,824246703410593939),(1842,232760536037201907819716591638),(1843,9150368735829206351897),(1844,16617053857906804222975521130776256530),(1845,19441987887311658655405553198144315410),(1846,1139547609419415733),(1847,2974031),(1848,7584071742),(1851,6510329918),(1852,95663820357678),(1853,1121528813870399686),(1855,13761568335255637671942),(1856,1135041812513890484),(1857,76171514204269013099806900),(1858,824246703410585742),(1859,914325292021031050),(1860,13023964332520536506431),(1861,104575551798932480008347677),(1862,7895990143215137570841),(1864,972895730904776839),(1865,1116992766971658265),(1867,8080624277618901082254),(1868,66196621656182987506696327),(1869,68916704750337343626526855),(1870,238052858339353),(1871,936862535503962251),(1873,819754099772031030),(1874,55011991501149145550733358),(1876,38689205305894383349112858),(1877,792729752825897095),(1878,8892398111550401233038),(1879,1085463729074946190),(1880,7932919694248597602358),(1881,128658095956162),(1882,932356186829086859),(1883,8486322025257252274310),(1884,8633913992245169733770),(1885,936862535235526815),(1887,38689205292378636128141329),(1888,6899902026121131114550),(1889,235301998673951),(1890,1049465169229701254),(1891,1085497266528559277),(1902,11622011780168623579165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec243c13f0399 0x12be75b82910606 0x73451c847f134d 0xea465381bd0d82) (w 0x5942188cc1150e 0x6fc06c84fb0a02 0x262402a816f0146 0x842b7885b0ae2)) (q (w 0x157c6f88b73034e 0xc2418181f9027e 0x35c06c84fb0882 0x10c446781bf02ca) (w 0x15c44c48285037a 0x842b781a71342 0x137602a816f0146 0x2c2c623855b147d))) (q (q (w 0x13e434c86931352 0x12bc11a84dd1232 0x24d40a581bd0d82 0x116466083c316ba) (w 0x21fc06b8431194e 0x36427d850102ca 0x6fc4d08285119e 0x262402a816f0146)) (q (w 0x842b8856f034e 0x52c15682a8895f 0x26841428b5d126a 0x1540b780a3037e) (w 0x15c42b781a71312 0x17344d342a98042 0x344fd82990b76 0x26ac1bf83230eae)))) (q (q (q (w 0xc0c185853f039a 0xa440fc80bb0552 0x13414a8c751d6e 0x2a1c1e184af02ce) (w 0x10c46608ca70752 0x1b1436081bd037e 0x15c44c482850146 0x842b781a71342)) (q (w 0x3ada154c05502de 0x115422983c300a2 0x1b9c6dc86ac8863 0x194c0fe82031616) (w 0x2cbc32882f30d22 0x1d5c3ac89a9161a 0xab415782b50566 0x1b0418883fd06fe))) (q (q (w 0x2544466899f0d8a 0x246408b885b01ee 0x93c49a8c89006a 0x1104129859b134a) (w 0x3adc0288cc109ea 0x48446780a30252 0x1540b789a1050a 0x15bc0d389890552)) (q (w 0x109a0fec0210ae2 0x7f41e18cc100a2 0x3dc05186c50d82 0x4a448c811710b6) (w 0xa141548121119e 0x69c4d085711312 0x1540b780210ade 0x45c610885a8043))))) (q (q (q (q (w 0x69e04c8e3e82df 0x7f60938121119d 0x6f40dc8e5515f5 0xf0c02a81a703fa) (w 0x85a0feca7317fa 0x80e2e185c90452 0x30415a87a90b2d 0x16f411f823d002e)) (q (w 0x9fc14182f305de 0x1d5c50d8b0d13f6 0x7fc36286c106fe 0x13ec06c8afa8183) (w 0x45c557851f037a 0xc44189885b1356 0x6f210bca7300aa 0x7fc10b8a7902de))) (q (q (w 0x23ec4ce8a7300aa 0x5be0fe8c890042 0x2bec04f80d71985 0x15409481bd0372) (w 0x7f45398bfd0042 0x85e11f827e83fb 0x5be0fe816f1231 0x26d20fec23f1369)) (q (w 0xad411f89b90d32 0x23f4362833b067a 0x39540dc42a98042 0x49c0de42af8242) (w 0x69c1578afb15e2 0x29cc5fe80550786 0x307a157c16f0ade 0x217448d82b383fe)))) (q (q (q (w 0x6f407b81170252 0x23f4539805515f6 0x3224010816f0ade 0xc2448d4427855e) (w 0x286c14181f903fe 0x321c06b8abd0eae 0x4840de81b900ce 0x1b041578c89084e)) (q (w 0x23f453980550d8a 0x5be010816f0ade 0x30213bc2771235 0x5f460e40c18622) (w 0xf1c22581bb055f 0x24da213c16f00aa 0x1b040a5817f1862 0x1722257c0550d8a))) (q (q (w 0x26cc34f84271d66 0x7e44ab816f03fe 0x6ea213c02111fa 0x15421e8e631806) (w 0xabc04f8d9089bb 0x13760b7805509ba 0x109e26e84271235 0x1a8c34f81fd126d)) (q (w 0x1d5c50d828103fb 0x43442e831106fe 0x5bc36286c10372 0x2bf403384dd1236) (w 0x23f402a843d013e 0x138e02a81bb0042 0xabc277c09f17ad 0x7fc4d9842709c6)))))) (q (q (q (q (q (w 0x8447e816f00aa 0x306a213c4dd1236 0x307c42e4527847e 0x6f402a80f70226) (w 0x5bc02a82af013e 0xabe21384dd1236 0x138a213c40b15e1 0xc2461c42af855e)) (q (w 0x28f419d82ad056a 0x128c55e8c370eae 0x24dc013802909fe 0x52c0bf8583036a) (w 0x2dac02a86c50d82 0x30dc31183fc89bb 0x45c61c885d0d36 0x13740dc80f70252))) (q (q (w 0x1541578b6b0046 0x30ac19c42af82de 0xa02271c28109bb 0xbd229fc6c519a2) (w 0x1b140ff8c490e7e 0x157e09081b88a83 0x158642c81211095 0x6d40948e6315fd)) (q (w 0xea42de459780aa 0xf0c15987688b83 0x15146958ab28bff 0x6ec0de817d02f2) (w 0x2d4c4c9823f1852 0x8402a8b6b11f2 0x1a7c35182af0ae2 0xf0c101460182de)))) (q (q (q (w 0xad42a087690c3b 0x8407b8597117a 0x1a6c3b681df00ce 0x325c34f87e9047e) (w 0x1a8c04f80991182 0x1540b7860100ca 0x52c29f88bc8a83 0x8fc2a081b916b6)) (q (w 0x27c46087e90eda 0x1a7c3518c970132 0x5bc30080650d36 0x36ba29fc06700aa) (w 0x1540da85830a86 0x150629f860102de 0x45c45e840710ad 0x6e407b80250b2e))) (q (q (w 0x14fc4988c370a82 0x1a6c35182af0ae6 0x1540b7860100ca 0x2c7c2ff85608a7f) (w 0x45c093871b08ae 0x5f42a280f70252 0x14fc01181bb037a 0xabc2b8860100ca)) (q (w 0x8e010805502de 0x16f42ca869f0fd1 0x1b1419d874f148a 0x5be60a85bc80cb) (w 0x1960ff82b500c9 0x13fa157c4890c8d 0x1943b4453f9d2e 0x1db429f83a90786))))) (q (q (q (q (w 0x23045ad8b1f0d36 0x5fc0be81791b36 0x156c68f40658296 0x17e434985fb1616) (w 0x1b0415a8c53134a 0x842b788fb0d8a 0x89416583028a7f 0x15066f2821903da)) (q (w 0xf0c2ce853f1232 0x136c22b83a9150e 0x21fc027804d0296 0x5ec2b7893502ce) (w 0x8c0d780651696 0x14fe31e80550042 0x305a2b0c46d09fd 0x15bc01088fb0d8a))) (q (q (w 0x1b144d2823f067a 0x842b788fb0296 0x2a1c0ff86990b2f 0x23ec02784db08ae) (w 0x6bc032856f126a 0x1540bd80210046 0x165c0fc84028bff 0x5ec49a814b0d32)) (q (w 0x6bc03285ff1232 0x15bc02a80210046 0x2d2c2b7853f1352 0x8401181af00ca) (w 0xab419f440380aa 0x52c36286c11986 0x24dc47e823f0b66 0x1945a5817b0806)))) (q (q (q (w 0x1540108023035e 0x16d434889bc867f 0x1cb456f8c471372 0xcfc48d81ff04fe) (w 0x23f40a586c5047e 0x1945a5817b126e 0x1540108023035e 0x31ba19fc403136e)) (q (w 0x17ec21a8a3d1be2 0x167415a85f911b6 0x32e450286991372 0x6bc5b186c503fe) (w 0x8447e802300aa 0x150229fc4590b66 0x2f3c29f891b0d32 0x8c0d780211616))) (q (q (w 0x2674027804d1612 0x5ec49b81671102 0x2d2c67c85b300aa 0x26d422b83a90d26) (w 0x1945a5804f067e 0x1540108023035e 0xaa219fc403136e 0x17e448d85fb189e)) (q (w 0x2f3c34c859d0a82 0x8436086931616 0x13401181af0296 0x5ec49b8167009e) (w 0x313a154cb4b00aa 0x14fe36081990aae 0x26e42a08c531235 0x15401181af0296))))))) (q (q (q (q (q (q (w 0x165e49b802111fa 0x16d610081fb1801 0x38c070895b0b76 0x217452287090322) (w 0x1d4430286031376 0x14fc28b85190e9e 0x2c2c5e784fb0332 0x26d42cb8691093e)) (q (w 0x2a6c1d484b50552 0x322419f8cf908ae 0x26744408937193e 0x25544d788d111fa) (w 0x59c027817b0806 0x2c240a58b4b006a 0x8401181af00ca 0x1d240cc40e380aa))) (q (q (w 0x19445858bcf0ca6 0x314c2cd89b90d22 0x23f464486c10bd6 0x666440899d0042) (w 0x21740c8813305dd 0x1d3428f87090dde 0x236c1b589bb0ea2 0x26e446982b50caa)) (q (w 0x1b1435385570d32 0x1540d784fb0296 0x23f40ff899d0046 0x1a4c4de41338042) (w 0x246c0cc89b50266 0x32245b1814b1102 0x13fc1d480211986 0x4ce0118055035e)))) (q (q (q (w 0x2bca0ccc6931349 0x109413383d90442 0x1abc35882d50986 0x6440c9859105de) (w 0x2b0437788010b76 0x1d3451e8a450e12 0xad419d874f0ea2 0x2c2c2ad86991352)) (q (w 0x1b1436089a50332 0x2544466899f0296 0x842b788fb03fe 0x2c2c76e836c8333) (w 0x26a432886530d22 0x6642f58c530b36 0x15bc47d887f1232 0x13ec1d485010266))) (q (q (w 0x3646448cc309fe 0x3954643816501ae 0x8403280e30016 0x1540d78b630296) (w 0x2c2474d40658046 0x1540d7806516c6 0x6bc0328e990046 0xbca032c02300aa)) (q (w 0x1f4431240e38622 0x1a342e586530267 0x1b1427041998d1e 0x194544891b03fe) (w 0x15407b802111fa 0x246c08b885d0622 0x6fc02a80651512 0x17a110c05500ca))))) (q (q (q (q (w 0x23ec42d805f83fe 0x15bc01086c50d82 0x6fc08b80f70442 0x732154c05500ca) (w 0x1a8c478433f831e 0x1a6c1fe8909056a 0xdae07b80210566 0x2cbc64d869f10c9)) (q (w 0x1b14360837d0eb2 0x100e2e585b887fb 0x15408b836b07f9 0x212c159871a86d7) (w 0xdac2a486f10816 0x45c09080f70042 0x15403281bf024e 0x17c43642a98552))) (q (q (w 0x8436286c1121a 0x1940df811701ee 0x2a5a02fc2a900aa 0x243a154c513063a) (w 0x24643608cfd0d46 0x24ac2a485fd0ade 0x115c27981988567 0xaa449482b30616)) (q (w 0x246420586f10d82 0x248c49585fd0ade 0x49c58f884f0d3e 0x15bc48c8121022e) (w 0x194544805f0442 0x15403281bf00aa 0x15bc34a891880bf 0x1540328a891236)))) (q (q (q (w 0x1a5402f419980be 0x6640ff8c2080bf 0x21742b7885a8333 0x23f42b788fa8443) (w 0x17c11081990553 0x17e02a81170042 0x6fa0ccc2b505dd 0x17e032805500be)) (q (w 0x16ac2d68e1d1381 0x80c20581de8567 0x1bda1b5c3c3193e 0x3dc351893d0622) (w 0x1a6c08b88631242 0x49c0108a8906d6 0x15402f81bf01d6 0x1d846ad43fd80ca))) (q (q (w 0x321411f85f30f86 0xfb436286c10d3a 0x11542158dc10442 0x167c64585930566) (w 0x80c0908b4b081a 0x1540328a89024e 0x327c1c780210786 0x10ae02f83fd1912)) (q (w 0x138648d856f1231 0x33d2154c0210551 0x1384154842b0baa 0x32241e18c9f08aa) (w 0x2a2402f82b307fa 0x269a02fc05500ca 0x26a21fec9b70ade 0x26aa215c9b90ade)))))) (q (q (q (q (q (w 0x6fa28ccb350ade 0x311229fc05500ca 0x165e0078455151a 0x2a6c1d3840508a5) (w 0x3c2cb83c3077a 0x1ed43a280e28b2f 0x32240ff85bb01c7 0x138436283a90786)) (q (w 0x3dc15480651512 0x15429f81170442 0x1654638459b8b96 0x80c15a8c890672) (w 0x322c2cf842b047e 0x13dc1f6840d093e 0x84362859b08ae 0xaa40328a8909c2))) (q (q (w 0x4845a58597001e 0xff402a853f024e 0x16e22cdcb0900be 0x32240ff859501c6) (w 0x322c2cf842b0c3a 0x166c64286a10d3a 0x138401086c50b96 0x3dc15480651512)) (q (w 0x2d2c00781170442 0x15429f81270242 0xc54347851881c7 0x15bc4dd45198616) (w 0x85c642459b9356 0x165421582178d3a 0x175615486c51916 0x175435080c11909)))) (q (q (q (w 0xe2c0eb82a903fe 0x1cc452285bd0183 0xea40ff82f30e82 0x132460584f71912) (w 0x165c07b82a90d8a 0x17c1fe81211696 0x88407185191612 0x138429f8127022e)) (q (w 0x17fe03280551512 0x1a4c21586551615 0xfb42f946018d32 0x32141d4823f08ae) (w 0x2c2c2ca86970b7a 0x10ac70e86551912 0x2d2c00782a90b3e 0x15429f81270242))) (q (q (w 0xf0c2e346239916 0xaa40fc81ff1912 0x103424f859e8c93 0x3c64f8c0b0c3a) (w 0x10ac31186408dcb 0xea427b8489093e 0x1a242cd85d50b7a 0x31b452287310bfe)) (q (w 0xbcc39e8c0d0e82 0x146436280f70c92 0x138408b822101c6 0x2c242cb86e51912) (w 0x14fc09381211696 0x194544805f07fa 0x2a7a2eac02100aa 0x115c15a83a90182))))) (q (q (q (q (w 0x1034300842b190a 0x32242ea86990d42 0xbcc3a087310dca 0x17fc344859b0c92) (w 0x8436280e30a32 0x3dc0328a8909c2 0x2d2c2cb81170442 0x15429f81270242)) (q (w 0x306584805f07fa 0x1a042e582170c45 0x291463687f10cfe 0xbcc3a08b0d0e62) (w 0xaa436286c103fe 0x166c18a850101ee 0x88458485970a2e 0x19454484e1022e))) (q (q (w 0x2d2c22b840d1916 0x13cc02a81270242 0x17c1fe853f0182 0x1a042e5864881c7) (w 0x1ef43a28a1105e6 0x321411f85f30f86 0x18742c9859f0d3a 0x103464580e31912)) (q (w 0x166c22b831507da 0x30428b850109e6 0x8436286c10b2e 0x19454484e11612) (w 0x3dc02f83fd0552 0x2d2c00781170442 0x15429f81270242 0x17c60f88668183)))) (q (q (q (w 0x17e02a811701ee 0x165415a816f0671 0x38e4f189ed186a 0x26f44dc86551881) (w 0x1cf45608b2f1826 0x1b0418a82f30e86 0x276a0b7c5490d8a 0x8fc649421781c6)) (q (w 0x16ec48189d513b2 0x1d0439e8a4515be 0x1a2418585cb05e6 0x1fea10bc2170d1a) (w 0x85a18ac68d0616 0x134c01086c502de 0xc2c346894482df 0x1d1456082f31826))) (q (q (w 0x16542de87b50f66 0x24dc49e8943127e 0x1b0454d84d302de 0x11641d485490d8a) (w 0x15b40cb805282df 0x840f983a504b2 0x195455d41978046 0x21b44328595042e)) (q (w 0x5bc431885110d2 0x45c07b86c500be 0x2a24090812706d6 0x1a8c02a80210d3e) (w 0xea42a486950d36 0x10cc1d384d309e6 0x115c1c683bd08a6 0x17e03280c10de2)))))))) (q (q (q (q (q (q (q (w 0x249c11f85951405 0x23bc4908923121e 0x49c1b586c500be 0xea434d8a890242) (w 0x1a542298433032e 0x154010869f0d46 0x115c06080650de2 0xac43028c0082df)) (q (w 0xdb419c85f10186 0x1ed43d686f518ee 0x304a10bc23f0d8a 0x172c10f89291a8a) (w 0x7ec2ca82170b6e 0x243c493892b0402 0x23bc490884f1246 0x1b0448d8911123a))) (q (q (w 0x85e0e885490042 0xad43ed83151215 0x2414484890d0b2a 0x276a10fc1ff109a) (w 0x1bbc60982f11402 0xce43a8874d1582 0x27544ec823f056a 0x87c4d9890310c6)) (q (w 0x87e01086c50d82 0x87c47881ff1279 0xe9c269816f042e 0x45c07b8035032e) (w 0x2a24090812706d6 0x1a8c02a80210d3e 0xea42a486950d36 0x115c27983bd071a)))) (q (q (q (w 0x1bc4229843308b2 0x17a0b7c0650182 0x2c7c3f7876903fe 0x49c1b5816f0e36) (w 0x19454480c10242 0xbd202fc02100aa 0x165415a85f318f2 0x23043b6823f03fe)) (q (w 0x1c6c58f87e90ed2 0x1a6c02f83ed0816 0x49c1b5869f0d46 0x2a2436280f70242) (w 0x15401080650182 0x17e02a8065037e 0x1961f483df09f9 0xcf2060c4dd04fd))) (q (q (w 0xdf43ab8a3d03fa 0x8466986c50d82 0x2ff40bf89370296 0x15402f81bf00aa) (w 0x150c6508de482df 0x31dc3d641978d36 0x160a10bc5bd0be6 0x2ff40df817f032e)) (q (w 0x32320cbc05500be 0x13fc1d483c918a6 0x1a6c2a1873b186e 0x846698bfd0d3e) (w 0x65c61c85830296 0x5fc0b785731262 0x17c5fe8055037e 0x17c5fe805501d6))))) (q (q (q (q (w 0x215c2b9885c81d7 0x1a6c2038c3682df 0x5bc5fe86a317ba 0x1540948c39022e) (w 0x17e02f80eb01ee 0x8e2075c6c509c5 0x5be27f84fb0052 0x1a2a0cbc6a317b9)) (q (w 0x9c6f2421f8806 0xa42e442b18a82 0x195433e42f5804e 0xa0411f8196862b) (w 0x1b143ee87571436 0x2ff40108cd300ce 0x2ff434f873b00be 0x1fa460288c0832f))) (q (q (w 0x2bec64b869f0d46 0x65c04f809900ce 0x279a1b5c05500be 0x20fc677859108ea) (w 0x16542e589cb1372 0x1fdc56085bd0b76 0x8fc624872f0e66 0x65c04980670d82)) (q (w 0x7fc2a4805500be 0x194c66780e286db 0x310c3a982ef0b76 0x1cbc59786ef0fee) (w 0xad436286c10e5a 0x27942b188870506 0xdb44e289e1136a 0x2d8c03380210d8a)))) (q (q (q (w 0x15402f80230366 0x152434a869b0d46 0x165407340e383fe 0x7fc071893f1286) (w 0x1a8c02f80670d8a 0x11c464740e38d36 0x2b0460685910c8e 0x172c71087b30f5a)) (q (w 0x196c603890719de 0x165415a84191576 0x24244868825074e 0x23f448088f1120a) (w 0x1b0407188ff11e6 0x6cc5b184db0042 0x17c0cb80930046 0x1a6c351852900aa))) (q (q (w 0x38e29d85490d2a 0x276411f82b501d5 0x38c481893d13aa 0x1a8c05f80670042) (w 0x6c472684cd0d36 0x13fc22583bd0752 0x129427d8501032e 0x15402f81b306d6)) (q (w 0x172c69140e38046 0x1654603892519de 0x243c493891b047e 0x209c49089231256) (w 0x1b14360891f11de 0x1a8c04980670042 0x39342a486950d36 0x13fc22583a90362)))))) (q (q (q (q (q (w 0x129427d8501032e 0x15402f81b306d6 0x24ea071c0e30046 0x158c48089c5180a) (w 0x38c183813f039a 0x393427f84fb077a 0x19c01084a50d46 0x8c0d98b630362)) (q (w 0x15402f81970126 0x298c15440e386d6 0x128426684fa81d7 0xe6c5488e4086db) (w 0x17c03380ea877b 0x38c64582a9047e 0x39e1d480e681d7 0x36c27084ff03fe))) (q (q (w 0x6cc03386c50586 0x15402f82a90046 0x19c36280e68793 0x39e15481ff00be) (w 0xc2c1dc80ff05e5 0x147c345871d0442 0x172c1ea859b131e 0x194c32a865b070a)) (q (w 0x19042de85b90b52 0x1cbc60686ef0fee 0xe9c20c82830e5a 0x13fc27e8489098a) (w 0x330c27081ff01ce 0x10ac58585950792 0x3ac642869d0d2e 0xaa46448c8b077a)))) (q (q (q (w 0x8436280e31612 0x6cc5b1806709b6 0x65c04f843d0046 0x38e1b5805500be) (w 0x330c27081ff158d 0x1b1436084ff01b6 0x8c0d980670042 0x65c154836b013e)) (q (w 0x3214644805500be 0x296a073c69f0d42 0x1b9a075c6c50d82 0xcec0f1852b12a2) (w 0x1ac415685a90cba 0x13842fd8cc30d5a 0x7ec2fc8a3d165e 0x1d5c3ac81ff0402))) (q (q (w 0x74c11a823d046e 0x3ac531837d0506 0x10ac64280e7089a 0xaa46448b0b0b3a) (w 0x1a7c34986990d42 0x1b041b580bf01c6 0x6cc03380210d8a 0x17c0cb809f0046)) (q (w 0x319c31440e380aa 0x321427083fd056a 0xc24215845908ee 0x36c2528e390d42) (w 0x172c03283a70b3e 0x1314325859303be 0x171c15984fd0912 0x16cc1e18cf50b92))))) (q (q (q (q (w 0x6cc5b186c101c6 0x65c04f80990046 0x3212032c05500be 0x167c32382b50d42) (w 0x8417582030b26 0x129c21584890786 0x27c04c81d919ea 0x1540d98b63032e)) (q (w 0xa0c3968c0d0046 0x1b14154806503f2 0x1caa071c05f00ce 0x38c27083030616) (w 0x7e40338cf501b6 0x27c04c806503b2 0xaa401181b316c6 0x38e02a805f032e))) (q (q (w 0xe842cd86710d15 0x18ec1fe861f0b9a 0x165464585f90d26 0x32240fc85bd0b76) (w 0x88c1148225057a 0x8640f582c304ae 0xea4163842b0b3a 0x36c27f844d0896)) (q (w 0x84071821d1986 0x27c04c806503b2 0x8c02a81b316c6 0xaa404a805f032e) (w 0x1940fc80670d8a 0x30144ef409580be 0x2a52071c941120e 0xa0c47e882508ea)))) (q (q (q (w 0x19c434580e301d6 0x89411482231776 0xea466182bd03de 0x13fc10e821906da) (w 0x1a6c34a8cf51c9a 0x25425286a30d3e 0x27c03281f903b2 0x2d8c0cb80990126)) (q (w 0x17c03381b10366 0x8c01080550d8a 0x17c0108b0680bf 0x49408f8ab28043) (w 0xc005812e80cb 0x17c3518a72812b 0x17c34f8a7281c7 0x3ae03281be81cf))) (q (q (w 0xce42f8863f0d59 0x1d6451e87b9165e 0x266c2fe8abd0eae 0x3fe34d8695132e) (w 0x2040b180a9067d 0x408a86f90e06 0x30c48b80818dc2 0xce400c81ff006e)) (q (w 0x286c51e827f067a 0x1b143608abd0eae 0x2c0401180550346 0x23240108a730a52) (w 0x3fa097c05f129a 0x2d4c0738993047e 0x1b14360857101c6 0x38e010805f14e6))))))) (q (q (q (q (q (q (w 0x39e15a869b1371 0x8402f81fd14e5 0x39c19c40ff81c6 0x17c53986c501fe) (w 0x1b0455e8757147a 0x39e071891b01c6 0x52c0618081037d 0xcf403380370032)) (q (w 0x1b14140833904fe 0x29cc2948b010346 0x23444aa802100be 0x28f450d805501ce) (w 0x8c0718abd0eae 0x49423e40198d82 0x1ab2040c3070602 0x7f400c40e797f2))) (q (q (w 0x38c010805f14e6 0x643518b528033 0x26da00cc05f14e6 0x6402f89950ae2) (w 0xad40c483388033 0x1a3c267852481c7 0x2dac2ec83bf0d16 0x9fa07fc01900be)) (q (w 0x14846fa418983f2 0x3fc345868f022a 0x1a6c00c80550bb2 0x3fe02f8a730d2a) (w 0x298c2578067037d 0x840fe8055022a 0x3020cbc05f14e6 0xc0c18382ad03f2)))) (q (q (q (w 0x7f43518b530d8a 0x30602f8a730042 0x114c22b847b1725 0x49408f8af10816) (w 0x15407f80c10366 0x167c5b580190046 0x29cc34d869f12ae 0x1b0407140c180be)) (q (w 0x7f43518b530d8a 0x29cc34d89b90042 0x1c0c0b141e380be 0x1a4036818f0002) (w 0x68c41a81cd14c6 0x23444aa852900aa 0x30cc0f1891b032e 0x1d5c51e8339056e))) (q (q (w 0x1b14360802306f6 0x1a8c5a9802103fa 0x17c539869b1372 0x49408f842683f7) (w 0x24c23f81bf08a6 0x154619814b03f6 0x1a8c5a98b6b0032 0x17c539802103fa)) (q (w 0x26ea0fdc1e31236 0x7ec185831d0182 0x78c48d819710ba 0x151420580ea8183) (w 0x65e049847f08a6 0x7340b5812f037d 0xc744cc80ff1322 0x1a6c4a7859f10b2))))) (q (q (q (q (w 0x640cb8a6300ce 0x8fc011805516d6 0x1a7c06085711326 0x17c53986a316a6) (w 0x4540df40ff8042 0x30c403380ff0296 0x15436286c114c6 0x3042b88993047e)) (q (w 0x1a8c5a980210d3e 0x245a07fc05f14e6 0x1b1436080ff01c6 0x264c11f869b132e) (w 0x1a8c5a980210d3e 0x17c53980c10ae2 0x245c0c4830081c7 0x28f419c82ad056a))) (q (q (w 0x38c1bd87571436 0x1a6c4cb86c50d82 0x8434f8993047e 0x3042b886a316a6) (w 0x58a071c05f14e6 0x6fc3818115067e 0x1a403680670002 0x245c0cb883114c6)) (q (w 0x28f419c82b5056e 0xdec61987570296 0x1b1436080e30616 0x2dac01180550346) (w 0x253446480190a52 0x264c11f869b132e 0x8434f80c10ae2 0x17c53986a316a6)))) (q (q (q (w 0x860fc8cae8033 0x2e4a011c42d0829 0x172c344405587be 0x1a61ee8b9280bf) (w 0xc22036c1670375 0x38e14a80c1868e 0x3860a880e10321 0x18ca07fc5950c85)) (q (w 0x1f440f412f8bc2 0x1c4417416380ea 0x28aa0b1c163113e 0x2c4c6c2418980fa) (w 0x78e36b8498832f 0x110a0fdc22b0d15 0x1b5c50f41fd88ca 0x154469c85348403))) (q (q (w 0x1c9a101c6c50d86 0x1db210ec2430dce 0x8864e5800d000e 0x24ec00680071181) (w 0x44c04e81bc846f 0x95e56a8896847b 0x1c0ed81d9051d 0x33aa13fc1f7001a)) (q (w 0x11c6c342a98a0e 0x33aa159c291051e 0xfd449f433f8922 0xdb6008823686d7) (w 0x2cfa13fc01104fd 0x343aa43b986d2 0x285a1e4c8a9000e 0x22ac44f85cd08d2)))))) (q (q (q (q (q (w 0xff636182f50142 0xfd464e87730885 0x1c8444f840388d2 0xbdc14a806707fa) (w 0xa641a7881f115e 0x1b0c1e48269052e 0x167c456830b0d8a 0x1a8c451889d0d42)) (q (w 0x22c434b88b50caa 0xd3a203c8990d3a 0x101c00882c304d2 0xf22203c8a91132) (w 0x326a1e4c8a90022 0xa52213c5571afa 0x5c43aa820f07fa 0x228c32a842710de))) (q (q (w 0x22d4456859f1162 0x1a5c350869d0d46 0x21ba1fec89d0d86 0x22b4451816d084e) (w 0x1a8435183fd116a 0x101c40f88af0d2e 0x9a413882970532 0x22cc44c830b0d86)) (q (w 0x2fcc3fc43fd8792 0x1a8434e88b11752 0x1734203c8b30d86 0x84445581f91166) (w 0x10ae1e48245051e 0x2b644508b870a65 0x1ab4280880109f6 0x21bc5f98d890aae)))) (q (q (q (w 0x5b406c88b11146 0x1a74351814b0566 0x2f042fd8279069e 0x1a5c45a842b115e) (w 0xa3c10882fb05ee 0xc2c36286c307fa 0x91445488b3113a 0x19f21fec8990792)) (q (w 0xff2073c6c301ce 0xcac1918ba106c6 0xaca1fec3b9064e 0x464184442b8532) (w 0x1b0c2014119841e 0x173407344038d8a 0xda41fe40e78bfa 0x18ec21a8bf687fb))) (q (q (w 0x197c3b244338c6a 0x19f41f883f9075a 0x28440fe84451ade 0x8043e787d316ea) (w 0x1b1436185fd0b9a 0x5dc0df41fd88ce 0x119c1014201821a 0x2740ed43f187ea)) (q (w 0xa641478293048e 0x113609f81bc87f3 0x124406f44998936 0x8e424d44af8762) (w 0x1fd433f423989fe 0x9c051821889bb 0x119c1fa8d5089c3 0xf2a271c6c50d86))))) (q (q (q (q (w 0x16642e243cb9b9a 0x8ac112828e8a33 0x14ee0e28d8e8a57 0xaa229fc5510fa9) (w 0x1e4a154c6c30922 0x138c5b24543948e 0x35c184454580ce 0x172c5cc893c8ac7)) (q (w 0x111434083a90762 0x1e6c3cf8b751422 0x119c49985070b1e 0x20a449b849b1262) (w 0x71409f80670146 0x1b1436181b9037e 0xcac4a283fd0616 0x3ae22b6ca8306c6))) (q (q (w 0x15b22c1c2950492 0x164618482c301b6 0x19546e58e531799 0x6fc4868909014e) (w 0x1b1436186970d3a 0x242c541800b000a 0x4fc0e2836710e6 0xff447e81b90382)) (q (w 0xc9c195821906ce 0x1aba2cbc591000a 0x21fa2cdc6c31afa 0x19542cd855b0a9e) (w 0x17562a884e28b37 0x26b4447898713ca 0x279c0fe89828bff 0x272447189d913c2)))) (q (q (q (w 0x26aa0fec59b12d2 0x278c4c289e90806 0x39a0fec5ff03fa 0x20f441c883b0caa) (w 0x39e421883f1082 0x2c0c4ce8403136d 0x39c0fe89bd136a 0xd840f9827910aa)) (q (w 0x19c14580a3069e 0x6e40df81c1038a 0x1a5c35086a30d3a 0x375a073c0bf06ce) (w 0x250c25389330a0e 0x1e743c08b2f0ea6 0x1b0c2ad858d0f36 0x7f624483630d8a))) (q (q (w 0x1e6c28383b11c59 0x12a425388191266 0x2152254c4890d8a 0x1a4c49f459b8c2e) (w 0x1f3c4fd85b90b2a 0x166c4a085cd0c52 0x7f44a384a91286 0x251449d86c308ce)) (q (w 0x6fa0fec363127a 0x6fc1fe44a994ee 0x1806233877e8bff 0x70443b81fd126d) (w 0x24441481b90ada 0x4425489310bfe 0x165c10880e71276 0xc2c2c881f905ee))))))))) (q (q (q (q (q (q (q (w 0xcac191836307fa 0x2740df40e7864e 0x172c5cc876883fb 0x111434083a90762) (w 0x1e6c3cf8b751422 0x2bc423385070b1e 0x1f3400a8b5b1566 0x25c0488c97118e)) (q (w 0x1b0c0df8067013a 0xd9c1fe830b0d8a 0x171a254c0e70656 0x1e7c50886810b96) (w 0x1b0c6e78bcd0b1e 0x1dfa2b6c90b0d8a 0x1b0c47c8bcd0762 0x240c27e85918d8a))) (q (q (w 0x19c01380290ada 0xe7435184b08adb 0x164411c84fd079a 0x19c10c89031996) (w 0x325c47b88fd08ce 0x8e60dc81c5104a 0x36ea2c8c55b1b25 0x1a042e586a10d3a)) (q (w 0x11146ac83a9179a 0x1e6c3cf8b751422 0x15b411c85910b1a 0x21cc41288fd08ce) (w 0x6e40e081c5027e 0xc9c18586c50d86 0xcac48588f51506 0xff464b88f700ce)))) (q (q (q (w 0x6fc254836701ce 0x138c41340e787fa 0x1b0c2a88ac48473 0xff4752830b0d8a) (w 0x2462254c36506ce 0x70443a84a90d46 0x243c1fe81b9037e 0x246c1b1836501ce)) (q (w 0x6ea073c36501ce 0x44c08681391572 0xd9c1fe80e7022a 0x122467540e786ca) (w 0xd8c1a6890e8273 0x245a254c36501ce 0x249c01785db0552 0xcb4494869d052a))) (q (q (w 0x2740bd89130296 0x8f45b68551027e 0x5a443a8ec1143a 0xd8c487817f1232) (w 0x12a41b280e707fa 0x8ac112828c8b23 0x249423a8ac48b2f 0x16442cb8ea30856)) (q (w 0x209c5b685510952 0x27448c88750a76 0x5fc0bb81690226 0x287448789131d82) (w 0xff418586c50d86 0x12a6073836506c6 0x164623384751301 0x17fe2a78551111d))))) (q (q (q (q (w 0x12a430ec20f0529 0x21dc1f889348c3f 0x188e49f89311052 0x18fe0a5817b02fa) (w 0x52c0bb81790c45 0x23041f88b5c8c47 0x543f488c70f4a 0x188e0a5863f0c46)) (q (w 0x24dc0bd817715e1 0x15443ea86288c7f 0x21dc49a85cd08ea 0x25144a0893d1052) (w 0x1b0c0bb816502f2 0x24d2324c3630d8a 0x5f431488770a7e 0x23042e6847502ce))) (q (q (w 0x25144a0893d1052 0x19241b186c50d86 0x1a8422086228a7f 0x14fc0bd8169063e) (w 0xa5c108863f0c92 0x187c14882950532 0x12a419580e706c6 0x18445e0461f87fa)) (q (w 0x11a43d5462983e6 0xec431489410b9a 0xa2449e816f1266 0x1b0c18481f90422) (w 0x18a61b18931128a 0x17344a3859b1281 0x1fdc29a85bb0aae 0x111c3ba877716f2)))) (q (q (q (w 0x24f40b789330762 0x52c36281f90422 0x39c03381f3022a 0x24c4254832b128a) (w 0xc241b183fd0146 0x24d4314893f07ea 0x364414893110ee 0x5dc0b280d702f2)) (q (w 0x28c04883270656 0x39c30f84a9022a 0x25ca314c3fd06c6 0x25ac2808d890d2e) (w 0x1a7407987a50282 0xe645ae81690062 0x79c3e688c1072e 0x25c04881b10c52))) (q (q (w 0xc2c361861f013a 0xcac19180e706c6 0xff42548115064e 0x4e46b5816e8283) (w 0xaa42b688f90a02 0x242447e855108ce 0x9c47b88251996 0xc2c361809f0116)) (q (w 0xcac48581150296 0x1c6c6a588fb0952 0x5a4439817702f6 0xd9c07383fd1506) (w 0x342c2c641398282 0x14cc56c879b0a76 0x126229dc6c50d86 0x1a744844499822a)))))) (q (q (q (q (q (w 0x122424c88f90922 0x2a0c2548d4b11f6 0x15b61b380e707fa 0x14045e68e9111ed) (w 0x15442b68ceb0a76 0x1c6c439813911fa 0x23ec0bd817702d2 0x1b0c0a08d4b1506)) (q (w 0xcac073814b06ce 0x4e61fe84a9022a 0x8dc0bd861d16b5 0xc9c191849901b2) (w 0x24ec0084141822a 0x2745ad453b82ee 0x5ec08a81410c3f 0xc8c193853b046e))) (q (q (w 0x272c2a882a88283 0x273c44189b11342 0x45410780071996 0x22e4314c3671aba) (w 0x5fc0b481411196 0x357429d823702f6 0xd9c1b1813903ee 0xcac19180e70296)) (q (w 0xff42548115064e 0x5fc0b486288273 0x14ec46581db046e 0x1340a5836303ee) (w 0x15445e68cea8283 0x52c361856d11fa 0x5a4439817f11f6 0x4e40a0824506ce)))) (q (q (q (w 0x12a4191832b064e 0x23f22b6c3fd01ce 0x22c47b882507e2 0x21cc482856d013e) (w 0x5a4126824511f6 0x5040a5836702fe 0xc8c19583270272 0x9361fe80e70952)) (q (w 0x83c1f8c09d0525 0x504134824d1506 0x12a4191832b064e 0x93609c83fd01ce) (w 0x250c5088c910ca1 0x162c15487fd0f3e 0x160c28385510422 0xc2c36286c30c7e))) (q (q (w 0x92449989450296 0xcac19381411506 0x36406b84a90646 0x5e449a816510ee) (w 0x4e4026824d1182 0x15b61b180e707fa 0x15b4314c28b0611 0xd8c54188c101ae)) (q (w 0x39c254804d022a 0x15b6126813907fa 0x15b40bb82450e35 0xd9c1fe8141049a) (w 0x12a4193832b0646 0x5060738139009a 0xbc013844d0bb5 0x5dc1a381db0612))))) (q (q (q (q (w 0x93608a8b63009a 0x70424c84a30315 0x46411e809d0596 0x126211ec323000a) (w 0x35c06c83090516 0x934541823d16b6 0x45409c804d0282 0x39e1fe80e70952)) (q (w 0x35c184828b1505 0x6f209cc12916b6 0x37c20a0c129039a 0x50405e833308f2) (w 0x2d8c0f881f304da 0xf34143822f044a 0xf7409483090422 0x362434c89428283))) (q (q (w 0xc944a28693128e 0x24d40a0801104ba 0xd8c541893b10ee 0x39c18586c30272) (w 0xc24112817902ca 0x13fc27d850101ae 0x4e60948b5b01b2 0x28e44a0829f090d)) (q (w 0x24f429d8325128a 0x39c361836310a2 0x140411281f902ca 0xc2410881bd0752) (w 0x36427f84fb01ae 0xa5c0e641418252 0x59407382910282 0x4a40de813916b6)))) (q (q (q (w 0x84405341399506 0x33d4270414182de 0x5bc1088a82847b 0xc241128139047a) (w 0x4a45ad80d701b2 0x9363618ea88273 0x251414b8325046d 0x9340e68513017a)) (q (w 0x18fc43b80e710a2 0x13f411783cd07b6 0x59c005814b01ce 0x89402381bd0086) (w 0x2a0c10882cd0912 0x5f41b189350252 0x93431f422f8272 0x21dc49a822f0a02))) (q (q (w 0x52c166848906c6 0x4a409c817d02ce 0x732117ca830422 0x8bc67c82b30176) (w 0x2c5b180e71506 0x11c0de8167009a 0x2112117c1290272 0x216a143c88d0a26)) (q (w 0x2a0a1edc9ab0a26 0x11c026822f052a 0x7340dc41398272 0x2a24094809101ce) (w 0x35f43a9422f8272 0x1b14361860087fb 0x14041d48937089b 0xc2406d84fb09fe))))))) (q (q (q (q (q (q (w 0x24c409480670422 0x2a2404888290146 0x1c0c0b08cea88f3 0xfdc1f780010a96) (w 0xed41d68b750886 0x1b0c2c7844d0f36 0x17e2243c4670d8a 0x153c49f89470c26)) (q (w 0x10442de858d0b2a 0xe6c3fb879b0022 0xf343bb8b75064a 0x13f46ac89450752) (w 0x119c24385010a26 0x24dc0fc82250516 0x24d42ce89430612 0x129425380db031e))) (q (q (w 0x5bc49e822f0912 0x2144498882908f2 0x24b449d8939117e 0x68c07386c50d86) (w 0x2fc051809100ce 0x4e4544809716b6 0x288209cc3630252 0x4e4541422f88ea)) (q (w 0x83c16b83088273 0x10460738a830666 0x8ac11283f11505 0x23f4117890688f3) (w 0x242c42688251206 0x11e409484108933 0xd8c11b44118272 0x83c04e8583046f)))) (q (q (q (w 0x11e420883251506 0x4e609c8003000a 0x248c48a82391235 0x24dc2a888768473) (w 0x14041d4844c8823 0x18d223cc4fb09fe 0xfd421f44a98c1e 0x4e609c8a6e89c3)) (q (w 0x6f40dd812716d1 0x157a2b6c1390a77 0x25c00a455f82ee 0x15b200ac09d0122) (w 0x157c00a81bd0252 0xb7c1a7456d8272 0x176e2cb833105ae 0x4a40d78b67049e))) (q (q (w 0x15b409c80e7024e 0xbc2364601802a 0x1a7414a86139942 0xd34324c1bf02fe) (w 0x18040df817b16ce 0x38a325c139002a 0x192c5ad80e3841e 0x5430081bf02f6)) (q (w 0xd4c00846018272 0xa2c1a782df039a 0x192e1618309044a 0x209a07ac0f509f5) (w 0x20dc325865f86ca 0x5dc09081bf0122 0x4e4073856d0c02 0x180609381fc8adb))))) (q (q (q (q (w 0x1b0605480e70399 0x1e4a372c3651245 0x1b042b646f19af2 0x1bde0948b5a8d83) (w 0x1c0e0bb8b5b16d1 0x163a384c20f0611 0x4845b3471988ce 0x24aa393ca89037e)) (q (w 0xd9448c82390a9e 0x2a434b8e0316da 0xa2c5b181db00ce 0x180439380a30366) (w 0x93c2b686c102d2 0x8e609c86a304a2 0x9f404e83651571 0x14ee2af853b0d83))) (q (q (w 0x187e094861f0379 0x93c11c855f0a76 0x5ec0dc42398272 0x157c29d81290c3e) (w 0x2a242ed453b8272 0x1c0a2edc17b012e 0xb7c1a781af0c92 0x1b042cb833105ae)) (q (w 0x4e411c853b0bb6 0x27430e459781ce 0x176c2cb812916b6 0x165e07381390472) (w 0x192c30fc3651231 0x2db2324c0e71342 0x11e60338b6508f2 0x11e400281411c05)))) (q (q (q (w 0x8e42ed856d0152 0x4e40bb81bf0146 0x11e607385970242 0x63c28084871361) (w 0x25ec4e083610d12 0x16842d688d512b2 0x380c325821103e6 0x19c429583310666)) (q (w 0x129c1a7869705be 0x11e424480db0942 0x19c05186a30c92 0x2fc0bb8121037e) (w 0x2a411c853b0b2e 0xcd40d180e70ada 0x1a1c70e42398272 0x12841d344799ca6))) (q (q (w 0x7cc13c843b01ea 0x2ac05983610ad2 0x11e405384170386 0x8640df834f0bba) (w 0x1400581770abe 0x1a842cf86a30d2e 0x8941998b630d3a 0xd861b38d5c8157)) (q (w 0x9c0ec80850399 0xd141a981b9037e 0x184c5ad434596c6 0xd141a7817b090f) (w 0x4a407380ab06c2 0x8e450e82f7044a 0x2ae09c869d0d46 0xd3c0bd8177090d)))))) (q (q (q (q (q (w 0x1a8c34e80ab05be 0x287417b81290272 0x22c5ad40ab8472 0x4e21a2c129010a) (w 0x287409483090686 0xd2c54443618472 0x4a405583090272 0x732243c239143a)) (q (w 0x5ec02081b9033e 0x131c27e802916b6 0xd1409484c50996 0x1a1c199453b8962) (w 0x1a842cf85c50462 0xa45ad809902de 0x1a8c29d84fb09fe 0x380c16b8361090e))) (q (q (w 0x4e40558ccb0612 0x287409480e716c6 0xa45ad40ab8472 0x328418443618092) (w 0x2a240bd834716b6 0xd8609484ff06c2 0x89411e81c30281 0xb0c70180f5037e)) (q (w 0x1400581770abe 0x10ea07ac12906c2 0x105c0e180b30ad2 0xe9c1368479014e) (w 0x7cc13783330bba 0x1a842cf825b03e2 0x29c40df82250d2e 0x380c25284a1094e)))) (q (q (q (w 0x2c0bb855f0586 0x3d40948b63000a 0x4e411c8a1d0156 0xd2418440a781ce) (w 0x1245ad80270167 0x28740558129037e 0xd3405381390472 0x111a053c1390156)) (q (w 0x26b2055c6c51186 0x3d62ff887f0ab6 0x277209ccc951305 0x195432c88eb12b6) (w 0x195441f41418b4a 0x1b0c26e42399086 0x1a742b0423d8d8a 0x9b63c28e5e84b7))) (q (q (w 0x14d21b0c5951241 0x34ea20bc6c50de2 0xa5223cc6c50d86 0xec4226434d869a) (w 0x287436081ba890f 0x14ee248847889bb 0xd322b0c36510e9 0x287476081bd0056)) (q (w 0x165e34b892a8adb 0x287436083650ad9 0xd9449544dd89ba 0x13740bb81ba8adb) (w 0x2db42a2861e89bb 0x287426e80910cbe 0x137635086e50d46 0x13745b6854f0c3d))))) (q (q (q (q (w 0x1a5c2b644dd8d46 0x3d45e744dd89ba 0xf241038eaa8a8b 0x2274122824f03b6) (w 0x23404381d8840f 0x22741038291051e 0x81e26e83b8811b 0x137614d81ed0119)) (q (w 0x1a8434e859f0b89 0x9401582928b43 0xa7414c83c88bb7 0x17e434c859c8bbb) (w 0x1a341f48d488bff 0x352434746498d16 0x192433884cf073a 0x1b062dc88aa8c97))) (q (q (w 0x226044808f0ea9 0x14ac149804904b9 0x23e115822503d6 0x1b962738b25087d) (w 0x3852378c5d90c69 0xd945a647278db6 0x18ea395c0190db6 0x27dc396c5e30456)) (q (w 0x28da397c89d1152 0x384c32147318db6 0x225c45582b51752 0x167c11283290b8a) (w 0x178c44e8e0d0d1e 0x226433388b10ca6 0x382c12b86db0d2e 0x335c00c86970bc6)))) (q (q (q (w 0x19b43444667914a 0xad415784d88e67 0x22c45d483a717c2 0x1afc34886151026) (w 0xabe454889d0d26 0x3941eb85090729 0x16342c582b5084a 0x3a2c07081930322)) (q (w 0x2b643838ac10676 0x1d5c3ac875f147a 0x228c437815506f6 0xabc2a4855d0aca) (w 0x225c00c88a50db6 0xcb41928363108e 0x227418582df05c2 0x22ac453889b1152))) (q (q (w 0x1a342f0866d1a26 0x199c1e4866d0e66 0x21ba072c6971132 0x1a541ac88a316de) (w 0x124439342af8d7e 0x2ea417488a3055a 0x1a4435d86951162 0x37c41d388a109a2)) (q (w 0x140445482af0c2a 0x178445280190d0e 0x22ac3418693113a 0x6471442af8bb2) (w 0xd8c1578549114a 0x1a5c44c85e30792 0x2af81ca 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,788217355763310608),(12,95),(16,100615380688935),(17,1053963823470960778),(42,1049465171377447046),(47,136905573990505),(49,5111783787408652626005325860470984),(50,7896030709700805869654),(52,1035947225669755014),(54,720663362090942603),(64,7158165463547197513866),(68,7637663695530959691806),(70,463043982848657011876903919646),(71,1053944579802652841),(74,963870386017198219),(83,118209916428351),(85,227808473316528056540720521230),(89,842273747109200022),(96,6899906536318566621334),(99,1634898480936575074),(111,35063091983885842455773222),(112,10478165015062468829203),(113,56524034363530048621887623),(114,76473745654660271652978718),(115,12416393279),(117,64684283573870651220508758),(118,8633913992245169840270),(122,1135026963334570077),(126,86441553801714655652192281),(127,13651113095330943262770),(136,118211795427475),(140,824256600088977543),(151,1121528814205796553),(153,4722929496602325123176),(156,9298248997517256466510),(160,41875347121050544711177245794234810412),(164,534854176828936409132123234440),(171,122407096840658888262115334),(177,927828394320977935),(183,8486470663288824971407),(195,981886983952629915),(196,38689094571372449563402262),(203,16118796210821200318585276337091715094),(204,93695994050526330485137446),(205,10551947471814895312910),(208,8117414157133615882380),(211,932353985255563403),(212,1288077325875011610),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(241,12987016787982040105039),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,1121530463204548777),(254,788217356300238983),(256,842260551761551502),(257,29319808793404828972982298),(259,102816552321087),(267,32342566145363964701524006),(268,1035923583082487942),(269,1035927981128999046),(270,1338782648789837784812605715595270),(271,108208048433037489554079782),(272,8929034874177625145458),(279,299615645461932319828600889361),(283,6862999537922155364415),(284,9298248963432396005392),(286,36574286124867380446748728),(289,10994520702001000833034),(294,29319808829438024038457370),(299,837769596852756510),(300,1053944579064430763),(301,8043748798921450897554),(302,1053944578930204810),(303,1053944579064422538),(310,2596433184796368979650289248952342),(315,977399328853983289),(319,8412526042313250930856),(322,8412683685342639022215),(323,9150287705671201398812),(339,131953275027600),(340,299616249703458678613350015002),(343,76473745654669617501814814),(344,599232499111764944048062873743),(345,7158129430352400441490),(348,11289668611578937106450),(356,1103514961828012178),(357,1089973376486105234),(358,8486470663288824971398),(378,127008760782983),(394,113643749973274493660758072),(399,7158124910807975280774),(400,2434136757675242939008448914014232),(415,316947410253454002462005059610),(418,7932924197847889485967),(422,842269348727054478),(427,57128644842754463595454510),(432,8486321992267675230262),(437,8633913946059842347066),(438,8412553066109837049914),(444,175930249535544),(476,12215107647),(477,6775131975356348764950071230414920),(478,8634058129426230091926),(479,1121523315976560841),(484,810742502202261534),(485,69823804974949734867583110),(486,1035941177416278150),(487,69521130771167260737863874),(493,9150566928848098377817),(503,2028466290842674116885172300431366),(504,792729752826011783),(508,72844938756707060769087634),(510,4722929499351238279224),(511,6775141880085588885621298107613254),(513,309519165923762284773838561294),(515,41875712367843886710728734713403719710),(519,1053962173398221003),(520,837755298839748666),(521,1040432681274695830),(522,1053962173263995018),(523,227808473205825071900833038350),(526,1630361895557636173),(531,38690238422652148850819101),(533,72844938756707061037490322),(536,532377088673105276788441964678),(537,9298244509318241452204),(544,113812541137055),(550,29319698108434588064948238),(566,73148055835491134084399250),(569,72543260848257297793810571),(572,29319845722928921511976982),(574,873796744135131270),(579,255044967790932804962105827342),(588,5030631862444126027076012874334254),(589,972895731106177177),(596,1139543212648366256),(597,1089990970954121427),(598,981904030141407383),(599,287236849531992826346637746214),(600,1089990970819895442),(601,1089990970954113170),(622,56523739188604920503869470),(624,100949253964441708053258310),(625,264948488252807814149484716046),(631,1040445877024710791),(636,579425458483194356600140841094),(652,1094503917638443174),(657,9187505488733100589209),(659,15680214381902067785766),(661,101716571013289),(668,1121496924475826326),(669,284755528881373903497284018198),(670,70730204160228680669446282),(671,41210936217145907449569525474930729023),(672,599232499111764944048062873734),(673,1562805702123634726),(674,138553096110173),(686,9335079443522806939842),(687,968376734960574611),(688,100066027626524),(689,824250001677009043),(690,9335079443521531822237),(692,138553297944732),(693,3023201),(694,138550679928895),(705,6862977020473640075402),(712,1080977166776803345),(715,102816552026166),(717,76473708761179824573505709),(718,16242229475),(719,133056612294850),(720,1044962120163614886),(730,17115838850114959986196219847254360074),(736,1612398074918617126),(746,264948488215860274008162443278),(747,7302553858654636807934968194465862),(749,96768768532615),(750,8892141388779454971934),(754,1080992019110232232),(755,1117020816129196200),(756,1117024664621220008),(758,114852675792886373519482955),(767,1062978720112394410),(768,968370137823658119),(771,20771479616325677961960456857401491490),(773,2271899778577775247328590166507564),(774,13429788193594314162220),(777,73148055835466941607329927),(781,1135039063399416012),(782,824254950485901447),(783,119858981978175),(785,38884097446799227845398842472791531578),(787,13577380161132188786705),(788,6752310067930112114831),(799,716157561896435770),(804,75264635363109006095089831),(805,5111783787408652626005323712725159),(815,100065222320144),(816,2434178864865468816033824912195636),(817,7627107077052457967525339046019156),(818,13724936103172250435636),(824,1135041812513849524),(825,1135043461982617785),(853,4650209049288385189583074884517069763633700946),(864,108207347069409139836108830),(867,237503102304318),(878,14351864145614343323654),(879,8486466158039661658246),(880,14499438098204019736582),(881,14647012050793696149510),(882,232759326963785821503552569414),(883,14942159955973048975366),(884,15089733908562725388294),(885,15089887040847405711394),(886,113643749955257344492765209),(887,3449143),(888,1121528814205984944),(889,3514655),(890,3547451),(891,7932924197847889428614),(894,3186967),(897,532370740041543257975054975039),(898,3350811),(900,824256600088952967),(901,3547421),(902,3383583),(906,1121530462063755417),(907,3547423),(908,106390194929471083827027985),(909,783706608773414958),(910,3187015),(911,2028384577127457100133599765872650),(912,512560072893786255320668389406),(913,3252597),(916,3350827),(917,53332488683575),(918,1121528812326559913),(919,616566985499189421722469384222),(920,436900846807679038),(923,14757656497436332810258),(924,11326751267404990971970),(930,3547447),(931,932341340804694166),(933,4722789855323438268442),(937,14020102025499160502364),(938,711649014735487006),(944,3547457),(945,14647165200672710262850),(946,2028448957264014187361744988487686),(947,14942313105852063088706),(948,1035908187906162790),(949,15052993570294320398402),(950,1089951383434608754),(951,3187019),(953,3023183),(956,3481935),(957,3514703),(960,3383639),(964,3514711),(966,316950432973840416405763801162),(967,2842911),(970,3514715),(972,1080944184179867760),(977,1589841044790116432),(978,702641815480746012),(983,2941263),(984,1400676665629884486),(988,3383659),(991,264948790558054204299589312554),(998,1116972981198831736),(1003,38689795678274732618809406),(1004,84025989410114156860948486),(1007,1616856045618741298),(1008,3039595),(1012,1053922586415644778),(1018,13909421545661928276056),(1019,3449191),(1022,15705358563),(1023,136355079839911),(1025,38690238436163497690366014),(1030,38690238422652149052342334),(1031,3383667),(1032,228707009282110),(1033,230906032537662),(1034,233105055793214),(1035,2596433186609757704566984049025086),(1036,871575682010008341325995057232),(1041,64685206127272410331078795),(1061,684627416971264024),(1080,563003285842886718),(1084,8892380097151891751054),(1097,826976288808761382545797021775),(1120,837749804301860922),(1123,927821796849270862),(1125,963869287847886934),(1127,981864992377716826),(1131,5111781311226121239412233716990152),(1135,16308879423),(1136,68915929865480813025755282),(1138,316944992291134308760995618878),(1140,29059186750),(1142,1135006073687965820),(1197,20106703344301110340738612848971055138),(1207,1022417731398590602),(1223,14315123807345938333762),(1273,196819561537603),(1274,196819561537571),(1275,1026942225639678146),(1276,113813011112078),(1277,3383655),(1278,4722834913862317703206),(1279,4722789855321559089174),(1282,1117019159009239136),(1283,1117019161626460249),(1284,38689094625415645897154582),(1285,1117024659184681049),(1286,1288079525166702614),(1288,3449209),(1289,3088753),(1290,36574286196931022402813969),(1292,8412692696941886718105),(1294,12215238719),(1296,299615645461932319830211756057),(1297,316949224343182218854134317112),(1298,1585320401054597151),(1299,13872496542763753201752),(1300,235304079048766),(1301,4722789855321559056398),(1302,227057741840443),(1303,227057741840446),(1304,38690090808160015501213752),(1306,194072393007166),(1307,4722803383716452892734),(1308,316949224232528772709898043417),(1310,3383611),(1312,38690090862203211029659704),(1314,3481959),(1315,1914086473058533414),(1316,316949224343254281396377288766),(1317,4722789855323438333994),(1318,100617260548153),(1320,972895730972352647),(1321,1026940026280878283),(1322,68916778559838786648817806),(1324,824256049930616982),(1326,8590704702),(1327,8590704699),(1328,1058448728514674830),(1330,828762948495417479),(1332,2482463),(1333,114363101986887),(1334,12987016787982040104977),(1335,12483739711),(1338,86441664500193498298048526),(1342,11142315339769518088206),(1344,102266258841646),(1345,12483674175),(1346,4722929496601049923646),(1348,968374535870169230),(1349,2332732148481149351820365128089614),(1351,132506722082992),(1357,72846267160992591470190726),(1358,11179150281119902154766),(1360,70375052918840),(1361,2629947),(1362,1139543212648366288),(1364,1044962122311065775),(1365,34760417784597621097512998),(1366,316950433158366406686861361232),(1368,932341340871843994),(1369,963850593868234838),(1370,6715330993791345016878),(1371,76168193357941247314985006),(1374,21475885115),(1375,38690238350587407987507259),(1376,3514721),(1377,38690090776634818378055705),(1381,10604257310),(1382,10201604120),(1383,2744623),(1384,3121473),(1385,38690238458685343916343325),(1387,707150362641645626),(1388,3383643),(1389,316941969976585272188461465626),(1390,2842939),(1392,3209999204295301636121),(1393,12483305530),(1394,2064513),(1395,14630789210),(1396,14056842373115293614106),(1397,21475885103),(1398,4722803383716721328190),(1399,1134987379708313724),(1400,80273610948704),(1403,38689205292383034577305622),(1404,38690238458685893739479096),(1406,5866722219609308266574),(1410,10551947485560401289245),(1418,3449175),(1419,3088727),(1420,2547999),(1421,69519986937908557633470598),(1422,176480206962750),(1423,819735405792378934),(1424,3547439),(1428,1040432131183337622),(1429,1117010367546597430),(1430,2892119),(1431,3416445),(1436,932341891634380959),(1437,27918336062),(1438,788223404419539083),(1440,788217906391629963),(1441,842261101920067731),(1442,1139547611231617208),(1444,136904768684149),(1446,4722803383716721393726),(1447,28723642430),(1448,986391133402873998),(1451,986407080079573139),(1452,716150965162065966),(1453,7932924192900087103622),(1454,842260551895662682),(1455,788217356300238987),(1456,842269348257251467),(1457,14430003350),(1462,12214599743),(1463,3579091738698310991901),(1466,3383631),(1467,2892111),(1468,3416411),(1469,232760233695066539720165605402),(1470,284754622187009192525403045914),(1471,1139547611231748312),(1472,2744607),(1473,9187528005075795230806),(1474,16644055165),(1475,842259997576028190),(1476,2031745),(1477,14362353750),(1478,2941271),(1479,257522661479598424338324570134),(1480,65289927187888124550340744),(1481,1035945575462789254),(1482,102266259619903),(1483,626472622171585122908373622984),(1484,1044962120432017583),(1485,1040432130981970062),(1486,38689205292379186219532358),(1487,8929260079443331440723),(1488,11678236735),(1489,15503745190),(1492,8929278060856559296542),(1493,1053905541636317280),(1495,116560246309013),(1498,981870487116439579),(1499,842269899086741643),(1500,932347939015483531),(1502,9334975834338937225364),(1503,1058442130840871051),(1504,74962293209726508034556072),(1505,16711983288),(1506,842274297670189203),(1507,842274297670213779),(1508,132505715417264),(1509,3481969),(1510,9150548926544216793134),(1516,232756606401022289577106423822),(1520,3449203),(1522,833263249520951440),(1528,3039601),(1529,9298275992726473170974),(1530,12655042961844489355320),(1531,1135037413930401964),(1535,720663361889640587),(1539,316950433158366406686861361169),(1540,2332732148481149351820365128089626),(1542,3416435),(1548,3121521),(1553,1121528814205984976),(1559,136349642858551),(1562,9150422825756194070571),(1573,1711498159119638644),(1574,87421510336535),(1578,299615645461932318731236999185),(1579,111225898316026437949988881),(1585,28455206974),(1590,3481963),(1593,103915594293390),(1594,96218677321870),(1595,3416427),(1601,35063092006408789468790858),(1611,932332543839166510),(1612,66195551528853929433546810),(1613,14020102025498623565916),(1614,13577380167729594327120),(1615,1040449725315760270),(1617,8412710712439840768194),(1619,936862535503962271),(1621,74962293209726508034818248),(1624,8412710709141305884866),(1626,136903694680169),(1629,1121515066820534441),(1630,12765709902292852490266),(1631,3947882487389488365582),(1632,932356186829086879),(1633,8486326530506415587462),(1635,38689094494809606832078874),(1637,1094477526070509718),(1638,136905573728361),(1642,977398780709625990),(1643,136905573990569),(1644,828762948898046099),(1645,2028466291749516060052333485178886),(1646,316950433453550339013697060920),(1647,8634058125577939419334),(1648,4612122917624525439038),(1649,175930249560120),(1650,7505387856700126030729720984199195),(1651,13356005721448725102666),(1652,1121528813870252208),(1653,38689205310399632647012378),(1654,1441222257623416857),(1656,581900735574752482063663251626),(1657,10551960980964509982742),(1659,8389378110),(1660,114363102093451),(1661,316941969976585272188461531210),(1663,287236849347507371761057022026),(1664,716156463458951310),(1665,5866758253904959512715),(1667,38689094571372448489586705),(1668,10588710352276196573206),(1670,14056995498251604688984),(1671,38690238350587407786033181),(1673,1121530463808970968),(1675,932332544376094859),(1677,9187577559523492823249),(1684,38690238400128653357416477),(1686,69521204589670402503540930),(1687,118211593576519),(1688,106390195001530327535157327),(1689,8486331036855090659496),(1690,1896072624640639046),(1691,106390195001530327535157265),(1694,1121523315976634537),(1695,1044962122311065769),(1696,1121523315976364201),(1697,70126220951341723301773506),(1699,71032878368518053767520450),(1700,8855486620552901755047),(1702,74961333870937287085834423),(1703,316949224343213745701196070992),(1705,316941969976585265590451822609),(1706,118209178165311),(1707,1612380482799722594),(1710,810743601982406702),(1711,24361566270),(1712,8043618171440365387911),(1713,1094475876803010707),(1715,1878060425422848074),(1716,972895731106373785),(1718,64986920911189875035816070),(1719,100949106390483070995275783),(1720,3121511),(1721,2596457948433337590067969590444111),(1722,2941275),(1723,17780534069267299817583672046115242063),(1725,29059186744),(1727,69521130771167260804972683),(1728,4746653365566915466453483746033858),(1729,6752292044734167334958),(1732,316950433453550337364429570077),(1733,1544798451580813394),(1734,2332744531810993868252225357930575),(1736,824246703410495623),(1738,102266259374174),(1739,9297942706013082640430),(1740,6899865976430840930350),(1742,102816014876718),(1743,911162559152462534475478999119),(1744,175934276632638),(1745,118761685434451),(1746,136903694680181),(1747,13208337187768711700559),(1748,1035943925054292115),(1749,73148498570860252624249006),(1750,3039579),(1751,968389378673074311),(1752,128457260727661745998151750),(1753,38690238458685344117915710),(1754,13466573562360965169186),(1755,8929206035155875692742),(1758,70126220951343373106135234),(1759,132506990485703),(1761,38689795628729638756933694),(1762,118761685434439),(1763,108206830817305543899406434),(1764,11806492734454722404414),(1765,38690238436157450376380445),(1766,127008761258150),(1768,76473450403172853042766025),(1769,828762947153215635),(1772,940931148645387678607005655102),(1773,8929206035155875668169),(1774,13577380161131920351249),(1775,1094477526137757862),(1777,8560329705972183711912),(1778,8929061901822569136274),(1779,73148535320217265558929543),(1780,136905573728345),(1782,136905574121529),(1783,75264524651118265860980930),(1784,9187505488733838868674),(1785,38689795660256485818695697),(1788,76171514204273961640591561),(1789,1139547610493149365),(1791,38689906390261073732845630),(1792,127006881423459),(1793,842273746773524627),(1794,1121529912375042229),(1795,114857140314817162126532700),(1796,101713416273982),(1797,1121523865061089449),(1798,9335174030111171870889),(1799,797232803033186448),(1803,846785747288966696202599587919),(1804,75264192600716640590938286),(1805,1080992019110232241),(1806,1044962122311327951),(1807,69521241478653850850771138),(1809,9039931532844889342146),(1810,921139219441970303187357958226),(1811,936862535503929483),(1813,316950433453550340663367401560),(1815,86441664482179099520131086),(1816,114363102478351),(1817,1094493471136735379),(1818,1085495067505434827),(1819,9187564043225576104141),(1821,8892357580805304344770),(1825,9298244509318241714379),(1826,828762948696793241),(1827,4192714342501109059612010883309064809450373186),(1828,106390195037559124554080336),(1831,13208332681419164295238),(1832,1089990971155439762),(1836,3039575),(1837,24898437182),(1838,4722888963654916128830),(1839,103367400751576146292432918),(1840,103367400751576146292432966),(1841,824246703410593939),(1842,232760536037201907819716591638),(1843,9150368735829206351897),(1844,16617053857906804222975521130776256530),(1845,19441987887311658655405553198144315410),(1846,1139547609419415733),(1847,2974031),(1848,7584071742),(1851,6510329918),(1852,95663820357678),(1853,1121528813870399686),(1855,13761568335255637671942),(1856,1135041812513890484),(1857,76171514204269013099806900),(1858,824246703410585742),(1859,914325292021031050),(1860,13023964332520536506431),(1861,104575551798932480008347677),(1862,7895990143215137570841),(1865,1116992766971658265),(1869,68916704750337343626526855),(1870,238052858339353),(1871,936862535503962251),(1878,8892398111550401233038),(1879,1085463729074946190),(1880,7932919694248597602358),(1882,932356186829086859),(1883,8486322025257252274310),(1884,8633913992245169733770),(1885,936862535235526815),(1887,38689205292378636128141329),(1888,6899902026121131114550),(1889,235301998673951),(1890,1049465169229701254),(1891,1085497266528559277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2292196c2df0d15 0x225c2a485010e56 0x1ad4345433b9bf6 0x39419d83c90e5e) (w 0x1acc0fd433b855e 0x22920fdc6330c76 0x17745ca80190e62 0xe560fd84590a02)) (q (w 0x1e9c3b08ded06f5 0x19ac1b186db0b1e 0x18541d38019114a 0x22a444e83950c6a) (w 0xf8c22c85011132 0x39434b83c903f6 0xcb435f41fb855e 0xad40cb432d8cda))) (q (q (w 0x95c18584910206 0x1a2c45888a3112e 0x226434886951bf6 0x211c45280190cda) (w 0x18546f885231142 0xabc19d81fb065a 0x22a444e869701ca 0x65e1fa853481cb)) (q (w 0x22b20fdc483074d 0x1ebc2db42578d42 0x36dc00283cc855f 0x17f43eb433b8962) (w 0x8fc2f843958d96 0x120e2a788a2884b 0x3b12333c5df0b89 0x35600280d50606)))) (q (q (q (w 0x114a383c04f0319 0x1a3c45947278812 0xd7a395c5010a0e 0x337a1aec35d03e2) (w 0xd7e1e78b93085a 0x2e144de86d313e1 0x15941ad86be8e5f 0x165452388148e63)) (q (w 0x1cd62488e648e67 0x50a39dcbcd11f9 0x1434428473d81ce 0x14343e6473f928a) (w 0x143442e47439096 0x14244dd47498a0e 0x21623a4c74910d6 0x398a3a6c98b0a26))) (q (q (w 0xb2a3a7c11f0ac6 0x21e42f2475181b6 0x5f40ec475b87ca 0x1d344cc475f82f2) (w 0x2d6c55947498e92 0x1dc609187548e9b 0x1dfe27b83df1a59 0x1f8c3c2ca450b71)) (q (w 0x1eae6b885b88f53 0x1eee4da850910c9 0x1f4643485091371 0xc0c04b80db16b5) (w 0x4a4544860109f6 0x126024828e8fa7 0xc1c18080d30595 0x1f5e08e88a08fab))))) (q (q (q (q (w 0xa4a218c09b0861 0x1b3455f40498092 0x397c5c685b88fb7 0xc0c18080f703f2) (w 0x1f7628085cb0d0e 0x191c2dc82ed09d1 0x28a46068a450f12 0x292a176c811102a)) (q (w 0x351c67882b5046a 0x1a8429185211132 0xbb40818ba9108e 0x13a407b8303112e) (w 0x28a440b8789113e 0x172c28088a9113a 0x167424884db0d0e 0x40e56585b30c7a))) (q (q (w 0x22643ee86a11751 0x18f408183630772 0x1f541a183008207 0x397c72c864685db) (w 0x8a414947dd8922 0x5dc3a647ef845a 0x1fe60948a8902f6 0x1d6e02a875b08a9)) (q (w 0x1fee27b83df0d1d 0x2eda402c11f1789 0xec457b4837812e 0x140434787489073) (w 0x16542a185369077 0x258a2a1c6c507ea 0xec42a188558d42 0x8444b587690922)))) (q (q (q (w 0x11044a58ec10d3a 0x1c0c0ec8ab306ca 0x52c0bd8b5d02ee 0x21860df870383f2) (w 0x12442de8b8d09d9 0x231a435c6c50b2a 0x245a43cc1d90882 0x1dc374488386ca)) (q (w 0x44c58f488f8ed6 0xe4c2cf4891821a 0x12b627884ac8b3f 0x3522278c0451d0d) (w 0x4a403248958b5a 0x225e1c78ca280cb 0x22244ec3911961 0x45444840898126))) (q (q (w 0x22e63678abc9123 0x238245ec6cb1939 0x11ec09748c38022 0x1d4e3648752825f) (w 0x397a462c6cb1935 0x7cc2cd48cd8aee 0x234e09587088b37 0x376a449c5791125)) (q (w 0x15ec53a48d587c6 0x23862bc8e1691b7 0x374248bc39f1bf1 0x15fc717491d87c6) (w 0x25662ba8ec28aff 0x34c2075ca8901d5 0x1b6c1bd499f8dae 0x1fee28d87fa9383)))))) (q (q (q (q (q (w 0x379a4e2c6c91b11 0x16a433049c9800a 0x280636b8d9e8cc3 0x10c240bc579102d) (w 0x74c10e44318006 0x280e3618af8843b 0x1cc2324cbc30c91 0x15bc3ed473183e6)) (q (w 0x283e3688a488fb7 0x1efa50bc6c919b9 0x1b2456947bf8af2 0x181e2d386069437) (w 0x2b0a50fc5791811 0x15dc5bd4a338da6 0x28fe2bb8e649477 0x3a6a521c6cd1b95))) (q (q (w 0x7442da4a478012 0x16d636b8c0683a3 0x2ab24adc5a512b5 0x1b5451c4a498d96) (w 0x126600c84989473 0x1b92213c6d9084d 0x1b4c6a746e58afa 0x50632b81409497)) (q (w 0x78a527c57d1aed 0x1b5467641e38ae6 0x230e0fb88c294af 0x39821b7c36f11b5) (w 0xdcc2bf48db8aee 0x96e351825a8aff 0x2baa2b9c573133d 0x15e4472499f8d9e)))) (q (q (q (w 0x296e2bb8b7c91cb 0x297a531c57d1515 0x15dc39a46cf8d9e 0x299e2be8d8c8e6b) (w 0x11123adcc750eb5 0x15c41d8846700ea 0xdb649d836c8ae3 0x3792538c0251b5d)) (q (w 0xda452e4a73841e 0x936248824c94eb 0x31321e1c3c31d6d 0x1d4c4944a7780ce) (w 0x6fc0018d6094f3 0x9e413f8d5c94f7 0x29fe31d86390b5a 0x2a1e36286c31a51))) (q (q (w 0x2a2e4c384671085 0x207640e846710f5 0xa3c024826f04b9 0x2a461cd8bf6951b) (w 0x3362549c3b10b75 0x7e41494a95823e 0xfd45314a9780ce 0xaa62a782a89533)) (q (w 0xc0c5ad80db0599 0x1410c4a9f814e 0x16bc31a4aa78596 0xec44ee4aad8b5a) (w 0xf3427e4aaf930e 0x8441028bc09573 0x179e54885e69577 0x2a4636286c31b95))))) (q (q (q (q (w 0x398a55fcb2f1189 0x8443244ac382ca 0x47c1638308958b 0x2b2602886de958f) (w 0x2e3a569c04d0565 0x17d42cf4ad58d8a 0x17146e685e895bf 0x121e24388408bd3)) (q (w 0x1734579cbf509d5 0x2bd636286c30762 0x119441cc6c31071 0x2a5654a801095f3) (w 0x2bee4ee85cd13e1 0x2bfe08f8dd31cc5 0x6e2521c6551485 0xac45444b01822a))) (q (q (w 0xebc66d42b18252 0x20410781d89607 0x2b6e2a88ada960f 0x2c2608f8125063d) (w 0x28ea585c2e70d15 0x26c3aa4b0d8922 0x2e644554b0f8142 0x27b2588c3a90762)) (q (w 0xc7a589c9d90b9a 0x49417f4b238022 0x443e64b25841e 0x273e4e78007001a) (w 0x374a1e5c3cb0b91 0x2c1c5848747023e 0x2d8a593c4410146 0x2cc60048ab300ca)))) (q (q (q (w 0x26e44ce88cd1315 0x265c32a899a9667 0x2cde1fa85f2966b 0x235a41cc4671071) (w 0x1b0c56d48d788b2 0x29c1814adb8d8a 0x2d1e3298650967f 0x21c44f84e3103d)) (q (w 0x19c1b188991772 0x2d4e289823c9697 0x6123fac7f50d01 0xfac019418581a2) (w 0x1db41548aee8067 0x1c6c1ba87548553 0x2d9608e830296ab 0x1ab23ebc7d7108d))) (q (q (w 0x1b0c2fe85950f56 0x2d9e15d88c28f57 0x279a5b4c01103b1 0x18925b5c9eb0caa) (w 0x16542e6864317e2 0x2e1c4504b718d86 0x14d4298814f16e7 0x2ea46d34b7b8d8a)) (q (w 0x113a5bec8a11156 0x1daa5c2ce1f071a 0x98c25e82430e52 0x1b140c981910a66) (w 0xfe01f838706c6 0x34da131cabf0f39 0x163225ec6c50d86 0x35a2394c6c50d86))))))) (q (q (q (q (q (q (w 0xfb43c68b7b0912 0x1b0c35184531146 0xd8c44c83b90d8a 0x23414b83c88f1b) (w 0xc1c15d8205157f 0x2b643c64b7b8606 0x2f1c04488c51002 0x119444f858b0a02)) (q (w 0x12f440f872908b2 0x1b1436185fd04c6 0x39c1b188990772 0x98e1078ba08113) (w 0x1ca61b186a11131 0x2294423808904ad 0x228a044c3631132 0x1a845be478d8d46))) (q (q (w 0x84444f85cb0a3e 0xa3c5dc86350d1a 0xaec45885dd17e6 0x2e8412780e7058a) (w 0xee432983631132 0x2e1c23c4b7d8d4e 0x2d9418188a101ee 0x1e6c2fd89fb16fa)) (q (w 0x1b0c2c58a871522 0x226407383b90d8a 0x208c44f4a8786c6 0x16ec2c683b108b2) (w 0x200440489fb1582 0x178434686530d5e 0x1cac45588b30b96 0x22840fc82110a0e)))) (q (q (q (w 0x1b143618b650602 0xee42808ba101ce 0xc41ce8bae8e57 0x8140e481470286) (w 0x1774147808d05fa 0x2a1c280872b0576 0xee4001800b049e 0x63c07383631132)) (q (w 0x1d52411cba1114a 0x208c532cbc714ca 0xee404488af1742 0x211c07383631132) (w 0x22cc5978e068113 0x22842b985070f3a 0xc1c390811d113e 0xc07383630d86))) (q (q (w 0x1c861dc85010016 0x1a741a8864b1165 0xbf4450834f0a0e 0x22b2411c8a9023a) (w 0x2fcc35085cd0f56 0xaec458864b1166 0x22ac4118303058a 0x22bc39081f90422)) (q (w 0x5c407388a90d4e 0xee41b18899049e 0x22b45a588a28e43 0x177414886a10d46) (w 0x93c390872b0576 0x1c861dc83631132 0x22641278b4b0521 0x306445e472b86c6))))) (q (q (q (q (w 0xa7c1484823918a 0x211c39088a4917b 0x1c865d0808910de 0x207c23a8a4904ad) (w 0x22bc1b18899114a 0xf241a8834e84af 0xa4414a829705fa 0x2c04384dd16f6)) (q (w 0xd3a26ec24f02e2 0x228a524c3510576 0x1a8c395c8ad0e56 0x229412b85dd0d42) (w 0x5c45d0824f1492 0x13741dc83631132 0x22641dc87211742 0x21bc42380e706c6))) (q (q (w 0x29941dc40898112 0x211c07383631132 0x162a044cba10112 0x5b41a742579d12) (w 0x1c86016830689bb 0xb146ef802b0605 0x82c5b3830294cb 0x4c4199420b8056)) (q (w 0x2d2e3928242950f 0xf245b383250601 0x1a842cf4b7d9152 0xea45cac5c9171f) (w 0x91414a8067088a 0x177c55f4b998d8a 0xc0434582bb0586 0x9141474abf8422)))) (q (q (q (w 0x2afc1948b7d052e 0x2afe1088469103e 0x18ec34583250bb9 0x2e8455f88af0bb2) (w 0x2afe1b1889908b2 0x16861088ba30b41 0x2afc6ee87731731 0x1a7414b881f0d86)) (q (w 0x22641228211051e 0x3441a7477386c6 0x2afe58782c31c06 0x16842e58773113e) (w 0xa3c2ee8271115e 0xf2412282111736 0xd8c44c8329064a 0xa541388abe8ee7))) (q (q (w 0x228a55fc245051e 0x1a8c45688b50806 0xa5403386a10d2e 0x91455f889f103e) (w 0x2e662ee8ba0957f 0x226455fc297157d 0x11c3aa4ba586c6 0x9145d2828e974f)) (q (w 0x22bc1b188991742 0x7941618300974b 0x17145d182f50462 0xd8c34e8898975b) (w 0x22842868af29763 0x380c09188b301ee 0x172c3aa83a916fa 0x171417a85c9175a)))))) (q (q (q (q (q (w 0xd8c44c86c50d86 0x2bce07388470616 0x1a5c2748bf31b15 0x48c4508b870a1a) (w 0xc2407b85db0eaa 0x211c36288a916ce 0x22ac5d488b101ce 0x93c149859f15e6)) (q (w 0x226412883b9048a 0x22cc5d88ba106c6 0x173431a88ae975b 0x1fc42f886810bf6) (w 0x1b0c3c3878118da 0x2e1c2744bb39166 0x3dc450850d1766 0x8d43628e030246))) (q (q (w 0x39c423830b115a 0x167c57988ab1752 0xee4122824f0526 0x2e841b1889904a2) (w 0x2eb411888b31762 0x1d541a488d295e7 0x2e841b18899049e 0xfd43c64bb38772)) (q (w 0x2fca5ddc3631132 0x1b0c33f8bc58d2e 0x22cc18583631132 0xae432b8738979b) (w 0xae61b186470c82 0x2eec32bc457113d 0x16f42f983a907da 0x2f343f889fb0f72)))) (q (q (q (w 0x2ecc57981f90516 0x226412888ad046a 0x22aa39ccba106c6 0x167c1dc87391552) (w 0xd8c44c82510c7a 0x27ec36047399742 0x2eb43f881f90422 0x1b0c2e582310d02)) (q (w 0x22cc1858ba10772 0xf2419287390d83 0x22ac5d48245040a 0x226412883b90422) (w 0x1ce631e8ba106c6 0x1eb41f98c0d0571 0x12942de82171146 0x13f427d83a90912))) (q (q (w 0x22cc39c85010a2a 0x2fc16783251752 0xbec3aa83c91156 0x7e410782050422) (w 0x8d41b288a71136 0x944456824f048a 0x211c5d083631132 0x85e1dc863d01ce)) (q (w 0xae610b8af31765 0xae41f9c32916f9 0x2e8412283b9042e 0x226210bc3631132) (w 0x2ca15cc36307e6 0xae457987550bb6 0x226412782450772 0x195a15ccba106c6))))) (q (q (q (q (w 0x17cc1d48b1107da 0x1fc44fd87b90b7a 0x22cc28686c1179a 0xf2445583251752) (w 0x7e410282110516 0x91411a83b90572 0xd8c44c8251115a 0x18f407388471742)) (q (w 0x1e3210bc2171142 0x22641a9886f084e 0x163445242b986c6 0x16e42ab87b31582) (w 0x1a743518ba91146 0x18d453f85cb08b2 0x1ca445682b9115e 0xa3c0fc82111156))) (q (q (w 0xd4c138827910de 0x1b0c16f83c9048a 0xc2c1b188990d8a 0x18215cc3671742) (w 0x10dc1a7875502da 0x83c17b8041015e 0xa3c31c829104f6 0x226412281f10bba)) (q (w 0x5c43aa404186c6 0xd3c213886f02da 0xae4185820f05ee 0x1a844568ba1048a) (w 0xd8c44c86a31146 0x18455f828e80c3 0x2e841228041115e 0x1061b188990572)))) (q (q (q (w 0x17c420f83d5007d 0x64c29a85b90b7a 0x1c2c56c89fb0f72 0x155c358880b1002) (w 0x11c3aa816d10de 0x83c17b834f0296 0x9d4147829103f2 0x22ac5d480410bf6)) (q (w 0xd9c36286c3114e 0xae45d082450d3a 0x1a8c45186a1115a 0x1dca01fc3631132) (w 0xd8c44c85a10d0a 0x39c0f88333007e 0x1434466403f9742 0xd3c0238b9a8083))) (q (q (w 0x22840918755049e 0x19f43f887810082 0x172407b85cb005a 0x1b0c10883090b8a) (w 0x211c18583631132 0x2cf41a7406181ce 0xbec0918755049e 0x2be46983631132)) (q (w 0xc2427f81f90b81 0x12245c388a1015e 0x22c44fd880f0c82 0x226434e86a11752) (w 0x122406f43d586c6 0xc2427d83a903f2 0x143445080af09fa 0xf543f8867f0a02)))))))) (q (q (q (q (q (q (q (w 0x2fcc03088ab1752 0x1a8c458859f1146 0xc9445986a10d3a 0xae401f8b670792) (w 0x226436188a90d4e 0x39c423830b06c6 0x85c458403f9742 0x1a5c45a40619762)) (q (w 0xfe1b18899007e 0x8ac1128061051d 0x1dc201fc03f1742 0xfc1dc406191a6) (w 0x240078754807f 0x9c0128306815f 0xf941f1868e81bf 0xd8c34b8898842f))) (q (q (w 0xb1415d86708573 0xae434e8e8087ab 0x227a1f2c3631132 0xfd427983f394aa) (w 0x2240988adb025a 0x5c4023854f10de 0xd3c45688a30296 0xf9417386a10d46)) (q (w 0x1a2c26783d50606 0x140405788b51152 0xee415c88a50eaa 0x2261b18899007e) (w 0xf540f8820b0601 0x299434584cf1d02 0xd8c44c88a90112 0x22615c83b9007e)))) (q (q (q (w 0x2e6c1468b991c35 0x98c18082bb1742 0xfc1b1889901be 0x82e04483e90772) (w 0xa3a131c5dd051d 0xa361f485e5045a 0x2e9414685df0791 0xc0415d808904c6)) (q (w 0xd8c44c83b9007e 0x1c64452428d9742 0x227c2dc87b31582 0x17743948bb91752) (w 0x2dec16282bb103e 0x226436286c30606 0x14041dc803f06c6 0x21bc2ea88a287cb))) (q (q (w 0x227c40f83530d46 0x234456834f00ce 0x1ca421582911772 0xd8c44c83c90bba) (w 0x156c395408d815e 0x292443786a10d46 0xee41b188990566 0x292220fc8a5015e)) (q (w 0x1a745d4443782e2 0x1e6c4fd85b90d42 0x10dc437855b0b16 0x1b1436188a5011a) (w 0xae445a83631132 0x22ac1f282fd0a02 0x1a0c01f8ac50422 0x1d540fc82291742))))) (q (q (q (q (w 0xee404485cb0416 0x1f7c2dc4089851a 0xab416288b11752 0x98c046872903f2) (w 0x2361dc83631132 0x15a402780430875 0xd3c1d386310c5a 0x19bc20f84370d46)) (q (w 0x229404682bb05ce 0xd8c44c88a90eaa 0x172c05782b9116a 0x22ac34686530bc2) (w 0xfc044868f0bb2 0x37c30e40438772 0xee401f8043011b 0xee401f808c8087))) (q (q (w 0x227c201881e811b 0x2e6c0338b0f010e 0x19c4451839d0bca 0xd8c44c869d0d46) (w 0x1d5445782b9116a 0x22b40f88043011a 0x22434783b90e52 0xfc044868d007e)) (q (w 0xa3601f868c8417 0x113c45084af113d 0x13c10b83df0ff6 0x2ea4258868f1146) (w 0x1a8c1a788b100c6 0xb9c33786690d42 0x844455828d0ca6 0xf245be8b6703f2)))) (q (q (q (w 0x10c04687550416 0xfc1b188991152 0x10e04482b90772 0xfc0448cbb051d) (w 0x2e8402183b9040a 0x1a34081868a8087 0x226435188a30d8a 0x2e8410888ab06c6)) (q (w 0x18e01f83b90602 0x1a3c3f185cb0f09 0x194c1738e810c82 0x8444558ba900c6) (w 0x2e1c35088b11742 0x344450869d069e 0xc0418181f90246 0x226415c80430586))) (q (q (w 0x10e1dc803f06c6 0x2ea45c38d8b0081 0x48c5f988ab1142 0x228c423821101ee) (w 0x2f1c18083031162 0x1a8434b869d0d46 0xee416188b3007e 0x1d4a044c3631132)) (q (w 0x236362855715d2 0x222081c0d10605 0x40c1a7420b8086 0x82c5d041038586) (w 0x85e0128ba68417 0x2dc2146c11d108d 0x17343d542b98bfa 0x2dcc32043c98caa)))))) (q (q (q (q (q (w 0x1eb44238c0d16ca 0x7e420385b9063a 0x195401f83b90602 0x22cc4588697116a) (w 0x2264350869d1752 0x2d2c2f943df86c6 0x107429686050ec6 0x31dc59787530d5a)) (q (w 0x123c32a83630d86 0x19fc69785bc87cb 0xc741f287f30f5a 0x2e1c4508b65108e) (w 0x1b0c453889b0912 0x7e435188a3115a 0x195401f83b90602 0xd9c4588697116a))) (q (q (w 0x2264350869d1752 0xd445cc43e586c6 0x155c2fd886f1576 0x203c40087530d5a) (w 0xf7c2e983e50c82 0x22ac5d483c9115e 0x1d5401a8ba10422 0x228c0fc802b0caa)) (q (w 0xc0c45688b51162 0x1a7435183430602 0x1b0c45486a10d2e 0xee401f83631132) (w 0xae10580431166 0xa5415d802505fd 0xd8c44c820f04c6 0xbfe5d083b9007e)))) (q (q (q (w 0x1a8c0a5808d1145 0xaec21b834f10de 0x1a7445880431166 0xd8c44c83b90056) (w 0x23610582ff0eaa 0xbf41d4825b1141 0x227c1a785bd0762 0x98c5dc82b303f2)) (q (w 0xee41b188990bba 0x1d545d0802b015e 0x2321e4c20b05fe 0xaec34b88b507ca) (w 0x174c1dc83631132 0x22bc17f8755006a 0x82c02188b30b9a 0xf2415687de811b))) (q (q (w 0xacc3508ba9069e 0x2e8404682b38bba 0x10c45985cd115e 0x1a74458820b015e) (w 0x2361b188990056 0x22c410580af0565 0xd8c44c802b0d3a 0xaec1ef402b9742)) (q (w 0xee41b188990056 0xf7a015c08d0086 0xae445a40af8086 0x22cc3508697115a) (w 0x226434e88b10086 0x22bc05782ad06c6 0x17a2015c08d0056 0x844554828f045a))))) (q (q (q (q (w 0x22ac02186211742 0xee434e859f0056 0xc02046c3631132 0x2e8410882630576) (w 0xee401f83631132 0x22bc350808c815f 0x226401588ab015e 0x1a744588bc506c6)) (q (w 0xae1b188990086 0x37c18087ef16cd 0x1ea43204043841e 0x18c5c38ba90ca6) (w 0x84404488a11156 0xc04181806103f2 0x172c02187550586 0x9141dc803f1152))) (q (q (w 0x22645d08251049e 0x10e458802b06c6 0x133c1d483b107e5 0x228c347868b10d6) (w 0x3dc35180891142 0xc0c03081f90516 0x22a400982c30602 0x22b412783b9007e)) (q (w 0xac1b1889904a2 0x83c1a4830080c3 0x2aa445580610eaa 0x93c1dc803f0086) (w 0x2e84128859f1162 0xae01583631132 0xc0a01fc5e70865 0x84418040438246)))) (q (q (q (w 0x226434e802a80c3 0x1b246d9402b86c6 0x226094841280c7 0x76a046c2b505e1) (w 0x231a057c011000e 0x25ec008800d000e 0x98e5408e788417 0xdbc0a6c14d10fd)) (q (w 0x1f8432142b38356 0xae615a8595084a 0x24f449a8a991265 0x2672178c93f1286) (w 0x243a17fc97907ea 0x5321dcc36306e2 0x149c3a0414d82b6 0xbbe0ff82b505de))) (q (q (w 0x86c024437186e2 0x1b4c57643c983ce 0x24dc519885087bf 0x154446743e58032) (w 0x2bc21f9c7a515e2 0x100e0068011000e 0x662203c6d3146d 0x56c437419986c6)) (q (w 0x29a41b7441f82aa 0x100a212c3630502 0xbbc4d944039362 0x26e448d8937136a) (w 0x4411042ef8772 0xa0456784428443 0x8fc03884248773 0x10962c08bd880e3))))))) (q (q (q (q (q (q (w 0x2e22257c4cf0ce5 0x2c1a28acae50cda 0xda40154527823e 0x16c42d686888a5b) (w 0xec41fa89d48b43 0x27522eec4450886 0xa0c53e892303fe 0x20dc4028b0683ff)) (q (w 0x179604888bc8507 0x20322f3c3b10889 0x39da32bc6cb08d2 0x1f52337c98b0032) (w 0x1fbc2f4467d8c7a 0x5b455945e98b8a 0x1b0604881ba8d5b 0x2ffa362c54f0b19))) (q (q (w 0x39c722471982ce 0x3ae31480ea8e53 0x199a314c5d90d15 0xa6446546678412) (w 0x15d4550472b853a 0x1ce600c86ce8aeb 0x3dc3a0c14b0e8d 0x1dce0a581be8ee3)) (q (w 0x28ba3c2c4671061 0x1ea63ab878d8032 0x315c41847ab86f6 0x1b2c23a86c48fbf) (w 0x1f8658e89c08d8b 0x2af43ab8a2d1265 0x644c586db1266 0xfac1f3863a8fdf)))) (q (q (q (w 0x1fee0138ec487cf 0x1992406c1f9051d 0x64363481f8976 0x8c4254808e90d7) (w 0x2f2421c83a68953 0x1b6c52f44398c72 0x21fe30a83a690df 0x207e321881f0c8d)) (q (w 0x22b603d80770dcd 0x10e2469c60f0c71 0x22c5594439899a 0x37ba045c1b71a06) (w 0x6de31c863b0c32 0x6dc0fdc48103f5 0x182c11f8338836f 0x12fc33081e105a2))) (q (q (w 0x2cbc35886af0846 0x1d5c3ac83d7147a 0xd8c55e87db10e2 0x38220f0c54f0db6) (w 0xb74325433986c6 0xa7425444238c92 0x12a62ca86468903 0x12fe024825d051d)) (q (w 0x34fa305c10f1565 0x7040de46498462 0x27066da860c8fb7 0xc023e5c7cb0c19) (w 0xdba516c2d905be 0x172c6ab4a3380fa 0x29a610287d4947b 0x261253ec52d14b9))))) (q (q (q (q (w 0x162c2c6850708ce 0x2a062968cf694ff 0x124454cce5b0c89 0x42468481a89543) (w 0x6a604d8c748213 0x15d255dc54f0d5d 0x9c4378457586d2 0x117c57b4abf84f2)) (q (w 0xa521d5c3ab0a0a 0x141c4204acf8142 0x392253fca7f0b16 0x2492574c88d103a) (w 0x20f2579c9210bb2 0x16462c8882f08ca 0x12f62ad8e890979 0x2d32269c4d307a9))) (q (q (w 0x1b2c4db482f8a5a 0x153c2338976961f 0x1492588c58b0b1e 0x1a3434584cd07d2) (w 0x13362a7826c87d3 0x18ea542c54f1509 0x2cf623f85e30546 0x9145a5c2970521)) (q (w 0x30bc749884e96e3 0x2dee1b3884c96e7 0xa6e14d82050525 0x2be0fb800d015d) (w 0x2df63ca84df0a65 0x12dc20d807b111d 0x14cc29a819b092e 0x2d345bc83d70e2e)))) (q (q (q (w 0x15444088aed0d8e 0xa8c461419b829e 0x23740cd42a38542 0x278444389c312c2) (w 0x28a45be89fe87af 0x272c110441b969a 0x29fc2a88ae88443 0x14d60ec8300896f)) (q (w 0x1c6a447c36711f9 0x238448148dd86ce 0x270e47d88f71212 0x1e8e23287a30ae5) (w 0x272e4f5854f134d 0x210e421854f1065 0x1f12241c4831169 0x8343ea4a7f8dba))) (q (q (w 0x289622c8a24841b 0x16962d485a50cf5 0x170a2d4c5d90d1d 0x1712574c393071a) (w 0x66c43e4b7d8b3e 0x25344c688c91312 0x5c43564b87932e 0xc2c36d85748d5b)) (q (w 0x14d60ee85348aeb 0x278a5ccc227060d 0xc1e64ba5986a 0xe141c38424974f) (w 0x2ec628088cc975b 0x22b40ab810513fd 0x1b644db415780f6 0x1b8637086f8915b)))))) (q (q (q (q (q (w 0x58237cc3671ced 0x314380c6e30e02 0x15c62b889da818b 0x82a5d9c3671ce1) (w 0x28da5ddc87b06a2 0x1e62282c50508be 0x2f1600680070022 0x2f264f2854f1349)) (q (w 0x2aaa373c15f0dcd 0x51a555c3b10b2a 0x57437341479732 0x123624687648dcf) (w 0x1d962748b0309d5 0x1fac3b585d30cc5 0x2d340ab86e90a96 0x1dc3b2810510e2))) (q (q (w 0x28bc3f8850700f6 0x2d3203bc813162a 0x1de28380770a9a 0x56403dc3fb0a6d) (w 0x56613480ae82af 0xfee4bf88e113a9 0x27aa2e9c5071481 0x22d2331c6d70d9a)) (q (w 0x233a3b2c94706de 0x2906008800d000e 0x2612581c9c71789 0x29025ccc8570a26) (w 0x144c4a24a419342 0x2104289881a978b 0x162c2c68b9908ce 0x2f361928e6c9733)))) (q (q (q (w 0x2f3e436851313e1 0x2a2a5e2cbc510a1 0x2f462c7858b0a9e 0x2f4e5cc854f179d) (w 0x2f5643685091335 0x218a5e9cbd317a1 0x28b43ea4bd78a12 0x26b474489a897b3)) (q (w 0x15c44cc4bdb9356 0x2cd435745719082 0x391a5eec99b1332 0x13344f34bdf8982) (w 0xb32266c9eb134e 0x2f8e18384ff005e 0x210c4d683db1621 0x26b2588cb9917a6))) (q (q (w 0x119c41f47658eca 0x285c4f34b999306 0x8fc4f24bd393d6 0xbc2a04be7928e) (w 0x8325f4cda91bca 0x2f4c4f4420d83da 0x7dc0038b6897a7 0x8bc4144b69801a)) (q (w 0x8be4a2893d1282 0x2f7a208c4111269 0x283c3f8846b08de 0x17345178407169a) (w 0xb42798cd488d7 0x2f7e3c488cc88df 0x79a087c10f19b1 0x193c27d4beb99f2))))) (q (q (q (q (w 0x2eba327c11d16ca 0x2d9427d81430996 0x192c3ea4b65823a 0x2a9c3ea4bed9786) (w 0x2dac07f47d59a66 0x200a553c9e713be 0x2a7414048038bfa 0x2a2c2ad881c953b)) (q (w 0x265240ecb4d146e 0x264a5f7c8670a12 0x14244994bf18f76 0x19545074bf390a2) (w 0x8be1178850941f 0x1e642e683631461 0x2fd63b487cd1182 0x23045778363142d))) (q (q (w 0x2c425fbc76d0f9a 0x9b44674b118f36 0x47c07b876d00ca 0xce119803297f3) (w 0x85a119c129167d 0xd8c19e4217836a 0x2cc60078b30867b 0x179a3fcc4db0ff1)) (q (w 0x15e4270457d8afa 0x179e36c8ddc89c3 0x1c620abc57b02ad 0x15bc362457b8386) (w 0x1b661b18cbe8d8b 0x2f021bfc36706fd 0xd8c4384719955a 0x2a7e0948a9e967f)))) (q (q (q (w 0xaca38fc1d30e3d 0xdcc08442b386c6 0xdce2d389c08213 0x288a4e0c363198d) (w 0xd8c0ff4a238da6 0x2f0636b8df283ff 0x22a2eec5770bb9 0x7cc0db408b838a)) (q (w 0x2a163668a84836f 0x1d2a0c4c5810311 0x15bc136458186c6 0x188e1b1862284db) (w 0xf22325cbc30c95 0x2f0c21143c983d6 0x66e2b7819a8847 0x2cc210bc0d1042d))) (q (q (w 0xd8c04640138026 0x1b363668aba811b 0x3520cbc579032d 0x1b5c3d140d581b6) (w 0x15de2bb87dc8af3 0x6da21ccaad0871 0x15bc54241b78542 0x6261ba81888adf)) (q (w 0x1e943e68a4315dd 0x15c44c243758eda 0x1d2e23384428ae3 0x76a266c4cd1329) (w 0x275a3d1c125023e 0x25323eec9e9154e 0x25a61c2896911b6 0x6c40bf86130ff1))))))))) (q (q (q (q (q (q (q (q (w 0xa423646138252 0x9bc057446d94e2 0x2acc19f876c84df 0x5ec0a58b5d07e6) (w 0xfce2e68bc0867f 0x290e0b78a7b0599 0x1d46181875117c5 0x11c57f80df16b5)) (q (w 0x29c609481b9037a 0x298a53dc5fd1369 0xbfe4bc899d05fe 0x1aae5bc8c0d0d55) (w 0x15da542c3b11261 0xab41a74aa78b2a 0x1cfe39f89329577 0x2cc649a855710ed))) (q (q (w 0x2bea5e0cbdf1451 0x18a50bca31142e 0x153c1364bdf8a8a 0x277432a89d897f7) (w 0x8f411c8b6b18aa 0x2bec32a8b1297fb 0x1e7c5118a110d02 0x272c536ca6d08ea)) (q (w 0x24da4e5cbfd1086 0x250449e882907e6 0x141c49b43f386c6 0xd8c1f989339266) (w 0x1cde000873695f7 0x285e5188a171625 0x23f443986551521 0x28c64848e79121a)))) (q (q (q (w 0xc201fc03f0e31 0x285c5e943e787ce 0x24dc68788768e33 0x141c4cd4a17928e) (w 0x11ac4ee4bfd937a 0xfc11484be88d7 0x1fd449b403f8866 0x19540994229928a)) (q (w 0x242448285cd0bfa 0x241c485890d1206 0x83c04b87f88267 0x29c1618307160e) (w 0x136c00981290466 0xe341cc8d4c8027 0xa1e14388808867 0x173428984751495))) (q (q (w 0x214449b88290caa 0x29a223ac943127a 0x14046d144bf83da 0x292e02d843a8feb) (w 0x1f7e28387df1321 0x2512534c44d1051 0x3dc6e349339266 0x21a44328cf30b2a)) (q (w 0x30062808287108e 0xea432380210b79 0x8627d84fd0912 0x95a601c2c30085) (w 0x29c53842578ab6 0x301e12280ae980b 0xe5e1cb83910865 0x2502219c5950041))))) (q (q (q (q (w 0x30264a2894708ea 0x10a605c2050091 0x173418a4c0f858e 0x2f3c50587f110d2) (w 0x1c645178513140e 0x2d5e0918b56862b 0x4ce35083670265 0x212a608c5451699)) (q (w 0x4cc52e4c13863a 0xd9c18e84988267 0xd9c518449996f6 0x23745d084990af6) (w 0x28c611382188933 0x21b44318a0f10d1 0x2a0c38c831d10ce 0x283e08f8e028e33))) (q (q (w 0x4ce3a481330e31 0xaac17e8353069d 0x93c41b8c75052a 0x73438cc17b012e) (w 0x25c0bd81bf0376 0x4cc3a489cb1826 0x1d4c43449cb8d46 0x2c4a609c31d10da)) (q (w 0x19fc3408b35119a 0x1e045978a111826 0x1e6c3ce879f17b6 0x3dc0e185450b16) (w 0x1e7e3a481bf0376 0x133219fc169067d 0xcfc0df879f01ee 0x272c04886a30e92)))) (q (q (q (w 0x2daa19fc52d0266 0x1644511823914da 0xc2c0df87470122 0xcfc402811f02ee) (w 0x4cc3a483690056 0x21b4438885a8267 0x1a8c3a48315063a 0x21a432a8a26867f)) (q (w 0x1fc4433886d10c6 0x4ce099833e899b 0x15ec0e18ac317ed 0xac12b831d10ee) (w 0x251c4a188511812 0x4cc3a4836306d2 0x28bc18e84cc8267 0x4cc3a48315862a))) (q (q (w 0xb1458d8cca8267 0x133634e8132867f 0x8a42a7869b1269 0x24f4428831d0b9a) (w 0x1e7e1b189471282 0x21b64f586cf1281 0x272e43886cf1269 0x16944e5897108d5)) (q (w 0x21b434d8a2f0fe2 0x1334235c79f0c7a 0x398a099c7490266 0xb0c24c44cd8386) (w 0x2dec5d085130466 0x4c29644998266 0x126609984990f3f 0x272e16181231985)))))) (q (q (q (q (q (w 0xc5618a8e711415 0x301224cc69d0932 0x95c01588770386 0x250c5e2836908ea) (w 0xc541b189471282 0x4ce24c813308d6 0x4cc5e286cf179d 0x12f448441338932)) (q (w 0x2094439890d120e 0x6e468181c106ce 0x237218acba102f6 0x4540738315100a) (w 0x543ed43159742 0x195412b8a150f4a 0x2d843b6876915de 0x14b40738115100a))) (q (q (w 0x2d843cc4257862a 0xac08a846b900a 0xc5412b80e706d2 0x15ac3ef42578266) (w 0x1644351849b1032 0x70407980990996 0x51c0a28d03037e 0xaec10c8a3102f6)) (q (w 0x2f1c181830711ba 0x2e8408a850101ce 0x8661b38906828f 0x2d843a64147828e) (w 0xda40158115100a 0x39c12b8507028e 0x1d320a3ca5d0266 0x4742194257823a)))) (q (q (q (w 0x51e34e8146862b 0x24468044339b2a 0x14fc28087d288eb 0x11d44148a1515f6) (w 0xda432a802b022a 0x251c4a0893d1286 0x10cc52e836301ce 0x1b32219c133028e)) (q (w 0x379224cc54f1a1a 0xfca25ec30901b6 0xac1f9c11508ea 0x51c7388a8306d2) (w 0x15ae0a3886d0266 0x39c42c8c0e70c9d 0x15ac28085070fde 0x193e09981470866))) (q (q (w 0x15bc3ab867906f1 0x27ac4d38941145e 0x13ec25185910c9e 0x140428387ef023a) (w 0x4cc0a384330ad6 0xb0c58d8e028267 0xde634b8132828f 0xc7a219c55104d9)) (q (w 0x2440e644a38882 0x20145b08ab28ad7 0x141c3a480e7022a 0x594208456f8026) (w 0x1e8c12e87470e4e 0xa5414b805103b6 0xea451c81f90526 0x11944988ebb194e))))) (q (q (q (q (w 0x8a4510809108b2 0x24bc428831d045e 0xac1b1893d0b9a 0xac54183f306d2) (w 0x14fa114c37906d2 0x39c08a87d308ea 0xd8c2808bc51266 0x2a0c11483690056)) (q (w 0x1a5c4a0422986f2 0x297409983630452 0x216c0cd88688267 0x21244298847108a) (w 0x66c4ec422990be 0x26fc45588851346 0x228a0cdc8d912ba 0x8be45888a11782))) (q (q (w 0x22821bcc11d0c15 0x5a43d243f3970e 0xc743f0453f82ee 0x141c27d87ee8b23) (w 0x1945ad460b8a02 0xde4425464f82f2 0x28341ed437981a2 0x3dc08e8847178a)) (q (w 0x3dc4ff87d687b7 0x95e12b884a8cf3 0x14d40f281e9150d 0x79626d839704ae) (w 0x36456180a31485 0x1940f2864f037a 0x2ddc2be47278fde 0x141423880828e9b)))) (q (q (q (w 0x1ba4371876b0df6 0x27a2041c017020a 0x11c6099890b1766 0x1d24219869d13d9) (w 0x2d844cc80f7022a 0x39dc1b488b30026 0x1c62282c4710266 0xda44598b610af6)) (q (w 0x31d45b889ce8e33 0x93c3628841010e 0x1b1434b89f08d8b 0x10dc38c8a2f0f36) (w 0x4cc4f48505111a 0x26aa282c471049e 0x141609985050d46 0x26140338091090d))) (q (q (w 0x39c3a381bf0e92 0x4c402811f1332 0x2974243c3691166 0x4cc4ed85050f9a) (w 0x297c4a2447188e2 0x2a22238c13308e2 0x47c3a346c5812e 0x1f4e43789448e33)) (q (w 0x1e545a687f50a65 0x4f419947d79452 0xc2406e820505c2 0xb1c2538c0f1c66) (w 0x3dc3eb413d8246 0x4a4459433393fe 0x1f4a253c3330fae 0x2662282c1330a0a))))))) (q (q (q (q (q (q (w 0xda42a884a70836 0x604459888d1356 0x1f340a5817702da 0x106e23881330a0a) (w 0x4ce20d81330fa5 0x106e3288691095d 0x23e442c836714ad 0x1d843c083a909d6)) (q (w 0x11fc3d3879b08aa 0x4543a481cd0b16 0x2640dd81bf01ee 0x162c59689c288e3) (w 0x1e12253c73b11f2 0x1d244ba81150116 0xd9c1ef8b4d0a0e 0x22e0058471094e))) (q (q (w 0x2d042f281150399 0x29aa1efc24f16c2 0x116443d88db0132 0x28a420388170f12) (w 0x21f444583670a0e 0x11c62a88873110a 0x22c253c69701e9 0x2aea045c3df0d3a)) (q (w 0x1654136857706ae 0x240c484890511f2 0x21a446d885887bf 0xdfc22a831d0752) (w 0x101c3b08b1508b2 0xf7c1b386c71026 0x1440e080f70e92 0x26436f806d037e)))) (q (q (q (w 0xec41fa8ebe80db 0x241447c88f7104a 0xf7e1b389030e76 0x2f42257c4d7033d) (w 0x135e517879b0d2e 0x23b2282c1c11601 0x884136854f0d2e 0xa6407b84371196)) (q (w 0x20dc0df80510352 0x1d2404c86df00da 0x4cc34e808b0a0a 0x6a61ef84d680db) (w 0x16b42d784850c65 0xa64006839f0746 0x25c41b843718ea 0x15ec03681a9049e))) (q (q (w 0x4cc04585050e92 0x6a61d8898280db 0xdfa036c6a100d9 0x29021bfc367163a) (w 0x20dc63a84370532 0x23ea1efc24f012e 0x216c18e83df06fe 0x4cc045850500da)) (q (w 0x22e34b848280db 0xac4508507169a 0x131455c406d80da 0x5bc1bfc4b1073a) (w 0x1b140948099067e 0x820b7c00b1512 0x2f842808513051a 0x2ea44098b4d0fee))))) (q (q (q (q (w 0x22ac35088b10056 0x1b40b7808b051b 0x75c323406d8d3a 0xebc3b586e903aa) (w 0x233446d8107020a 0x20045ee408b8922 0x2ff42a78105945e 0x1b653a806c820f)) (q (w 0x53c11483151115 0x2d3419985010a26 0xf5c3fb8be1094e 0x2e8473c88130336) (w 0x144713419b8346 0x8a604388bc83af 0x51a1ebcbdf1359 0xf7e5d088dd023e))) (q (q (w 0x15145a685070209 0x120e4e581e4820b 0x191c1e886591cd1 0x124427380bf1bfe) (w 0x27bc4ee8aef0b2a 0x152c2a68bc91336 0x101c43889690b4a 0x28445148789169a)) (q (w 0x41a203c81317c2 0x12a2083c4070a0e 0xf7c52e44078922 0x20141ba43df80da) (w 0x6fc04881cd01ce 0x15140158bf90372 0x119c2ee437586d2 0x8f459a81390472)))) (q (q (q (w 0x2cbc03380911826 0x1e740df874716ea 0xac2c58bf90f36 0x19c226423986d2) (w 0x6fc4218987155e 0x2bbc08f84cd0e32 0x141411c854f1336 0x15bc1b4802b06ea)) (q (w 0x1b434b83690056 0x15bc296423987be 0xf7c3cf8238847b 0x8e434b81068473) (w 0xbac19a806d0d42 0x7947048c0286eb 0x1b4350823906ea 0x113441942398d3a))) (q (q (w 0x6fc1d880670122 0x1c6408f898912ee 0xac47d80130ade 0x268c52e836906ce) (w 0x1b611c806d119e 0x13a44288e9d0f15 0x6fc24880f7022a 0x1b1404b87ef1266)) (q (w 0x2a0c4a183690056 0x6a44ec423986c6 0x227a0d4c8cd09d6 0x22aa1bac8e10116) (w 0xf6a1efc97d1466 0x8e452e43db8252 0xf4466d423980da 0x13ac27488e3076e)))))) (q (q (q (q (q (w 0x129e46689d9119a 0x3dc0948a091169 0x12a63498541128e 0x12a21bfc37f0599) (w 0x1502254c00b10e2 0x1bcc254851307b6 0xdba254c00b1452 0x22c4a188e30106)) (q (w 0x2f8451487890de6 0x2d342a6854b1026 0x13362c888468117 0x13345048a5710a1) (w 0x28bc3ab80f7023a 0x514191800c899b 0x8a414880310532 0x153651a8bd089af))) (q (q (w 0x26c2298ead0bf1 0x22fa206c253081a 0x7560e981d51382 0x1de45a80770ec9) (w 0xe9a2b7c06d1b29 0xa740574591972e 0xbf414a829307f2 0x12243298651057e)) (q (w 0x214423c831d16a6 0x4543f7893301ee 0xac362809716be 0x24ec005800f06d2) (w 0xfb474f893087f3 0x13ec2448ce111ca 0x1404499811d08b2 0xfe443883e515da)))) (q (q (q (w 0x1ff449f89470a9e 0x4cc2b78a5f0d22 0x302a1f2c23900da 0x1a641f243f9853a) (w 0xf4473542398472 0x124446d86471bfe 0x204c5f08a290f12 0x1bf452b810a87cb)) (q (w 0x236c00e83d1131e 0xf464b485a5119a 0x227a117ca09045d 0x23841fd837502ae) (w 0x28cc4c141578922 0x22c20abc1571162 0xea403388db06de 0x164223cccdf0dbe))) (q (q (w 0x177645488470222 0x12620abc15707bd 0xd8c4a189470caa 0xbc224cca5d07bf) (w 0x47c0df893100ce 0x23041b4802b0e32 0x16541f245f986c6 0x23044a1893f017e)) (q (w 0x10bc65543e5927a 0x337c227839b0746 0x141c2fc8a5c8dfb 0x1b411c856f0fde) (w 0x141c34983de8bf3 0x1b43f785f914ba 0x1bac18d86808bf3 0x2a7a0a0c6590282))))) (q (q (q (q (w 0xc6e1b4802b0e32 0x2144088851d0b21 0x2f8422c802114ae 0x204c51b87570fee) (w 0x24fc2ca831b145e 0xe5c49d893d1286 0x4cc34981e50246 0x1ffc71a84148223)) (q (w 0xdbc0338eb908a6 0x1c6437e83bd0bba 0x10a1dec6930246 0xb3406d851d9b42) (w 0xd8c0918a57077a 0x28dc3ab86f308b2 0xd8c1cb8a2f1452 0x4cc0f284990222))) (q (q (w 0x1b411c856f0bf2 0xa6430886368223 0x1ccc191893f06da 0x250c5e2831b1536) (w 0xce41d4893b127a 0x10c0fc82050ffe 0x13f425080db097a 0x48c08885010c16)) (q (w 0x8e403685f903ca 0x29a2088c1330ade 0x24c403380910762 0xac38c811f037e) (w 0x162c560887112b2 0x251c09e854f0fde 0xc6e348893d1182 0xcf219cc87115dd)))) (q (q (q (w 0x297c18d43bd8482 0x1b411c856f0222 0x4f609e81e48637 0x4f43f785070635) (w 0x1b411c856f0222 0xb7416c86be8223 0x297c49a413d8596 0xa74102828e8473)) (q (w 0x1b4088823885bb 0x4460d98b0880db 0x2f3a18dc6a300d9 0x27744f789e5062a) (w 0x126618d8d94862b 0x12f649e88b913b9 0x19042ca8a5f127d 0x164636789428adf))) (q (q (w 0x37242c8856f0979 0x204c5f08a2f0eae 0x16dc75d8a84897b 0x390c3f785cb00aa) (w 0x122415685470466 0x27ec40786410c86 0x19fc51187f108b2 0x21dc2828851063a)) (q (w 0x38ac2ca85490ab6 0x251c49f802b0caa 0xd8c1b4893d1286 0x312c319456f8d3e) (w 0x200432a867b0b96 0x164451787f108b2 0x127471d45dd946e 0x12761c886df08a6)))))))) (q (q (q (q (q (q (q (w 0xc6c24c856f0bb9 0x1fba2eec13300da 0xea457784e7094a 0x274c24e844f0136) (w 0x9840a044a58912 0x117c14f876b007e 0x130425289871516 0x27442a384891bfe)) (q (w 0x27942ca897111d6 0x1e2451787f113ba 0x108422c85491452 0x19ec0a087ca807f) (w 0x17bc2f985cb04ca 0x108401f83ed1c86 0x16543f88c7708b2 0x28bc4088b4d146e))) (q (q (w 0x23ac4b889ef13ca 0x15bc2ee89d113ba 0xc6c24c86210d3e 0x1d2a01fc13300da) (w 0x2264498882900e6 0x14420588bd0d9e 0x24ea0a0c3ed0096 0x102e04d849d0d9e)) (q (w 0x25fc1ff811d1b89 0x17b41dd43ff90ca 0x1dbc1ff859512fa 0xe2c2d1898f0e3a) (w 0x1dec51788011bfe 0x122420585911452 0x15242c285590a8e 0x37240a0869f1bb2)))) (q (q (q (w 0x144428785130a52 0x1dec51788010eae 0x794362852d1452 0x141c3f7850116ae) (w 0x1b418d8499007e 0x2f8418a41418266 0x14b440981410fee 0x2d5c0f2869f0d8a)) (q (w 0x140418d85070fde 0xfe0368499007e 0x30042ca86771bfd 0x2f14503886910ca) (w 0x204c3fb8a290de6 0x1a5401f41418a26 0xf840a2403f80da 0x3dc41c431587ba))) (q (q (w 0x1a6c01f431b9052 0x38ec227403f80da 0xfcc33c84fa80db 0x2d3428085070a26) (w 0x5c45d080f51cf2 0x21c21ddc14b02f6 0xf764678aef11ba 0x5dc0b68ba11821)) (q (w 0xd9c08243dd87ba 0xf74283873b0d5a 0x26a2082c03f0906 0xa340cd83dd87ae) (w 0xeec5d080f50966 0x414005817b02e2 0x2072082cd95007e 0xa320cdc6df0a5a))))) (q (q (q (q (w 0x162c560819b12b2 0x5ec0b8822901ea 0xfc0278047009a 0x2aca0cdc133020a) (w 0x14b2154c8cf0552 0xaa60a582a902ee 0x41c4d48ad707ad 0x20ba083c3350552)) (q (w 0x7940bb816d01ea 0xfc175819b020e 0xaa65408bfc8337 0x21a414383691435) (w 0xa3408e885b179e 0x5c407a82a909f6 0x144c280803f02f6 0xde427d42878336))) (q (q (w 0xfc1758287020e 0x66c28985070a02 0x3d419983dc820f 0x5c407a828d047a) (w 0x364259825702f6 0x66c2838513020e 0x416082803f0296 0x29741b183df1269)) (q (w 0x4743868b10820f 0x1a9208ec37f07b6 0xda40314105820a 0x1d543b68aef0ab6) (w 0x5fc0c081830f4a 0x343c443417582ea 0x285c2c0823f17ce 0x207422c8cf88303)))) (q (q (q (w 0x6041318229146e 0x1340be81730a5a 0x326429641818296 0x5d40c08a5d06c6) (w 0x251c5f385808303 0x36845b24183897a 0x60c13182290392 0x1d5c30584890282)) (q (w 0x14040a58a2f0cf2 0x13428387ef0a26 0x5060be81730a5a 0x7643aa85750609) (w 0x504327837903ba 0x144c3f7839716ae 0x5d40c085010a0e 0x41601f8133020a))) (q (q (w 0x12a411c41418d42 0x41e0a0810682e7 0x14b4206812906fd 0x5cc005859d1506) (w 0x50408385070fde 0x4720b9c133020a 0x1fbc0b98229081a 0x13408385070a26)) (q (w 0x4142ce803f0016 0x79208ec1410266 0x1fbc1bc860b01b2 0x47408385070a26) (w 0x41434f8141007e 0x41e0f28ab2820b 0x170208ec6970209 0x7e43cd8eb513f6)))))) (q (q (q (q (q (w 0xa542ca858b0c46 0x250c49f84110452 0x13c1b18a83127a 0x12da0a0c04d008e) (w 0x8e42388229194e 0x13402781330fde 0x5ce01f811d0316 0x5cc0948cf906fd)) (q (w 0x2d3451b879b08b2 0xfc0c58141145e 0x1bf20a0c11d0266 0x1e2422c84e70752) (w 0x28a451b8491118e 0x1da40838363102e 0x59c46788c10eda 0x474099803f0282))) (q (q (w 0x14dc1fa897c8283 0x5ce24883fb06ea 0x22c44a181570115 0x25a436f817313b2) (w 0x1fbc11c84a70a96 0x11c01a87070296 0x1e24379803f031a 0x204c5f08a290f2a)) (q (w 0x16945a68a370842 0x5042968a2f0fe2 0x13341bf408b823a 0x634023870708a6) (w 0x14b451b8459007e 0x47411c811d0282 0x135c0e6408b8116 0x8a40de83a50996)))) (q (q (q (w 0x59c258820513f2 0x15040278047009a 0x41c3058de506fe 0x141c3f785010252) (w 0x4cc01f808b14fa 0x93443b408b823a 0x41e1b18943126a 0x15442a583d11115)) (q (w 0x1e2421087ef0472 0x2d3451b87570fe2 0x1fbc0838a2f1452 0x22f40e641078346) (w 0x166c051813f04ba 0xb34661872709f6 0x35c00584db0086 0x41c0b280d901a2))) (q (q (w 0x52c09982eb02ca 0x36430580bf020a 0x47401f808b01a2 0x4fe08e8d94820f) (w 0x2e4c1cd841508f1 0x1ec0b941418dfa 0x20a03dc49107f6 0x22c44c1836f00f2)) (q (w 0xf94117814100f6 0x1bcc0ea854b12d2 0x2f8451487950f12 0x28dc21084591026) (w 0x28bc3f885a5169a 0x16f42728dfe80f3 0xa5417481f90ca6 0xd6442d80670646))))) (q (q (q (q (w 0x295c4ff81ab0b2a 0x26a445189a51482 0x97416e80791346 0x1fdc09f827d0b36) (w 0x28a440987570de6 0x4140a582eb145e 0x36430580cb0016 0x344083852d030e)) (q (w 0x4cc01f808b01ae 0x147203cc11d0fde 0x14b406b8a2f0eae 0xfc0458079020e) (w 0x1b7a03cc1050d26 0x193a03dc04f008e 0x1e2041c4db02fa 0x1a7403cc1050d2a))) (q (q (w 0x25c40b380768117 0x1a4457780f513ba 0x52c43881d50c7a 0x8e45a686c70e2e) (w 0x98c4098a110b4a 0x1de3f785071506 0x19443298a4d0ba5 0x1dc06b80d101b2)) (q (w 0x1de3f787fd1506 0x134114807b0c45 0xd8c29688c102ce 0x8a403d854c8197) (w 0x32e0658339009a 0x288c1ce83a111ad 0x194c2d8830b0ce6 0x34406c86510606)))) (q (q (q (w 0x1dc34880cb01ae 0x4cc11c87ef0a0e 0x22c3fe8079007e 0x32e0458d9480ef) (w 0x14b411b82bf0465 0x1341fc842b14ba 0x1dc1cb803f03ca 0x22c09980790196)) (q (w 0x38cc20d80428117 0x1dc04580d701b2 0x1a6c3fe8079007e 0xfe03c869900f2) (w 0x3dc08a87491199 0x26642b88099037e 0x1dc0b782b080ef 0x204c40a8b150ef2))) (q (q (w 0xd9c3e689ab13da 0x27c203bc03f1216 0x1a744a281e10d22 0x4cc31080770c7a) (w 0x242c4d589cd12da 0x1d245b74077807e 0x15ec0e28a89111a 0xd9c03b8bff010a)) (q (w 0xfc3e689ab1216 0x25141b18a2880ef 0x153c3c489f10d2e 0x27c203cc26d119a) (w 0x1a743488945167e 0x4543a4807913da 0x1b145af899901ee 0xfc4d587cd00ee))))))) (q (q (w 0x27c43498ba480ef 0x242c1b3899f0502 0x1b1c3ab8b21028e 0x47c0df8067145e) (w 0xfc485836700ee 0xfd43bd874a80f3 0x1a8424389e31452 0x11141e983ee8117)) (q (w 0x1dec2a5874b1ade 0xd8c5148aed146e 0x2734473808b128a 0x119c01f89db017e) (w 0x1c6404889851082 0x47c0df806700f2 0x1de01f89ab00ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,7932942225442484772927),(10,788217355763310608),(12,95),(16,7505377983709173572520184189345890),(17,1053963823470960778),(21,10603716638),(25,128103306305670),(31,614087779472288341232139903070),(32,103367622207080622914215958),(33,968375087236792467),(36,96768768655499),(42,1049465171377447046),(47,136905573990505),(48,1040432681274720431),(49,4612231017210527318078),(50,824246153117778006),(52,1035947225669755014),(54,72846193301955953345216706),(56,3948013091778682150929),(59,41210733363338403295646939335369695326),(61,8486466158036507517062),(64,7158165463547197513866),(65,8080642278820653785222),(68,8523364137141049614495),(70,11437499272096421175318),(71,1053944579802652841),(74,963870386017198219),(83,118209916428351),(85,227808473316528056540720521230),(87,1026919682631098536),(89,842273747109200022),(96,6899906536318566621334),(98,1683603422718953213516427619811334),(99,1634898480936575074),(106,8597218682273772396691),(111,101167351849095),(112,10478165015062468829203),(113,56524034363530048621887623),(114,9335174030106943537182),(115,12416393279),(117,3712121717019055393730459348320342),(118,8633913992245169840270),(126,86441553801714655652192281),(127,13651113095330943262770),(129,6936818046012461760659),(132,3209985700644520189978),(135,828762948898070675),(136,58639654547858948816560266),(140,824256600088977543),(151,1121528814205788361),(153,614090803521052000414520320094),(156,9298248997517256466510),(158,76473487377727441545355410),(163,69520134534379144305860742),(164,534854176828936409132123234440),(166,981870484633411611),(172,1026919682966642856),(177,927828394320977935),(194,8043492070650799120522),(195,981886983952629915),(196,576504186167091222),(203,12765628834750780792858),(204,11437499272096421175334),(208,8117414157133615882380),(211,932353985255563403),(212,6937183316948720518830955654995990),(219,9187564032778806075537),(231,80273610948643),(232,2089335797133173826439968242941962),(235,114363102224523),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(241,1585329197751664719),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,8892357580805304238225),(254,788217356300238983),(255,91282533493058972573622286),(256,842260551761551502),(257,29319808793404828972982298),(259,102816552321087),(261,927840490828922958),(262,8929264565456276480169),(267,85222285762590),(268,131953073193023),(269,1035927981128999046),(270,163425616307353245215308726278),(271,108208048433037489554079782),(272,1089970077414260850),(281,968374537145278527),(289,10994520702001000833034),(300,1053944579064430763),(301,968382784086392978),(302,1053944578930204810),(303,1053944579064422538),(310,316947410253454002462005059606),(311,1067478468093370536),(315,977399328853983289),(319,8412526042313250930856),(321,58639802162356030908260511),(322,8412683685342639022215),(333,824254950418817166),(337,8892357563211104788625),(339,131953275027600),(343,1508763056686776390),(345,86446239585475346231975950),(348,287236849716500806075570118703),(356,1103514961828012178),(357,1089973376486105234),(366,1085468127255675049),(374,8929075413172348158118),(375,599233709660911552356982128687),(376,40213893525859272070707472436092682254),(378,127008760782983),(383,4422075359652815110169665919967246),(394,7416487435122425118868),(397,30907613902407310180356840959578202170),(399,7158124910807975280774),(400,2434136757675242939008448914014232),(406,9335174027362191507637),(413,4908912642396202648349303235002568),(414,172627285327898),(415,73450729886136376067539078),(418,7932924197847889485967),(422,842269348727054478),(427,57128644842754463595454510),(430,138551150198940),(431,38884584378153020884084269259488247942),(432,8486321992267675230262),(437,8633913946059842347066),(438,837768498281513018),(439,1288079525166702606),(440,34760565381055563587575855),(441,307042983687456028022492430370),(447,599232500292500697545736077446),(458,37783101309060161110409278),(469,4722803379867558158358),(476,232756908816962648371078971406),(478,1414189110826057739),(479,1121523315976560841),(481,532376786146502467953674535046),(484,569511057688933808552142848134),(485,8523413693231168536710),(486,1035941177416278150),(487,69521130771167260737863874),(490,9298262511619103187123),(499,8892123369431062618246),(500,9187577548526832779416),(503,2028466290842674116885172300431366),(504,792729752826011783),(508,1085468127255666827),(510,4722929499351238279224),(513,98967590600800),(515,111829881547431942942285874),(519,1053962173398221003),(520,981886983817895994),(521,1040432681274695830),(522,1053962173263995018),(523,227808473205825071900833038350),(526,1630361895557636173),(527,711654509138894875),(529,623997044361407791257462661287),(530,23879015370797896071069710),(531,4612194984015260221469),(536,7933036814229268979851),(537,316947410253449497213042663446),(539,6899906541816393212043),(540,8892326058356624605360),(544,113812541137055),(550,29319698108434588064948238),(565,4868241350068433632791428345151600),(566,73148055835457595490033799),(567,119310837670039),(569,72543260848257297793810571),(570,788217356233130129),(574,873796744135131270),(576,9335137971074227364009),(579,41209861133067225487703887469530062911),(582,156546505898354161178027518096747805097990),(589,972895731106177177),(593,62568368241635472765436038),(597,1089990970954121427),(598,119861331779735),(599,74054823978158554413744268),(600,1089990970819895442),(607,8929061902373466005673),(617,9298262516566905512115),(622,6936818042713054355603),(624,12322906976431257542726),(625,264948488252807814149484716046),(631,1040445877024710791),(632,111611974123661),(636,579425458483194356600140841094),(642,824246153520562329),(650,16443154561),(652,1094503917638443174),(657,9187505488733100589209),(659,58639691477383589836021898),(661,101716571013289),(662,1294399),(666,7158165463545855164550),(668,1121496924475826326),(669,284755528881373903497284018198),(670,70730204160228680669446282),(671,6899798441129537486876),(673,19109822912278910582534009236425588762),(674,138553096110173),(686,9335079443522806939842),(687,968376734960574611),(688,100066027626524),(689,824250001677009043),(690,9335079443521531822237),(692,138553297944732),(693,6457085592759994351759),(694,138550679928895),(697,1585329197751697487),(699,34760233285634986286137366),(700,508963939007823951),(701,87421711687819),(702,12322888959833724805134),(703,1288077325875011598),(705,6862977020473640075402),(715,102816552026166),(718,16242229475),(719,16242262243),(720,16711983320),(724,1121528813870317752),(730,37783101309056312685559825),(746,264948488215860274008162443278),(747,7302553858654636807934968194465862),(749,96768768532615),(754,1085463728873529489),(755,1657386792259280913),(756,74962256293718159898493070),(767,1062978720112394410),(768,968370137823658119),(771,2535581007851665260734022372622370),(774,13429788193594314162220),(777,4908875494824631283617992176525458),(781,1135039063399416012),(782,824254950485901447),(783,119858981978175),(785,4746593926611233867846538387791935),(787,13577380161132188786705),(788,1121530463808970936),(799,716157561896435770),(804,1040455771153162409),(805,623997044361407791257462669479),(811,37783101309054662545489937),(815,100065222320144),(816,297140974714950986839901093940),(817,138554572284001),(818,13724936103172250435636),(819,1121523315976298665),(823,14362001470),(824,1135041812513849524),(830,6863017558368784269427),(853,69288605738238080202272175032671887442),(864,788217906391629969),(866,7932924206644854997131),(870,1711436585662947419),(876,481917598875992078),(878,14351864145614343323654),(879,8486466158039661658246),(880,9998432544218889142278),(881,14647012050793696149510),(882,26599578134329822517215302),(883,122407096840672632358789126),(884,15089733908562725388294),(886,113643749955257344492765209),(887,3449143),(888,1121528814205984944),(889,3514655),(890,3547451),(891,7932924197847889428614),(892,6510329903),(896,1338782645162543749576811622776838),(897,463042471359269041020626583615),(898,3350811),(900,824256600088952967),(901,3547421),(902,3383583),(906,1121530462063755417),(907,3547423),(908,7637776301465502171283),(909,783706608773414958),(911,247605539200129040543652315146),(912,896317493198766215),(913,3252597),(916,824256599015235647),(917,8892294512816187367510),(918,1121528812326559913),(919,16913465473),(920,76473561164692741804105885),(922,34760011924705551143452694),(923,1338782651207984607975840436797446),(924,1024059),(926,7969714099905612644415),(927,9150548933144977547322),(928,932341340804661275),(929,74959009283906837427200087),(930,3547447),(931,932341340804694166),(932,136353804386393),(933,100948885029553636389298190),(934,13023865234634687766542),(935,824250002012627091),(936,4908912641489139218137072927146134),(937,1711436585998639196),(938,711649014735487006),(941,576949579437753854169768378502),(943,8080547694432385982598),(944,3547457),(945,14647165200672710262850),(947,14942313105852063088706),(948,1035908187906162790),(949,15052993570294320398402),(950,1089951383434608754),(952,932341340803653655),(953,87421241901083),(956,3481935),(957,3514703),(959,70428415467721786926940354),(960,3383639),(964,3514711),(966,27717009470),(967,2842911),(970,3514715),(972,1080944184179867760),(977,7158160953350030549130),(978,702641815480746012),(980,21542993982),(981,8590442552),(983,2941263),(984,1400676665629884486),(988,3383659),(989,1053925882802675799),(991,32342381650910976496230442),(998,1116972981198831736),(1000,1089954680358510679),(1002,599232499111769452597506064552),(1004,84025989410114156860948486),(1006,7505115550093248009750285254524978),(1012,1053922586415644778),(1015,14362820694),(1019,3449191),(1020,7932942225441410891910),(1021,1049465169229701263),(1022,15705358563),(1025,316950433269073898224575283262),(1026,842274297670262931),(1030,96768768688167),(1033,230906032537662),(1039,921139219441970303187357696050),(1041,563012083009683536),(1051,842269899086880907),(1053,1044952773643403353),(1061,684627416971264024),(1066,13087760490),(1072,463042471359269038271310643263),(1077,28992077886),(1084,52896666536813259746492494),(1087,76473450488747293545136322),(1089,117659958689855),(1095,11677728831),(1096,716156463526002742),(1097,100949254004974105169363023),(1098,1080992019110232231),(1099,1026942225639629000),(1102,1026942225236975816),(1110,16107184224),(1120,837749804301860922),(1121,1026919683100868776),(1122,1711436585461702748),(1123,927821796849270862),(1126,12618090910408166268950),(1127,981864992377716826),(1129,1139543212648169648),(1130,1089990971021205705),(1133,12618090910408166268998),(1134,783706608773414975),(1135,16308879423),(1136,103367400792108542938767439),(1138,38689574245281106435366974),(1140,29059186750),(1163,9298280542513911234761),(1166,9335137988668561154249),(1177,1117010367815032890),(1197,2454431560583041301546289728946210),(1207,1022417731398590602),(1223,14315123807345938333762),(1249,6937183316949163745137512682283054),(1250,37783396492986990253768733),(1252,8929264565456209174663),(1253,69521167570066619963170950),(1273,196819561537603),(1274,196819561537571),(1275,1026942225639678146),(1277,3383655),(1278,4722834913862317703206),(1279,4722789855321559089174),(1280,111225787599529900205940815),(1281,37783396497491139637010488),(1282,1117019159009239136),(1286,1288079525166702614),(1287,842273746773598355),(1289,3088753),(1292,8412692696941886718105),(1294,12215238719),(1295,284757342233196325944452268058),(1296,299615645461932319830211756057),(1298,1585381974309797919),(1300,235304079048766),(1301,4722789855321559056398),(1302,103916131229862),(1307,4722803383716452892734),(1309,27506309415048039130251290),(1310,1612416770911297634),(1311,27808651550416138681237526),(1314,3481959),(1315,8412683685340961161351),(1316,6899906541816393212058),(1317,71334740861516989502693515),(1319,2170475350252355925755882562535503),(1320,972895730972352647),(1321,1026940026280878283),(1322,68916778559838786648817806),(1324,824256049930616982),(1325,34760011924706101771681818),(1326,8590704702),(1328,1058448728514674830),(1329,284757342233196325944452268046),(1330,1094477526137757831),(1331,284758853980834210783664201807),(1335,12483739711),(1336,968375087236645023),(1337,73146875099735434166681735),(1339,87421509361679),(1340,114857103268174190911127606),(1341,1053911039865626720),(1342,10604249182),(1343,13466420430076284846086),(1345,12483674175),(1348,968374535870169230),(1350,8744810635517526139046),(1351,132506722082992),(1352,4612208489316382924829),(1353,13208337187767973437478),(1354,68915560944106289157628051),(1355,96768767614991),(1356,4722888963653842223154),(1358,28412044368901199901179918),(1359,569517405434962017292318195775),(1360,38689906390257224972222514),(1361,2629947),(1362,1139543212648366288),(1363,284758551601751309691830812694),(1364,1044962122311065775),(1365,284758551601733291994249576486),(1366,16175112368),(1367,9298194954321929101383),(1368,932341340871843994),(1370,6715330993791345016878),(1371,76168193357941247314985006),(1374,21475885115),(1375,1121528813870096557),(1376,3514721),(1378,75264635363083714307678375),(1379,1094475325906346131),(1380,69521130766643865874161798),(1381,10604257310),(1382,10201604120),(1383,932341341542989959),(1384,3121473),(1385,7158129430351393734795),(1386,257522661258232982507863982102),(1388,3383643),(1389,29319808829433625991946266),(1390,2842939),(1391,16242204843),(1392,3209999204295301636121),(1393,12483305530),(1394,2064513),(1395,14630789210),(1396,15571148995),(1397,21475885103),(1399,1134987379708313724),(1400,80273610948704),(1401,9187527987483609186358),(1402,2454451367623817491130021256298518),(1403,38689205292383034577305622),(1404,279805582297415733729370300438),(1406,5866722219609308266574),(1407,828762947488833683),(1408,824246703410593945),(1409,1080962878159519856),(1410,10551947485560401289245),(1411,58639691477383589835980938),(1412,58639654547857848767987850),(1413,1121523863249158325),(1414,34759975017706604842237978),(1415,131950053400672),(1418,3449175),(1419,3088727),(1420,2547999),(1423,819735405792378934),(1424,3547439),(1425,4624869764775942602002249773301894),(1426,6789226075725204021383),(1427,7637780809464249835658),(1428,1040432131183337622),(1429,1117010367546597430),(1430,2892119),(1431,3416445),(1432,8043618171438351753274),(1433,103372086783084842814472214),(1435,13355924648408021327914),(1436,932341891634380959),(1437,27918336062),(1438,1121528812259319953),(1440,788217906391629963),(1441,842261101920067731),(1442,1139547611231617208),(1443,1094498968359288949),(1444,136904768684149),(1445,788225053955334286),(1446,4722803383716721393726),(1447,28723642430),(1448,986391133402873998),(1450,6420178586665659449407),(1451,986407080079843475),(1452,716150965162065966),(1454,842260551895662682),(1455,788217356300238987),(1456,842269348257251467),(1457,14430003350),(1459,8412557571359201657000),(1460,1026919682631073959),(1462,12214599743),(1464,842269349196734606),(1465,136351656902713),(1466,3383631),(1467,2892111),(1468,3416411),(1469,95667712679960),(1470,1089999768255258790),(1471,1139547611231748312),(1472,2744607),(1473,9187528005075795230806),(1474,8486479672687237652682),(1476,2031745),(1477,14362353750),(1478,2941271),(1479,16242204859),(1480,65289927187888124550340744),(1482,1089998116705755302),(1484,8929151952371149709393),(1485,1040432130981970062),(1486,38689205292379186219532358),(1487,8929260079443331440723),(1489,15503745190),(1491,1035941177416278155),(1492,8929278060856559296542),(1493,1053905541636317280),(1494,2914887338908084027406),(1495,116560246309013),(1496,12618550290764498919446),(1498,981870487116439579),(1499,842269899086741643),(1500,932347939015483531),(1501,62266653421680964301078556),(1502,9334975834338937225364),(1503,1058442130840871051),(1505,16711983288),(1507,842274297670213779),(1509,3481969),(1510,1139547609419407541),(1513,5111781311528573523746344162279480),(1514,9298122867041077305433),(1515,8486186877131357364311),(1516,8929075414271926919334),(1518,940910601334199779887437021270),(1520,3449203),(1521,69521167673662056447795350),(1522,833263249520951440),(1524,599232500034174211926862971030),(1525,62871780445800678707839110),(1526,5111783787408652625982233968566452),(1527,8855401009271242760281),(1528,1053959970750283865),(1529,7896044216647773003834),(1530,337599989490859269897237404605286579896376),(1533,316950433232108343686622535702),(1537,968376736571383955),(1538,968374535937318975),(1539,8412557569709665771688),(1542,3416435),(1553,1121528814205984976),(1585,28455206974),(1590,3481963),(1593,103915594293390),(1594,96218677321870),(1595,3416427),(1601,35063092006408789468790858),(1611,932332543839166510),(1615,1040449725315760270),(1619,936862535503962271),(1626,136903694680169),(1630,12765709902292852490266),(1632,932356186829086879),(1637,1094477526070509718),(1638,136905573728361),(1643,136905573990569),(1647,8634058125577939419334),(1649,175930249560120),(1650,7505387856700126030729720984199195),(1651,13356005721448725102666),(1652,1121528813870252208),(1653,38689205310399632647012378),(1657,10551960980964509982742),(1659,8389378110),(1660,114363102093451),(1661,316941969976585272188461531210),(1663,287236849347507371761057022026),(1667,38689094571372448489586705),(1673,1121530463808970968),(1675,932332544376094859),(1677,9187577559523492823249),(1686,69521204589670402503540930),(1689,8486331036855090659496),(1690,1896072624640639046),(1694,1121523315976634537),(1696,1121523315976364201),(1697,70126220951341723301773506),(1705,316941969976585265590451822609),(1706,118209178165311),(1711,24361566270),(1713,1094475876803010707),(1715,1878060425422848074),(1718,64986920911189875035816070),(1719,100949106390483070995275783),(1721,2596457948433337590067969590444111),(1722,2941275),(1725,29059186744),(1727,69521130771167260804972683),(1728,4746653365566915466453483746033858),(1729,6752292044734167334958),(1736,824246703410495623),(1739,9297942706013082640430),(1740,6899865976430840930350),(1742,102816014876718),(1746,136903694680181),(1749,73148498570860252624249006),(1750,3039579),(1752,128457260727661745998151750),(1755,8929206035155875692742),(1758,70126220951343373106135234),(1759,132506990485703),(1761,38689795628729638756933694),(1774,13577380161131920351249),(1775,1094477526137757862),(1777,8560329705972183711912),(1778,8929061901822569136274),(1780,136905573728345),(1784,9187505488733838868674),(1789,1139547610493149365),(1792,127006881423459),(1793,842273746773524627),(1794,1121529912375042229),(1796,101713416273982),(1797,1121523865061089449),(1798,9335174030111171870889),(1799,797232803033186448),(1804,75264192600716640590938286),(1806,1044962122311327951),(1809,9039931532844889342146),(1810,921139219441970303187357958226),(1813,316950433453550340663367401560),(1816,114363102478351),(1819,9187564043225576104141),(1821,8892357580805304344770),(1831,13208332681419164295238),(1832,1089990971155439762),(1837,24898437182),(1838,4722888963654916128830),(1841,824246703410593939),(1843,9150368735829206351897),(1847,2974031),(1852,95663820357678),(1853,1121528813870399686),(1855,13761568335255637671942),(1856,1135041812513890484),(1857,76171514204269013099806900),(1858,824246703410585742),(1861,104575551798932480008347677),(1862,7895990143215137570841),(1879,1085463729074946190),(1880,7932919694248597602358),(1883,8486322025257252274310),(1884,8633913992245169733770),(1885,936862535235526815),(1888,6899902026121131114550),(1891,1085497266528559277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e601f86f91215 0xedc1d784950919 0x1e2421084eb09d2 0xd8c5148a37169a) (w 0x239c4f686a3128a 0xd44ed89cd12da 0x4543a480f71332 0x1e434d86c516be)) (q (w 0x22e03b803f0f9a 0x32e40284871c11 0x14042be8b570fdd 0xd8c5148a370ef6) (w 0x19c03b80cb128a 0x244420846713b6 0x1c644c2811f037e 0x29f401f808b00f2))) (q (q (w 0xa541158c0680ef 0x1423640798526 0x32e05184a28117 0x3461c6838f089d) (w 0x3661c8838d09ed 0x271207ac6b50d11 0x1bd419e4105863a 0x1a4c2cf41078f86)) (q (w 0x4fe0018414823b 0x24220a0c4691045 0x179c49241579b2e 0x1e620b7c915104e) (w 0x27aa0b9c17702f6 0x13f20bac6d10d92 0x27a20c0c029004a 0xf320c1c6c90d96)))) (q (q (q (w 0x4a454484fd0302 0x6363c781968303 0x382a0cdcadd0679 0x646b941d58bc6) (w 0x28041d48e0083c3 0x1ee45e584e10bde 0x1194400880716ea 0x7961fa88c50bfa)) (q (w 0x26da0bac17513e1 0x645a6422994f6 0x8de1fa8ce6845f 0x4a40c58ba709f9) (w 0xa7c14941818302 0x8f600c8a5c8473 0x93600c86db0b15 0x2baa0bac18302e9))) (q (q (w 0x1bc062418395a2 0x110c2988197006e 0x16343cd8b7515b2 0xde00c83f508ce) (w 0x6aa062c0191aa5 0x26f20c6c019031a 0x60c46242298452 0x198c58789bc8307)) (q (w 0x98e00c881284af 0xa060dc856b037d 0x2612143c4ad0605 0x640d641398272) (w 0xa3600c84e6835b 0x162a154c0190b1d 0x640d542b18032 0xb3600c85328357))))) (q (q (q (q (w 0x1632174c0190a61 0x642c442eb8032 0xcce00c84ea860b 0x13a219cc01909d9) (w 0x6429b43698032 0xde600c844286eb 0x10fa1c8c0190889 0x6422343978032)) (q (w 0xe9600c8a2a8737 0x33ca1d7c01919ed 0x6451043b78032 0xf3600c8cfe8777) (w 0x35ba1e8c01913fd 0x6473c43d38032 0xf6e00c8e8a87af 0xee21cac0190729))) (q (q (w 0x6415943b98032 0x18e00c80628567 0x341a1eec0190cad 0x6454e43df8032) (w 0xf9600c8bd287c3 0x1d2a1f9c0191005 0x645fa43fb8032 0x102e00c86aa87ff)) (q (w 0xfa206c0191c55 0x640d4403f8032 0x4ce00c81328353 0x33ea20dc0191b85) (w 0x6403b442b8032 0x1de012861c8033 0xcca21fc14b06e9 0xa1c32844438f12)))) (q (q (q (w 0x11160178720850f 0xabe1d882af0735 0x8a1bbc6c306ed 0x8e1af83cf0006) (w 0xd7e14787fb0521 0xcc2045c0250115 0x8fc1dc42e385c6 0x329c6d543b987ea)) (q (w 0x4a427d889d098e 0x8541e38b94888f 0xaf402143c79392 0x1a342f08e228087) (w 0x1864525445f8d1e 0x11c616184dc88db 0x344a23cc6171d8d 0x9d467444838cd6))) (q (q (w 0x70c0dc42759846 0x12ec303448782d2 0x126604b8eae891b 0xb2a24ec00b15a5) (w 0xe4216dc2db019a 0x128e23282a916ee 0x1a2a252c3670479 0xefc11283a7099e)) (q (w 0x2c1a1dfc5df0b8a 0x39c08a8bc716c2 0x12a65328612894f 0x115a256c46705d5) (w 0x36b41ba44578a7a 0xb0c0ec44b38c8e 0x12de1838303041e 0x1bb2238c35308e1)))))) (q (q (q (q (q (w 0x1060208655162e 0x12ee3c18b7905d1 0xfea25ec3290605 0xfee23382eb16ee) (w 0x8442e444cb8d86 0x135e1098860899b 0x115a26ec34d037d 0x1a841a68457805e)) (q (w 0x13961078860869b 0xc1a273c3f50155 0x12a609381770952 0x422274cc05040d) (w 0x12441ba4109856a 0x13ae07288b2856b 0x293a276c78f06e9 0x29fc306450f8b2a))) (q (q (w 0x340038b228a23 0xed40e8821c800f 0x169c13280c305a2 0x27cc2dc8ce5007a) (w 0x17bc32086470b6e 0x30343fb8375166e 0x1dd43bb8b7918ee 0x2b92061c3f50b2a)) (q (w 0x33c07942658d6a 0x73424d8117028a 0x2ef406784fa81e7 0x33e0b280110242) (w 0x6bc5de80070549 0x1a5425884fb0366 0x3cc0e080cf01e2 0x100a067c0d915ca)))) (q (q (q (w 0x3a45c840f18db6 0x17421d840503ce 0x99406781c90396 0x14540788a5101b2) (w 0x6740d08bea80bb 0x1c445240cf8ace 0x1c636d8835136a 0x1ad421d40e995c6)) (q (w 0x36457281e7080a 0x1a5c07440f394a2 0x294229840115ce 0xf5c52880f30016) (w 0x9cc57286c30532 0x3a62028052814b 0xc4417740f399f2 0x67657f855f1236))) (q (q (w 0x6740f38afd01e5 0x52405286db10ba 0x11e41398693019e 0xa6413483d700ba) (w 0x29441d3803101e2 0x17842f1862d0a2a 0x1a3c2d4868d1c76 0x2b9436185a1168a)) (q (w 0x3c202ec0d9087a 0x29630b86890a2a 0x33e572812f0bc2 0xacc386875706ed) (w 0x159c03380a309d6 0x86c21886bf1d72 0xb7c57186930d2a 0x2f940788697064a))))) (q (q (q (q (w 0x38dc1858a510cea 0xe9c30a86330d0a 0x38ec572822b019e 0x2e2402e80d90b42) (w 0x52636d82ee81e7 0x2b8c5738071088e 0x1a5c1eb86930d2a 0x3cc23c82990d7e)) (q (w 0x1a1471b830b0d86 0x33c1d386150c66 0x168471d8ae50456 0x1a445c4805d01b2) (w 0x178443f405d95ca 0x38ec02e863b0c72 0x3645728b890b42 0x3ce36d88ac80bb))) (q (q (w 0x1a4c572405d80ba 0x68635e8ae4833b 0x136409b80c901dd 0x2fa40a440c989f6) (w 0x112c14883d709ea 0x5241eb40ef8d86 0x1b0c198811b0792 0xf5a08dc0f10616)) (q (w 0xbec147807180e2 0x3bc27e811b0252 0x2b9c0d080c90942 0x9c4135869515c6) (w 0x185c398847906aa 0xe7436182df01e2 0x1a341858cd701b2 0x120c0ce86910cd6)))) (q (q (q (w 0x2b9402e80f31712 0x26e41b8891a8193 0x1b6c077c9b3136a 0x12409bc3d70237) (w 0x2b8c19281e90436 0x18ac34b80f114a2 0x131c35f86170c5a 0x1a2406c86c30942)) (q (w 0x19ac346830b19ae 0x2e24241819d0d22 0x2320a4cae501e6 0x26e448d85950f62) (w 0x68636d89b3136a 0x6840e4c69715c5 0xc2c34485cb15ca 0x1c420d0c0f70d1a))) (q (q (w 0x22942ca83b71a6a 0x26cc4da89b91102 0x1cc434b8ae30db6 0xc9409480f10c2e) (w 0x13dc07b83a90342 0x1a44064814909f6 0x335c34685cb033a 0x2e2433584830d12)) (q (w 0x36402e839d01e6 0x12c578405d95ca 0x4ac0918a5500da 0x2f62064c9b109e6) (w 0x100435f84b101aa 0x18cc03684ff112e 0x10c078406d9c76 0x3cc57286bf08f2))))))) (q (q (q (q (q (q (w 0x10b471882b28087 0xc0a06ac5670aba 0x1c5c06a8043027a 0x1b41d485b70f6a) (w 0x146c57289b90b2a 0x37c471b89b3066a 0x178c34386830b96 0x3244d88e3b0c66)) (q (w 0x2b94348851701e6 0x283458c808c80db 0x1a543488ae71372 0x1b413b891b01f6) (w 0x1b6c4da885d114a 0xa92036c51f15ca 0x1b402e408d88f2 0x159c021813c80db))) (q (q (w 0x178c5388303039a 0x38ec31986830d0e 0x4a428f85171be2 0x10e0798ae50d22) (w 0x7d40f781f301e1 0x13e427981be8193 0x3561428ebb0146 0x1b64091c6db1369)) (q (w 0x19c27981b90296 0x1afc2168453089e 0xa943988479039a 0x178c02180d507ae) (w 0x18e4319806d0d06 0x37c471d86151c6e 0x147c28b8ae50d86 0x17406480f30a36)))) (q (q (q (w 0x1b6c4ab4043866a 0x1b634b8ae480bb 0x1b457186930085 0x10e5c48ae500ba) (w 0x18c471d866b0d11 0x75c34b825c81ab 0x352095c26915ca 0x3cc57280c900ba)) (q (w 0xf6a06acb890256 0x220424881550336 0x2b8c095c6db1372 0x2b9411a806d0d22) (w 0x26c564413d8a92 0x66e12c825d0006 0x2e2c23d85650279 0x2ab402e8ae70086))) (q (q (w 0x4f60798ae501aa 0x1afa0d0c6db1365 0x66a0e5c61704d6 0x120c09e81cb0d2e) (w 0x2ab402e8e3b0cd6 0x2e240218ae501e6 0x10541e7413d81aa 0x3440eb86150bc2)) (q (w 0x3cc67486390c76 0x10c57280d5027a 0x1a2206ac19d1712 0x8fc095413d8c62) (w 0x26e4084891a8257 0x20342dc41098db6 0x1c4411f87f707ae 0x21742ca80fd15c2))))) (q (q (q (q (w 0x3f636189b91102 0x2b2c084832b0db6 0xdda084c30b083e 0xf5c11f833d1546) (w 0x1b6c44081551672 0xb7c07887310212 0x2b8c348868d0616 0x18d403685cb0bc6)) (q (w 0x10c5c580d50d86 0x4f424181a115ce 0x17423b83a70cd6 0x2e24064847b15ca) (w 0xe9c3358d1b0246 0x174064847b08ee 0x4aa084cae51712 0x1afc57185490aca))) (q (q (w 0x19ac68d806d0d22 0x2b9402e8477074e 0x4ae09180c908f6 0x26c0c380dd03b1) (w 0xd7c01382fb05ee 0x55614782911672 0x13540aa812b07ad 0x1b435f8565098e)) (q (w 0x4243468d1b0d12 0x2e2c06a86c3027a 0x120c3358ae70086 0x32423d8477074e) (w 0x1a4c5728b8900ba 0x17846c040d595ca 0x18e4674863b0c2a 0x3c2084c0d111a6)))) (q (q (q (w 0x4ae572847905be 0x1a1435f86930045 0x3442f085d90c5a 0x145434440238212) (w 0x8c0528632827b 0x1cb457280430256 0x26e2052cb8901aa 0x17c42ca81558db6)) (q (w 0x2b8c091823f0342 0x79e36d891a830f 0xae20f7c62d0d1d 0x246c187830d06e6) (w 0x46c36d88d11372 0x98414c83d70faa 0x2b8c329866d01e2 0x48c0d086970d1a))) (q (q (w 0x35fc34984150832 0x308c31983cf0bc6 0x2945a281ef025e 0x188406a80d10212) (w 0x10c57286a70d86 0x2c12052c0f31712 0x2b9206ac14f09da 0x23c09b412f8d2a)) (q (w 0x4de18586c315c6 0x4aa052c12f0149 0x24720f7cb890e5a 0x29457280f3025e) (w 0x1a441448b7c83e7 0xe9c267862917ca 0x1a4c61182750c2a 0xf3c22981090bb2)))))) (q (q (q (q (q (w 0x3245c4805d025e 0x2b9402180a503e6 0x966348859e83eb 0x2b92134c5d90b86) (w 0x6640f3426b8d22 0x2b9434b832515c6 0x2afc35f41998616 0x1d140cc80f10c2e)) (q (w 0x171446d81f90f16 0x9ac2cf8155077e 0x176431482690752 0x2b9c0218b8b0a02) (w 0x11dc34989f7025e 0x32471d84cf15ca 0x246a0ccc0a500ba 0x1f5408d82698622))) (q (q (w 0x3f44528b3907ae 0x172c34386db10ba 0x1b41388ae30c6a 0x185c0e586bf0e62) (w 0x2b9436181f103d6 0x10c5c5805d03e6 0x294267812f15ce 0x39fa139c1a10246)) (q (w 0x9a4077401d803a 0x229459c83d71a66 0x66c36d885d01fa 0x1b416c835915c6) (w 0x18ac31880f10d7e 0x1b0c34585cb0bc6 0x6840918b8b15ca 0x8ac35d863481df)))) (q (q (q (w 0x3f657282df01e2 0x3c401383250435 0x2b942408a8d0522 0xca419280f0804f) (w 0x66c01383d70236 0x1afc317869715c6 0x3bc185868701fa 0x4bc57386c304e6)) (q (w 0x11dc291869313ee 0x66402e8e3b099e 0x10c05280c903ea 0x2b943488b8915ca) (w 0x23435f402781e6 0x42431986830bc6 0x10c57284770c2a 0x1d02046c12f014a))) (q (q (w 0xea40348a3b005a 0x720fac5011d76 0x233446d8e2501f2 0x762488b1517c2) (w 0x1afc077868701f9 0x743de85ef0bf6 0x1a440aa82730b2a 0x148420a885d006a)) (q (w 0x294c23b84b5099e 0xfb42808ae50d4e 0x2e2c0798b890daa 0x6840978ae70086) (w 0x9c44b88d112aa 0x6744da81f3014a 0x14d200ec6db0192 0x35448d810f0232))))) (q (q (q (q (w 0xb640fa88811596 0x3c424886bf06b2 0xa740aa86830d0e 0x149434886330532) (w 0x10541d0842f011a 0x67400e8d7f0212 0x3245c58ae7112e 0x2b9436d8b8901e6)) (q (w 0x4bc0f980a50086 0x76013838f07da 0x12440dd841f1475 0x1a5c0aa81cd15c6) (w 0x18a40f78691033e 0x13c26784d10752 0xe9c2918cdf0096 0x225c30a84f1082a))) (q (q (w 0x6643498c2304ea 0x3cc0648b8b15ce 0x14040218ae51712 0xfb409781f3014a) (w 0x7600e8027071e 0x9e00e847f01e5 0x1a34192830b0235 0x2e2457180f11846)) (q (w 0x8b4150829f07ae 0x1ae435a86390c66 0x1a4c34b801d0d86 0x3cc0138ae50d22) (w 0x1a340f786be8087 0x18e415080f10a2a 0x10c5c48b3d15ca 0x12e079801d004e)))) (q (q (q (w 0x8c170814909b1 0x3c41d386890d1a 0x185c30a86bb0d66 0x2e2459e80cf0096) (w 0x2b9434a801d0086 0x3cc064802701a2 0x378c63681868047 0x18b43c383d71bf6)) (q (w 0x2e2c08488db053e 0x3c466f8df10752 0x1b0c2fd86170c2a 0x167c01380d10d2e) (w 0x8c28080c90d26 0x1a440aa869515ce 0x745c48b3d15ca 0x4fc5c2404381e6))) (q (q (w 0x34466f8df100d2 0x19c1d48a548097 0x2c843fb81ff0b6e 0x114a046c7c30f7a) (w 0x17cc1f6843b015a 0x34cc02583a1011a 0x1afc2ca823f05b2 0x1a1c0d080f107ae)) (q (w 0xa8414f85cb0d06 0x10c31c86331846 0x2b8c0918155167a 0x1a5c00e86c31712) (w 0x2b9434886950d26 0x3cc064802701a2 0x8fc1f040438046 0x19c04980e5083e)))))))) (q (q (q (q (q (q (q (w 0x2b8c0918ae707ae 0xa8414f84531712 0x10c21c88970aca 0x3cc0648023123a) (w 0x1a5c349869501a2 0x2b94361801d004e 0x8e3ca8196803b 0x9e00e86db12f1)) (q (w 0x23842fd8db10f0d 0x10e2ca83b114ce 0xe243b184631069 0x65c1ba84b90b0e) (w 0x3c4167881f066e 0x1f1c14f82990e46 0x8ec11f860d07ae 0x31dc60684e1166e))) (q (q (w 0x1ecc3d6877b0f2a 0x2b9435386c30b6e 0x3cc3108b890cea 0x169c2ca802707ea) (w 0x1b9c24b83748097 0x18343e287c90dba 0x2cdc0e982410476 0x1ecc3d6879518ee)) (q (w 0xadc259408d87ea 0x8ec28840a5892e 0x41c59b40ad8482 0xfd435380a5015a) (w 0x2f842608640819f 0x2cdc24787bd0f7e 0x57436e80ad131e 0x2344fa80cf02be)))) (q (q (q (w 0x12c1c283ad076a 0x188457286a70b4e 0x2362ca802701e6 0x14bc71284c11905) (w 0x33e2f787bd17c2 0xef2068c6db135d 0x57405240d582be 0xdd406782e8814b)) (q (w 0x1ba43f6876b091e 0x7c1d680d5014a 0x27cc4fa85b90b6e 0x1f0437a87f70f2a) (w 0x2342f787c30f7a 0x18e431985cb0bc6 0x2e2c6f884190c2a 0x2b9435385950086))) (q (q (w 0x17406480f30a02 0xfd40688b890cea 0x1a440aa401f804e 0x2b94573801f0087) (w 0x2b940d081230d2a 0x2b940e48ae50d26 0x37c412c8dbc803f 0x17646118aa50c2a)) (q (w 0x2e2400e8ae5003e 0x7e02e80c901e6 0x1d4046c6db1069 0xee45734075804e) (w 0x1b0c34986950246 0x1164067c02715ca 0x34657281c9003e 0x35635f8683151d))))) (q (q (q (q (w 0xea41d88e7b0341 0x1a440aa84910dca 0x145c5c584590a02 0x1a5457383f51712) (w 0x7c349812303f6 0x3cc572805d0192 0x9ac2cf40ef804e 0x1d4077c69301de)) (q (w 0x2b92068cae501a2 0xa6407840ef81de 0x17643788667065a 0x3f60798b8915ca) (w 0xa6414e832d01e1 0x3cc5c48ae50c62 0xde43d785b8820f 0x426147806703f2))) (q (q (w 0xa4208cc1cb18e6 0x31c02441098212 0x42411a825d166e 0x165457383f50232) (w 0x1a4c03681230d2a 0x35431a85cb0d06 0x47407e81a1020e 0x1214348843502aa)) (q (w 0xf8c06883d701de 0x9c00f845913ee 0x2e2407980c900ba 0x7e00e8ae50d86) (w 0x1dec2dc8a9706f1 0x2cdc3de87c10fee 0x422036c3f50b2a 0xfd42ca806d046a)))) (q (q (q (w 0x31e2ec8ae880db 0x3dc2dc8b8d0351 0xb64516830303f2 0x287c033877281a3) (w 0x4041f740d594c6 0x42606c894e81df 0x466689877f0d11 0x34b42ec80fd1c31)) (q (w 0x46435986b51b7e 0x7c27b801d15ca 0x167c27d81291712 0x1a5c34981090fde) (w 0x1224079801f15ca 0x2b9207ec4910c7a 0x99408c41098392 0x36600f80d9003a))) (q (q (w 0x3f408ec04315c9 0x3f40978ae681fb 0x2e2400f80f481fb 0x7ec03a40f595ca) (w 0x2b8c091866b0772 0xf5c34b86930d12 0x18cc31a8459020e 0x7c57286c301ea)) (q (w 0x1740648b8901e6 0x12aa07ac12f15ce 0x12840c0413f8676 0xd6c1eb8b8b0236) (w 0x18c4078806d1126 0xc2c09582df08b2 0xe84335845f0d7e 0x2b8c09180c3027e)))))) (q (q (q (q (q (w 0x7436186970d26 0x17406480fd003e 0x17842e5812f15ce 0x3d42ec81a10bc6) (w 0x2e24348815501e6 0x19ac09f411b95ca 0x131c348813e8257 0x3d42f085d90236)) (q (w 0x3cc00f801d15ca 0x1b9a07ac12f1712 0x27d44f98375076a 0x1fdc3ca87eb0b6e) (w 0x320c3de87c10cca 0x9ac0aa85950bde 0x12d4167869715c6 0x17641d380f10342))) (q (q (w 0x1a9c2e585e10bc6 0x17406480f315ca 0x48c1fa8b890cea 0x16545a48c828237) (w 0x7c5bf815507ea 0x12aa09fcae51712 0x120c2e183a70782 0x2dfc2cf813f0342)) (q (w 0x185430781230236 0x2b9407a85fb0c2e 0x2e2407e80f3003e 0x4bc573805d0192) (w 0x5263598d1281eb 0x2b9c09183b90211 0xa641eb807508b2 0x1764347822b01e2)))) (q (q (q (w 0x1b0c3788d130cda 0x4bc0a48c2303f6 0x2b945c4848300ba 0x1a4c06480f3003e) (w 0x359c3d6410995ca 0x293c21085b70096 0x30c5c588930762 0x18e457185cb0efe)) (q (w 0x7457286970c66 0xfd402e80fd003e 0x674091859515ce 0x3d408e81090342) (w 0x2e2a025c0f3025e 0x172c3bf80c31126 0x68402e801f003a 0x6dc03a80ce8187))) (q (q (w 0x41c078866b07ae 0x30c31a832d0d12 0x2b94361869715c6 0x1745c480f3003e) (w 0x2b9c07e804b08b2 0x474084819d0246 0x1a3a025c12f01ea 0x7c5728697026e)) (q (w 0x12c2f181d51712 0x18f4084819d003e 0x12e0798b89023a 0x2e2c329805f0a1d) (w 0x12c2a480d9079a 0x67409183f50b2a 0x68457380fd003e 0x2e2407a811d0212))))) (q (q (q (q (w 0x2e2a025c0f3025e 0x1fdc2db83b10232 0x17bc2e586530f7a 0xfd42ca813f1906) (w 0x12c2fd860f0246 0x3d408e81090342 0x2e2402e812f15ce 0x3cc00f801d15ca)) (q (w 0x35d41ba404b81fa 0x69419c405f8b6e 0x1ddc5bc8b1506ea 0xfd41d888930eea) (w 0x30e5748d4280eb 0x554248859500bd 0x1a5c571826b02b6 0x172c09183b107ea))) (q (q (w 0x33a431d88d30342 0x2b2c5c480f315ca 0x1244021405f8096 0x1a4c0d0812300ea) (w 0x17c22c81fb0906 0x1cc1eb808d053e 0x1745658ae700fa 0x7c57286c30192)) (q (w 0x10e5c4804b01e6 0x127c2e5806d02a9 0x46434481a10246 0x7ec33584830d26) (w 0x7c00e8ae508b2 0xa7c5c4805d0192 0x122408d405f81e6 0x1dfc2fd86170c2a)))) (q (q (q (w 0x33a431d863911a6 0x3cc00f801d15ca 0xa7c02f8b8900ba 0x1f403983d7011a) (w 0x1b0c5658ae71716 0x1a54021804b01e6 0x15fc0f3404395ca 0x39400f81d50086)) (q (w 0x3cc572804b03d6 0xfd4091405f9712 0xe6c22c8aa515ce 0x17c38987790afa) (w 0x4bc0218ae50762 0x17e5c480f30bc6 0x2dfc69e8e0d0b3d 0x17c0d0406d8bc6))) (q (q (w 0x3cc5c4806d1716 0xe6a02fcae5003e 0x3ec1fa81ad1702 0xea457381e70246) (w 0x19ac1978db7159a 0x17c7068cd70d1e 0x75409780430d86 0x2dfc02581eb01ca)) (q (w 0x2e2400f80f30bc6 0xa8431a405f95ca 0x6da036c0f10c2e 0x1ce30b87310cd6) (w 0x17ec38785951acd 0x1afc1fa836f02aa 0xd640918ae30d22 0x3c428a86930d2e))))))) (q (q (q (q (q (q (w 0x176403981a100eb 0x2e240798ae50bc2 0x2b2c02e805f0086 0x1ce0978ae70096) (w 0x1b4046c01f0279 0x2e240798ae500e6 0x41c038406d80be 0x1a5c319863515c6)) (q (w 0x23407886170d26 0x12c0798ae50d86 0x4bc573805f1712 0xabc5c5406d80da) (w 0x5541fa85950efe 0x1cc434881230256 0x7457286170d26 0x2b9c02e8043003e))) (q (q (w 0x6842f085cb025e 0x2e24079806d0bb2 0x1b42ec81a100ea 0x10c5c480f315ca) (w 0x2b9c0258acb00be 0x27d4056401d825e 0x2942f785f3083a 0x165463b87f7076a)) (q (w 0x1c445d6818d084a 0xacc0ad81550e1e 0x48c57183f504d6 0x1a9c36186930d2e) (w 0x2b2c021862115ca 0x740978ae70096 0x3cc2ec81a10b96 0x1b6c5da405f9712)))) (q (q (q (w 0x12446db8b8a80db 0x2b9c21283a906ea 0x7c02f8b7f02aa 0x1c3c5bc8ae51712) (w 0x4bc00e806d0356 0x1b0c0258acb0086 0x1c63498122803b 0x1a24335801d07ea)) (q (w 0x2b9c5c4801f15ca 0x1a2200ec05f025e 0x1c200fcb89003e 0x17842b2806d031a) (w 0x3cc57286c3003e 0x17406480431712 0x4bc573804b1596 0x7200fc01d0a92))) (q (q (w 0x9c572801f0d6a 0x7418587aa803b 0x9e00e87aa803f 0x10e4a187351269) (w 0x8f2025c4910671 0x741bd405d803a 0x9e296802680bf 0x28741eb406d8616)) (q (w 0x1ce1b2805c80e3 0x2d3a03ac8950d1d 0x9245a5408d803a 0x2b63c48338814b) (w 0x172064c7890119 0x7459d40cf8a5a 0x6aa072c52d01b3 0x1f603e8b4f0de6))))) (q (q (q (q (w 0xd32078c8e90ef9 0xfd406240a18142 0x3ce16f8b0a818b 0x3d634482e30d1d) (w 0x3ee00e88830479 0x3f63148e810b51 0x1032083c7a919c5 0x24a448d8b2b0ab6)) (q (w 0x1cbc43a89271256 0xd4c1a8827e8213 0xd8c103890e8233 0x118422e876a8237) (w 0xaa459688cc823b 0x110c5a741238a12 0x35ec3f3412b8762 0x224c5bb8304825f))) (q (q (w 0xc1c1078132826f 0xb7c18141338826 0x8144e38b671606 0xc0c1858106827b) (w 0x83c1a081730a5a 0x41e00e869713d6 0x139a09fc3af13d5 0x269c1d885570922)) (q (w 0x265403386a31302 0x14b400981bf0e8e 0x279c35089df027e 0xd4c44481070d3a) (w 0x27ac10889d7027a 0x11ac29641078d2e 0x83c122834f05ee 0x6fc296413d820e)))) (q (q (q (w 0x4f45b3834f0516 0x4f60838205138e 0x1fdc5f080211329 0x219c13185010a1a) (w 0xc8c4f4817507ca 0x2c0c18183250616 0x864f389c716ce 0x108c3ee81751cb5)) (q (w 0x9141a782ad05ee 0x277c2ca813d0042 0x81434e86a113ce 0x41c10889d70d2e) (w 0x5b40b887988043 0x14b434b813e820f 0x86107802102e6 0x2c0a09ecb61019d))) (q (q (w 0xb7c147852b04e2 0x3561fa80d4827f 0x277c1fa85950965 0x29844c089d70296) (w 0x2745678b9b037e 0x4f415682c30f32 0x265435189a70922 0x8466589e70026)) (q (w 0x1e620a4c0210612 0x4f4161834703fa 0x8429681490612 0x2e6a010c01d047a) (w 0x20dc3cc413d85ea 0x1b4010811f024a 0xaaa036cb030456 0x93c0248295010e)))))) (q (q (q (q (q (w 0x55629683a48293 0x3dc08f815d915e 0x57e0108067003a 0x7a41278047069d) (w 0xbe44b3802502be 0x522012c2df0042 0x1e8c013414983da 0x1b40128149052a)) (q (w 0x8417d830b12ce 0x41c0238184804b 0x4fc03b834f036a 0xbec4e386a300f2) (w 0x9140f8802105f2 0x14b41e84025804a 0x572013c8af003a 0x5cc0134047803a))) (q (q (w 0xa5417e834f0296 0x9e010807701ee 0x20f4457852d07bd 0x26c04380971302) (w 0x3dc0818799004e 0x9e0108077004a 0xc04108803f136d 0x1dc0ba80270686)) (q (w 0x27a401280210d2e 0x93c3d180ce80db 0x1b6010896700da 0x1fdc2808cb50b6d) (w 0xec42ca82630256 0x1e6741868e80ef 0x844b38527019d 0xb9c5624103804a)))) (q (q (q (w 0xd3c34b864b020f 0x1b4012802105fa 0x2e6c00181730d3a 0xa54081824f012e) (w 0x4fe081824f012e 0x93c14a8067008d 0x4fc081802101ee 0x26041ef883c808f)) (q (w 0x40c07b809b010e 0x14b400e8021115e 0x2edc0814021827e 0x41c58140218042) (w 0x1b4012802104e2 0x740138047040a 0x12ea010c103049e 0x17ca012c8db0922))) (q (q (w 0x14414840279abe 0x10c470e8c9f0c62 0x50a023c0970252 0xeea036c1450162) (w 0xea457b408788ca 0xa64461409b88b2 0x2c615d82dd051e 0x7407b81550ea9)) (q (w 0x1a32081c0670586 0x1a8c1ea88cf1762 0x3dc1318b150d2e 0x1db40ee839905f2) (w 0x7403282c50586 0xf546f48576820f 0xab43518697119e 0xb143b682f901ee))))) (q (q (q (q (w 0x165416181dd0732 0x77417e8ba30ed2 0x19416282c30eda 0x4fc35087e8827f) (w 0x622081c1030586 0x1a5c1ea413f81ee 0x52616181dd0732 0x14042288a2515e1)) (q (w 0x52409f868d1296 0xbe400e8b4f1582 0x1d54081838f071a 0xb0c0ee871b16aa) (w 0x5261a48294827f 0x4fe08182fd027e 0x4fc16188dd020d 0x41c17e8148820f))) (q (q (w 0x49406741038206 0x101c4ba41038206 0x25dc4c1897f12fa 0x4fe5d589b2820f) (w 0x26720a4c4d307d1 0x5564dc898b0aee 0x5761be8ad10d99 0x742025c3b10095)) (q (w 0x191c2dc865d092e 0x1a8c5d488a30c86 0x22c4453889b0d42 0x3946318c0d148a) (w 0x92c058801d07ae 0x178c45588c304c2 0x1e407e88b50b96 0xd417e82bb055a)))) (q (q (q (w 0xac17c8bc30206 0x2c20afc697058a 0x148c09640b1849e 0x3fc4d2412d9be2) (w 0x3fc443416d9352 0x3fe0b6814f1116 0x3fc442814f1345 0x7407283d1181a)) (q (w 0xab434686530a5a 0x3f4350815f01ee 0xbe416282bb0d2e 0x10140b140e58d46) (w 0x9ec318846d074a 0x16c30c8569036e 0xb0c072812d0742 0x57c007800301ee))) (q (q (w 0x178c461824b003a 0x1a5c29683d700f2 0x1a8c0818bc30162 0xbf417c82c505da) (w 0x3a40b1405b8576 0xe840db83a500ce 0xc07b868d025a 0x14b400e8bc3001e)) (q (w 0x134c25783d481cb 0x16c02c80e501d3 0x92c1eb834b05da 0x1e42f188c30a5a) (w 0xb0c162815f0d2e 0xbe45e180b10576 0x67a02dc2fd0206 0x164292814909a2))))))))) (q (q (q (q (q (q (q (q (w 0x5ec08a812906a6 0x230c2f0810300b6 0x2f0c16280790bc6 0x2cca072c2bb05f2) (w 0x3fe1318b15045e 0x242447c853b11f5 0x151407f888f06ce 0xbf405880f70d46)) (q (w 0x3fe162801d0252 0xbe45e1810300b6 0x23ea072c0e50a02 0x23e44828903154e) (w 0x2e7c1b4412d9212 0x2e7c322412b8256 0x19bc3dd87d100ee 0x741318be1020e))) (q (q (w 0x223c1b38e8c80ef 0x3fc03b814996f6 0x2c408a80f7055a 0x1a34351865305fa) (w 0x69c5e186a101ca 0x1e400180fd00aa 0x4a415d82f9058a 0x4540e6810300b6)) (q (w 0x164074405580b6 0x1a8c207407786a6 0x15c05e805308fe 0xcc0bd82a3010a) (w 0x230c1258003022a 0xe8403b80550576 0x1a84072868d07aa 0xb1403c85e31186)))) (q (q (q (w 0x5ec17c8bc30576 0x4b202ac10300b6 0x15202dc01d094a 0x4fc0aa40558d2e) (w 0x93c14a40779372 0x16a058c099010b 0xbf408180b10252 0x16e15682c501ee)) (q (w 0x39600e8367169d 0x744db82290c49 0xe541f9858501d3 0xd9c3c687cf0d4e) (w 0x2f5407440fd803a 0x1f3c07e869701ff 0x2fc400e83670f1a 0x2fbc4db413f8b96))) (q (q (w 0x1404347813f02ab 0x45417c85011b4a 0x4fe02d812900aa 0x213447c850911f9) (w 0x454094805b027e 0x16e17e81030162 0x2e0c4c981831335 0x4fc22180e4827f)) (q (w 0x23e401288fa827f 0x3fa012c13f1212 0x194c3c680fd0f9e 0x5540a4868d07ae) (w 0x1514012850117e2 0x95c2e582a70af6 0x101430d827b004b 0x11612583ed008a))))) (q (q (q (q (w 0x15e02c80570399 0x6ec0e680250179 0x14c1f680030066 0xd4c022402582f6) (w 0x6ec02b80530d2e 0x94125809902f6 0x92c02b80530892 0xea42d686971186)) (q (w 0x16cc2e485c51a82 0x2640dd80b100b6 0xbf417c80f70576 0x5ec08a812900aa) (w 0x96162859f0206 0x41c095841b1329 0x394131878917c2 0x74096807706ce))) (q (q (w 0x3fc50080e88067 0x1a5c2e5815517e2 0x2f843e781071076 0xcc0a482630f1a) (w 0x3dc00e859f0796 0x9408a81290006 0xbe417e810300aa 0xa52012c2ad058a)) (q (w 0x94019c24f012e 0x9b2012c10305fa 0x7447e814906ae 0x92022c8f907ae) (w 0x33c012c6a30d42 0x1a3426484b080ab 0x57445140579ca2 0x16629688a5116a)))) (q (q (q (w 0x381202dc4690721 0xc9415f8669050e 0xc17a85828133 0x259a05ec2110796) (w 0xf0c04a40c7818e 0x21e204ac02d049e 0x28c1498bb90bb6 0xd8c34b88f081cb)) (q (w 0xd2c22b830881d3 0x360c38d8c970d42 0x23c40bf817b02ee 0x3f601588ef06c6) (w 0x6fc04f8147192d 0x2424022834e813f 0x3dc35188fb0d3a 0x4a436f8051022a))) (q (q (w 0x4946c1811f192e 0x1161b188f1013e 0xab40128e670aed 0x45447c884d008a) (w 0x165404f80f70252 0x241434e89091206 0x23c435188fb0d42 0xc74020404586c6)) (q (w 0x9447c884d1216 0x345c54480f7022a 0x1b0c16181dd192e 0x9647a836311e2) (w 0x102c020c54f111d 0x1b0c18e86ed0fe6 0x242448681570922 0x5242da8906813f)))))) (q (q (q (q (q (w 0x383c137854f0de2 0x440e68471111e 0x23c404f890b064a 0x23ec486890106c6) (w 0x6e4426823311f2 0x1c6c0498225104a 0x345c0df83030612 0x9439486a1120a)) (q (w 0x1a8c47d8045078e 0xd8c478869d1212 0x5245fd4011921a 0x1ca400880f7111e) (w 0xf1c012823311f2 0x1a8c48488fb008a 0xd8c47886c30d3a 0x23dc07480fd121a))) (q (q (w 0xd9c1b2802b11de 0x9b43b88cea8023 0x9636185090922 0x2ec46a804708e5) (w 0x2542188eb71982 0x48458f80e5049e 0x3ec1428ec10e8e 0x2ad448f8131004a)) (q (w 0x167c493811b04fa 0x24ac2a786a10d3a 0x4435189190d2e 0xd8c487802b122a) (w 0x218426e402586ca 0x3b02022c117050a 0x1a8c3a38b610142 0xd3c63982aa808f)))) (q (q (q (w 0x31d416485a90127 0x394127868d1d6e 0x42444881130276 0x7140e08201008a) (w 0x247c012884f01ce 0x1a5c34e827d156a 0x243c48a8047035e 0x46c015801106c6)) (q (w 0x961b2891b06ca 0x24a022c4e514c1 0x93c0588c7505fa 0x28c5b080e502f6) (w 0x6420140478016 0x73421b869700f2 0x2e6c34e875b05f6 0x11c558829918ea))) (q (q (w 0x5ec41b824f0162 0x45409481250d86 0x28c22080251612 0x2952023c0110056) (w 0x1a3c3458069099e 0x2e6c3ad82fb0032 0x1b0c0278051052a 0x11045848129024a)) (q (w 0x26c653404f8146 0x2fcc02786c31982 0x11c49d89370fde 0xd8c07b8129022a) (w 0x11e008802b004a 0x2c9c209800300f5 0x3792027c74701ce 0xc7c1078eb90d32))))) (q (q (q (q (w 0x13c0e6816702ca 0x28c0de87470882 0x147c23b8132809f 0xb3424484fb1432) (w 0x1164175879b15b2 0x33e449a8411039a 0x291c593808302ce 0x24ec49b804f014e)) (q (w 0x52c22086c306c6 0x13e05181bd0e8e 0x2b3c07383471649 0x5a418f81cd041e) (w 0x6f40278b6102ee 0x110401280470e8e 0x11e008802b0146 0x13e0268b9b00f5))) (q (q (w 0x8440eb80bb0525 0x281456a40799736 0x644c589b3136e 0xea4034868f0e92) (w 0x2ec0fc82fb1d76 0x2ce414a875b0bca 0x2ac403c86df00a2 0x4a408a8b09009e)) (q (w 0x110436180f7024a 0x2ec67c404f8146 0x8cc5f94051893a 0x21dc49a80d715b6) (w 0x21840ec875f0c7e 0x1a60a58363041e 0x62a03cc563063d 0xa54060819b0812)))) (q (q (q (w 0xfb40348079000a 0xf1422080a30e8e 0x1d1c1f6806900f2 0xc7a03cc4410146) (w 0x1e42778b2901ae 0xa5c05d8ca71d76 0x6f402881c308ea 0x110402787470146)) (q (w 0xfb411986de80f3 0x83c0ec806901ae 0x14403c82930422 0x1d1c23a81bd0386) (w 0x11040518047009e 0x11e01280110056 0x252c0bb80e3063d 0x4401283631262))) (q (q (w 0xac0df80470056 0x18d42e589fc809f 0x25dc13c84271302 0x165443d820b130e) (w 0x46416f86970d46 0xa2c34e834f1306 0x1b0c0fc82050512 0x25fc185802512f6)) (q (w 0xd8c49880110d42 0x2ca44be8309008e 0x231c0bb82c3100a 0x11c498804f013a) (w 0x94008802b06c6 0x24c4008802b16c2 0x24c2027c363008e 0x231c5ac8363010a))))))) (q (q (q (q (q (q (w 0x940278125023e 0x11c015801104fa 0x1434346898480a3 0x3cc09c40698a02) (w 0x3443c185cb0816 0xb9c2ab8069119a 0x25dc1058bbb0922 0x25fc3518c730b2a)) (q (w 0x1a5c350834f130e 0x14410282fd05f6 0x1a745cd898312fa 0x215c5ac817b049e) (w 0x49408f8115118e 0x4c4ba804f01ee 0x9f401280471262 0x1b0c1b1802b0022))) (q (q (w 0x440d1852c8023 0xc0402a83068023 0xae09281be804b 0x16bc1374047813a) (w 0x1460bd853e809f 0x272a034c323021d 0x3c24e4079800a 0x1ee1238498801f)) (q (w 0x42041c5d50021 0x2ac0084085882e 0x25622680108127 0x51a01fc6d3007d) (w 0x132c008409b800a 0x2865748dbc813f 0x14b2055c4e30021 0x2bd400840b18e06)))) (q (q (q (w 0x30657c80108177 0x1a068c6cb03c1 0x150c008400783ee 0x16612b805881c7) (w 0x128a01fc675007d 0x12a453840e58dae 0x3f60bb861281d3 0xda07fc54f03c9)) (q (w 0xc744a24037818a 0x88c52c40c590a2 0x41e18e83ba8207 0x42659b8e6f0735) (w 0x2ca2087c3b10519 0x164c2ce8647055a 0x70c41441138c7a 0x4ae1f581448237))) (q (q (w 0x43e0f18b2d021d 0x2332096ca65067d 0x194c31441338192 0x4ee008823c8273) (w 0x36209fc01d18c5 0x29c296414796f2 0x53c20f887682ab 0x216a0a6c14d126a)) (q (w 0x2a844c1414f8622 0x17220abc97512ee 0x1b8403f415d95be 0x2dd41bc84e10036) (w 0xbac0a981510f36 0x24f200dc3f50406 0x248a0a9c93f0b2a 0x56c1ba415f86c2))))) (q (q (q (q (w 0x10f400e813a82b7 0x58e0028a728277 0x5b608f81250f49 0x1401680b31bc9) (w 0x2ce56f815d0796 0x242a0aecbd71365 0x416439884d020a 0x176440087531215)) (q (w 0x344174890715b2 0x241443983f50aae 0xb426e89c882e3 0x84426683cb0052) (w 0x29bc34e892682e7 0x4e44a0417586ca 0x2314357830b018a 0x1ee43b088010702))) (q (q (w 0x24fc5988b370f86 0x25c5cd8235049e 0x14a4092811503be 0x164c00886c306c6) (w 0x14b4108859f158e 0x4e43268b288273 0x1a844a141398b3e 0x5d41b181390b32)) (q (w 0x60646f89088273 0x60209cc3670272 0xafc594418186ce 0x4f40168649015e) (w 0x10f41e580bd088a 0x16b426682110022 0x55404440af9552 0x56616b8158817b)))) (q (q (q (w 0xb432482931652 0xf2c222813d0052 0x133455485ad017a 0x5d409c81810422) (w 0xa6008843d0a5a 0x4421e80bd02e5 0x245c3a481048273 0x34405080c3120e)) (q (w 0x18f421e890502e2 0x21cc2ab88f90922 0x39c35080a18d4e 0xa431e81391506) (w 0x41600883670a5a 0x10f42e484450795 0x2ebc18a413d8022 0x170c08a8729073a))) (q (q (w 0x1a840b880a10186 0x10f447c8491020a 0x18f409c8a830022 0x2861b3852d0052) (w 0x21cc2ab80ab11f9 0x1a84482410586ce 0xd14412810502e3 0xc1c10a87f900ce)) (q (w 0x2840aa81291806 0xd9c29681391506 0x2a0a050c0290c7a 0xa431e80a1171e) (w 0x12440978112820b 0x25bc18586c30fde 0x14b431e859f177e 0x380c04e81de825f)))))) (q (q (q (q (q (w 0x2044b7812f14c2 0x41410880bd177e 0x14b405083930b3e 0x246a050c0290c7a) (w 0x19c048865f0156 0x1a8449185610aae 0xd942968a6f143a 0x135c26e41058142)) (q (w 0x14b45378a1d020a 0x35b41e541058142 0x172414a802d049e 0x24a45b983fc805b) (w 0x170c23780f4825f 0x2bcc07f891a81eb 0x1b0c08b812f01ea 0x248c2b085570b66))) (q (q (w 0x4140d9802d0412 0x18f410386a10b3e 0x29bc1b289130052 0x28742968011087a) (w 0x200453c402d8142 0xea44928ad91cf6 0x124451f80d105d2 0x41407b802d01f6)) (q (w 0x1a84491859f07ea 0x28453785610aae 0xd9400880290c7a 0x153c01b89228053) (w 0x70c5b6865f0d42 0xb610388bb1222 0x44361836314de 0xa40c783650a5a)))) (q (q (q (w 0x2862cf8138806f 0x3ae2068c6a10d3a 0x20a207ac1df013a 0x47403789410472) (w 0x1c141d983970736 0x1e540cb81610e02 0x122c24987c10ef6 0x2e6c11a87bf166e)) (q (w 0x164c07a8035012e 0x2841fa8ac7015e 0x8440d18011127e 0xd8c4968939117e) (w 0x2ba037c0bd0fde 0x40419c40af8b32 0xb341fb87010766 0x1f943c4879505d2))) (q (q (w 0x25bc0ef8113017e 0x250c09c89c90922 0x2040738851015e 0x24b43f7806f177e) (w 0x2f45d180d1117e 0x68c00883630422 0xfdc380406f831e 0x10ac67580f90202)) (q (w 0x2a0a05ec49104da 0x52421540bf8d42 0x23e424886c3111e 0x3d600883f506ce) (w 0x19c447809f1049 0x3d42748a890386 0x24141fa88df1212 0x14141b38011017e))))) (q (q (q (q (w 0x1be0378a8302d2 0x242444781490179 0x4436183630d3a 0x22dc479818f0346) (w 0x2a0c0b48505109a 0x14b204fc36711f2 0xa601b802900de 0x6ec5a0809d1181)) (q (w 0x2fe04e8d9080df 0x153c44780d1126d 0x14b41b180370052 0xc2408181588053) (w 0x24ec14a8293160e 0x49404e820f125e 0x5941b181671182 0xac46040378a5a))) (q (q (w 0xac08f81be8057 0xae01b83630a5a 0x153c233874d05d5 0x24dc068c0110d86) (w 0x2744148a9f0fde 0x14b401580670122 0xa449e8011087a 0xc6a015ca6f06c6)) (q (w 0x14145af857b17e6 0x24dc36287ef0022 0x29bc01b802b06c6 0xa42968363127a) (w 0x1d2400c80768057 0x3dc15680550d42 0x2da41d1840e8033 0x65414a8c7500a6)))) (q (q (q (w 0x64350834f06a6 0x1a745a0850516be 0xc04b824f1492 0x5a4008843d0d86) (w 0x153c57840198026 0xec424883f5147e 0x494032876d0fd2 0x14b400880f7023e)) (q (w 0xa2c2388b68806f 0x380c3a484bd064a 0x26c417f82c3100a 0x2bc44da898b1372) (w 0x2f2029c09d00ce 0x208441580558a12 0xd8c068883f1036 0x14b40d180110d86))) (q (q (w 0x2ac41840778a9e 0x14c2a780771326 0xdc24381bf00ce 0x10f4294869d0d42) (w 0x1414009818f0022 0xac00c852d02d2 0x66294852d0052 0x4436183630059)) (q (w 0x14b4015818f06ca 0x15434e89d8805b 0x141443189b30a9e 0x644c8895d11b2) (w 0xac0b4802d0026 0x443618363031e 0x66014852d0346 0x218c4d985090855)))))))) (q (q (q (q (q (w 0x2e7c253855707ea 0x26444af888513aa 0xa400886c30a52 0x1a7429680130032) (w 0x29dc51f402b8d42 0x33342dd402d8126 0x7e417d865313c6 0x2cbc14a86af0ea6)) (q (w 0x1e0c04b824f148a 0x49419c87e90f0e 0x14b436180f7023e 0x18d201bc0110762) (w 0x87a029c28f147a 0xb7c1738bdd03f2 0x1d641a78b2f145a 0x14c39583810576))) (q (q (w 0x291463685ef0bf6 0x4c4cb85950d86 0x1d741c040538a5a 0xac34e86c300a6) (w 0x155c0a0802107ea 0x1a9c29680131326 0x3aa029c0110d42 0x15612783490f46)) (q (w 0x14b4009894f00a6 0x17bc302871e80a7 0x16e43d68c77166e 0x7e41a780f30b96) (w 0x1cac01280350576 0x20141418999160e 0xc2c18e83170632 0xd8c0a0802100a6)))) (q (q (q (w 0xfd42ca855706ce 0x263435089930022 0x15434e89970056 0x21642968013129e) (w 0x4c4a78831094e 0xfd401640358a5a 0x8dc2eb40538922 0x1ddc3db8c770fee)) (q (w 0x14341cd87670eea 0x6fc06a80670a16 0xb42a985550b2a 0x441fa83b10922) (w 0x11944ca40778a5a 0x15405485e50036 0x253c4c9898b006a 0x1b0c43e894d1192))) (q (q (w 0x4c1b381a30022 0x1a9c2a286a10a5a 0x198201ac5290032 0xfc54882cf08b6) (w 0x1f44110801b0756 0xe2424589b911c6 0x1b0c1fa802d0e6a 0xd9c29681a30022)) (q (w 0x2fc4219401b8052 0x49400d89b513c2 0x2dc414d81c501ee 0x2a404886c1037e) (w 0x1a7429680130d86 0x6435385450d42 0xac01a83b10a52 0xdc140401b8022))))) (q (q (w 0x258c4f084a70922 0xac350869d0a5a 0x14a400c86a70a8a 0x1f4409b4037806a) (w 0x26e44b58b99094e 0xdc1fa802d0922 0x10f429686c30036 0x6435385450d3a)) (q (w 0xac01a83b10a52 0x14c445401b8022 0xd41d8801b110e 0x14b400885290a8a) (w 0x1a8434e80190d4e 0x1b8056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(6,1026919682631073931),(7,96768768565387),(8,639039),(9,7932942225442484772927),(10,788217355763310608),(12,788216254841970751),(13,56524034363529497187934271),(14,129),(15,1515582),(16,1080966727188471920),(17,15827788350986566361114),(18,1121499123901980838),(19,4722848421910810181674),(20,127001982361663),(21,56524034363513552725827647),(22,3225284440321367044948420565975103),(25,842269348727087243),(31,1035928528602734689),(32,783695060881072191),(33,4908882922159277873238764220268566),(34,581888342498492261450233528383),(35,824254949747802247),(36,96768768655499),(37,103367400792108542871592982),(39,130304208887976),(40,842260551895662620),(43,9187568539678109270162),(44,9298239996917554511902),(45,12322933991431280402446),(46,62),(47,21475344440),(48,1040432681274720431),(49,563016481593065534),(50,824246153117778006),(52,100617461899411),(54,65288783350142316842197135),(55,56221507693169416856551482),(56,12215238702),(57,55),(58,75264487744112721684529319),(59,1717361570478530721170360724664267818513457177),(60,8486470650642897944723),(61,1085463729074856075),(62,4722722301328222314522),(64,7158165463547197513866),(65,32342344752903832729690126),(66,27808651491862745717096462),(67,36574175471427284128694297),(68,8523364137141049614495),(69,1089990971020664967),(70,3506238),(71,1053944579802652841),(73,27808651527893742229381134),(74,3579064705553996587022),(76,9187573047676252905653),(77,8486344547653704138899),(79,529893651590573223251081388095),(80,73148646203343692121759807),(82,1058442131310518414),(83,118209916428351),(86,1932092074401251350),(87,601709892007956807705922232383),(88,56523739179596072250032191),(89,73148535446330701119840422),(93,299615645461891783584133873686),(95,824254949814952071),(96,34155954870290006558629910),(97,8560329705974331457736),(98,1116994972370288697),(99,136904701403248),(100,2809918),(101,7637740263871517638790),(103,158),(108,3407934),(111,101167351849095),(112,10478165015062468829203),(113,2332742054721546701964535277076506),(114,4169401058206027399182),(115,12416393279),(116,64986662715332832934453383),(118,8633913992245169840270),(119,136128068501605072126751667825461067702290),(120,22482518078),(121,136904768463029),(125,14362787926),(126,599227965676834873488524435611),(131,4464621029226963402777),(132,264948790447315183715521740814),(135,34155954870290006558785615),(136,58639654547858948816560266),(137,111834013960417611940257874),(140,68915745429563624255717533),(141,6862913962381670826000),(145,316947410253449496662817054742),(149,70427898891316682393043092),(150,73450729886136926427529366),(153,4243161012903638188054),(157,207),(158,69823804974937639165935679),(159,3473470),(163,2842686),(166,8043618172539943247899),(167,981868287690743863),(169,8634112156672665083962),(170,14429921343),(171,4908882930625964652860649224257586),(173,12765556771658043711519),(174,1035911484024758359),(175,8634112154473641828406),(177,8929061901823173116039),(182,6752224489090489335836),(183,111230030769542853118722102),(184,102816015007790),(185,599232802819099002784970039455),(192,11677876287),(203,12765628834750780792858),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(239,124804368777350),(259,102816552321087),(262,8929264565456276480169),(267,85222285762590),(268,131953073193023),(270,163425616307353245215308726278),(281,968374537145278527),(284,1085463728604979342),(286,1048638),(289,10994520702001000833034),(294,193520556802136),(301,968382784086392978),(302,1053944578930204810),(303,1053944579064422538),(305,28186771518),(320,6457076583911337951382),(326,1540279456911474758),(333,824254950418817166),(340,1585337444088873040),(344,1585337444088905816),(346,12765664862997775466522),(357,1089973376486105234),(358,1558296054712647706),(365,133053390676117),(366,1085468127255675049),(372,1558296054712647754),(373,1585337444088905808),(376,40213893525859272070707472436092682254),(400,2434136757675242939008448914014232),(409,1540279456911376406),(412,1540278906820018198),(430,138551150198940),(437,8633913946059842347066),(438,837768498281513018),(442,1558295504352788506),(447,599232500292500697545736077446),(456,1504246261309030414),(461,1504245711217672206),(485,8523413693231168536710),(489,12322888955985366491143),(491,11677450286),(494,4612194984014454964241),(499,8892123369431062618246),(503,2028466290842674116885172300431366),(504,792729752826011783),(508,1085468127255666827),(509,38689205310393034637189134),(511,41210936217145906969877612866856222776),(515,111829881547431942942285874),(520,981886983817895994),(543,1558330689328922698),(574,873796744135131270),(576,9335137971074227364009),(582,20771560755870332929125839613823615010),(595,58639802157848032093347903),(597,1089990970954121427),(598,12987084341976316370961),(603,58639802162356030840946826),(607,8929061902373466005673),(622,6899870504772298784910),(624,12322906976431257542726),(652,1094503917638443174),(661,101716571013289),(662,1294399),(668,1121496924475826326),(674,138553096110173),(688,100066027626524),(694,138550679928895),(697,1585329197751697487),(699,34760233285634986286137366),(700,508963939007823951),(715,102816552026166),(719,16242262243),(724,1121528813870317752),(754,1085463728873529489),(755,1657386792259280913),(756,74962256293718159898493070),(767,1062978720112394410),(768,968370137823658119),(781,1135039063399416012),(783,119858981978175),(785,4746593926611233867846538387791935),(787,13577380161132188786705),(804,1040455771153162409),(815,100065222320144),(816,297140974714950986839901093940),(824,1135041812513849524),(830,6863017558368784269427),(866,7932924206644854997131),(881,14647012050793696149510),(882,26599578134329822517215302),(886,113643749955257344492765209),(887,3449143),(891,7932924197847889428614),(900,824256600088952967),(901,3547421),(906,1121530462063755417),(909,783706608773414958),(916,824256599015235647),(922,34760011924705551143452694),(923,1338782651207984607975840436797446),(924,1024059),(926,7969714099905612644415),(927,9150548933144977547322),(929,74959009283906837427200087),(935,824250002012627091),(936,4908912641489139218137072927146134),(944,3547457),(945,14647165200672710262850),(948,1035908187906162790),(950,1089951383434608754),(953,87421241901083),(956,3481935),(960,3383639),(964,3514711),(970,3514715),(977,7158160953350030549130),(998,1116972981198831736),(1002,599232499111769452597506064552),(1004,84025989410114156860948486),(1012,1053922586415644778),(1015,14362820694),(1019,3449191),(1022,15705358563),(1026,842274297670262931),(1061,684627416971264024),(1066,13087760490),(1072,463042471359269038271310643263),(1077,28992077886),(1095,11677728831),(1097,100949254004974105169363023),(1120,837749804301860922),(1122,1711436585461702748),(1123,927821796849270862),(1127,981864992377716826),(1133,12618090910408166268998),(1136,103367400792108542938767439),(1138,38689574245281106435366974),(1177,1117010367815032890),(1197,2454431560583041301546289728946210),(1249,6937183316949163745137512682283054),(1277,3383655),(1281,37783396497491139637010488),(1287,842273746773598355),(1289,3088753),(1295,284757342233196325944452268058),(1314,3481959),(1325,34760011924706101771681818),(1328,1058448728514674830),(1335,12483739711),(1345,12483674175),(1348,968374535870169230),(1353,13208337187767973437478),(1354,68915560944106289157628051),(1356,4722888963653842223154),(1359,569517405434962017292318195775),(1365,284758551601733291994249576486),(1367,9298194954321929101383),(1370,6715330993791345016878),(1371,76168193357941247314985006),(1374,21475885115),(1376,3514721),(1379,1094475325906346131),(1388,3383643),(1389,29319808829433625991946266),(1399,1134987379708313724),(1407,828762947488833683),(1408,824246703410593945),(1411,58639691477383589835980938),(1414,34759975017706604842237978),(1418,3449175),(1423,819735405792378934),(1428,1040432131183337622),(1431,3416445),(1432,8043618171438351753274),(1435,13355924648408021327914),(1441,842261101920067731),(1443,1094498968359288949),(1447,28723642430),(1448,986391133402873998),(1454,842260551895662682),(1455,788217356300238987),(1456,842269348257251467),(1457,14430003350),(1460,1026919682631073959),(1466,3383631),(1468,3416411),(1469,95667712679960),(1478,2941271),(1485,1040432130981970062),(1486,38689205292379186219532358),(1503,1058442130840871051),(1505,16711983288),(1509,3481969),(1510,1139547609419407541),(1520,3449203),(1521,69521167673662056447795350),(1526,5111783787408652625982233968566452),(1529,7896044216647773003834),(1537,968376736571383955),(1538,968374535937318975),(1585,28455206974),(1590,3481963),(1593,103915594293390),(1611,932332543839166510),(1630,12765709902292852490266),(1706,118209178165311),(1713,1094475876803010707),(1729,6752292044734167334958),(1740,6899865976430840930350),(1742,102816014876718),(1774,13577380161131920351249),(1775,1094477526137757862),(1780,136905573728345),(1831,13208332681419164295238),(1838,4722888963654916128830),(1841,824246703410593939),(1858,824246703410585742),(1880,7932919694248597602358),(1883,8486322025257252274310),(1884,8633913992245169733770),(1888,6899902026121131114550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1908857 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5ec028816d0e11 0xc2410780b0806b 0x14e1d88734806f 0x1fa43b683f500ca) (w 0x155c01b80f7024a 0x5dc0bd834b006a 0x1a74350802b0036 0x6e00c852d0022)) (q (w 0x16f412d83b101f5 0x291426e81f9005e 0x248c0af81970f26 0x248400889270d42) (w 0x642b085570052 0xd9476081770296 0x14b400d82070362 0x20c48d402b8d3a))) (q (q (w 0x6fc03380910cbe 0xd9401586a11246 0x6400d85610a5a 0xc1278eb68057) (w 0xd6103852d0366 0x249c0298eb101f5 0x1a8449183f50d3a 0x155c01580f7006a)) (q (w 0x4400d89210ac2 0x6401483650a5a 0x19443298a028037 0x122439f8945018a) (w 0xb40218099057e 0xfe403d83b1000e 0x6bc0d981110fde 0x14a407b8129022a)))) (q (q (q (w 0x24ec537852d0022 0x24da015c363125e 0x2d7c007829f0c46 0x4421e852d0006) (w 0x1982001c5eb06c6 0x99c1ec859512b6 0x1abc26182d50852 0x224c2de85bb0d62)) (q (w 0x291440081910326 0x1e4c56c870b0ef2 0xec436181970f2e 0x1fbc3b9800f8022) (w 0x3ae40fc820f153e 0x22fc49e843d0a5a 0x17ac0088363125a 0x1abc1638b46806b))) (q (q (w 0x12242488b2f1286 0xec41cd80930eea 0x27454f88c10fde 0xac001803500ce) (w 0x24f421e852d0d86 0xd8c598887714de 0xfd400c801b0a52 0xa42f587fd0022)) (q (w 0x2b042b989368007 0x2504462802b9012 0xd8c59880110006 0xe00c801b0a52) (w 0xae1b1802b0021 0x17342e882d30641 0x7346ee81310702 0xd9400886c31052))))) (q (q (q (q (w 0xd61b18939117e 0x173c2e8848d05d1 0x94c2ff857907da 0x25141928a95160e) (w 0xdb442882cf020e 0x24405281c50536 0x1d8456c8bcb006a 0x11943d3879b0f42)) (q (w 0x17ec30489370ae6 0x1b0c01586b10d5e 0xa449e852d0022 0x24ec49688bf14de) (w 0x642948b31125e 0xd8c00d8003127e 0x12242c986508057 0x236c14685bd1286))) (q (q (w 0xac43cd878113f6 0x1fbc5f982bd0762 0x7e41078a9f1182 0xa6c49b836d04a6) (w 0x2942f28239038a 0x4421e86c30122 0x2a4a01ac363127a 0x1c5434587ef0b96)) (q (w 0x2512021c0e70022 0x7e41078043007e 0x194c1b1893d060e 0x27ec296811501ce) (w 0x73423382eb0f36 0x194c01a8829126e 0xa429680110d86 0x14a400c8b3114de)))) (q (q (q (w 0xac4a08003127e 0x20a2015c3630036 0xd60e28937095a 0xd8c36180c50701) (w 0x2f8c06d80568087 0x10f40aa81290466 0x3bc17440538022 0x1244281850b0672)) (q (w 0x14c3f783b111c2 0x4429486991286 0x24e445f8a6f127a 0x2144070804306c6) (w 0x1e0456c8ac1006a 0x200440487610e16 0x24fc01586af1016 0x14b400886c30006))) (q (q (w 0xd8c59888770052 0xe00c801b0a52 0xce2015ce6300dd 0x1c2c58a8191026a) (w 0x296c16687970f22 0x19c07640358922 0xfd4007808503f2 0xd44a18699127e)) (q (w 0x22fc428802b0296 0x14a45988877125a 0x30143f783b10032 0x24f4537852d0006) (w 0x441b180290036 0x2c1c04b8e84801f 0x39c1b1892f1ac6 0xb6c394404394de)))))) (q (q (q (q (q (w 0x1fbc52d85010e7a 0x250c2968115180a 0x52c0dc405386c6 0x3c08a804300a6) (w 0xc60287ef0762 0x6c49e8a6f1662 0x441b185290032 0x1c6a001c0290a5a)) (q (w 0x2c04742817b01be 0x39c038852d1686 0x3e00183671506 0x12242488be311f1) (w 0xe4200cc011087a 0xfbc0df83ad00ce 0xb34174814b02a2 0xf4c357865b0032))) (q (q (w 0x1e745ba8ad9165e 0x209423382eb0f36 0x242400781c5111e 0x1b0c0738115025a) (w 0x240c038852d0022 0x22dc47f8a830052 0xc1b388730aae 0x23e45558170801f)) (q (w 0x37c15681f906fe 0x6418183070136 0x10f42968529037e 0xd9c48180710022) (w 0x5c200cc63d1506 0xec4248802d07ea 0x14b40088d5511f2 0x21cc2ab8a831206)))) (q (q (q (w 0x6e014800306ce 0x55447c807702e1 0xa4481801b0032 0x213447988ff1506) (w 0x6040018367001e 0xc0c040198006 0x441d880348037 0x23e40aa80e8805b)) (q (w 0x5ec38d801b005a 0x213400c814b02ee 0x14b44398557001e 0xa41b3890300e2) (w 0x2a22007c0031506 0x4a403c837f0116 0x1c4008843d11f2 0x60431e8a8306ce))) (q (q (w 0x27c00180408033 0x3c0b4801909b6 0xa400180711506 0xe296852906ce) (w 0x1a8c34b89a913de 0x21ac007c3631286 0x1d84007837c8037 0x4fa007c01d0036)) (q (w 0x3c4270401b8ef2 0xb600e8abc8053 0x124442d850d1355 0x3a01ac3330672) (w 0x1a4400740418d3a 0x14e00e886a8087 0x17bc47286a91cb9 0xfd40018c6318da))))) (q (q (q (q (w 0x393c0144055803a 0x87439283b50ec6 0x1fdc1fa80270486 0x26ea014c01d04c6) (w 0x123c014803d197a 0x180c3028055092e 0x9c3ca8c6d0bde 0xc1fa8b4f18c6)) (q (w 0x1a8c2ca89f11356 0x3c35089e30d2e 0x27344b689db0d3a 0x4ec4c2827d066a) (w 0x2440df4027803a 0x47c59480268053 0x1f341b289290586 0x8f4296809d012e))) (q (q (w 0x7403e4027803a 0x261c39c8930807b 0xc4a34055807a 0x1be31e82ca80af) (w 0x19c2038c69b001d 0x18f42cf40778c7a 0x1ee326800e80f3 0x1a0203ec01d0551)) (q (w 0x18f42554083803a 0x22e162800e810b 0x2e72049c2c7001d 0x741314099803a) (w 0x27e6ef800e8137 0xbc2052c01d0dd9 0x18f44e140ab8c7a 0x2f631e8bec8163)))) (q (q (q (w 0x1d42068c63d0fa9 0x741ff40d58c7a 0x38631e820c81bf 0x3f2074c63d097d) (w 0x18f41bf40eb8c7a 0x3be28c800e81db 0x2a62078c01d0245 0x7431340f5803a)) (q (w 0x7431e815681fb 0x406096800e81ff 0x282057c0af001d 0x741fd40a18c7a) (w 0x40e31e8162803b 0x2ca082c63d02e5 0x2b1c00740b38c7a 0x13c31c8074801f))) (q (q (w 0xa4410882f7057a 0xc405b80b900da 0x50c0a28005044e 0x13e06982f7019a) (w 0x15203ac6b706b9 0x186c34f88a3029a 0x9ec35980770742 0x115407a849100ea)) (q (w 0x1a342df8b690ca6 0x16a4296868f1786 0x13ec3f782bd055a 0x24c16180db01a6) (w 0xf407f405585ee 0x1a7c2298059029a 0x1a3429686530bee 0x16a402a825f0d26))))))) (q (q (q (q (q (q (w 0x13c1eb80d109f6 0x2e405b80b50a5a 0xc403681c7038a 0xab40a18145044e) (w 0x33406d800b000a 0xbdc15e809301a6 0x334095400b8586 0x2f34347806f0016)) (q (w 0xbc12d400b8656 0x16093800509ba 0xbe30f80030ad9 0x12018c013003d) (w 0xc4954005813a 0xc4f2403d9232 0x8c046404f934a 0x1a5c57780030aae))) (q (q (w 0x32c35088c70fd2 0x5dc0bd805116ba 0x2c7a011c0050296 0x7448d40518dee) (w 0x246c2a78596803b 0x2444138067003a 0x6fc13e8ab507ea 0x248c35189190046)) (q (w 0x300a00ec1210d42 0x1cc028801d0062 0xbc02e4005800a 0x1a8c01186c50d2e) (w 0x2d7c0ec4005800a 0xb200ec60116c6 0xc47d40238ec2 0x24d2016c90d07ae)))) (q (q (q (w 0x262018c36300ae 0xb4439b405588ca 0x172c2ec816e80af 0x17e189805e80b3) (w 0x212036c49101e9 0x16b4061406f898a 0x2f8404d4075873e 0x2ca41a38b9a80ef)) (q (w 0x24e5308078810b 0x1d204cc1df0795 0x84c14a40758b56 0x325c04c40b5813a) (w 0x2661288a61016a 0x28e2f480a30795 0xad43f483f5118d 0x2d60a5817716ba))) (q (q (w 0x195403640b7828e 0x1b655b86a3119e 0x4ec1e586a100f1 0xb040364079813a) (w 0x1b605b834f055a 0x7643f483dd018d 0xb0455b8015118e 0x2dc036834f004e)) (q (w 0x274351802f0d42 0x84407d828b012e 0x20b42fe80fc802b 0x252c42a80c712e6) (w 0xbcc099814e80db 0x76406e80f7021a 0x164280806f00da 0x1bbc5e580f30d1a))))) (q (q (q (q (w 0x7e405b809b027e 0x1a8c01782e501f6 0x16616f82e705b2 0x24aa031c54500c5) (w 0x14c3b0806300be 0x1a8402c8027005e 0x2da400a81190d46 0x824108828900ea)) (q (w 0x27404b809100f2 0xba00ac6970276 0x9e34b805d0d46 0x9c10880930209) (w 0xb2013c13b002a 0x1a5c013802f8d46 0x5e40be88c0804f 0xd8c34b893a80a7))) (q (q (w 0x1a8c4d0800313a6 0x16602e83631276 0x3202fc0ad0119 0x16454a400d80b2) (w 0x1e02c800680c7 0x252202cc0590231 0xe1c0ad406d8276 0x324146406f8712)) (q (w 0x25440a3806e80eb 0x1de03b864680df 0x1d61c4838500e9 0x24b41b1807100dd) (w 0x8c3cb406f8082 0xe1c544814b06ea 0x2544020892d0712 0x226c039891100e2)))) (q (q (q (w 0x10fc0df402380de 0x17c06c80f716f2 0xe1c1c28023129a 0x10449683630712) (w 0x1bc44d807112a2 0xe6c1b1801a8047 0xe14036802300ce 0x6e020892d070e)) (q (w 0xe0c28484a710a5 0xd9c4798363125a 0x2582011c0731222 0x179411a82510be6) (w 0x1e1c4b2882b18da 0x1b94146805508ce 0x23cc009894d0046 0xd8c0088367125a))) (q (q (w 0xe241c58387070a 0x1d4009c0731222 0xe241c580768047 0x14e400dc2ad0036) (w 0x14244b68853022a 0x244400980230a0e 0x4c00d402380e6 0x7c181401b92aa)) (q (w 0x8c4a681290036 0x255403989110026 0x844a04013819e 0x24da00dc3630432) (w 0x30143f783630182 0x14b41b28363121e 0x865f98936803f 0x243c2968c05003e)))))) (q (q (q (q (q (w 0x7e073836506c6 0x1d3c26f81f901c5 0x14c46080ab126a 0x19c04e80970086) (w 0x1a4c0de814b127e 0xec42d98a830056 0xd8c4878c050fde 0x3dc008852d06ca)) (q (w 0x24da00fc01f0047 0x1a54011893501e2 0x185c31c84590086 0x2a0c00f89410532) (w 0x243c2968c050fde 0xd8c073885106ca 0x10c34980a0803f 0xd941b1890f0a5a))) (q (q (w 0x124407140239506 0x5f433e893503f2 0x52c49f8b070086 0x7c015869315fe) (w 0xdb4011893d0762 0x1fbc4978a830022 0xd8c487852d180a 0xfd4586401f86ca)) (q (w 0x24f449a80430762 0x8c0a5817d127e 0x2a0c008802b0d26 0x243c2968c050fde) (w 0x1404583836506c6 0x7c45e6832500c6 0x14b44978a83003e 0x7e1b28363121e)))) (q (q (q (w 0x14b401580bf00a5 0x2a0c1b28363121e 0x1a4c1b58a1e80bf 0x1345cd893d0086) (w 0x1cfc08f81251182 0x1fbc0088e85037a 0x17c0188935180a 0xd94487802b0296)) (q (w 0x13629683631506 0x35c594803f126d 0x27404b82171182 0x2a0c0d1802b009a) (w 0x25142968365121e 0x17c018801f06c6 0x119c08d8410803f 0x1e6c49b807d049a))) (q (q (w 0x4429488e10f02 0xd8c49e801f0a5a 0x16f434f81528057 0x20a4048823903f2) (w 0x29143cd807d08ce 0x24f400887870f02 0xfe541852d06c6 0x8e4014820f00a5)) (q (w 0xd8c487852d0122 0x732026ca8306ca 0x40b586ff0fb2 0x1ac0338017037e) (w 0x3dc0268829012a 0xfc1468333092a 0x22fc0d18365126e 0x441b1893d0762))))) (q (q (q (q (w 0xd8c49a80130a5a 0x20c50985e6807f 0xd8c4a280c50b9a 0x4c40e6404d8022) (w 0x5ac03f810b0152 0x40df86fb0dfe 0x3dc00b803b0dc6 0x30402a849500ce)) (q (w 0x6c49b810f01ca 0xec40158935007e 0x14b40d183670022 0x7c45f8365121e) (w 0x60098363127a 0x144076817d0039 0x40c06a82bd060e 0x10f4094823302aa))) (q (q (w 0xd8c487852d0022 0x24ca00eca8306ca 0xf9c05e401f86c6 0xc1c0a282890016) (w 0x1ca41958069019a 0x2d7c460893717e6 0x40c0298029037e 0x400f85011506)) (q (w 0xd8c487801d0fde 0x82014c52d06ca 0x42968029022a 0xd8c487801d0fde) (w 0x2c183402186ca 0x2fcc394832b022a 0x7c0108031126e 0x743f780010a02)))) (q (q (q (w 0xd8c1b2890f0a5a 0x10c03880308003 0xc2000c0010017 0x7600080710046) (w 0x8c00fc69f0061 0x4296801d0142 0x2a0c1b28363121e 0x22403d813c8003)) (q (w 0x814050808f00c2 0x2a0c2968365121e 0x14aa00ec3630002 0x2efc04086490bea) (w 0x814497852d003a 0xd8c4878a830002 0x3a4005402186ca 0xd9448780010652))) (q (q (w 0x6a005c3631506 0x3143f7873f0176 0x3dc08a812907f2 0x24bc29683070102) (w 0xd944878001040a 0x8e1b189451506 0x24da014c363127a 0xfc00d802b810e)) (q (w 0x44248893500be 0x21441858945127a 0xd9448783270e7e 0x5543f783630002) (w 0xac00840318052 0xae1b18851128a 0xb741fc83f103b5 0x4102892f0a5a)))))))) (q (q (q (q (q (q (w 0x2a0c1b28363121e 0xec015801a8077 0xc9c1158031001e 0x24f400580290616) (w 0x4102852d0042 0x2a0c1b28363121e 0x3c07780de8043 0xc9c39f82310616)) (q (w 0x12404781550652 0x8141158293013a 0xd941b1890f0002 0x16a007ca830a5a) (w 0x44c1d487e30ef2 0x13449e80a30b8e 0x24400787a31052 0xa4c0248067013a))) (q (q (w 0x8ac118873f0a56 0x44194832702aa 0x4102892f0a5a 0xd8c487801b1506) (w 0x2bc00e400f86ca 0x4296808901c2 0x2a0c1b28363121e 0x24f400580228037)) (q (w 0x841b1800f0036 0xfe410280808017 0x243c0008a830016 0x14b41b1892f06ca) (w 0x3c240801e801f 0x2c16e83f904ba 0x2a0c1b28363121e 0x104000c00103d6)))) (q (q (q (w 0x3e34b802e8017 0x26200dc3670002 0x201410880a1177e 0x41b3852d0036) (w 0x3a00ec0010082 0xd9c296801d000a 0x1a8c00c400f8002 0x14183810101d6)) (q (w 0x14b426d8129180a 0x2002c00f0002 0x2d4429640198d2e 0x1a5c016401d8002) (w 0x23ec6368b36803f 0x12444a940218f0e 0x22c3f486a31556 0x257c35081f9055a))) (q (q (w 0xc1c1818009129e 0x3c0088b61096e 0x400d8805000a 0x2e3402540098a5a) (w 0x16544a980238b7a 0x1fa402086a30762 0x440328769160e 0x14b409280f7100a)) (q (w 0x400d86a103f2 0x8a014c00f0012 0x266c55789dd0b2a 0x8e008843d0006) (w 0x1e241998de90069 0x16541d885bd0f66 0xb9c01189a31312 0xd3c0278c73000e))))) (q (q (q (q (w 0x25c34b86a30082 0x443508029049e 0x3dc002800f0002 0x8140fc852d022a) (w 0x1600482fd0036 0xec424880e312c5 0x1da458386a10082 0x52c0bd8b5d00ca)) (q (w 0x3c00881f9000a 0x494000801b100a 0x254a002c52d0012 0x258c35185950aee) (w 0x1943b486a10e86 0x49407b880508fa 0x942968009022a 0xab40078001013e))) (q (q (w 0x1401980050602 0x16296801b0002 0x2d74001869715dd 0x40bb817b024a) (w 0x3e402b40078a5a 0x101c32080170072 0x2f841cd8b370672 0x1e443bc8c6d162a)) (q (w 0x12441fa85950f26 0x73c42587e9016a 0xd9421e836316ba 0x14b4000817702f6) (w 0x2600980110762 0x14b4107809d09b9 0x39c35080090002 0x260038001000a)))) (q (q (q (w 0x1c004808b006d 0xd9c00f40078002 0x5fc00380010013 0x22003c52d0002) (w 0x26296800102fe 0x22141fa8adb1365 0x11404289d51346 0x52c0088125013a)) (q (w 0x14b4000816902fe 0x77c0828768801f 0x140538011087a 0x14b4000817702f6) (w 0x3c042815c8027 0x240098125013a 0x1407380010a5a 0x1e0008041000e))) (q (q (w 0x262400180191335 0x29c000817f000e 0x14b2003c0050a5a 0x266a004c007008e) (w 0x1a8c4c486970006 0x14b400280a70002 0x4e1fa8108801f 0x16541d886a3119e)) (q (w 0x400887e90ed2 0x4200bc235001e 0x283c00b40138026 0x29c1b38067002a) (w 0x914004852d000a 0x2c0008251049e 0xe00188ce8017 0x1a5c351811f15de)))))) (q (q (q (q (w 0x1c000852d037e 0x4004824f0016 0x29c01380408017 0x412580050a5a) (w 0x1654010401586ce 0x10f4020801d0162 0x240c00780010022 0x3664020401786ce)) (q (w 0xccc3c087f1014a 0x240c1d8801701ee 0xc2c008850d002a 0x39c5bd8235001e) (w 0x412a8905000a 0x3200ac00b06ce 0x544858329064a 0x1400083670496))) (q (q (w 0x360c0df400d8016 0x1c2968367001a 0x4c6ce400d8016 0x19c11a89050b2a) (w 0x2c1b3800d0082 0x4400783b10002 0x4421e80b2801b 0x14b40208005014e)) (q (w 0x1a84006400f8002 0xd9c005800f1206 0x1a8c000400b8002 0x14b40018ab6801b) (w 0xa5404b8a0f06ce 0x6c004800d0d2e 0xe000852d0016 0xa241a780590501)))) (q (w 0x14b400488610516 0xbec17b822501ce 0x1c00080050006 0x1a5c01e40038036) (w 0x41b28003001a 0xba 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h95 h111 h112 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,Z1880,Z2757⟩,⟨⟨Z322,(R Z3952 u112 112),Z322,Z322⟩,(R (R Z1153 u24 24) u55 55),Z2053,(R Z3096 u59 59)⟩,⟨⟨Z521,Z4027,Z521,Z521⟩,(R (R Z1389 u95 95) u123 123),Z2223,Z3445⟩,⟨⟨Z663,Z4110,Z663,Z663⟩,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R u63 Z2402 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3898,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u34 Z1916 34),Z2859⟩,⟨⟨Z345,Z3970,Z345,Z345⟩,Z1224,Z2094,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z551,Z4044,Z551,Z551⟩,Z1418,Z2265,Z3496⟩,⟨⟨Z723,Z4126,Z723,Z723⟩,(R u98 Z1739 98),Z2541,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1043,(R Z1981 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z3986,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,Z1479,Z2320,Z3577⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,Z1780,Z2636,Z3808⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3933,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1076,Z2017,Z2989⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,(R u82 Z1328 82),Z2177,Z3319⟩,⟨⟨Z639,Z4093,Z639,Z639⟩,(R Z1552 u96 96),Z2363,Z3619⟩,⟨⟨(R u18 Z894 18),Z4159,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u98 Z1829 98),Z2690,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,Z950,Z1892,Z2768⟩,⟨⟨Z330,Z3957,Z330,Z330⟩,Z1161,Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z531,Z4031,Z531,Z531⟩,(R (R Z1393 u95 95) u123 123),Z2230,Z3456⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,(R u34 (R u1 Z1668 1) 34),Z2456,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),(R (R Z2884 u24 24) u55 55)⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,(R Z1233 u96 96),Z2109,Z3194⟩,⟨⟨Z557,Z4048,Z557,Z557⟩,Z1429,Z2276,Z3525⟩,⟨⟨(R Z747 u16 16),Z4130,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1746,(R u34 (R u18 Z2561 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3920,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1053,Z1985,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1285,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨⟨Z617,Z4079,Z617,Z617⟩,(R u125 Z1491 125),Z2329,Z3589⟩,⟨⟨(R (R Z827 u96 96) u112 112),Z4147,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,Z1792,(R (R Z2646 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨Z303,Z3937,Z303,Z303⟩,(R u82 Z1103 82),Z2021,Z2995⟩,⟨⟨Z486,Z4014,Z486,Z486⟩,Z1337,(R Z2193 u59 59),Z3327⟩,⟨⟨Z647,Z4097,Z647,Z647⟩,(R u63 (R u32 Z1563 32) 63),(R Z2378 u112 112),Z3639⟩,⟨⟨(R u82 Z903 82),Z4163,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u98 Z1839 98),Z2699,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z1900,Z2783⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),Z2076,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z542,Z4036,Z542,Z542⟩,(R u32 Z1400 32),Z2240,Z3463⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4118,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u98 (R u65 Z1694 65) 98),(R Z2461 u16 16),Z3737⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3907,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z2904⟩,⟨⟨Z384,Z3978,Z384,Z384⟩,Z1242,Z2115,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z565,Z4053,Z565,Z565⟩,(R Z1441 u96 96),(R Z2297 u61 61),Z3540⟩,⟨⟨Z752,(R Z4134 u112 112),Z752,Z752⟩,Z1763,(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3924,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1064,(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z3999 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R u98 Z2158 98),(R u63 Z3269 63)⟩,⟨⟨Z625,Z4083,Z625,Z625⟩,Z1532,Z2333,Z3595⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4151,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1800 34),Z2654,Z3827⟩⟩,⟨⟨⟨Z308,Z3942,Z308,Z308⟩,(R u82 Z1113 82),Z2029,Z3016⟩,⟨⟨(R Z509 u66 66),Z4018,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1364 u59 59),Z2200,Z3335⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,(R u63 Z1571 63),(R u63 Z2388 63),Z3665⟩,⟨⟨(R u82 Z910 82),Z4167,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1855,(R (R Z2722 u55 55) u61 61),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,Z1905,Z2795⟩,⟨⟨Z341,Z3965,Z341,Z341⟩,Z1212,Z2086,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z546,Z4040,Z546,Z546⟩,(R u32 Z1411 32),Z2253,Z3488⟩,⟨⟨Z719,Z4122,Z719,Z719⟩,(R u98 Z1732 98),Z2525,Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3912,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1027,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z397,Z3982,Z397,Z397⟩,Z1256,(R u34 Z2122 34),(R u125 Z3211 125)⟩,⟨⟨Z597,Z4057,Z597,Z597⟩,(R (R Z1469 u30 30) u61 61),(R u125 Z2308 125),Z3561⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R Z4138 u112 112),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1768,(R (R Z2616 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨Z281,Z3929,Z281,Z281⟩,Z1071,Z2011,Z2969⟩,⟨⟨(R u65 Z450 65),Z4005,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2166,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z633,Z4088,Z633,Z633⟩,Z1545,Z2343,Z3615⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4155,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 Z1811 34),Z2678,Z3831⟩⟩,⟨⟨⟨Z315,Z3948,Z315,Z315⟩,(R u82 Z1120 82),Z2041,Z3087⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,Z1370,(R Z2218 u111 111),Z3384⟩,⟨⟨Z657,(R Z4105 u112 112),Z657,Z657⟩,(R u32 (R (R Z1628 u24 24) u30 30) 32),(R u63 Z2396 63),Z3684⟩,⟨Z917,Z1868,(R Z2749 u119 119),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,Z1881,Z2761⟩,⟨⟨Z323,Z3954,Z323,Z323⟩,(R (R Z1154 u24 24) u55 55),Z2056,Z3111⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,(R (R Z1390 u95 95) u123 123),Z2227,Z3446⟩,⟨⟨Z664,Z4111,Z664,Z664⟩,Z1659,Z2440,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u34 Z1917 34),(R Z2880 u55 55)⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,Z1227,Z2102,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z554,Z4045,Z554,Z554⟩,Z1423,Z2269,Z3517⟩,⟨⟨Z724,Z4127,Z724,Z724⟩,(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34),Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1044,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z3990,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,(R u34 Z2137 34),(R u63 Z3236 63)⟩,⟨⟨Z614,Z4062,Z614,Z614⟩,(R u125 Z1480 125),(R u125 Z2321 125),Z3578⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,Z1789,(R (R Z2641 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3934,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1082 18),Z2018,Z2990⟩,⟨⟨Z471,Z4011,Z471,Z471⟩,(R u82 Z1329 82),Z2183,Z3321⟩,⟨⟨Z640,Z4094,Z640,Z640⟩,(R u63 (R u32 Z1557 32) 63),Z2364,Z3620⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4160,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1836 98),Z2691,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,Z1893,Z2776⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,Z1167,Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z533,Z4032,Z533,Z533⟩,Z1394,Z2232,Z3458⟩,⟨⟨Z669,(R Z4115 u112 112),Z669,Z669⟩,(R u34 (R u1 Z1669 1) 34),(R Z2458 u16 16),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3904,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2897⟩,⟨⟨Z381,Z3975,Z381,Z381⟩,(R Z1234 u96 96),Z2111,(R Z3198 u61 61)⟩,⟨⟨Z558,Z4049,Z558,Z558⟩,Z1430,Z2280,Z3536⟩,⟨⟨(R Z748 u16 16),Z4131,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1751,(R u98 (R u82 Z2577 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3921,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z1991,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z437 65),Z3996,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,(R u98 Z2152 98),(R u63 Z3266 63)⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,(R u125 Z1492 125),Z2330,Z3591⟩,⟨⟨(R (R Z828 u96 96) u112 112),Z4148,(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z1794,Z2647,Z3817⟩⟩,⟨⟨⟨Z304,Z3938,Z304,Z304⟩,(R u82 Z1107 82),Z2025,Z3003⟩,⟨⟨Z492,Z4015,Z492,Z492⟩,Z1341,(R Z2195 u59 59),Z3328⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,(R u63 Z1566 63),(R Z2379 u112 112),Z3641⟩,⟨⟨(R u82 Z906 82),Z4164,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 Z1841 98),Z2700,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z1901,Z2788⟩,⟨⟨Z335,Z3962,Z335,Z335⟩,(R (R Z1180 u95 95) u119 119),Z2077,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z543,Z4037,Z543,Z543⟩,(R u32 Z1401 32),Z2242,Z3464⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4119,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u98 (R u65 Z1695 65) 98),Z2488,Z3738⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3908,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z388,Z3979,Z388,Z388⟩,Z1247,Z2116,(R u125 Z3208 125)⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,(R Z1446 u96 96),(R Z2299 u61 61),Z3542⟩,⟨⟨Z755,(R Z4135 u112 112),Z755,Z755⟩,Z1764,Z2594,Z3791⟩⟩,⟨⟨⟨Z244,Z3926,Z244,Z244⟩,Z1065,(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨⟨(R u65 Z446 65),(R Z4000 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u98 Z2160 98),(R u63 Z3270 63)⟩,⟨⟨Z627,Z4084,Z627,Z627⟩,Z1534,Z2335,Z3596⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4152,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1801 34),Z2655,Z3828⟩⟩,⟨⟨⟨Z309,Z3943,Z309,Z309⟩,(R u82 Z1114 82),Z2030,Z3017⟩,⟨⟨(R Z510 u66 66),Z4020,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1366 u59 59),Z2205,Z3337⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,(R u63 Z1572 63),(R u63 Z2390 63),Z3680⟩,⟨(R u82 Z912 82),Z1860,(R (R Z2726 u55 55) u61 61),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u34 Z1906 34),Z2800⟩,⟨⟨Z342,Z3967,Z342,Z342⟩,Z1214,Z2088,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z547,(R Z4041 u112 112),Z547,Z547⟩,(R u32 Z1412 32),Z2257,Z3489⟩,⟨⟨Z720,Z4123,Z720,Z720⟩,(R u98 Z1735 98),Z2537,Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3913,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,Z1955,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z399,Z3983,Z399,Z399⟩,Z1262,(R u34 Z2125 34),(R u125 Z3212 125)⟩,⟨⟨Z598,Z4058,Z598,Z598⟩,(R (R Z1470 u30 30) u61 61),(R u125 Z2310 125),Z3572⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R Z4139 u112 112),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1770,(R (R Z2619 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨Z283,Z3930,Z283,Z283⟩,Z1072,Z2013,Z2971⟩,⟨⟨(R u65 Z452 65),Z4006,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2170,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z634,Z4090,Z634,Z634⟩,Z1546,Z2345,Z3616⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4156,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1826 98),Z2679,Z3832⟩⟩,⟨⟨⟨Z317,Z3949,Z317,Z317⟩,Z1126,Z2043,(R Z3092 u59 59)⟩,⟨⟨Z518,Z4024,Z518,Z518⟩,Z1375,(R (R Z2219 u111 111) u123 123),Z3385⟩,⟨⟨Z658,Z4107,Z658,Z658⟩,(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u63 Z2398 63),Z3686⟩,⟨Z924,Z1872,Z2753,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1882,Z2762⟩,⟨⟨Z328,Z3955,Z328,Z328⟩,(R Z1155 u55 55),(R Z2059 u112 112),Z3112⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,(R Z1391 u123 123),Z2228,Z3449⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,(R u34 (R u1 Z1663 1) 34),Z2446,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u34 Z1918 34),(R (R Z2881 u24 24) u55 55)⟩,⟨⟨Z347,(R Z3972 u112 112),Z347,Z347⟩,(R Z1229 u96 96),Z2103,(R u125 Z3175 125)⟩,⟨⟨Z555,Z4046,Z555,Z555⟩,Z1424,(R Z2271 u112 112),Z3521⟩,⟨⟨Z735,Z4128,Z735,Z735⟩,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3918,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z3992,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨⟨Z615,Z4063,Z615,Z615⟩,(R u125 Z1483 125),(R u125 Z2322 125),Z3579⟩,⟨⟨Z808,Z4144,Z808,Z808⟩,Z1790,(R (R Z2642 u119 119) u123 123),Z3810⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3935,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),Z2019,Z2991⟩,⟨⟨Z472,Z4012,Z472,Z472⟩,(R u82 Z1331 82),Z2185,Z3323⟩,⟨⟨Z645,Z4095,Z645,Z645⟩,(R u63 (R u32 Z1560 32) 63),Z2374,Z3632⟩,⟨⟨(R u82 Z901 82),Z4161,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1837 98),Z2696,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,Z952,Z1894,Z2779⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,(R Z1176 u95 95),Z2067,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z539,Z4033,Z539,Z539⟩,(R u32 Z1395 32),Z2233,Z3460⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,(R u98 (R u65 Z1689 65) 98),(R Z2459 u16 16),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z2898⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,Z1235,Z2112,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z560,Z4051,Z560,Z560⟩,Z1436,Z2281,Z3538⟩,⟨⟨(R Z749 u16 16),Z4132,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1752,(R u98 (R u82 Z2583 82) 98),Z3786⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3922,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z1997,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1287,(R u98 Z2154 98),(R u63 Z3267 63)⟩,⟨⟨Z621,Z4081,Z621,Z621⟩,(R u125 Z1493 125),Z2331,Z3593⟩,⟨⟨(R (R Z829 u96 96) u112 112),Z4149,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,Z1795,Z2652,Z3823⟩⟩,⟨⟨⟨Z306,Z3939,Z306,Z306⟩,(R u82 Z1108 82),Z2027,Z3004⟩,⟨⟨Z501,Z4016,Z501,Z501⟩,Z1355,(R Z2196 u59 59),Z3331⟩,⟨⟨Z650,Z4099,Z650,Z650⟩,(R u63 Z1568 63),(R Z2381 u112 112),Z3642⟩,⟨⟨(R u82 Z907 82),Z4165,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1852,Z2706,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3884,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z963,Z1903,Z2793⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,(R (R Z1181 u95 95) u119 119),Z2080,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z544,Z4038,Z544,Z544⟩,Z1404,Z2243,Z3465⟩,⟨⟨Z711,Z4120,Z711,Z711⟩,(R u34 (R Z1729 u2 2) 34),Z2499,Z3739⟩⟩,⟨⟨⟨Z194,(R Z3909 u112 112),Z194,Z194⟩,Z1023,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z390,Z3980,Z390,Z390⟩,Z1248,Z2117,(R u125 Z3209 125)⟩,⟨⟨Z569,Z4055,Z569,Z569⟩,Z1447,(R Z2300 u61 61),Z3543⟩,⟨⟨Z761,(R Z4136 u112 112),Z761,Z761⟩,Z1765,Z2598,Z3792⟩⟩,⟨⟨⟨Z247,Z3927,Z247,Z247⟩,Z1069,(R (R Z2009 u111 111) u119 119),Z2966⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1308 18),(R u98 Z2161 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z628,(R Z4085 u112 112),Z628,Z628⟩,Z1535,Z2337,Z3613⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4153,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 Z1802 34),Z2656,Z3829⟩⟩,⟨⟨⟨Z310,Z3944,Z310,Z310⟩,(R u82 Z1115 82),Z2031,Z3071⟩,⟨⟨(R Z511 u66 66),Z4021,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1367 u59 59),Z2211,Z3339⟩,⟨⟨Z654,Z4103,Z654,Z654⟩,(R u63 Z1573 63),(R u63 Z2392 63),Z3682⟩,⟨(R u82 Z914 82),Z1866,(R u125 Z2744 125),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u34 Z1910 34),Z2804⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,Z1215,Z2091,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z548,Z4042,Z548,Z548⟩,(R u32 Z1413 32),Z2258,Z3491⟩,⟨⟨Z721,(R Z4124 u112 112),Z721,Z721⟩,(R u98 Z1736 98),Z2538,Z3759⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3914,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z1958,Z2912⟩,⟨⟨Z402,Z3984,Z402,Z402⟩,Z1264,(R u34 Z2126 34),(R u125 Z3213 125)⟩,⟨⟨Z607,Z4059,Z607,Z607⟩,(R (R Z1471 u30 30) u61 61),(R u125 Z2312 125),Z3574⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R Z4140 u112 112),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1777,(R (R Z2620 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨Z293,(R Z3931 u112 112),Z293,Z293⟩,Z1074,Z2014,Z2972⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,(R u82 Z1323 82),Z2171,Z3317⟩,⟨⟨Z637,Z4091,Z637,Z637⟩,(R Z1549 u96 96),Z2361,Z3617⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4157,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1827 98),Z2681,Z3833⟩⟩,⟨⟨⟨Z320,Z3950,Z320,Z320⟩,Z1129,Z2044,(R Z3093 u59 59)⟩,⟨⟨Z519,(R Z4025 u112 112),Z519,Z519⟩,Z1381,(R (R Z2221 u111 111) u123 123),Z3422⟩,⟨⟨Z659,Z4108,Z659,Z659⟩,(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),(R u63 Z2399 63),Z3688⟩,⟨Z926,Z1874,Z2755,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z949,Z1886,Z2767⟩,⟨⟨Z329,Z3956,Z329,Z329⟩,Z1156,(R Z2063 u112 112),Z3117⟩,⟨⟨Z530,Z4030,Z530,Z530⟩,(R (R Z1392 u95 95) u123 123),Z2229,Z3452⟩,⟨⟨Z667,Z4113,Z667,Z667⟩,(R u34 (R u1 Z1666 1) 34),Z2449,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R (R Z2883 u24 24) u55 55)⟩,⟨⟨Z349,Z3973,Z349,Z349⟩,(R Z1232 u96 96),Z2106,Z3177⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,Z1428,(R Z2275 u112 112),Z3524⟩,⟨⟨(R Z745 u16 16),Z4129,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2560 18) 34),Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3919,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z3994,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,(R u98 Z2148 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z616,Z4064,Z616,Z616⟩,Z1490,(R Z2324 u111 111),Z3582⟩,⟨⟨Z814,Z4146,Z814,Z814⟩,Z1791,(R (R Z2645 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨Z300,Z3936,Z300,Z300⟩,(R u18 Z1095 18),Z2020,Z2992⟩,⟨⟨Z478,Z4013,Z478,Z478⟩,(R u82 Z1332 82),(R Z2191 u59 59),Z3325⟩,⟨⟨Z646,Z4096,Z646,Z646⟩,(R u63 (R u32 Z1562 32) 63),Z2375,Z3635⟩,⟨⟨(R u82 Z902 82),Z4162,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 Z1838 98),Z2697,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,Z960,Z1899,Z2781⟩,⟨⟨Z333,Z3960,Z333,Z333⟩,(R (R Z1177 u95 95) u119 119),Z2070,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,(R u32 Z1399 32),Z2235,Z3462⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R u98 (R u65 Z1692 65) 98),(R Z2460 u16 16),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R u98 Z1937 98),Z2901⟩,⟨⟨Z383,Z3977,Z383,Z383⟩,Z1236,Z2114,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z562,Z4052,Z562,Z562⟩,Z1440,Z2283,Z3539⟩,⟨⟨Z751,(R Z4133 u112 112),Z751,Z751⟩,Z1754,(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3923,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1063,(R (R Z2005 u111 111) u119 119),(R u125 Z2957 125)⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u98 Z2157 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z622,Z4082,Z622,Z622⟩,(R Z1494 u95 95),Z2332,Z3594⟩,⟨⟨Z830,Z4150,Z830,Z830⟩,Z1796,Z2653,Z3826⟩⟩,⟨⟨⟨Z307,Z3940,Z307,Z307⟩,(R u82 Z1109 82),Z2028,Z3007⟩,⟨⟨(R Z506 u66 66),Z4017,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1363 u59 59),Z2198,Z3333⟩,⟨⟨Z651,Z4100,Z651,Z651⟩,(R u63 Z1569 63),(R u63 Z2385 63),Z3661⟩,⟨⟨(R u82 Z909 82),Z4166,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1854,(R (R Z2721 u55 55) u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,Z1904,Z2794⟩,⟨⟨Z340,Z3964,Z340,Z340⟩,Z1211,Z2083,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z545,Z4039,Z545,Z545⟩,(R u32 Z1406 32),Z2252,Z3467⟩,⟨⟨Z712,Z4121,Z712,Z712⟩,(R u98 Z1730 98),Z2513,Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3911,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1025,(R u98 Z1944 98),(R Z2908 u119 119)⟩,⟨⟨Z396,Z3981,Z396,Z396⟩,Z1254,(R u34 Z2119 34),(R u125 Z3210 125)⟩,⟨⟨Z594,(R Z4056 u112 112),Z594,Z594⟩,Z1464,(R Z2302 u61 61),Z3559⟩,⟨⟨(R Z771 u95 95),(R Z4137 u112 112),(R Z771 u95 95),(R Z771 u95 95)⟩,Z1766,(R (R Z2615 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨Z276,Z3928,Z276,Z276⟩,Z1070,(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u98 Z2163 98),(R u63 Z3272 63)⟩,⟨⟨Z631,(R Z4086 u112 112),Z631,Z631⟩,Z1536,Z2339,Z3614⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4154,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 Z1810 34),Z2673,Z3830⟩⟩,⟨⟨⟨Z314,Z3945,Z314,Z314⟩,(R u82 Z1119 82),Z2040,Z3085⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,Z1369,(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R u63 Z2394 63),Z3683⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,(R u125 Z2746 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u34 Z1912 34),Z2805⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,Z1218,Z2093,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z550,Z4043,Z550,Z550⟩,Z1414,Z2259,Z3495⟩,⟨⟨Z722,Z4125,Z722,Z722⟩,(R u98 Z1737 98),Z2539,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3915,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1038,(R Z1979 u55 55),Z2921⟩,⟨⟨Z406,Z3985,Z406,Z406⟩,Z1265,(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,(R Z1473 u61 61),(R u125 Z2319 125),Z3575⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4141,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1778,Z2630,Z3806⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3932,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1075,Z2016,Z2977⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R u82 Z1325 82),Z2174,Z3318⟩,⟨⟨Z638,Z4092,Z638,Z638⟩,(R Z1550 u96 96),Z2362,Z3618⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4158,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1828 98),Z2682,Z3835⟩⟩,⟨⟨⟨Z321,Z3951,Z321,Z321⟩,(R (R Z1151 u24 24) u55 55),Z2047,(R Z3094 u59 59)⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,(R Z1388 u95 95),(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨⟨Z660,Z4109,Z660,Z660⟩,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R u63 Z2401 63),Z3697⟩,⟨Z935,Z1877,Z2756,Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
