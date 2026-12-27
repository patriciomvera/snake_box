import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 53330676293657) (lf 8560262142083443769480) (lf 3260675)) (node (node (lf 43432789794827) (lf 917605) (lf 43432789794827) (lf 43432789794827)) (lf 15637749897) (lf 133605092925651) (lf 3178821)) (node (lf 954862087519248530) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3416479)) (node (lf 102815008792731) (lf 103366643761306) (lf 1630362445917470794) (lf 119857371365406))) (node (node (node (lf 2617434119) (lf 15435874368) (lf 2617434119) (lf 2617434119)) (lf 1859747) (lf 1053962173398221003) (lf 3277077)) (node (lf 96217938911367) (lf 6862972516324592599178) (lf 14564368595) (lf 3162451)) (node (lf 100615985504407) (lf 3825639445) (lf 14832853149) (lf 128652524994576)) (node (lf 8043618172539944263826) (lf 1441187618913386528) (lf 15906726061) (lf 1335363))) (node (node (node (lf 92919001325703) (lf 13825212494) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 15906480269) (lf 3178789)) (node (lf 6493974569610265067656) (lf 11879686285) (lf 119311441748167) (lf 3514795)) (node (lf 1253401) (lf 101717107957927) (lf 827491) (lf 15369175064)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 13724904574675183108148) (lf 100067235512366))) (node (node (node (lf 11476885643) (lf 14362280022) (lf 11476885643) (lf 11476885643)) (lf 3825541159) (lf 53331750412361) (lf 3309875)) (node (lf 12013707411) (lf 96768768688270) (lf 66526963769417) (lf 3375473)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 127558852821158) (lf 10469769244)) (node (lf 18144022470673) (lf 4899528713) (lf 8121032793) (lf 12214337590)))) (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 50033081278475) (lf 3449251)) (node (node (lf 87420906365067) (lf 983141) (lf 87420906365067) (lf 87420906365067)) (lf 58827831894059) (lf 133605361377491) (lf 3293509)) (node (lf 17044108140551) (lf 102816485367955) (lf 120960977551514) (lf 86871082516496)) (node (lf 102814874558603) (lf 35738222026797) (lf 130307900334251) (lf 128653464518686))) (node (node (node (lf 10134560903) (lf 983104) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 1053962173398212746) (lf 3424537)) (node (lf 6420178585566483398790) (lf 4094009387) (lf 14832836821) (lf 3211609)) (node (lf 118209782161559) (lf 12685058227) (lf 53332555800657) (lf 85772107743256)) (node (lf 1286173) (lf 680003) (lf 1657386792527724592) (lf 14362632278))) (node (node (node (lf 1138699) (lf 128656685744206) (lf 1138699) (lf 1138699)) (lf 100616656707719) (lf 1504246261309063182) (lf 3326245)) (node (lf 7674638256168252850312) (lf 1433647) (lf 118761685926086) (lf 3342691)) (node (lf 84628054252200188107210772) (lf 101167352135846) (lf 1876195) (lf 133051108442136)) (node (lf 1288047087694594062) (lf 118210990497927) (lf 991347) (lf 113261375242286))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288670217) (lf 62128917192781) (lf 3473723)) (node (lf 14161207443) (lf 35737416622125) (lf 119311441764505) (lf 3506545)) (node (lf 32437673631771) (lf 101716906541208) (lf 1908841) (lf 10469900316)) (node (lf 35736342749209) (lf 7047159881) (lf 13872496542763149099064) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 88521156264080) (lf 113813212455051) (lf 3383707)) (node (node (lf 96216999387271) (lf 133056342933606) (lf 96216999387271) (lf 96216999387271)) (lf 129204361732267) (lf 981902380739747986) (lf 3342663)) (node (lf 47830836371475) (lf 133603213631667) (lf 53332555817037) (lf 102264245534736)) (node (lf 120407194820755) (lf 12685107381) (lf 129758144512170) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 786499) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 14027432139) (lf 3391773)) (node (lf 1187857) (lf 7315267629) (lf 9003002018649834406036) (lf 3490139)) (node (lf 100615985488007) (lf 16443187381) (lf 1585320401323032608) (lf 100065759117336)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 134706483716275) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 127005875364007) (lf 114912858300559) (lf 3326247)) (node (lf 1812111379) (lf 1360113478899384334) (lf 118211594469526) (lf 3359083)) (node (lf 119309428007061) (lf 100617260679318) (lf 1892455) (lf 95667980976156)) (node (lf 720663361889681550) (lf 127007486173319) (lf 942183) (lf 11677769774))) (node (node (node (lf 112710479126669) (lf 15435874400) (lf 112710479126669) (lf 112710479126669)) (lf 12416524455) (lf 114912858284177) (lf 3326269)) (node (lf 7748434236364146507923) (lf 62126769446957) (lf 1794139) (lf 3277175)) (node (lf 50029859659795) (lf 1414163272303001626) (lf 66528037642313) (lf 10940039198)) (node (lf 53330676293663) (lf 15638012103) (lf 1941725) (lf 126456051843126)))) (node (node (node (node (lf 2617319431) (lf 14362001472) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 129207314800843) (lf 3162383)) (node (node (lf 113811198713999) (lf 16241279088) (lf 113811198713999) (lf 113811198713999)) (lf 102816082649227) (lf 1744981) (lf 3408207)) (node (lf 87421443301523) (lf 8929043885775664726162) (lf 14832853205) (lf 117657408552976)) (node (lf 120409073868947) (lf 12685058205) (lf 62129722712141) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 14832771277) (lf 3440927)) (node (lf 97316510998665) (lf 12684992683) (lf 5973401623) (lf 3375457)) (node (lf 6715326495144419672198) (lf 3825655847) (lf 133606435250403) (lf 113259898847256)) (node (lf 6936696433977169445004) (lf 1876173) (lf 134156727894194) (lf 1335408))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 8486285992611741450374) (lf 114363102445710) (lf 3457327)) (node (lf 5570224147) (lf 97318524477583) (lf 66526963769431) (lf 3539307)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 6912794663) (lf 10469531676)) (node (lf 87971601760398) (lf 1035945575462789254) (lf 843831) (lf 11677859886))) (node (node (node (lf 25840603766799) (lf 983136) (lf 25840603766799) (lf 25840603766799)) (lf 11879653513) (lf 114912656949392) (lf 3473729)) (node (lf 117108257235091) (lf 97318524493969) (lf 1558296054712582170) (lf 3449251)) (node (lf 50031738707987) (lf 103916399583387) (lf 128108541542568) (lf 10603724830)) (node (lf 53328528777233) (lf 14027399305) (lf 134156258083004) (lf 12214796342))))) (node (node (node (node (node (lf 286727) (lf 119859250413626) (lf 286727) (lf 286727)) (lf 53330676293649) (lf 1663051) (lf 3293443)) (node (node (lf 43432789794823) (lf 1876080) (lf 43432789794823) (lf 43432789794823)) (lf 1400875) (lf 118211795902611) (lf 3195205)) (node (lf 954862087519273109) (lf 102816619602099) (lf 120410684874907) (lf 3383707)) (node (lf 120407194837147) (lf 102816283967642) (lf 1630362445917470762) (lf 10603986974))) (node (node (node (lf 4764917767) (lf 15704342592) (lf 4764917767) (lf 4764917767)) (lf 434211) (lf 981897982156300426) (lf 3211543)) (node (lf 113810124955783) (lf 8633913991695816810658) (lf 14832804051) (lf 3342675)) (node (lf 118208171548823) (lf 4094074901) (lf 14832803997) (lf 9664593936)) (node (lf 8043618172539944263818) (lf 1441187618644951072) (lf 1067481769849749676) (lf 13825064995))) (node (node (node (lf 92919001391241) (lf 13825253454) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 3195173)) (node (lf 7674566190327676371080) (lf 15906250925) (lf 119311441748119) (lf 3539297)) (node (lf 48929945346057) (lf 101717107957911) (lf 860261) (lf 126454038577176)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 16443662549) (lf 102266258800686))) (node (node (node (lf 13624369291) (lf 14630518874) (lf 13624369291) (lf 13624369291)) (lf 2751782921) (lf 62128917192783) (lf 3473717)) (node (lf 14161191059) (lf 96768768655502) (lf 53332287234073) (lf 3441009)) (node (lf 1269787) (lf 101717107974297) (lf 1044962122311188646) (lf 15369207836)) (node (lf 35736342749213) (lf 5973352521) (lf 8121032761) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 99739700883462732043010058) (lf 3482023)) (node (node (lf 96216999387275) (lf 1876088) (lf 96216999387275) (lf 96216999387275)) (lf 90068884532266470469812234) (lf 120410953375891) (lf 3342661)) (node (lf 30238650343447) (lf 133603213615283) (lf 120410617757850) (lf 10939924496)) (node (lf 120407060603019) (lf 35738222026781) (lf 130307900137643) (lf 10604118046))) (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 6241755211) (lf 3490073)) (node (lf 7600770206283894702214) (lf 7315234859) (lf 16443449557) (lf 3359067)) (node (lf 100615985488019) (lf 16443154611) (lf 53332555800609) (lf 86871619387416)) (node (lf 51129237069837) (lf 811075) (lf 1657386792259289136) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 13825343566) (lf 2885787659) (lf 2885787659)) (lf 127005875314855) (lf 1504246261309030414) (lf 3162407)) (node (lf 7674638256168252833928) (lf 26941189349391) (lf 118761685926038) (lf 3211625)) (node (lf 84628054252200188107210760) (lf 101167352135830) (lf 1908965) (lf 10201530392)) (node (lf 1288047087694561294) (lf 127007083520135) (lf 991335) (lf 117659421818926))) (node (node (node (lf 86321394720907) (lf 14630649946) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 62128917192777) (lf 3506491)) (node (lf 12013756563) (lf 35737416622097) (lf 119311441666201) (lf 3539313)) (node (lf 50029859676187) (lf 1531963) (lf 66528037642343) (lf 133051376877596)) (node (lf 53328528793625) (lf 5973286921) (lf 2007277) (lf 12214599734)))) (node (node (node (node (lf 89070240874630) (lf 12483231802) (lf 89070240874630) (lf 89070240874630)) (lf 319523) (lf 129207314784459) (lf 3211529)) (node (node (lf 113809185431687) (lf 15436021862) (lf 113809185431687) (lf 113809185431687)) (lf 102815948431499) (lf 1089988771796639890) (lf 3293515)) (node (lf 30238650327047) (lf 133602945163411) (lf 53332555816989) (lf 9664200720)) (node (lf 102815008776331) (lf 103916399599773) (lf 129758144315562) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 14832738507) (lf 3522845)) (node (lf 82209907429036952849072140) (lf 4094009357) (lf 1761367) (lf 3539291)) (node (lf 118208171532423) (lf 12685058197) (lf 1585320401054597152) (lf 102264782405656)) (node (lf 121506840682651) (lf 1745097) (lf 134706483585203) (lf 15704342563))) (node (node (node (lf 9597722763) (lf 14362083414) (lf 9597722763) (lf 9597722763)) (lf 127005338427527) (lf 114363102478534) (lf 3326251)) (node (lf 5570207763) (lf 1360112928808026126) (lf 1777753) (lf 3391851)) (node (lf 119307817394313) (lf 1515577) (lf 7047274567) (lf 100066027552796)) (node (lf 720663361889681550) (lf 127008023044231) (lf 942167) (lf 15369355310))) (node (node (node (lf 112711552868493) (lf 15704342624) (lf 112711552868493) (lf 112711552868493)) (lf 11342766217) (lf 114912791199944) (lf 3350935)) (node (lf 1220629) (lf 62126769446953) (lf 51133398212635) (lf 3342711)) (node (lf 32437673615371) (lf 1414163272302936090) (lf 62129453998121) (lf 95668115193886)) (node (lf 35736342732825) (lf 13490512009) (lf 1941693) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 14630469696) (lf 1543626759) (lf 1543626759)) (lf 1368227) (lf 120410416439435) (lf 3457297)) (node (node (lf 96217938911371) (lf 983152) (lf 96217938911371) (lf 96217938911371)) (lf 129205167055019) (lf 5973385299) (lf 3457359)) (node (lf 100615582834835) (lf 8929061900174174208146) (lf 121510733455517) (lf 119856431841296)) (node (lf 120409073868939) (lf 12684992669) (lf 62129722712109) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 983107) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 15906513101) (lf 3473695)) (node (lf 114910844559501) (lf 11611234445) (lf 5839151127) (lf 3440993)) (node (lf 7895918115861830975622) (lf 3825655831) (lf 1053968771944571042) (lf 117657945423896)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 134156727763122) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 8486322021408760414342) (lf 113813011087502) (lf 3506479)) (node (lf 3422773267) (lf 96218744414351) (lf 53332287348761) (lf 3244397)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 128108608643271) (lf 113260167282716)) (node (lf 87421510402190) (lf 1646665) (lf 712759) (lf 133052584837166))) (node (node (node (lf 43432789811215) (lf 15435874405) (lf 43432789811215) (lf 43432789811215)) (lf 15637815465) (lf 1728595) (lf 3506497)) (node (lf 99516339658901) (lf 97318457409704) (lf 1558295504352788506) (lf 3539321)) (node (lf 50031738707979) (lf 102816351084699) (lf 128108407095464) (lf 10603749406)) (node (lf 53330676293661) (lf 15638143177) (lf 3162371) (lf 12482773050))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483035194) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631641) (lf 50033081294923) (lf 3326211)) (node (node (lf 43433863667727) (lf 16241279077) (lf 43433863667727) (lf 43433863667727)) (lf 32438747504683) (lf 133605361361107) (lf 3227973)) (node (lf 1237015) (lf 100617462112403) (lf 120960977617098) (lf 83572547584016)) (node (lf 102814874558611) (lf 1548349) (lf 1630362445917274154) (lf 15369224222))) (node (node (node (lf 4765048839) (lf 917568) (lf 4765048839) (lf 4765048839)) (lf 434217) (lf 1053955576194228362) (lf 3277079)) (node (lf 113811198697607) (lf 8633859947400709554314) (lf 16443416787) (lf 3359063)) (node (lf 100615582834823) (lf 93091568025198314593337364) (lf 14832738461) (lf 133050571571216)) (node (lf 8043618171440365453450) (lf 581699) (lf 1657386792527921232) (lf 13825761358))) (node (node (node (lf 110511187435657) (lf 15369617486) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 1695823) (lf 3260709)) (node (lf 7674638247921714299016) (lf 15906349229) (lf 119311441649815) (lf 3195235)) (node (lf 48932092846103) (lf 101717107859607) (lf 893029) (lf 128653061865496)) (node (lf 1302559) (lf 113812943986823) (lf 16443662517) (lf 11677466670))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 7046766631) (lf 53331750412305) (lf 3359035)) (node (lf 10403111059) (lf 96218677297294) (lf 66526963769369) (lf 3457393)) (node (lf 17044376608787) (lf 101717107875993) (lf 127558852591782) (lf 126454307012636)) (node (lf 53328528793629) (lf 7047094345) (lf 8120901689) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 88521290514584) (lf 120410416455883) (lf 3514795)) (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 133605092909203) (lf 3162439)) (node (lf 47830836387863) (lf 133602810945683) (lf 1810525) (lf 95667175669776)) (node (lf 120409073885339) (lf 11658617006051033448476) (lf 129207851638955) (lf 133051511095326))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 5436448781) (lf 3522841)) (node (lf 7600842263877932630150) (lf 4094042157) (lf 14564368533) (lf 3391835)) (node (lf 118208171532435) (lf 12685090997) (lf 1585320401323098192) (lf 10939990040)) (node (lf 51131384569877) (lf 696393) (lf 1990771) (lf 1335392))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 1504245711217672206) (lf 3211559)) (node (lf 1204243) (lf 1360113478899417126) (lf 972895731106496662) (lf 3309929)) (node (lf 119307817394325) (lf 828762948696850582) (lf 1941733) (lf 86871887822876)) (node (lf 1288046537603203086) (lf 127008023109831) (lf 991319) (lf 119858445107246))) (node (node (node (lf 112710479093899) (lf 14630715482) (lf 112710479093899) (lf 112710479093899)) (lf 7046766601) (lf 62128917192721) (lf 3522875)) (node (lf 14161240211) (lf 62126769446959) (lf 119311374647496) (lf 3178869)) (node (lf 50031738724379) (lf 33539064422427) (lf 62129454243913) (lf 10469965852)) (node (lf 35736342749201) (lf 14027399367) (lf 2007261) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 548928) (lf 1105927) (lf 1105927)) (lf 352291) (lf 120410282221707) (lf 3244301)) (node (node (lf 96217938927759) (lf 15704391786) (lf 96217938927759) (lf 96217938927759)) (lf 129205167038635) (lf 1089990970819895442) (lf 3342667)) (node (lf 47832447049751) (lf 133603213598867) (lf 53332555767837) (lf 9664225296)) (node (lf 120407194820747) (lf 12685107373) (lf 129207784521898) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 15704342595) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 15906480331) (lf 3359007)) (node (lf 82209907429036952849072136) (lf 7315365933) (lf 5973401683) (lf 3244381)) (node (lf 118209782210711) (lf 16443220149) (lf 1859683) (lf 10201071640)) (node (lf 121506572230797) (lf 1876169) (lf 133605898215603) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 127005875298439) (lf 936862535504150670) (lf 3359023)) (node (lf 1812127763) (lf 97318524510375) (lf 53332287348821) (lf 3457387)) (node (lf 119309428072601) (lf 35737953558553) (lf 7047274535) (lf 102265050841116)) (node (lf 87971601793174) (lf 963883583378350214) (lf 942135) (lf 126455514972206))) (node (node (node (lf 918828892453707914) (lf 917600) (lf 918828892453707914) (lf 918828892453707914)) (lf 15637749927) (lf 114912791199888) (lf 3375425)) (node (lf 10182981059645284720658) (lf 62126769446929) (lf 1558296054712647754) (lf 3375481)) (node (lf 50029859659787) (lf 1414162721943142426) (lf 108807751456828358694338600) (lf 100066161770526)) (node (lf 53328528777241) (lf 14564335817) (lf 1810621) (lf 12214730806)))) (node (node (node (node (lf 2617368583) (lf 786496) (lf 2617368583) (lf 2617368583)) (lf 1400995) (lf 129206509461643) (lf 3490065)) (node (node (lf 113810124955787) (lf 16241328242) (lf 113810124955787) (lf 113810124955787)) (lf 129204361715851) (lf 6241853525) (lf 3490127)) (node (lf 118207768879251) (lf 4094074931) (lf 14832853197) (lf 9664462864)) (node (lf 6862900449933387776138) (lf 1441187618913452080) (lf 13429720636300764741676) (lf 524323))) (node (node (node (lf 9740205152083657170950) (lf 117661569302606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1368103) (lf 14027432077) (lf 3490079)) (node (lf 114910844559497) (lf 15906218155) (lf 5839052823) (lf 3473761)) (node (lf 7896026202252887867526) (lf 3691405351) (lf 1089997568963535010) (lf 119856968712216)) (node (lf 8117414157133615939732) (lf 1630279) (lf 133605831098546) (lf 983075))) (node (node (node (lf 11476787339) (lf 14362214486) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 1712209) (lf 3522863)) (node (lf 5570256915) (lf 792729753094504590) (lf 66526426882073) (lf 3342701)) (node (lf 7969822186296669536392) (lf 66524816023605) (lf 127008828350631) (lf 117658213859356)) (node (lf 1318945) (lf 5973286983) (lf 13798705061769037660214) (lf 11677925422))) (node (node (node (lf 43433863553039) (lf 15436914790) (lf 43433863553039) (lf 43433863553039)) (lf 12416524425) (lf 102158438002440724053245970) (lf 3522881)) (node (lf 117108525703317) (lf 97318323159184) (lf 121510733439179) (lf 3187075)) (node (lf 87421711769747) (lf 103366643826858) (lf 1925227) (lf 113260301500446)) (node (lf 35736342700049) (lf 14564270217) (lf 3187075) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 58829979639883) (lf 3350935)) (node (node (lf 81605370723237347941498886) (lf 16242221170) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 58827026571307) (lf 133604958691475) (lf 3260741)) (node (lf 17044108140563) (lf 133602945179827) (lf 120960977617050) (lf 85771570872336)) (node (lf 120407060603027) (lf 35738222026805) (lf 1630361895557480490) (lf 126454441230366))) (node (node (node (lf 9597689991) (lf 16241279040) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 1053962173263995018) (lf 3375385)) (node (lf 113811198828687) (lf 8633913990596238000266) (lf 14295916693) (lf 3539287)) (node (lf 118207768879239) (lf 12416622771) (lf 995415378645057692) (lf 9664659472)) (node (lf 8043618172539877081226) (lf 614467) (lf 1657386792527921200) (lf 14362001443))) (node (node (node (lf 900812294652502150) (lf 126457662455886) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338443943) (lf 1504246261309063238) (lf 3309861)) (node (lf 7674638256168252850316) (lf 15906218125) (lf 118211661586583) (lf 3309923)) (node (lf 48932092846101) (lf 100617327796375) (lf 958565) (lf 10201464856)) (node (lf 1288047087694594070) (lf 127008023060679) (lf 1103514964915290292) (lf 11677491246))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825606697) (lf 62127843434513) (lf 3391803)) (node (lf 12013723795) (lf 1450033) (lf 103972048106303450790821912) (lf 3482023)) (node (lf 17044376608779) (lf 101717040857256) (lf 127008761233574) (lf 128653330300956)) (node (lf 18144022437905) (lf 5436416009) (lf 66527500640313) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 12483166266) (lf 1335435) (lf 1335435)) (lf 88521290514576) (lf 129206509478091) (lf 3547567)) (node (node (lf 87420906365063) (lf 15435956326) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 133605361344659) (lf 3211591)) (node (lf 30238650327059) (lf 102816619585683) (lf 53332555817045) (lf 100065222246416)) (node (lf 102815008776339) (lf 103916399665309) (lf 129758144512202) (lf 10604183582))) (node (node (node (lf 10134610055) (lf 14630469699) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 7315628109) (lf 3375389)) (node (lf 7600842271574514024582) (lf 3288702989) (lf 16443482325) (lf 3473755)) (node (lf 118209782145171) (lf 12416622741) (lf 1585320401323098144) (lf 95667712540696)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 134706483716307) (lf 15435874339))) (node (node (node (lf 2885902347) (lf 13825409102) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 114912858300615) (lf 3309863)) (node (lf 1543675923) (lf 1360113478899417102) (lf 118761685827734) (lf 3342697)) (node (lf 119307280490633) (lf 101167352037526) (lf 2007269) (lf 10940022812)) (node (lf 88521357615255) (lf 118211393151111) (lf 991287) (lf 11677728814))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 114912858316945) (lf 3277117)) (node (lf 14161436819) (lf 62125695688721) (lf 119311240331416) (lf 3252619)) (node (lf 32437673615379) (lf 1414163272303001642) (lf 62129454243881) (lf 10603487262)) (node (lf 53328528793617) (lf 14564270279) (lf 2007229) (lf 15369420854)))) (node (node (node (node (lf 1006706695) (lf 13825065024) (lf 1006706695) (lf 1006706695)) (lf 417827) (lf 129206375243915) (lf 3326221)) (node (node (lf 113810124972175) (lf 15704457322) (lf 113810124972175) (lf 113810124972175)) (lf 129204227498123) (lf 1089990970954113170) (lf 3359055)) (node (lf 84023517546404981246148614) (lf 6863008549520194945170) (lf 12839352759550854397980) (lf 113259361976336)) (node (lf 120409073901723) (lf 12685107357) (lf 1941613) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 917571) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 13758980237) (lf 3408159)) (node (lf 82209907429036952849055752) (lf 11879686315) (lf 5973401671) (lf 3318163)) (node (lf 118209782145159) (lf 1499191) (lf 106994141352965631956762658) (lf 10201096216)) (node (lf 103914654638229) (lf 1745101) (lf 134156727894226) (lf 917539))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 6715398561535624495238) (lf 114363102478478) (lf 3408175)) (node (lf 3422740499) (lf 97318524510351) (lf 53332287348809) (lf 3506539)) (node (lf 119309428007049) (lf 66524816023607) (lf 6913024039) (lf 10469507100)) (node (lf 87971601793166) (lf 1035941177416278150) (lf 843863) (lf 128654538260526))) (node (node (node (lf 1171471) (lf 16241279072) (lf 1171471) (lf 1171471)) (lf 12416589993) (lf 114912791167120) (lf 3440961)) (node (lf 86321931657363) (lf 97318524526737) (lf 1558296054712647706) (lf 3424633)) (node (lf 50031738740763) (lf 103916399648939) (lf 128108608430249) (lf 102265185058846)) (node (lf 35736342732817) (lf 15638077641) (lf 16443482301) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 1876032) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 129207314768011) (lf 3522833)) (node (lf 113811198697611) (lf 129205167022219) (lf 5973385237) (lf 3539279)) (node (lf 87421443301511) (lf 4094107701) (lf 121510733389981) (lf 126453501706256)) (node (lf 8043492070650799079562) (lf 1441187618913452064) (lf 15906726093) (lf 1335360))) (node (node (node (lf 84122371432583) (lf 119860592590926) (lf 84122371432583) (lf 84122371432583)) (lf 56628003282983) (lf 15906611405) (lf 3522847)) (node (lf 114910844690577) (lf 12685025453) (lf 12617969311018801217558) (lf 3490145)) (node (lf 7896026205551422750854) (lf 3691307031) (lf 1089999767986790562) (lf 10201333784)) (node (lf 8117414157133615939724) (lf 98531217821732469624815622) (lf 2007157) (lf 1335416))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 3288670247) (lf 53331750412365) (lf 3162419)) (node (lf 10403094675) (lf 96768768688294) (lf 53332287332377) (lf 3285391)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 127558852821190) (lf 119857237147676)) (node (lf 18144022470681) (lf 7047028807) (lf 8121131097) (lf 102266795671606))) (node (node (node (lf 25840603750411) (lf 15705350250) (lf 25840603750411) (lf 25840603750411)) (lf 15637881001) (lf 120410953392339) (lf 3547567)) (node (lf 954862087250813074) (lf 1466419) (lf 121510733439131) (lf 3219847)) (node (lf 87421711769739) (lf 103366643826842) (lf 59930565173291) (lf 117658348077086)) (node (lf 53328528744465) (lf 15638012041) (lf 3195139) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3a44fc4890991 0x1672450c71d05de 0xbd43e248a38a8a 0xbb438948a585de) (w 0x111a452c8a50e1a 0x21e442788a788c6 0x16cc26548a99136 0x172c44748ab8696)) (q (w 0xeea457c89b115b 0x116420788b187ea 0xfb422b48b388b6 0x175c43048b588b6) (w 0x12340938012916f 0xeec1e084c9099e 0x16aa45cc41d081e 0x172c44788bb914a))) (q (q (w 0x22ec44d48bd8dca 0x1fe245ec6e5117a 0x230644988bf8bb2 0x1f5438f8079059d) (w 0x195446085cb0f0e 0x22942d586e10c22 0x226a462c8af1187 0x1c0c31a48c78bc2)) (q (w 0x71c465c6751193 0x7c40bb83a3119b 0x15ac43387871016 0x23042b588710bce) (w 0x2314463c8c7114a 0xa7c22b845d08de 0x48c009805d053a 0xf3c1e68129023a)))) (q (q (q (w 0x17b428285930506 0x163c2d784cb020a 0x170c1e083bb081e 0x231626985eb0a9e) (w 0x75c0e0846f0421 0x15c09c80ff08ae 0x233e006805d00c2 0xaec221846f118d)) (q (w 0x4b4072837f0542 0x231e08288cf0026 0x2346438856b10f1 0x15ac469c4e50e85) (w 0x235e381867491ab 0x71c46cc8cb0741 0x1db40f881770716 0x2354436878f1026))) (q (q (w 0x1d1a46ac8a511a2 0x236e44d887509ca 0x115c0e0846f11a9 0x174030829f00ae) (w 0x4bc09a80ff0026 0x4142078593118e 0x5dc0e348c791b6 0x1e3c40981f111ab)) (q (w 0x172c3a148dd90da 0x2374470c4e511bf 0x23962e5887891c7 0x18ec47188e790e2) (w 0x2a245ec8bd0c16 0xa7c00948e380ba 0x117446188bd025e 0x41414188e308ae))))) (q (q (q (q (w 0x233c00948bd91b6 0xdfa461c135025a 0x4c15088cf81ca 0x115c221805d00e6) (w 0x230c46388bd08de 0x115a039c40f0b26 0x183c33e48bd88de 0x2302463c3a30cfb)) (q (w 0x21c2470c8e711c2 0x19ea469c89311a6 0x23a631e83a30c1a 0xa74009812f11c1) (w 0x132c28288c500e6 0x164c2c785af0b62 0xf041e783bb081e 0x17b42f5854f079a))) (q (q (w 0x134c2e285c30bde 0x23740b1837e80e7 0x19d43088635038e 0x7c41aa82f50746) (w 0x1fe43c7874b0e4e 0x238637c86f6918b 0x11c447285cb1189 0x4cc2b3845911a6)) (q (w 0x236c01a8137005e 0x103c45c80130776 0x16bc082858f083a 0x1324267848d0b66) (w 0x153c2698073113e 0x1ce2e185ef0bd6 0x7a438e82f50745 0x4cc22c878308e2)))) (q (q (q (w 0x5dc40248e5805e 0x1e0c1bf81e9038e 0x2394009812d01ca 0x106420788630776) (w 0x13ba475c105083a 0x114c2d784c907ea 0x23b62e185eb0b1e 0x1faa37dc60f0df5)) (q (w 0x2394009812f0b9e 0x103c1dd841d06c2 0x14e42af48e58a9e 0x21d42b488d111df) (w 0xbc246801291a3 0xfec22c84c9099e 0x229416748f187ee 0x4c05280930f9e))) (q (q (w 0x1344459848d00ee 0x164414188e5099e 0x184432a88750bd6 0x1bdc30486770dea) (w 0xd842df88d10bd2 0x170c43c80730e7e 0x2396476841d0a9e 0x16bc2d888eb09a1)) (q (w 0x182431a867711ca 0x17a437a86f70c22 0x153c39f836111da 0x1cc2e185ef0b7e) (w 0x1bd6468887910ea 0x4c207805d0b25 0x22cc08e81270776 0x234626484d109d6)))))) (q (q (q (q (q (w 0x22e4472c4eb0775 0x23442d7858f081e 0x22e62e185eb0a9e 0x1f52468c7030ca9) (w 0x1bdc16785e90ad6 0x19dc30886090caa 0x8041b083a30cea 0x42c46248df91be)) (q (w 0x237c3fc878f0e96 0xc41a888af114a 0x1dc05280930146 0x16fc2a788b30986) (w 0x23ae0f8853291bf 0x1c242b582f50b55 0x1aec37188eb0f0e 0x15ac1b085e88dc7))) (q (q (w 0x202a479c7870e56 0xdfc2e5886702ee 0x184431a81c702c6 0x23cc0f888eb0d72) (w 0x231437186090dee 0x100422e8471115e 0x41401481370266 0x16cc00988df099e)) (q (w 0x1cc2f785bf091a 0x23c42af84190dea 0x153c2e1840f0776 0xa0c45c88ed083a) (w 0x4a014c5eb0b22 0x16f445980e7005e 0x153c01484c909a2 0x22e4476841d0b86)))) (q (q (q (w 0x182646486b88053 0x1bd647586e38396 0x1bde3a187870402 0x226a45fc5cb117d) (w 0x173c3f848c58b96 0x4bc45fc8bf1126 0x1344459802f0026 0xa429c85af0992)) (q (w 0x153c45c88ed083a 0x182447540298b86 0x1992459c78f11ba 0x11b438f46658e06) (w 0x11b438448b9911e 0x1adc32348df8f16 0xebc476c2270d12 0x23d61e688be91e7))) (q (q (w 0xd2a47bc5d90fe9 0x4c097835104e2 0x23e614a829f0476 0x9c411d829104b1) (w 0x1c7a47dc3510696 0x1f543c386f700f2 0x117423788b30b96 0x4c02e829d08ae)) (q (w 0x41409488c3025e 0x17bc47a88f911f6 0x17ac2c983cf079a 0xeec20785ed0a0a) (w 0x21c237bc54f0782 0x1bdc47348b38b96 0x103c2c785af0b62 0xa41e683c10776))))) (q (q (q (q (w 0x170c2f5854f00e6 0x8842c840298b8a 0xc4c0094073843a 0x1164148803104ae) (w 0x157c13a83f70476 0x216437bc3c30ace 0x21842e288c38b96 0x1cc014841d0b22)) (q (w 0x17ac2c7840f0776 0x17a247cc54f0b86 0xb4c1a9865d0df6 0x1dc3e582570696) (w 0xfdc11d84590522 0x157c11e82750ad2 0x16fc2a783c30ace 0x172c42c45bf8506))) (q (q (w 0x2407485bf0df7 0x171447c85bd0922 0x103c1dd859110c2 0x163c20c854f0b86) (w 0x16fe2f580730052 0xe8c46bc8d70ca9 0x1f2c47cc2ed05a6 0xa4403b81dd06a6)) (q (w 0x8ec22c815b02ba 0x8f413a83f707fe 0x21641e185670abe 0x124407180e90b96) (w 0xa0c42e88610b8a 0x170c20783bb0b22 0xa42c784190a9e 0x16f247dc5eb00e6)))) (q (q (q (w 0x139439d88fb1186 0x103c1dd85bf09a6 0x153c2c78591083a 0x214c43085c50b86) (w 0x16fe2f580730052 0x1bea461c4190a09 0xa443085bf0a72 0xd2a014c5eb00e6)) (q (w 0xfdc2bd45bf86a6 0x159c2af84530496 0x153c2e5888d079a 0x9d42bd46fb912e) (w 0x1bec2e787f291f7 0x1bee014885b112e 0x116247ec4890a09 0x17c00948ff805e))) (q (q (w 0x10c44584901805e 0x2404482c4591207 0x241e26484d101ce 0xf34484c5cb1119) (w 0x170c2a785bd120e 0xa442d88970f6a 0x104400949078df6 0x242e1e083cf0776)) (q (w 0x116401885671211 0x1ed420884310026 0x243e38186e0921b 0x11641fb855f1211) (w 0x243421383bb00be 0x241c244848d1216 0x1ed42e1854f0df6 0x1bee014885b112e))))))) (q (q (q (q (q (q (w 0x13bc28383b1084d 0x17c480811d01ca 0x1344264890308b2 0x1e2410186f49203) (w 0x13bc23781230e42 0x1dc22e83f50776 0x414480845b08a6 0xf3426484d109a6)) (q (w 0x216c37d853b0b5e 0x153c01487b510e6 0xeea014c5c30bda 0xd2a37ac46f08e2) (w 0xd4237dc11b0626 0x1ed618985bd0aba 0xa4480c5cd112d 0x116c45a83d8920f))) (q (q (w 0x163c02e85391213 0x242e003841d0b26 0xd44460c5cd1181 0xeec207858f0b62) (w 0xf441e28039006e 0x242c00985c30a9e 0x24362f580730966 0x1b6a31fc60f0c7d)) (q (w 0xebc2ce86850dde 0x1876360861c8b3b 0xa6c17249118dd2 0x24562eb88929227) (w 0xc441a549178052 0x14142d7858e9233 0x246e2f685eb0832 0xdf248ec8d10dc1)))) (q (q (q (w 0x173448b491f8622 0x1bdc2bd49178052 0x159c2c885bd04ea 0x124448b85390abe) (w 0x17142e1854f121a 0x241c485891b00e6 0x24362f580290966 0x1da248bc2ed0745)) (q (w 0x1f7248dc86b0a26 0x7742e6889b11f2 0xd2c1a9836902b6 0x1164148807704ae) (w 0x8f407480e30476 0x9d41fb83ff07f6 0x1bdc2af85670b7a 0x163c20783bb0786))) (q (q (w 0x17142e1854f0a72 0x17ac259890b00e6 0x224a039c2830012 0x18ea039c0730b9a) (w 0x1da2071c6590dce 0x3940eb46f78716 0x63c1bf48f983b2 0x175c039490b862a)) (q (w 0x202c2e5881280e7 0x24562e689149243 0x21e2491c5cd1135 0x4141a549258b9a) (w 0x24a62eb880a924f 0x1cc2c885391229 0x241c2f58029121a 0x1ce2e688288053))))) (q (q (q (q (w 0x172c41049078052 0xf04478855f121b 0x103c1dd89071032 0x17ac2a7858f083a) (w 0x208c3cf88290b86 0x14e448648f18052 0xa4411882911e2 0x23c609384ce8053)) (q (w 0x241e2e585cd10b1 0x22de48388b71125 0x7c448ac1770391 0x1f742e687ca9257) (w 0x17342ed87f8925b 0x21842e787e6925f 0x241422d4931925e 0x159413f8348920b))) (q (q (w 0x15ac45d49338496 0x24d614482ce9177 0x24de0f881ed0e39 0xe8c29985e70b55) (w 0x179e33a86b90dc2 0x4a49cc2530ac9 0x197a49dc21f062a 0x89c18086410dfa)) (q (w 0x24f609a81da8cbf 0x24fe1f683f5099d 0x72a4a0c0e30391 0x19d24a1c1eb0216) (w 0x128448149458cca 0x25261288560928f 0x252e1d088cb0395 0x7524a6c39706fd)))) (q (q (q (w 0x253e3b987cb0246 0x75409081230fcd 0x254e05381d692a3 0x1f924aac7a90025) (w 0x4a4abc7c1014e 0x25663e087970136 0x1afa4adc36502b1 0x257e33d895d8d82)) (q (w 0x258e1d089618a62 0x1a7234dc6e70d35 0x259632d869d8d82 0x14c24b3c2d10896) (w 0x1c0c35549698c12 0x19aa4b5c6b90d57 0x1c04333496d8c1a 0x1ac24b8c63712df))) (q (q (w 0x1eac009496d92da 0x1e7e3cf80128f57 0x4a3d6c7ad0025 0x1b7c322479b8f36) (w 0x3d607a82270c42 0x1422310c3cd08a5 0x23924b9c51d081a 0x257c1d048e589d2)) (q (w 0x1966305865892eb 0xb424bbc67905a2 0x682308c6110caa 0x25520d0c1a3001a) (w 0x1c0c35241a38246 0x18d648786348cab 0x1a962d5860f0dd5 0x25e642785cf0fc9)))))) (q (q (q (q (q (w 0x25ee40c85db0fc1 0x4a4bec5db0efd 0x183c32e47978f2e 0x260614782e092ff) (w 0x20643f3835710c1 0x261612883509307 0x1fe24c3c51d0775 0x26263f587e709b2)) (q (w 0x18f24c5c6550d71 0x2494429460d8c1a 0x263604e81d68c7b 0x8ea4c7c0a705c1) (w 0xeba3d4c8570f52 0x173440949918d02 0x17343c749939002 0x1e3a4cbc77f132b))) (q (q (w 0x19224ccc7750b9e 0x23b2303c2270c0e 0xb92324c3af0642 0x3ac1a0801300b6) (w 0xd06146838106fa 0x75a476c41b0a11 0x4640ea499b8136 0x16e24cfc18f133b)) (q (w 0x268e2a489a18a9e 0x26961bf806106f9 0x1ae24d3c05d0705 0x65c0ed49a991a2) (w 0x26b624584ca9357 0x1f224d7c09d0f3d 0xd424d8c09d0136 0xb7a4d9c21b043e)))) (q (q (q (w 0x26c0ed49b58536 0x26bc40b49b78326 0x26e614d8592935f 0x209a4ddc0a703b5) (w 0x20a24dec8290b92 0x21e24dfc7e10b9e 0x270e3f589c18b9e 0x271640c85d3104d)) (q (w 0xe824e3c5390b21 0x6440ea49c992ee 0x273638186969397 0x274622589cf8d72) (w 0x16f24e9c7010d59 0x1a6c31d49d58a72 0x2a24ecc44b13af 0x276e22c845300be))) (q (q (w 0x15924eec41b0a09 0x94417249df84a2 0x115c1ec806513c3 0x1d924f1c09f08b2) (w 0x20424f2c80b0716 0x72a4f3c76b0716 0x1e4c00949e991d2 0x26ce4d9801293d7)) (q (w 0x16da3d2c7a50025 0xb824f6c5490a9e 0x38c0e549ef8532 0x120c26549f185a2) (w 0x86c12c49f389d2 0x1e1c0b4876484b3 0xc3c1a549f59016 0x10c423c49f78236))))) (q (q (q (q (w 0x27e622c845b07ea 0x16ac4fdc60b0dc9 0x1f2c26c87dc93fb 0xecc1db847893ff) (w 0x1b4638186d09403 0xe8a501c3d108b1 0x25dc1d14a0585d6 0x282648e85a6940f)) (q (w 0x282e02b805d0181 0x48c506c20503a9 0x142c2198424941f 0xc3c1bf4a118a0e) (w 0x28560be81d49427 0x4a50bc27f0801 0xdfa50cc133025a 0xdc250dc327065a))) (q (q (w 0x17ea50ec39f128a 0x89c00286410dfa 0xb3c46b83a0943f 0x17f42fd80049443) (w 0x17f601b84588bf7 0xa9a511c1910f59 0x1c0432b4a25856e 0x1d2a333c667144f)) (q (w 0xe7a514c35506ae 0x25141b94a2b928a 0x204c14487dc928b 0x1f041ab87c4945b) (w 0x28c60328382945f 0x14f2307c60f0cd9 0x76229ec2210a92 0x18c2ca466d8146)))) (q (q (q (w 0x106422d4a3380c2 0x17402f8594946b 0x243e4878696946f 0xb82305c60b0cf1) (w 0x182c3724a398536 0x1b9628c89868c17 0x282416749878a0a 0x28ee0cc85069413)) (q (w 0x28f633486e70da9 0x28fe15c82bf05c1 0xdca520c26f05c1 0x1b4a51ec585147a) (w 0x24741674a438e02 0x1b4e51386d2923b 0x1a82513c1970705 0x1c8a340c6810dfa))) (q (q (w 0xbb4350c7d905d6 0x22943504a458592 0xd661ac88288d43 0x142a523c33106d1) (w 0xf3422d4a498912 0xd401c84d09497 0x293e25483ba949b 0x294621c893f0996)) (q (w 0x26ba529c0a708ad 0xbf24d7c8170146 0x251c2674a55846a 0x295e1e784d0928f) (w 0x16a252cc22f06d1 0x29c22d491d923a 0x1976352865c94b7 0xd2c352c27104b1)))))))) (q (q (q (q (q (q (q (w 0x4a52fc35114bb 0x8a4009472d8e5a 0x298604481d68453 0xe0a531c31106a1) (w 0x183c1b84a658622 0x14ee2a4853a94cf 0x14ca4bac9750a5d 0x18c22d4a6988da)) (q (w 0x29b636086e894d7 0x1422537c4890995 0x23c2538c51d0826 0x12bc2db48f191ca) (w 0x29d620c845294e7 0x29de26883ef0995 0x29e60e386090a5d 0x292428281630a1a))) (q (q (w 0x10cc2834a7b8912 0xc442de4a7d8a16 0x2a06380863694ff 0x2a0e1fb83ed0ac9) (w 0xdca542c5390b6d 0x18c212497192e2 0x171a212c5070a0a 0xdfa543c32b0b66)) (q (w 0x273c2964a89832e 0x11a545c4630892 0x1ab2546c02d07e6 0x13e446a86ad9502) (w 0x5ac27c4a8182ee 0x1b9c3574a8f880e 0x161c27a86d58daa 0xcd41be4a91880e)))) (q (q (q (w 0x18242994a938656 0x119454bc1c9152b 0x5a40e34a9980f6 0x2a7610388f89537) (w 0x16ea54fc3cd09a1 0x29041724aa18052 0x18c02d84569483 0x2a964b5852e9547)) (q (w 0xc443e14aa789ee 0x2aae2cf858e9553 0x25c556c20903b1 0x1afe53686be955f) (w 0x742536c3110b71 0x111a558c0890412 0x1d42559c533139e 0x2a540e34ab58a26))) (q (q (w 0x2ae623185a4956f 0x7d43b9817f0ea1 0xa7c5324abb83d6 0x2afe2e587d4957b) (w 0x170c2db4ac18fba 0x14ca562c5391587 0x9bc12c446188c2 0x2b260f5872e958f)) (q (w 0x924565c365069d 0x1a2e34583ae959b 0x14c2567c1290e5d 0x115c35c8ad188ba) (w 0x182630481c695a7 0x132a56ac1dd03ad 0x114a56bc4c9006e 0x116a56cc4570066))))) (q (q (q (q (w 0x2b6e52b83cf005e 0x2b762d286bf0a59 0x2b0256fc90f0b49 0xf5c2644ac5958a) (w 0x25c3b94ae195ae 0x118c2d44ae38e1a 0x2b9e2cf83ba95cb 0x14c2574c7d3158a)) (q (w 0x7c43b94aeb92d6 0x2bbe13b834e95db 0x1582578c0e90695 0x1a141d74af38496) (w 0x2bd63e98ae68d0b 0x157c2b0803907a9 0x2be61e8856695ef 0x2ba457a84811259))) (q (q (w 0x157c47d856695d3 0x2bd62b485a491f7 0x474564cac90ee5 0x2bee3c980131432) (w 0x13e257ec17706e9 0x4a42774aff82ee 0xeba580c4c909a2 0x80c57146898d12)) (q (w 0x4743974ae383e2 0x2c0e26984e50996 0x7640be808f0025 0x1d44386817f1432) (w 0x7ec101894f0ee6 0x12cc3c981dd03e2 0x2c164e785309433 0x2c2603d8b078892)))) (q (q (q (w 0x14ca340c681075d 0x1b0435849d193a2 0x2c2e0cd850a8d63 0x108a258c0fd0961) (w 0x2c362c8858f00ca 0x1f145178361159d 0x2b3e22e85aa945f 0xa82587c0e703a9)) (q (w 0x1322588c3770572 0x70455a4b13879a 0x2c0c07580e10a5a 0x1ae449683d30026) (w 0xef445386970e06 0x1f4c3c987dd11f6 0x2c443e487d908c6 0x10dc3e687930b7a))) (q (q (w 0xeec2098433081e 0x100c3e987cf158a 0x271c29c858f00ca 0x72234bcae91582) (w 0xef4225470380f6 0x2ad61aa83a28f27 0x276603d89d90391 0xc6a29dc2210a75)) (q (w 0x86c12b431b843e 0x171e2a785c684af 0xc6229fc2210a7d 0x8741504319843e) (w 0xa8e10e82a28543 0xa92153c21d054d 0x86c12d42a5843a 0xc5e10f831684b7)))))) (q (q (q (q (q (w 0x15e22d1c54d0b45 0x152c2bd45798a96 0x289610e8a248af7 0x1702543c54f150d) (w 0xe941df45478a8e 0x102e1d3840a877f 0x15d2145c2150515 0x85c18045758a86)) (q (w 0x11f61d4847c8603 0x14da121c2130485 0x4744f942198432 0x17060928acc8a6f) (w 0xd0232fc2170cbd 0x180c00243418456 0x181630280048c07 0x122ffc5ff0009))) (q (q (w 0x190411340058c02 0x190632182268c03 0x89a321c645044d 0x198c19242278c8e) (w 0x191634183ae864b 0x17721d7c687075d 0x1bcc2ee46478de2 0x18c638086308bbb)) (q (w 0x186a314c6f90c51 0x1b04315461b8dce 0x187e33f861e8c57 0x18ca316c67f0c59) (w 0x1bf434646338cfe 0x186637e86188cc7 0x1b12325c6fd0c95 0x1bfc2ff467f8dfe)))) (q (q (q (w 0x190637f86408bff 0x1a12322c6ff0c89 0x1b7c00246838dde 0x190e36f8642800b) (w 0x1a4a1d7c6df075d 0x1adc30146858d6e 0x1a1e35b86888c07 0x194230bc6730c2d)) (q (w 0x19cc32946518ce6 0x19c633986708ca7 0x4a302c6730c09 0x8b4009421b8436) (w 0x8861108012845b 0x4a10ec21d0025 0x8ac009421f843e 0x19ce3d080128457))) (q (q (w 0x4a344c7710025 0x1eec009468d8f62 0x1ade3dc80128d27 0x4a360c74f0025) (w 0x1c2c00946c58f7e 0x2e005823a8027 0x8ea007c00f0475 0xeac10c40118022)) (q (w 0x152429f42198a82 0x14fe2528a868477 0x278a36fc43b0b45 0x7bc54c46e7800e) (w 0x1bc612a83168ddf 0x27aa379c9d30d31 0xac12c46f982fe 0x3c005821e8dfb))))) (q (q (q (q (w 0x1c061c5839e8dff 0x297a385c0610549 0xa923a7c00901d2 0x1dc61c1837f0572) (w 0x16a23d0c00d01da 0x105428447b18c16 0x1eee2518a728f73 0x12962dc84a50b79)) (q (w 0x11343dfc9d70391 0x27ce02f842693c7 0x13ea539c45908a6 0x6041bf4a878d5a) (w 0x2b061de88fa9533 0x2b16098812b0441 0x2a7a566c9fb0b51 0x3bc2484b0388f6))) (q (q (w 0x1ec63d883a09623 0x100c20386210f91 0xe140b181be962b 0x4400589ea962f) (w 0x11ec2dd4b19801e 0x1efc2244b1b85fe 0x2c7600481a48f7f 0x2c7e03d84670f7d)) (q (w 0x2c86189812b0695 0x1602591c2ff0b7d 0x4dc4f54b259486 0xf4c2684b27825e) (w 0x2cae1de84469653 0x1a62596c67d073d 0x1ab427b4b25964a 0x2cc634d844c965f)))) (q (q (q (w 0x133a599c8cb073d 0xc410d4b35820a 0x249e17f8926966f 0x142259cc08f03b1) (w 0x3944f54b3b832e 0x27aa59ec4cb15ae 0x141428380e500c6 0x27aa59fc4cb15ae)) (q (w 0x14225a0c1950322 0x132a5a1c40302c6 0x182c2d54b4588f6 0x3bc3a74b478746) (w 0x2d2601984d08e9f 0x1a8c1df83ad08f9 0x13406e86050d22 0x229c27a84f9003e))) (q (q (w 0x2c663e98b18875b 0x11f25a5c1fb12e9 0x101c27a46818d02 0xefa5a7c47b169b) (w 0x11244538b51803e 0x17243ee4b5388c6 0x7c302869096ab 0x2d6609184ca96af)) (q (w 0x2d6e29185250775 0x11ec2c7840309e9 0x2d4a5aec6970a72 0x101c2e585e115be) (w 0x13842cb8ae90fae 0x19f434f4adf89b2 0x170c24084b096bf 0x1a4406e86048963))))))) (q (q (q (q (q (q (w 0x13e406ec04f003e 0x2a2c5a988a709ea 0x1f5c2b884070b0a 0x1f1c2cb8ae915ba) (w 0x2c925b0c4630f22 0x1a3c3638b530432 0x2aca363c6450d0e 0x92c5654b25880e)) (q (w 0x111c3478b509597 0x138429486450892 0x2d8e100839e96a7 0x179a5b2ca190e5d) (w 0x1cbc10587c5114a 0x14cc28984e50ea2 0x13225b3c1dd0a62 0x13d45b4c3bd08f6))) (q (q (w 0x3a424a4b6b914e 0x13da5b6c4cf0992 0x8045b24b6f88f6 0x14e41e3855e96cb) (w 0x2dce1d88b0c96e3 0x2d745bac4070fad 0x133c1de83c7088e 0x1f042d281290b2e)) (q (w 0x172c2e785e10faa 0x1af44e686ab13f6 0x1f125bbc4d30d72 0x118c5bb85311432) (w 0x2d543ed89ff0fb2 0x28663ee84e50e5e 0xd2a5bbc123099d 0x2d442234b7986c6)))) (q (q (q (w 0x229c06e8b518892 0x161454584f509f2 0x15a447787d7080e 0x2d8456e83db078e) (w 0x118c3c887c70b2e 0x2dcc5ae40dd8faa 0x2a2a56ec4f10a72 0x2b743eb8407075a)) (q (w 0x273435586d101ba 0x24b42e686b90faa 0x1f1c231852d0b96 0x1f6c3ee84450f22) (w 0x1f1206eca1916aa 0x3743ec43ad96ca 0x1e4629c858e81bb 0x2d4c20184070fae))) (q (q (w 0x14443e387d10faa 0x133a50cc4d90a1e 0x134c56f8add878e 0x1384322868f0a52) (w 0x143c28887c70fa2 0x2c5c27d4adf8faa 0x229423d839f00e2 0x1f4c1dd84cb0f8a)) (q (w 0x139439784b10a56 0x144c3a887db0a1a 0x101c56e87d909a6 0x16942d582b11146) (w 0x274c35e86e116ce 0x1a6434d89cd0cfa 0x1f6456f8a190d3e 0x1b6c3ed852909a6))))) (q (q (q (q (w 0x1f1c3e884e10d06 0x4a43ea850f0a22 0x173c2f285e10f82 0x27fc272872f0b96) (w 0xac606e8b550fba 0x101c3eb8b7115d1 0x15c4322868f16a2 0x1f442cb85a50ad2)) (q (w 0x14ae3ea84b30f8e 0x100c1d88ac1114d 0x111429c858f161a 0x14ac5a88b750db7) (w 0x13c43ee87d30faa 0x1a3c3ec84630966 0x14ae3e387d10c8a 0x28662e184810b6d))) (q (q (w 0x2bd2560c129099d 0x1f5c4e688ef0dc2 0x1f543ed86c716a2 0x1f44322868f08c6) (w 0x17142dc4adf8f8e 0x2c6458bc30715eb 0x14e447785a10aee 0xf1c56f84070fae)) (q (w 0x165c3ea87db07b6 0x25741d6853295bf 0x1b1c2b885a50dd2 0x2b7c57487d7080e) (w 0x1f6c3e387d10b2e 0x374287851116aa 0x173449685cb0562 0x118c3ee85cf0f82)))) (q (q (q (w 0x27ec29545a58fb2 0x14cc35c86bd139a 0x1f6423183db075a 0x28bc125834e8a57) (w 0xe641cf8b1906a6 0x1b1e3e283850736 0x170c374c5af1601 0xef447d86c70bf2)) (q (w 0x1b6c3eb84071566 0x1b0c35c867d139a 0x169429583ad0a66 0x1f543e087d908c6) (w 0xac42e585cf125a 0x144428785130ea2 0x2d543ed80dd0a1a 0x3763ee87d309e2))) (q (q (w 0x17c04780e913d5 0x75c283850903aa 0x14ae0fd87c48563 0x145e34186b50a2d) (w 0x2b222d2c4370185 0x1ad657d8133024e 0x30a36dc1371651 0xd3421b815502ae)) (q (w 0x1c34481842509de 0x12ac29c83ef0aba 0x16ec2de84d10dde 0x3ac0978773015e) (w 0x2cf436d89eb1682 0x1414283816300c6 0x1f543e087db0912 0x1f4c2e585cf0b92)))))) (q (q (q (q (q (w 0x24b428687dd088a 0x16020abc0dd0f9a 0x2cfa1a6c42f0856 0x17243ed45818912) (w 0x24b40ab84d30b02 0x3743e687dd0a1a 0x1b3e30386ce82af 0x14ba3e8c3c70991)) (q (w 0x1322481c39f12be 0x1a5c1e388ef07f6 0x100c5958b008d2f 0x109428283b1076e) (w 0x1945324a2f888a 0x2a6c53d81630f86 0x1dcc4f581eb038e 0x41409a812f0e5e))) (q (q (w 0x1d4426484d111ca 0x1b9428e8521078e 0x18fc4e68697145e 0x118c29686c30d72) (w 0x1f6c24486db0fb2 0x173c2e487d50f82 0x1f743e9892d0b96 0x55e0ab80dd0f9a)) (q (w 0x29223e1c3c70dc9 0x4a45374a2f8316 0x173c2e487c10fb6 0x134c4ff84e50e5e) (w 0x1f7406e87cd02ae 0x66c20f850881bb 0x159c1f8856082af 0x2b7e1c58b4a9593)))) (q (q (q (w 0x14e43c884331619 0x2bee1e984ce95d3 0xe0c1c083290631 0x2ca64b481c68633) (w 0x2cae2e2830b0b71 0xa7c59ec1890701 0x2d0607b80f0967f 0x2d4e211800d0921)) (q (w 0x2db23d0c0ef0f41 0xd225aec3b3078e 0x2cbc0e34b618622 0x37606e87ce965f) (w 0x2d9628f851b0775 0x1c325b3c13315f5 0x1ad4397808903fe 0x1dcc0ea894f03ae))) (q (q (w 0x133a4a7c1dd0f96 0x243c2d44b718792 0x60c10382b096e7 0x157c01c82568563) (w 0xc9c18d4b758ac2 0x9545bdc351069e 0xd4c1d14b7d8262 0x133c03b879296ff)) (q (w 0x4dc57d4b8183b6 0x12a421c88b09707 0x2d40a181ca9163 0x2e160c385068287) (w 0xd42555c4131555 0x10c0af4b87861e 0x2e2e4b684f69713 0x2c661cc839b1631))))) (q (q (q (q (w 0x161a5c6c48f0b79 0x257c2994b8f86da 0x27343558b6a9723 0x2e4e08581c696d7) (w 0xeea5cac95d0a65 0xc441bf4b978872 0x2e6e0cb83809733 0x16e25cec06f0181)) (q (w 0x75a588c5b71622 0x157a5cfc097040e 0x1ad40ec4ba1879a 0x253c3868abb012e) (w 0x7740f581ff0ee6 0x253e25088c28d6b 0xeea35ac4b30d69 0xaf41504abb881e))) (q (q (w 0xf3c47f84ce9747 0x2e96046845a91ff 0x2e9e049808d13d5 0x16a25d4c33506fd) (w 0x2d942844bab8d7e 0x7360bb81cc975b 0x16545d7c05d08ad 0x12a44a74bb1883a)) (q (w 0x2ec447f89ea929f 0x3e607c80f09763 0x149a5d9c47b09a1 0xbcc3034bb58766) (w 0x2ee61d18bb785e2 0x115a5aacb550fb5 0x2bb43e24bbb8806 0x2ef6018825695db)))) (q (q (q (w 0x29ea5dfc433149d 0x1cbc20d87730d6a 0x1f240948b27026a 0x2ec253dc10501ba) (w 0x23ec24683f707f6 0x1f4c29c869711de 0x2c9c5814697879a 0x116458a805f09ea)) (q (w 0x16ea581c3cd0c42 0x170c35a88d51552 0x4d4580872f0ee6 0x2a7c1fa81050252) (w 0x1ad61e687cf1626 0x22941d185e3159d 0x100c3e2845b174e 0x11ec24684f5075a))) (q (q (w 0x1aac4fd8b030d6a 0x1ae435e867d0c7e 0xf345aa87cf0d86 0x173c3e080dd0f92) (w 0x2aa41d6852e9553 0x173c3e043ad8f9e 0x2a7c53dca7b1553 0x1f5c1d687cd0912)) (q (w 0x1f743ec87cf0d2e 0x24b406e87c916aa 0x23521d6c7dd157e 0x107422b47d78c7e) (w 0x123409784ca959f 0x2c561e68ac09607 0x172c2e787d50f82 0x27fc3eac4e50e5e))))))))) (q (q (q (q (q (q (q (q (w 0x27fe06e87c909a6 0x1f7245ec40f1179 0xeb63e783ad13fe 0x2e824ffc40f08a5) (w 0x132a593cb130b5e 0x231c3614ba7891a 0x18844f98458918f 0x18c0eb49f3879a)) (q (w 0xc541c14bb188b6 0x14ec50c83ba9783 0x2f1626c85329787 0x2e125e3c25515f1) (w 0xf442b24b85891e 0x11c44524bc984aa 0x2f3625084949797 0xf3426780e91625))) (q (q (w 0x3b40728a9e979f 0x157c1fd88fa97a3 0x2f5602d845a97a7 0x18825ebc43b0775) (w 0x2c642fc843b086a 0x23ec58085b51266 0xf343e983b1076e 0xeec5e585a89633)) (q (w 0x1ad42fc84810b2e 0x19f431f89fb0d8e 0x117429986c30d7a 0x14343e98b1913e6) (w 0xeb43e685130ea2 0x1a5c3ec87dd0f9e 0x1ad606e87c916aa 0x2c9a363c6e911f5)))) (q (q (q (w 0xec44f983f507ee 0x1f4c35a85c30d8e 0x1f245aa8697079a 0x1a5e3ee8aa901ba) (w 0x1f2434b84d30fa9 0x24b43ee87cf01ba 0x2ada34bc7dd157e 0x1dcc22c86b588ba)) (q (w 0x4144f58133005e 0x58c1e68a9f17a2 0xf0453d84d08d8f 0x1b1c29d8a1909de) (w 0x230c3ee840d11ca 0x134c28289dd0a0e 0x1f3c3e985810912 0x1a5c5aa83ad0a1a))) (q (q (w 0x160649680dd0f92 0x29a434bc6bf0b55 0x23945bb46bf88da 0x15ac2d546c7879a) (w 0x2e7c08f86f88dd3 0x1cbc3b98aaf153a 0x1f141008ae303e2 0x16041d685130ea2)) (q (w 0x37606e87c90f9e 0x1be638682030f89 0x1f3c3e6858101ba 0x1d441588aec81bb) (w 0x14342c080dd0a56 0x1f3c37c87cf075a 0x24ec1bf40dd8b02 0xeb609581d48563))))) (q (q (q (q (w 0x29a2295c96d06e5 0x14ca2c0c46d1756 0x4840ec46978d2e 0x1c3604b81d88df3) (w 0x1cbe1fd827b0af5 0x16aa3e4c16d09ed 0x129c08047cd8ad2 0x1f4e29c88fa8f9f)) (q (w 0x1f5601a80e90435 0x1fc23ecc13303b5 0xf3c26746e98dd2 0x1fc42eb87e6925b) (w 0x25b622c83d1079e 0xb9c17682e30f81 0x75c0bf879693d7 0x2243cb4a7b953a))) (q (q (w 0x1dd43988a7b0232 0x7c4100870f0ea6 0x2a760ee820303f6 0xe02554c4630fe9) (w 0x292428380650bea 0x1f044ac82e0957f 0x24c2571c2e705da 0x231c29948f591ea)) (q (w 0x1cc422e8aed86c2 0x24c445f86c713e6 0x1fd2363c7ef0ff2 0x106c20e86c715c6) (w 0x1b1e3cb80650822 0x27436388f508b5 0x178c3fc46c78f2e 0x1fe258cc3a30b56)))) (q (q (q (w 0x2d561cf8b2786c2 0x1f7c3a987310716 0x75c14c82070412 0x17403087c10e1e) (w 0x2c6457182ed05ea 0x1b0c35e867d13f6 0x1f943cb84630a66 0x2b8e3fa86c78d8e)) (q (w 0x127c19080d301e9 0x13dc13382af028e 0xe7c1d081b1035e 0x1ae433e86330d56) (w 0x1f92069c38b0d86 0x117455180f59552 0x144c57180d30a62 0x6543a987df0fd2))) (q (q (w 0x1e540b1817f0326 0x26220a3c7970fda 0x1aac27b847b16b2 0x127c324432189a6) (w 0x6bc13382af085a 0xe7c1d081af8362 0x5b419086750c5e 0xf8c3f687950fc6)) (q (w 0x76408f8a7a8363 0x1e5c54e8a14855f 0x1cc41578089011e 0x80438787530eea) (w 0x77410181fb03e2 0xc860be8796855f 0x1d4a216c2ef0fe9 0x7740fc81d502fa)))))) (q (q (q (q (q (w 0xd7c18f8226893f 0xe8c2d48603056a 0x27ec02880250742 0xb4422584490cfa) (w 0x273436186bd059e 0x118c2f3853311a2 0x1fb43ca87e30fca 0x6450f402585da)) (q (w 0x2d41af831f0096 0xaac1d083a30166 0xb3c168867d0c3e 0x160453488d10d86) (w 0x1c3c23682ed0bce 0x1f841578025012e 0x1e543f187f90fea 0x9606680770fda))) (q (q (w 0x2f3c025c5d10fe1 0x3400482c9015a 0x134c265848d0fee 0x9449787e7025a) (w 0x18be27287f880a3 0x144319c2090e62 0x134c26580ed03aa 0x24bc3f3812d004a)) (q (w 0x48c39840258fd6 0x134c2728b8100a3 0x1fd42f386c7139a 0x24bc3f382af0ff2) (w 0x1f94232842d00b6 0x22438787eb013a 0x963f080250f2e 0x18043318559077d)))) (q (q (q (w 0xaa418f826107c2 0xb3c16880b50896 0x187c4e683a10746 0x1b0c35c867d12fe) (w 0x1fb43ca82af0a66 0x1f841f0c42d08ca 0x1f9c01784cf09a6 0x1f94047870f0066)) (q (w 0x1fac01280150146 0x2742012c077125e 0x132c26884d3077a 0x1b1e14d83828c93) (w 0x28563fb85c90ff1 0x119424f8649091a 0x1dc4ab80950e1e 0x1f040508959025a))) (q (q (w 0x9649787e7004a 0x1faa24fc62f0a65 0xe2c1d04025804a 0x19f43fa87e105ea) (w 0x134c3f585330d86 0x3b43a987df0996 0x7640ee817d031e 0x15ac4fe4957804a)) (q (w 0xf4c29987f10d7a 0x256656b84d109a6 0x1af412989fb0dd1 0x13040a985330076) (w 0x5720a9c1dd09a6 0xbf411882770f9e 0xb417282e3056e 0x25640a984cf0072))))) (q (q (q (q (w 0x940ec81dd0fea 0x27343c984ce805b 0x1f41f085e709a6 0x51c00a802d0f82) (w 0x1fac3f0821105ea 0x7640ee87f90fea 0x255c25980b1004a 0x54e17a87f4805b)) (q (w 0x54c3fc84e515d9 0x8143f587e10e62 0x940ec81dd005a 0x18401a821c805b) (w 0x10b43e082e105c6 0x2b7c3f0415385ce 0x2624272805082bb 0xabc0a340518ff2))) (q (q (w 0x1440ae42af8fc2 0x1fa40bf87530a26 0x5760c987df032a 0x1faa1f0c5390b29) (w 0x4cc498415d82ba 0x3940ae87970dd3 0x101c22d87e482bb 0x11bc21347cf8806)) (q (w 0x256622c895788b6 0x1fd24c4c5130fd5 0x1f8401289eb93d6 0x394157803513fb) (w 0xb820aec15d0fd6 0xabe3e083730506 0x1cc40ee867d16a9 0x1d4c3ef838b0412)))) (q (q (q (w 0x5740ec87e1040e 0x1f9253dc70f004a 0x127c22e8aa912da 0x51c104873112db) (w 0x1f840ee87eb0322 0x1c3c012815d03b2 0x2a760cb8a7b0d86 0xf3c26784a11209)) (q (w 0x28e43e04b1994ae 0xb9c4ac87f505da 0x256401c89ea92b3 0x256600380250fc2) (w 0x1aac3f987cf09f1 0x127c17086b90536 0x1fd417684630f82 0x6944ac87e50072))) (q (q (w 0x7740b180070012 0xb9c10487310fc2 0x27f410387531312 0x7643f58a9d0fd2) (w 0x127e387802502ba 0x29ec361862f0a5d 0x262424f8147031e 0x1fac0ee8a9d0fd2)) (q (w 0x1d4c10487310fc2 0x940ae81d9040e 0x132c3f3449f8e1e 0x262456f84d309b6) (w 0x63c07687e90fbe 0x1cc43f087eb0322 0x76410387530412 0x127c387802502ba))))))) (q (q (q (q (q (q (w 0x76431987ea8c5f 0x18ce387802502ba 0x19f43fc83610745 0x2624319852f0d86) (w 0x81c3a982090e62 0x1c3c3f587e1093e 0x940ae81d903ba 0x19ec4ae896c8c67)) (q (w 0x65c3ef838b0742 0x82439886330fd2 0x51c24f82070ea6 0x1c3c3f587e10c5e) (w 0x940ae81d903ba 0x10b430782ae82bb 0x14bc56f86c305ce 0x34c29842af8716))) (q (q (w 0x26241c582af0362 0x1d4c10887e90fbe 0x1e540be8191031e 0x2c40b180250fda) (w 0x119401641b182ba 0x1fbc4988b190fca 0x51c0e7815d004a 0x231c534402d8362)) (q (w 0x54c3fc87f506c2 0x4cc3f384db02ba 0x23e40a3811f0e62 0x1f84012802d03b2) (w 0x5fc190402d8fd6 0x54e0ff87ea828f 0x51c3a981f90fd5 0x7640a98731023e)))) (q (q (q (w 0x940ae802d03ba 0xb437481da805b 0xa7c1c14147804a 0x76c096893082a7) (w 0x2b8a0aec025005a 0x75c0ee81db00a2 0x51c3f08025005a 0x240a012c15d0fd6)) (q (w 0xb3a016c4e506c2 0x5cc302414791ae 0x5d4301415d82de 0x144c56f416f82e2) (w 0xe1c1ad839e82e3 0xabe19483828363 0xd7c30343218702 0x10b60c6838086b7))) (q (q (w 0x2a9a24fc48d153d 0x12842db462f8a26 0x24417146338956 0x1f3e0f287528dd3) (w 0x18ca463c29b0701 0x27c22d48f98a72 0x290412d82e49207 0xb8c51282e484b7)) (q (w 0x25b6123856092b3 0x13d24c4c431084d 0x1e5a4f5c52f12d6 0x108a4fec193031e) (w 0x1122512c591086a 0xc541bf49cf939e 0x6fc06f81c29473 0x24c046879681bf))))) (q (q (q (q (w 0x1e5c49d8b8c94f7 0x2b8e12382de953b 0x2d561c080eb06f9 0x1e5a5bbc6b90a5d) (w 0x7225d5c0e51546 0xf0c1dd4bcb82d6 0x11525edc97317b3 0x11625eec3cf0126)) (q (w 0x141a5efc3cf0126 0x17dc1c04be18dca 0x13243ea84ce97c7 0x39c017821e97cb) (w 0x2fa6254850697cf 0xeea32ec65d05a1 0xfbc5f04be997d2 0xe825f5c4d10996))) (q (q (w 0x2f342674bed928a 0x2fc6073821e97df 0x142c28484a3172d 0xa9a5f9c3ed172f) (w 0xcac18b4bf5845e 0x11625fbc5bd0b6e 0x1844ac49899312 0x251c22c4bf985ca)) (q (w 0x272e09689ca928f 0x132c5fdc3ef07ad 0x2ffe2458bfd89a2 0x16f2600c4890b79) (w 0x300e24485b70656 0x16f2154c2a9143d 0x30162448c03062e 0x2fa218cc2990631)))) (q (q (q (w 0x9441a74be994fa 0x87410d82e4980f 0xf34032825a9813 0x2ec2605c45908ae) (w 0x9d412b4bb1813a 0x1cf212bc55f0ace 0x199c1b94c0d8402 0xe2c0fb83a08ccf)) (q (w 0x2d062468b40981f 0xf3c52b84a1099d 0x304e17688749823 0x163a511c1951445) (w 0x16125d1c5951746 0x4b40ea45858da6 0x30561fd85648da7 0x305e39d812d0e59))) (q (q (w 0x115a60cc3cd0acd 0x75a5f9c45b17e6 0xf1c1dd4c1b832a 0x307e1e68256983b) (w 0x8c4138831b0695 0x1c4212ccb7b04b2 0x10e423c4c2185de 0x30964bf82cc9847)) (q (w 0x15242a58ba110f9 0x2ad61768ab4984f 0xf345258947153d 0x12842608904928f) (w 0x235e46b82cc9853 0x1592615c4030b0d 0xcc5fd4c2d879a 0x159a5fdc4d10996)))))) (q (q (q (q (q (w 0x2fa2617c0310066 0x2fa626884cb078e 0x1422618c3851441 0x30d60c18c338a42) (w 0x30de098812b12a9 0x284a61cc0370acd 0x128c2844a13870a 0x4f261dcb0b0926)) (q (w 0x2eea61ec007001a 0x4c45f84c3f88ba 0x124a620c34f0692 0x3a42dd44938946) (w 0xeec2428be09887 0x311e1e18c14988b 0x10d62c884350b29 0x1c22504c2ed1411))) (q (q (w 0x1c5a624c07d010a 0x3126624877d00f2 0x14ca625c4670b55 0x1c4a4e7c463139e) (w 0x313640e877903de 0x1ffc3be81690eb5 0x1e2c0b48768989f 0x118c2244c51901e)) (q (w 0x205c042877898a7 0x165c5b988a698ab 0x118c2ca85910806 0x3c005869296e7) (w 0x1bcc2244c57910e 0x87410d82de98b3 0x2cda62dc00f0016 0x317617082df00b6)))) (q (q (q (w 0x4462d4c5f96aa 0x317e62f838098b7 0x12521a0c2bf0681 0x1a22630c4ff0946) (w 0x443c2800b001e 0x443cf4c638f0a 0x319640f800b001e 0x319e127812506a1)) (q (w 0x31a604d80a10f3d 0x2d64635c15503b1 0x63c0c9879e98db 0x31c656483d498df) (w 0x1582639c5390acd 0xcb41be4c758a72 0x9dc13882de98ef 0x31ee1048b3898f3))) (q (q (w 0xd4263ec4a30921 0x16842c84c7f81d6 0xa3451f83809903 0x31de1938c769907) (w 0xb7613b827105b9 0x3216232846d1095 0x20140c9818f0f59 0x322636d8bfa990f)) (q (w 0x1cf2636c12118d9 0x1122645c86d09ca 0x101c2234c8d939a 0x32462038448991f) (w 0x2ff2649c17d0da5 0x63c3694c95891a 0x25404d80128da7 0x2cc43574c978142))))) (q (q (q (q (w 0x26ca598c4f5077a 0x93c1a84c99826a 0x22404789b29937 0x2b40ed4c9d826a) (w 0x32861498380993f 0x64c0eb805d0701 0x75c5f3837e9947 0x17c5244be79946)) (q (w 0x32961c8837c9947 0x30bc653c25305c5 0xbc01a82e29953 0x32b61ca837c9957) (w 0x32be20f818b0a11 0x32c62c880650b1d 0x661f580190079 0xf623a83b108ed))) (q (q (w 0xa9a23ac4630a61 0x31e423bc2e300ba 0x32ce13b8271045e 0x10b265ac04502b5) (w 0x18c0ce442d872e 0x32de2eb877e833b 0x13e265cc4070f01 0xfec2bd4cbb880e)) (q (w 0xc0265fc27f197b 0x193c3308243044a 0xdcc00e80db0c06 0x199416682cf06de) (w 0xa241ce867511a2 0xb3c026837281b7 0x36c33a88d10cca 0x160a06dc289073a)))) (q (q (q (w 0xfbc47742258512 0xc4c4cc458387f6 0x167c3c884170d12 0x2dd2660c5390b7a) (w 0x330e11782910af6 0x108a662c3cd132d 0x330666284f11982 0xf546608be90f01)) (q (w 0x318c15082471592 0x19466285390f0a 0x2dd41f88cc29983 0x39c660822f0522) (w 0x3bc186831301d6 0xd3a660c5390012 0xc5c2bd8cc784fe 0x108c1db8b110b8a))) (q (q (w 0xf4c57b80370072 0x19466086890796 0x2b0a57bc539198a 0x104c561c3bb090a) (w 0x330434483cb15ee 0x2bde03285390f0a 0x24ec3ba83d312f9 0x25f60328af70622)) (q (w 0x2bde1ea80090921 0x33061e9848d0d11 0x2bde1dd841315ed 0xf2c586848f0d11) (w 0x12946608af70762 0x162c032897d0b7a 0x162e66285390f0a 0x2d4c247841f0d11)))))))) (q (q (q (q (q (q (q (w 0x25f42f585b692fb 0x33141d983c70796 0x14e42c584350b22 0x162c21a8ac30797) (w 0xf524bec5390f0a 0x25f421180071432 0x162c21a83cb0776 0xf2e66285390f0a)) (q (w 0x1e1457385391431 0xf2e4cb83cb0f22 0xf2e1e583c7132d 0xa5c12b8b1718c5) (w 0x159c13a8007053a 0xa5e1e588ef0a72 0xc2c34482530541 0x17142db85b901de))) (q (q (w 0xf2c29c8567046a 0x1bc434443d5852e 0x2418982568b17 0x265a2c5c5670b16) (w 0xa442c585bd091a 0xf546318295052e 0x23bc29c856704ea 0x11b43c1458b8796)) (q (w 0xb3446886e10b56 0x30bc062870905de 0x162c1fb83ff0d12 0xa443b9878b0af6) (w 0xf5463182b70576 0x8f42b48283052e 0x23bc29c856704ea 0xc1c4cc42978796)))) (q (q (q (w 0x168463185c50b72 0xf2c477856704ea 0xa5e29c82970b22 0x115a1e5c063034d) (w 0x2445f843d58832 0x162e171834f0692 0xea378c3f70af5 0x1dce0508131049e)) (q (w 0x137626c84dd0e7d 0x13743a584db10f1 0x214c272873a89bb 0x2b0e272872a92fb) (w 0x2bde0958c7f0759 0x25f626e897d10c1 0x2b825a9c12f0d11 0x16f2631c4c907e2))) (q (q (w 0x17416f4c7f8a76 0xd24073831a9983 0x27c6054cc5869e 0x330666082e29817) (w 0x1e1c14bc2970f19 0xb8a664c5cb0b92 0x26ca665c27b04ea 0x4d449e8193031e)) (q (w 0x2e4e0ef8b92999b 0x2fc2667c2db0705 0x33461bf83810532 0x75401780890345) (w 0x1e0a0d1c99f03ae 0x24de49b87090406 0x1f9203ac05900e9 0x14843a94cd3810a))))) (q (q (q (q (w 0xe2c0fd896299ab 0x46408f879692c7 0x1b7e16186de99af 0x30da630c0ed18c1) (w 0x24dc6264c37826a 0x661318018989b 0x1bfa66bc12119ad 0x47c63d46ff8022)) (q (w 0x31ee09b8c9a823f 0x1a02258c4e90961 0x245be46818752 0x302e0038c0a96fb) (w 0x331a644c02f1911 0x148c2584c9b84ea 0xc6600683188963 0x34a016c2010059))) (q (q (w 0xaf42d140d382da 0x2d260178b488b47 0x23ca663c24f16f5 0x1c58e4cd9856a) (w 0x2fca66dc1db163b 0xf5c2674cdd8832 0x3386017834e99bf 0xd42671c17d0759)) (q (w 0x31a4672c12b0626 0x3194147822a99cf 0x2422674c3070626 0x118c5924ceb80ca) (w 0x33b60fa8756964b 0x15ea677c06118b9 0x75a678c5611592 0x118c4384cf382fe)))) (q (q (q (w 0x311437287b899eb 0x311609081d48f73 0x16442c780650541 0x1b3e367857499ef) (w 0x3106620824f0435 0x33e609581311811 0x33ee38e84671081 0x33f6052809f0d11)) (q (w 0x302267fc03717e1 0x443624d018022 0x340e445800b001e 0x2422638cc710acd) (w 0x2fca682c007083a 0x16d42854d078836 0x101c27d4d098476 0x343620385869a17))) (q (q (w 0x67a687cb5b0381 0x39409c4d1181ca 0x34561ff80469a27 0xdfa68bc05b0155) (w 0x4a41a5470b8e16 0x1b5636a85869a33 0x882488c9110169 0x1524005800f0022)) (q (w 0x347618186fe9a37 0x3c68fc0110435 0x190e321866e9a43 0x2d541c08063033d) (w 0x348e24485b68cdf 0x1812692c48915ad 0x18120b2c16702ca 0x14220b3c68b0212)))))) (q (q (q (q (q (w 0x10742ca4d27831a 0x34ae20f8b0a9a53 0xd2a696c037069d 0x34be1888b61006a) (w 0x293a698cbb70d15 0x293e26584d107de 0x15925a9cc7b16a5 0x3382699c53b07a6)) (q (w 0x16c51f4ce18062 0x1caa69ac37d0706 0x4bc1a54d378252 0x34ee12883489a73) (w 0x347269ec25519e1 0x34fe1a5834f0496 0x346a6a0c135180d 0xd226a1cc7718f2))) (q (q (w 0x159c13f8d3f19fe 0xdfa67fc24b0ac2 0x2ea45364d3f8722 0x1840328a489753) (w 0x12cc0998c169a8b 0x4ac098872c982f 0x3c008872c9a8f 0x35263a0800b0e82)) (q (w 0x2d526a5c4bd0395 0x2c10e4d4d851a 0x2c3d24d4f8022 0x35464228011001e) (w 0x24546a9c1690ebd 0x161449a4d558392 0xa2451e45858512 0x21042038862947b)))) (q (q (q (w 0x15662ac844a9aaf 0x354a6acc5d11119 0x101c5404d5382ee 0x35762ec868c9ab7) (w 0x357e2ea85d91121 0x357e6af804b0fed 0x1eb26b0c1050995 0x358e00780110016)) (q (w 0x35960b681770e99 0x20026b3c16b0ea9 0x35a63998777021a 0x24526b5c5c910d9) (w 0x358a6b6c2cf01c6 0x26a41674d6390de 0x44005868c9353 0x315a6b7c87d001e))) (q (q (w 0x25942244c578022 0x1e46b64965859e 0x2fae2448bea9ae3 0xfc61f883fb113d) (w 0x35ce1f683f5113d 0x39c10f841b18c5 0x349444f85bb0ab6 0xeec5df84af0f76)) (q (w 0x29f45f58a4907e2 0x169a3ddc4890a0e 0x17c428248a39146 0x12246a2841f0b26) (w 0x35d65f884ca98c7 0x16c2c985f10a11 0x32026bbc41f00ba 0xa5448f4c81852a))))) (q (q (q (q (w 0x35ee17683a09af3 0x35f61aa81e9073d 0x35fe1898c430695 0x15d2621cbf11885) (w 0x21026c0c55504ca 0x2144f84d83810a 0xbac03c89e89b0b 0x291445288249b0f)) (q (w 0x362e13b82fa9b13 0x31c061827905f5 0x363618885ba84f3 0x13e252cc23514b1) (w 0xd7406d452b8a56 0x17242e785cb070e 0x8bc11e8cf081b7 0x19414182a1059a))) (q (q (w 0xb2429c8791138e 0x364628681be9b1f 0x214c430897d15d9 0x1e40e44aed8e76) (w 0xa246b84d9382ee 0x365e0bf89549b2b 0x16ac2d3846919b1 0x2f9e5f381d499b3)) (q (w 0x154445b4d998302 0x1dfc6cc875c9b37 0xe140ee81f103f6 0x1f526cec39d0746) (w 0x246453f85ef134a 0x260c5b08a6d0622 0x6040d1491986a6 0x138423041a38eba)))) (q (q (q (w 0x260e2cb8cb088c3 0x1f9c6718d9712a1 0x1dfc0d1871892a3 0x7c410181fb0e76) (w 0x25420d1c1dd0402 0x25463bf875d023e 0x2fd257cc25315f1 0x2fd667882df1982)) (q (w 0x25524a8c9510e31 0x301c1288cab1982 0xb3c00e82429963 0x9ec5fa4d97859a) (w 0x24c44a4825119e2 0x301c073834897eb 0x33c413d827f1962 0x216429a894904a2))) (q (q (w 0xa0c6944cb19b36 0xbfc077836f12aa 0x1cea694c5b90b6e 0x974678495192a2) (w 0x34a26d0c23d1b3f 0xd3c1c3883d006e 0xef413f860716e6 0x159c2b08283050a)) (q (w 0x1ea412e824b1b2e 0x16842f585b9060e 0x215446886651b1e 0x214c42c85350f4e) (w 0x1f2c176885f0b9e 0x194442e89311962 0x21842e482190d92 0x25425b9c8011b36))))))) (q (q (q (q (q (q (w 0x80c0f881fb0402 0xe1c1ad495183ba 0xbb41d089170712 0xb346d08d9686b7) (w 0x23445b9885b0512 0x2154400835b0cea 0xbb442c85350f4e 0x21744988cb10f96)) (q (w 0x172410c86c90ca2 0x21842e789511b36 0x9546cf4b7390a6 0xa0c4aa88d11b2e) (w 0xdf44d2867501da 0xc441d185ef06fe 0x2dcc48c8a6d14fe 0x1b24176865112a2))) (q (q (w 0x32c442f82190f96 0x218449885cf0b92 0x216429a885310ba 0x332c67846c99b36) (w 0x260c2d34b738ac2 0xd2401b856917e2 0x9fc2b38561069e 0x25524c1c56119e2)) (q (w 0x2062117c22f1a7a 0xa6469a46c98d92 0xd240198bf09963 0x9fc6658cc1180e) (w 0x9442b38cf104f6 0x24c445b8d299292 0x26760be899c9a6b 0x235439d81210efd)))) (q (q (q (w 0xe8c082885106c2 0xeec33e834f090a 0x158456486eb04fe 0xc1c3d4824b1306) (w 0x16842f585b90b6e 0x215c4008d8f0b3e 0x173c4a888b71262 0x21842e4885f10a6)) (q (w 0x1ea23bfc8d11192 0x17bc4d28d7919fe 0x215c5958a6d0622 0x178c36e88a290af) (w 0xe8c1ad84690712 0x19d437085e70742 0x217c42b88010efe 0x173c45b85c912a2))) (q (q (w 0x1e9c42a885b1262 0x214c69a87cb1032 0x192c6cb435b90c2 0x33c412e86dd8c02) (w 0x36c166859b047a 0x1b444688289044a 0x8bc152477f8b96 0x17bc3d0837d134a)) (q (w 0x20045368a7f0622 0x22dc2e4885f0efe 0x1e9c42a882d066e 0x15f443087cb0d92) (w 0xd6c69a88191262 0x2b640248954845f 0x290c2c384030816 0x192c5c28d970cae))))) (q (q (q (q (w 0x1d7442882890d0a 0x143440082270c02 0x24642cd85150a1e 0x217c2d38cd90a5e) (w 0x172c2e485e30bca 0x11a42358463107a 0xe841ae835f08ba 0x20b44a889170bce)) (q (w 0x214c36487a710aa 0x1b8435c867510c2 0x21841ad822f0b9e 0x8be40c8d350f96) (w 0x23aa1adc11b06a1 0x26438c435d89a6 0x192e22e846d08b2 0x217a32bc6e51185))) (q (q (w 0x218445b85c90a72 0x1dfe117885b0d0b 0x269469789f70441 0xe846ce838506a6) (w 0xb4403b845890af 0x28ea451c23d0aba 0x24c5014919891e 0x16ac2f085329307)) (q (w 0x19e433d89fb12ba 0x178c2f286969477 0x173c4a88a3b0746 0x256256cc85310c2) (w 0x192c04c83c30dce 0x118c41e845d04a2 0x2eea325c46d0e32 0xa2449a858700ee)))) (q (q (q (w 0x118c41e864b0f96 0x2b6422e88531262 0x192e2be86c91002 0x21845768a3b10ad) (w 0x24c418888530346 0x115c1418c2a8347 0x215e128809905ca 0x28ee11080e50ee1)) (q (w 0x2345518a3108ad 0x1f2c4518a631476 0x20f438c898310ae 0x68c22e846308da) (w 0x192c42989310622 0x1dfc2be823b0a76 0x206436488d10da2 0x16bc4ee41a3845e))) (q (q (w 0x21445c285f90442 0x1454287850d0eba 0x336429789830b2e 0x179441e87190b4e) (w 0xe1418f835f0bc6 0x1174235846308da 0x25442f383a10746 0x14ec43085cf10a6)) (q (w 0x1b843bf857d0476 0x8bc0d186750d72 0x20643d38855105a 0xb8c04889548347) (w 0x10bc2ce422f9982 0x28dc14e82e08a2b 0x22dc3428d288b3b 0xbb43e5885b1262)))))) (q (q (q (q (q (w 0x27ba325c8190346 0x94c4aa46858116 0x2fd43e546c9845e 0x15f440c81a305da) (w 0x1dfe45b836b0c96 0x26022c5ccc10b15 0xd6c52c47a78116 0x8bc2c582a70626)) (q (w 0x24c412882df1982 0xdac3bf823b0a76 0x1c6417687cb05ce 0x15f440c81a305ea) (w 0x17bc1bf422f8c96 0x9445c38c4301ca 0x1b2400483151262 0x1a1469a823b0a76))) (q (q (w 0x192c2be822f1002 0xbb417a87cb0e32 0x68e40c81a305ce 0xa74117c09f05c1) (w 0x162e34883be86b7 0x192e052824f05c5 0x1f52342c17f14c1 0x2d0c2c346918836)) (q (w 0x1b2633286d106e6 0x21723bfc41b08ad 0xbd462541a38346 0x16f425284908f97) (w 0x215603b82e290a7 0x2a3a42bc1130bf5 0x144c3e4485b8d5a 0x254623685a89147)))) (q (q (q (w 0x115a4c0c51312c5 0x215a4f7c8b51846 0x17643f34857821e 0xc5e07783168fcf) (w 0x31c2071c0e3059d 0x1845f94a318a72 0x2bfa51dc595146e 0xebc3234ad9880e)) (q (w 0x191435484e6875f 0xadc16185928c8f 0x2d0e08288d495db 0xd246608cab17e1) (w 0xdc25ddc251180e 0x232433288d5124e 0x249e0bb83a10cea 0x2bca5fac5c910bd))) (q (q (w 0x14e458b4af384fe 0xca419683489847 0x30ae04289148653 0x33125c6c3131719) (w 0x199c49a4cd9848a 0x1f416746678512 0x17342e9889c99ff 0x1b8e37185329a6b)) (q (w 0x37259ec2991679 0x2946534d3d85c6 0x2dde2698b76994f 0x2a9c29784bb0c11) (w 0x12d425c8b2e8977 0x190c1c644bb8976 0x190e04f8a408c13 0xb92597c0791295))))) (q (q (q (q (w 0xbac5974d8f814a 0x366e09287ac965f 0x321438b84630e45 0x29e60b58a78990b) (w 0xb826cec5db0fe9 0x334c3ba4d9f85ee 0x28a4593873099a7 0x28a41ac8734964f)) (q (w 0x368604281ca86b3 0x9141714da3821a 0x3c6a74da585f2 0x44007819e9a9f) (w 0x2b9c55d858e9b4f 0xe541c88d629577 0x358e2e6886c95cf 0x221a53cc51314f1))) (q (q (w 0x1c2c1be4da993da 0x315e4438c568e17 0xd22572c2ed15c9 0x14340e04dab8436) (w 0x36be4af89169b5b 0x216c5e54db188ea 0x36ce2e7876c90b7 0x2f2a6dac50d0a61)) (q (w 0x17243b54db78c7e 0x12ee0bb84ba9b73 0x36ee41f816d0eb5 0x1c9a662c24b1989) (w 0x26043b64dbd8b9a 0x144c25d4dbf90da 0x370e1a9834e9b83 0x371616883a3047a)))) (q (q (q (w 0x19ac1d082cb06e5 0x36cc3a942cb8cf6 0x1c666de87189b67 0x2fd669a8bf510c1) (w 0x34fa6dec06f037d 0x328269fc00f1a3a 0xe6c6de4ca18726 0x110c06f83ca9b7b)) (q (w 0x371e07e81ba81bf 0x1ad26e4c0fb02b1 0x87c6d54dcb820a 0x373651688969b57) (w 0x361619c833b1b09 0x184633a833f0c21 0x1c1eb4dcf93d2 0x374e2e4884c9ba3))) (q (w 0x2e226eac3951af1 0x173c3f44b8986ca 0x188e31181169baf 0x376610a821305a5) (w 0x376e1b183071a31 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1188999232510689289),(18,12215115830),(20,134706483552362),(22,4464548965583463874585),(30,14027440272),(37,126456051949622),(40,6715330998190666883126),(57,712768),(58,918845935957803149),(105,58654213782778251633642296189116481565),(109,2454436501159933558788927737159714),(110,1425454),(111,2631787418135186090497822093341228546779209868),(113,1292559484488859662),(122,927841585306673206),(124,64383048328715367900954771),(143,87421443252359),(161,47525417885100442990887960881211252750),(163,1445681871819456526),(169,1058448728715903115),(171,1058466873409495179),(174,123615100291544634567647238),(178,123615100178952994481725446),(179,136126905203972540193729921790144319471626),(183,122407096840658888262115334),(184,29319808829428677921341469),(206,7490215850328657715346),(208,981886983952629915),(209,1753174),(215,212523165492200682788326650029407069528578917757329434),(216,11806208973589042167833),(230,10551947470165627813902),(268,194621209362531),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(274,13355929156955920621615),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(279,932341891634380939),(285,16242262243),(289,10847144912192706764806),(299,8523413684433464967302),(300,599232499111764944048062873734),(301,8486322025257252274310),(316,62870562861605474578579596),(325,10994736881380184383498),(331,1058472916629209118),(336,837765199746654346),(337,1053944579064430763),(338,1053937981860438154),(339,1053944578930204810),(340,16616688737389691836617105506075492358),(343,851283146058317978),(344,8965964399367460831366),(357,1059696320886729280101571313679),(366,833262149740863630),(384,11289920813158069854226),(395,950361788171845811),(396,8929066404873044705419),(397,1089973376486105234),(400,102816485294234),(402,128150416794022560659816468),(404,103916131229862),(416,56524108186547236784939142),(422,1630361895557636173),(428,10201014327),(429,1058459723698135179),(430,12987485162342346924063),(470,824246703410593939),(471,19940732384038548716911702532657004598),(479,12027736550504451858438),(485,8043694749126906568850),(490,1058466322915647630),(496,1094503917571096746),(504,1094502817254269129),(517,12175256455500821782538),(530,8634067138824709456076),(534,120409073991837),(538,129207784546474),(560,12987052816778052313120),(570,12987016787981905813536),(571,70729023428980979902275750),(574,12470512451469814947858),(585,1089992620221554834),(591,8966158069548157419667),(594,133605831123122),(600,1094492921246490777),(605,29319845736439718850330655),(622,10201276503),(650,269902968788200383292715319340),(651,247616118703174372530829410332),(661,27808651491857247890653210),(667,118211795427475),(669,15705358563),(670,16242229475),(671,16443400371),(675,1675403390463148084),(684,12322888955985366671374),(698,13282196222757367775272),(700,15638249640),(701,15638003880),(704,34156139337730741036646417),(705,1094503917571219657),(706,32644945066125572801159182),(709,15053002578592818323462),(718,1058470169058599051),(721,130307833036971),(722,62871706699349633019265160),(735,100617260548153),(736,100616656593031),(739,134706416484532),(750,15053083658781287170102),(755,1020099166546597742856454406176),(765,14351864145614343323654),(766,936862532081139847),(767,14499438098204019736582),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,247606446115881701997610811420),(773,3023169),(774,3514655),(775,3547451),(776,11843057419692470886414),(779,3350797),(780,3186959),(781,3481873),(782,3514641),(783,3547409),(784,1040449725382910154),(785,118477903405421912725274630),(788,3449113),(789,3514649),(790,3547417),(791,29319808829438021958082586),(792,3416349),(793,133605831155925),(794,3023135),(798,1753184),(799,3547423),(800,14499591230488700059682),(801,932341341543014539),(802,14499591248083033849922),(803,2434136767347830231678982132613144),(804,532377691032703401500782886926),(805,932345739992227975),(808,3350823),(809,3350827),(810,3383639),(811,8670996655769147531464),(812,3481903),(814,34155991687194967395319822),(815,282280554095039643588122443794),(817,3187015),(818,3383611),(819,32340979549718945017839630),(822,932333094467453063),(823,65893947393870761792094364),(824,3350845),(825,80273610948675),(830,3547457),(831,3219811),(832,282280555275775397087943393298),(833,14647165200672710262850),(834,720663362090967179),(835,14942313105852063088706),(836,711649014735487006),(837,15052993570294320398402),(838,1035908187906162790),(840,8080624277619236724887),(841,1089951383434608754),(843,34155991763778153507848224),(845,3481935),(846,3514703),(848,95667175825457),(850,1035929630799093894),(853,3383643),(854,2842911),(856,3514715),(858,63169953139549035506647062),(859,80273610948720),(863,34155991763778151360233489),(864,702641815480746012),(866,80273610948728),(867,1058448728716075162),(868,1022604971449958754996294475818),(871,2434149150677748454006948261855266),(872,3383659),(873,968376734960574611),(874,1562807901146923050),(877,1040449725516931207),(878,411078048925814595148352666896638757109794),(879,130307833077937),(881,29319698112917294823948302),(882,125359158419656),(883,64685206127272410331078795),(884,792729752825897095),(887,3579064710499651502097),(888,15638077608),(889,2842959),(890,1026937277300465809),(891,702623118883528763),(892,824246703410585742),(893,1094475876802961555),(894,1035923583082487945),(895,1026919683100868776),(896,11806208973589243494429),(897,10551893412126692425745),(901,8633923006042299809964),(902,932333094467453073),(908,14362476560),(918,684627416971264024),(919,15638143153),(935,1035943925054292115),(952,8633918497494601515146),(953,7305734908138730094727),(959,986402681496125579),(968,1094504467595583690),(969,1504311682318065678),(971,819735405792378934),(973,837749804301860922),(975,80273610948672),(976,1053958323832209555),(978,927821796849270862),(979,792729753295659147),(980,963869287847886934),(981,981864992377716826),(982,80273610948704),(984,34156139261156903793066016),(986,73450766883216111613165715),(988,8966144560947828834443),(989,8966167083895043580058),(991,24181431311140196295327758),(993,8523422704279586791623),(996,12765561280206010277917),(997,13577312602188029632529),(998,1657452763560935472),(999,6715317457702084681759),(1000,1040450275608510665),(1001,8966176092744169619654),(1002,116009685147786),(1003,15975290227836303171606),(1004,968361341394993287),(1011,117659958829142),(1065,8966135553199758000274),(1066,96768768655375),(1067,117570471175457090184601610),(1069,264946977058585738679398146062),(1103,1094495120471548102),(1104,783705507583754289),(1105,12765583798204147130397),(1106,95667176218673),(1107,12322934001327489499206),(1108,1504315533293076550),(1109,74055672541911589154381974),(1110,15436030064),(1111,1884272),(1112,125359158403281),(1113,15436030048),(1114,113813011112078),(1115,1884374),(1116,1035907085978312785),(1117,111227595520068409375907920),(1118,1058459725644046478),(1119,1884342),(1120,15436529751),(1121,1058466873409683663),(1122,917607),(1123,1058449279075868826),(1124,3383583),(1125,2629919),(1126,1445673074652561430),(1127,846779546229465235),(1128,3383599),(1129,126454038577241),(1130,10551947470165694996502),(1131,1445681871819456550),(1132,1292568831210160160),(1133,10201464921),(1134,708167595791306944670606041110),(1135,711647912471961630),(1136,3449209),(1137,6420237140058287759494),(1138,1026940026482163865),(1139,1884256),(1140,1292568830941724704),(1141,12986944725439260139551),(1142,990912328437547147),(1143,1094503917638443206),(1144,8412683683694915035271),(1145,2028448957264014187371642338213922),(1146,13893165238),(1147,12214730855),(1148,1094503917571219669),(1149,1040456873416392902),(1150,1094495670428688586),(1151,972895730972352647),(1152,15704342615),(1153,932356186829086859),(1154,8412692695292820635790),(1155,15436791929),(1156,8486466158039661658246),(1157,1094478076094701715),(1158,15436030016),(1159,3023183),(1160,111526358554691710335696904),(1161,1058448728514674830),(1162,10551947470165694996494),(1163,11806425149669892284448),(1164,1094495670428459155),(1165,981870488190722141),(1166,34156139261147557071765518),(1167,1094478076094898346),(1168,15436562490),(1169,917591),(1170,786519),(1171,3732416480631746550397719739105311),(1172,126456320155706),(1173,86441775180659589822799886),(1174,972895730904776839),(1175,1491031),(1176,1753270),(1177,1040440377856114857),(1178,11142315338119512449038),(1179,86871082803233),(1180,1044962120431952007),(1181,1094477525801844870),(1182,968374535870169230),(1183,118211527385238),(1184,1364608281359892494),(1185,10551974489564368805902),(1186,1445688469694529562),(1187,8523422700980246069390),(1188,1044962122311065775),(1189,19647258394216945615552526),(1190,102816283861146),(1191,1058466323519676623),(1192,13577312604388260708369),(1193,932341340871843994),(1194,963850593868234838),(1195,579421832554398342737652990090),(1196,8633913992245169733770),(1197,55314591967526261657600136),(1198,3514721),(1199,2892097),(1200,1445708812874547232),(1201,29319845686888028321480733),(1202,24181431311148993462222862),(1203,24181431293134594952708110),(1204,1292586425543950368),(1205,2892123),(1206,1044962122311000233),(1207,3416379),(1208,1292566082363932698),(1209,120410416455834),(1210,29319845722916825407553568),(1211,1445681871819423758),(1212,13825917006),(1213,14362787904),(1214,14362542169),(1215,3547439),(1216,29319808793399880902377501),(1217,1040445877024596103),(1218,1040432131183337622),(1219,1026941125658230984),(1220,70730204160228680669446282),(1221,2892119),(1222,932333094467485835),(1223,932341891634380959),(1224,14315123807345938333762),(1225,14362820666),(1226,10603913246),(1227,14362591262),(1228,12215107614),(1229,788217906391629963),(1230,720663362091032723),(1231,842261101920067731),(1232,133606032556210),(1233,16309330098),(1234,103366643826827),(1235,842270997189091467),(1236,1589797059895312398),(1237,986391133402873998),(1238,986407080079573139),(1239,716152614697943104),(1240,716150965162065966),(1241,824241204979908742),(1242,1058448728581857446),(1243,842269348257251467),(1244,1062978718233223343),(1245,932341340804694166),(1246,1982528),(1247,1491008),(1248,786487),(1249,1491040),(1250,16242098240),(1251,1094504467595583658),(1252,19647258394225192422604814),(1253,986406526632845459),(1254,3383631),(1255,34155733468823776722681870),(1256,29319698112943135964528654),(1257,3416411),(1258,1094503917571162290),(1259,2744607),(1260,24181431293125797785845777),(1261,62871780463815627174445190),(1262,990912328639307915),(1263,1044962120432017583),(1264,1040432130981970062),(1265,23879015370781403396653070),(1266,8486340029205837258813),(1267,8929061886975671803965),(1268,19647110820264355939139598),(1269,29319845736440270149992480),(1270,16309330130),(1271,995409330659524750),(1272,14508844000472858901004302),(1273,70730683825120790760251596),(1274,8486340030308973068315),(1275,842274297670213779),(1276,977394931881607310),(1277,3481969),(1278,6899902026121131114550),(1279,1058460275534569670),(1280,14295900304),(1281,1040445877024571527),(1282,11806208971939372072977),(1283,19647110820272602746191886),(1284,34156139369243293977493518),(1285,6494024117452704669832),(1286,716158662750707862),(1287,968361341596418201),(1288,8634062630277010899082),(1289,842273745968193597),(1290,16241836086),(1291,65289669010057027776749704),(1292,133605831139541),(1293,102816753819802),(1294,19647258443769736931311642),(1295,2028404384168011861222355525255174),(1296,19647258394225192691040270),(1297,986375739971518560),(1298,71032730812578762820239498),(1299,986391134678106271),(1300,83567246254135),(1301,1418669620776599584),(1302,837765196256469035),(1303,8966104026352293486731),(1304,73450914551752541345202310),(1305,129207784136843),(1306,1058466322848465038),(1307,129207784038539),(1308,1094478076094660755),(1309,71032804635591001771688075),(1310,32644945066126123295170586),(1311,103915594293390),(1312,96218677321870),(1313,3416427),(1314,79169199677487),(1315,134702590918808),(1316,1094495120404332698),(1317,1040449725315760270),(1318,118211594215559),(1319,8412710711340798935190),(1320,8412710711340798976150),(1321,936862535503962271),(1322,99517681959056),(1323,968389382498336903),(1324,12416557208),(1325,932356186829086879),(1326,69519986937908557633470598),(1327,8486326530506415587462),(1328,720663361889640587),(1329,1094477526070509718),(1330,1094477526070542490),(1331,1950091627960090650),(1332,12987016787981636993041),(1333,932353984919879819),(1334,1099011914909311159),(1335,1094495120471548054),(1336,129207314784410),(1337,8634058125577939419334),(1338,1058466322915647686),(1339,118211594494102),(1340,29319808829410534100279318),(1341,7637771781922016583734),(1342,120410617782426),(1343,1094498968359362743),(1344,27808651491856696322809878),(1345,127007620407462),(1346,1099011915513651410),(1347,1292583126337929242),(1348,986391685037965471),(1349,34155733486843123370377230),(1350,109412682498185),(1351,104576031414278396255133725),(1352,32342381650910976496230442),(1353,134702725243050),(1354,1292586425275514912),(1355,29319698112917294823981070),(1356,846779546229530781),(1357,10551803340134145040406),(1358,601707171482019217629267410998),(1359,1040449725517127830),(1360,1094490172064940138),(1361,114363102093451),(1362,1562802403186245664),(1363,29319845736440270149648410),(1364,819708463931842614),(1365,129207784661197),(1366,716156463458951310),(1367,932332544308986001),(1368,5866758253904959512715),(1369,29319698112943136233275424),(1370,96718234826095207838384153),(1371,29319698112917294823981078),(1372,13577312604388730871887),(1373,8670996659617572446408),(1374,8966176068551893532811),(1375,73450324183882388303200395),(1376,972895730301067417),(1377,5829855740962542395422),(1378,1022417731398590602),(1379,1035925232752582790),(1380,127008761258150),(1381,1040432130579177622),(1382,1914091971287842864),(1383,1058460275534053515),(1384,1585381974309830688),(1385,124526997282158517313830944),(1386,87421510336545),(1387,118761685926023),(1388,104576031414278396255363103),(1389,968389382498762887),(1390,1040450275608436886),(1391,29319845722916825340444701),(1392,8486475169637500305608),(1393,1040428282691272873),(1394,111225344855148633803726895),(1395,103916399558752),(1396,73450951463264434129682638),(1397,1562802403186180128),(1398,129206173704365),(1399,824256049930616982),(1400,950360688727310483),(1401,1040455771153162409),(1402,133605830860978),(1403,824250002012627091),(1404,1040455772629491847),(1405,1040450275608019079),(1406,11584965138294637936671),(1407,12765561280205473407007),(1408,7933054830278254051511),(1409,1094493471136735379),(1410,1508759207657734176),(1411,29319845686895725909377038),(1412,240188175867049786649616834577),(1413,986403780672577675),(1414,8707921672962785788108),(1415,806232304901111955),(1416,9003105606939157643476),(1417,1040450275608510671),(1418,8523368657784717893785),(1419,133605830877365),(1420,8412683685340961161351),(1421,134156726722611),(1422,981886983818403975),(1423,34155069322960886986653713),(1424,1094475876803010707),(1425,100615380738099),(1426,279806791223248859707182989344),(1427,100065759207481),(1428,29319845686869884500394006),(1429,133605830910133),(1430,1950094376806318112),(1431,19647258389713345988182033),(1432,60147454136610015368790030),(1433,1292568831210225696),(1434,118761685827607),(1435,91819019985034),(1436,720663361621205127),(1437,990912328102273183),(1438,846779546028187787),(1439,1058449279075721355),(1440,601703845423247139973876596883),(1441,10552217703737335218207),(1442,118761685434451),(1443,34155991687204313848217632),(1444,118211594018951),(1445,29319845722916825407553565),(1446,12765628834750780817487),(1447,12766097217358431739983),(1448,827042477460455760500823244872),(1449,532369531816789994538309599262),(1450,103366643761299),(1451,98832305488410670100766730),(1452,972895731106177177),(1453,125359158263965),(1454,8929264583050610270409),(1455,2744641),(1456,1094477526137757862),(1457,11806353092076122865689),(1458,1026942225773822109),(1459,1040450275608092807),(1460,118761684885575),(1461,8377170021389043374715695199281226),(1462,8929206035155875692742),(1463,1558361475721682970),(1464,972895730502123655),(1465,1040455770481934478),(1466,8560329705972183711912),(1467,1855602349998571552),(1468,824258249557745814),(1469,8929061901822569136274),(1470,8929264565456209174663),(1471,1441253589946597408),(1472,827009236169709322316370542671),(1473,1040450275608289415),(1474,1094495670428213395),(1475,842273746773524627),(1476,65288746528717261354746001),(1477,1418684466264162330),(1478,1094498968963309715),(1479,109411734719749163661615131),(1480,1445708812606111776),(1481,10551785325185745502233),(1482,1932097572362125344),(1483,8412701700842472407194),(1484,1094478076094898330),(1485,986391685037899935),(1486,53199119357155448965939336),(1487,932332544577454225),(1488,1044962122311327951),(1489,8670987639222433071242),(1490,932356186828841099),(1491,1094493471136465043),(1492,73450582312183786861117594),(1493,62871780391747587306209334),(1494,8412701696994047139994),(1495,936862535503929483),(1496,932353985255563403),(1497,118210788769875),(1498,995415378108162204),(1499,123616834470152191827386402),(1500,8296297843674519892463142905856032),(1501,1040432681274704047),(1502,819750800968704143),(1503,1026942225639629000),(1504,1094477525197996179),(1505,73450877653768491484414152),(1506,12987052816778589241376),(1507,1040455772629557383),(1508,1044962121035997319),(1509,10551947455322220896270),(1510,1089990971155439762),(1511,1040450275608486035),(1512,1040449725315375251),(1513,1040456873416532166),(1514,932356186828923019),(1515,1067478470241165512),(1516,8523422699330979070151),(1517,69823878784447326914666650),(1518,7933036814230610911367),(1519,968388282986668167),(1520,1026941125658214554),(1521,1103503417291391130),(1522,972895730300936330),(1523,846779545021571226),(1524,69823878784448976383066262),(1525,8966144560948835467414),(1526,19647258443765338347929626),(1527,73148055835491134084399250),(1528,98416425255046),(1529,8412701699742960402574),(1530,1982678),(1531,8966135548799832473746),(1532,8633913992245169840270),(1533,8486470663288824971407),(1534,8486470663288824971398),(1535,69521315270132641979064454),(1536,1094498968963571890),(1537,1094498968963571893),(1538,73450582456316567458594962),(1539,1040432681274695830),(1540,788210208669253766),(1541,7933036814229268979851),(1542,8043465016613079097377),(1543,11806208973588706598929),(1544,968391031765778567),(1545,52780920610863),(1546,1040450824424702118),(1547,7932816107608877383704),(1548,1040455773166624934),(1549,986376289995833483),(1550,8523422700980582056135),(1551,69823804979453883109982342),(1552,6862837375892594237487),(1553,1094503917570941109),(1554,1950085030084952102),(1555,125908511481958),(1556,8412692696942356586638),(1557,86441553765684210439553055),(1558,1044962121573064870),(1559,127008760782983),(1560,57124143269719434202447886),(1561,120410080518298),(1562,120410080534685),(1563,824246153117778006),(1564,1040455769877831815),(1565,599229175598864247485581377675),(1566,963870386017198219),(1567,113808983597131),(1568,6789226074074862731402),(1569,9003105565702706249862),(1570,824246703410593945),(1571,1040450824827379878),(1572,927828394320977935),(1573,13577312602188029493265),(1574,10604380193),(1575,7600896314770914394139),(1576,837756402579406875),(1577,12322934001327489499150),(1578,927828388952268815),(1579,1089970077414260850),(1580,1562793056464879630),(1581,8412526042313250930856),(1582,792729753094414482),(1583,846779546095444138),(1584,133055739748507),(1585,1094503916765896843),(1586,98967590600768),(1587,824256600088977543),(1588,788217355763310656),(1589,8006720181342452236430),(1590,64987511270063823201181838),(1591,842260551895662656),(1592,8523413693231168536710),(1593,1094503917571063974),(1594,1094503917638443174),(1595,102816753819818),(1596,101716571013289),(1597,968374537145409671),(1598,995415378779332754),(1599,1094503367748239538),(1600,129207784399021),(1601,842269349196808334),(1602,113259362132049),(1603,716157561896435770),(1604,7933045820878834753671),(1605,981868288160776281),(1606,1860030631871332366),(1607,12322906976431257542726),(1608,12322906976431257542670),(1609,968361891486474387),(1610,73450730012249808406995078),(1611,788217355763310608),(1612,7932924197847889428614),(1613,128105386942614),(1614,7932924197847889485967),(1615,510083890325488161882828259462),(1616,842268248611438731),(1617,8966104026349072146571),(1618,102816485359786),(1619,1040445325188653191),(1620,1040455770549117063),(1621,96768768532615),(1622,102816283992234),(1623,1058466873409249419),(1624,842270998598623371),(1625,1053944579802652841),(1626,65289410570967669760229521),(1627,117658348216350),(1628,8043492043707663343646),(1629,12765628834750780792858),(1630,15638143144),(1631,15638143161),(1632,96768768655499),(1633,71032915316044996990574763),(1634,73148535320217816925634729),(1635,73146875099735434166681735),(1636,129203220455454),(1637,128104850071694),(1638,7932942225441410891910),(1639,6899884020519520125071),(1640,6936818041062713122950),(1641,7600878300365559554063),(1642,995415926386376732),(1643,716156463526002742),(1644,73146875104243433854066857),(1645,65893320073950822701056135),(1646,8670996655768945770638),(1647,69521204589668203077222534),(1648,101167351849095),(1649,824246703410618515),(1650,1094475325906346131),(1651,73448995838140904985714752),(1652,601694174053664785228046057536),(1653,69521130766643865874161798),(1654,702614872478982169),(1655,792729752087707787),(1656,127008760987814),(1657,720663362090942603),(1658,1035890043547951183),(1659,8707921672960638042284),(1660,6752296548333794738314),(1661,927820695659610193),(1662,7637740263321761865758),(1663,11142189231282564972561),(1664,564555066033151200969620537478),(1665,98967590600824),(1666,8671005660219421343883),(1667,8412701699739739078795),(1668,8634098664021563957402),(1669,12765628834200420999194),(1670,13355924648408021327914),(1671,68916151262426398723309708),(1672,8043492070650799120522),(1673,6715326496793754263686),(1674,1049431082355728518),(1675,7600770212331275804806),(1676,968375087236792473),(1677,124806650757288),(1678,8412557571359201657000),(1679,68915413320611904489603206),(1680,8412526040113757872262),(1681,1099011914909573335),(1682,1094495120471548039),(1683,990912328102273181),(1684,127008761110703),(1685,1058466323049701515),(1686,896317493198766215),(1687,1094477526137757831),(1688,18777373889419200718953653516160606242),(1689,8634121186418619629703),(1690,1982551),(1691,7932924197298468274200),(1692,968375087236792467),(1693,1040432681274720431),(1694,96768164479022),(1695,68915671624570731414896779),(1696,8523364137141049614495),(1697,8375664084311025746090),(1698,1094495120404078731),(1699,6752224486891466080280),(1700,810742502202212376),(1701,10551929462364255281166),(1702,846779546028318867),(1703,1026919682631098536),(1704,927840490828922958),(1705,981870484633411611),(1706,86446239585456102966550542),(1707,981897975645864011),(1708,128658296430698),(1709,264946977058585753522872246294),(1710,1035908187906162743),(1711,16242229430),(1712,118761685925911),(1713,14630469719),(1714,711654509138894875),(1715,6862891406993494630427),(1716,7896044219949998620695),(1717,14630674522),(1718,225322920576877649162462814222),(1719,1035926881885814886),(1720,225322920576877649162462814225),(1721,1094495120404390089),(1722,7969961829223145488518),(1723,129207314276491),(1724,8966176069101918019757),(1725,11806425149670160719904),(1726,11806208974138932191257),(1727,1099011912090706067),(1728,1621361843598065703),(1729,927794302950825999),(1730,23878388113937700028153887),(1731,19647110815760756311769105),(1732,95667175694383),(1733,101716705263788),(1734,1099011913835569335),(1735,932341341542989959),(1736,6936696433977169379421),(1737,86441553675605619815735313),(1738,264946673646399610962649014289),(1739,747804643539490373091471999016),(1740,846779545021571229),(1741,6752197464743610499168),(1742,12214730839),(1743,788225053955334286),(1744,10551893420373096783894),(1745,86441406191725022686732313),(1746,824254950418817166),(1747,564566551012904980684949651611),(1748,15369650290),(1749,828762946549137542),(1750,6936682921528617173085),(1751,13023910258534722691104),(1752,279803768724178326555694850080),(1753,12215091228),(1754,1585388571379499040),(1755,15975290212992829071374),(1756,133051376934940),(1757,8043708243427744768027),(1758,8117346603139205382289),(1759,539789009663046241232806699056),(1760,29319808824921777947009053),(1761,100616455241785),(1762,6491118844266153468700924303376398),(1763,66498779112442267255906444),(1764,55617266144289887205113992),(1765,63171945428472179177283610),(1766,1053944579064004651),(1767,6510814431904284138174343830298638),(1768,1035941177416278155),(1769,133054732378190),(1770,1094503914618151085),(1771,119858982232154),(1772,166029410197518),(1773,1094492919233421465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a145c4070515 0x172443c4ddd80d6 0x37e06f81be9bbf 0x1c1a6f0c4750fe9) (w 0x1a226f1c1fb0406 0x9541104de58236 0x33243c74de78a76 0x23043f388589993)) (q (w 0x23062e587868fcf 0x5fc5584de98f1e 0x2c00886b69563 0x7ec3ad4deb801e) (w 0x220441b88f29bdb 0x143c3454def8f6e 0x37ce0228ddc9be3 0x206237ec2730df9))) (q (q (w 0x24344144df58bae 0x37e60f287569bef 0x206257ec28915f9 0x144c5474dfb8b9a) (w 0xa2436a8afe9bfb 0x37fe0c4879e8dab 0x12a700c2b71a9d 0x5a40e4404b8baa)) (q (w 0x7946db86b29c07 0x5ac58f4db79bfa 0xa2444b4b1f880e 0x25a45e54e059026) (w 0x375c4364bcb8a26 0x2f405c84429baf 0x203c14488948173 0x1ffc0428776817b)))) (q (q (q (w 0x3086610880e9c0f 0x204a704c4631795 0x2472705c7df0b9e 0x209248ec2830b2e) (w 0x1cd2706c7470402 0x1caa707c1f103d6 0x226a708c1f10402 0x38563fa8e138b9e)) (q (w 0x44007800b0f55 0x1734086874a9c2f 0x43608688589c33 0x213a42cc8831bd5) (w 0x38226f5c73909ca 0x173441e4e09810a 0x17343d4483d909e 0x219470b47a99a06))) (q (q (w 0x386e27288129c2f 0x50a70ec56b0d7d 0x21420a1c63f0c3e 0xaf43c848519ac6) (w 0x386c39942bd87c2 0x37ac23188da9ac7 0x1d726f5c52f0a62 0xb4270dc76d0b9a)) (q (w 0x248c42e4e1f85de 0x1d1c0fa87689247 0x213c2e588469c43 0x101c15e88229c47) (w 0xbc53142bd8806 0x134401c8bfc9c4b 0x172c43e4e27869e 0x38ae21980669c53))))) (q (q (q (q (w 0x22e2716c55d09a1 0x23162998a69118a 0x1c42717cbd3099d 0x71c03c871b02ee) (w 0xedc2774e318396 0x4bc09b82209c67 0x17242e588909c6b 0x22e42e587269123)) (q (w 0x232435c8533118a 0x38de2e8889c918b 0x273a71cc5c90e4d 0x309c7174e3b810a) (w 0x1bc422c4e2f879a 0x2d7434886209c7b 0x2f4c47d86f11626 0x15441e68c271742))) (q (q (w 0x1544717469199e2 0x33161188cc491f7 0x224a5d9c3bd1765 0x1b8a717c8911c6e) (w 0x157a371c08508c6 0x172444d4e378a96 0x213a720c8991c7f 0x17444474dd39ba6)) (q (w 0x1ae42328c8c9c87 0x39161e684ce991b 0x347a723c29f0b29 0x219a68fc00f0016) (w 0x1a3253cc76514f2 0x38243b64e498b96 0x3826427889b10da 0x132c26883ef09dd)))) (q (q (q (w 0x39361e689049c97 0xeea727c3c71669 0x154c2254e518802 0x61c3624e538b56) (w 0x27342ac82d09cab 0x156637586e112fe 0x1d2272bc2ef1896 0x23543af4e598b92)) (q (w 0x9ec2b04e5b9536 0x25041674e5d8496 0x1c9c4a8889a9283 0x1d1c26d885c92a3) (w 0x1c1c23687689cbf 0x26360bf898c9cc3 0x398e44785d710b9 0x1d763b285d70eb9))) (q (q (w 0x2ce260dc0891835 0x4d40ec4e658262 0x251a734cc9d1ccf 0x27b45f54e6b813a) (w 0x225a736c489032a 0x172c3b24e6f8b96 0x2f444d94e718eda 0x11a739c05b015a)) (q (w 0x11e06080c707f2 0x4d40ea8e7303b1 0x1c9c03e884e9ce7 0x39de04e81da9ceb) (w 0x33f268ac2811a29 0xb246c44cfd814e 0x305e0918c169b13 0x1eea6a3c1211a8d)))))) (q (q (q (q (q (w 0xbdc3d347bb8a96 0x32860c48ca08f4f 0x233a342c2070d09 0xc0c5d448cf81ce) (w 0x2d4e09a8b529753 0x1b3a621c0091885 0x151428a46cf8a86 0x2cbe0f68b2e8a2b)) (q (w 0x2c7a6c3c1ed1b0d 0x88c06d41e183c2 0x50e0f3814281b7 0x11220f3c1e51795) (w 0x4ac10e4b1f88ca 0xcc5f74bcb8262 0x5b43174bef9692 0x2fec66d8bfc8c5f))) (q (q (w 0x1414189819c99b7 0x1c8273cc5bd0a0e 0x1c8614480bd05de 0x19b273dc6850f59) (w 0x77c54d466d8262 0x26d612289b49cfb 0x33c273fc30f043d 0x13644024e8184a2)) (q (w 0x27c68248019002 0x102e34a840a9d07 0x23ca34ac3bd1669 0x23ca59ac56f0ada) (w 0x2c6c3e4423f847e 0x1f2633286ab06e2 0x1a42479c23119b1 0x2e8460c88fb04ea)))) (q (q (q (w 0x1f463e883ba8d23 0x2d0a47dc4d31689 0x41214b1b8c7e 0x85c320865f0c9a) (w 0x15042a282248003 0xab418e825f0002 0x24d457e837305a6 0x25bc52186590512)) (q (w 0x60bb86370c76 0x1c2210bc47705bd 0x8963c787831c3a 0x226c42e84d910e9) (w 0xc764b58cba84bf 0x5b423bc51308ea 0x19060b68cba8a83 0x2592326c07d1269))) (q (q (w 0x30aa32fc07d1aae 0x34e25a2c0850002 0x39410e4cd9861e 0x29a270ec37f134a) (w 0x32fc2b24e8583de 0x4ec0728cd09d0f 0x3a2e1468d4e9d13 0x328a69cc3131a71)) (q (w 0x3a366a282e118ba 0x4bc2dd84ab1c95 0x3a3e2468b030626 0x3a467078e110ef1) (w 0x325a749c1ff0e25 0x1cca634cc690406 0x298a64bc7fb0402 0xeb274ac31114ba))))) (q (q (q (q (w 0x4bc52f4e97840e 0x31a40ec4e99861e 0x26ca74dc1dd0242 0x2545564e9d8252) (w 0xd440778b7a955b 0x3a860c58bac9d3f 0x2e1a751c463191d 0x34fa52ec30f14ba)) (q (w 0x2d82752c381072a 0x16c6d3824505ba 0xe0c1c883950336 0x3a9e1888299123e) (w 0x131c372847108a9 0x23420d850b0a12 0x3a941498d3e9d53 0x1d5c0c28dfe9a7f))) (q (q (w 0x796637877903ca 0x38ba6ffc135116d 0x3aae6ff8ea59d2a 0x1c7c3c383611b0d) (w 0x72a756c5cb0e86 0x118c04285e71192 0x3cc6d64eaf85da 0x14bc1cb806b01e7)) (q (w 0x18a44ae8a790292 0x211c33b867b1d52 0x1e1c1b08eaf122e 0x3ab42e5887d0e86) (w 0x3a9400681050276 0x19de48680dd1d56 0x39246d6ce99116d 0x29e43c346778cee)))) (q (q (q (w 0x3a544484eab8b96 0x6240cd8eab020a 0x4343c34eb18326 0x3a547558e590b96) (w 0x3940cc8185031e 0x19dc7588e491d32 0x168e2d185f8821b 0x19de1e089730775)) (q (w 0x43608685cb11a5 0x1ca44b9c3971b31 0x7740fd82011d22 0x30c2086c90d021a) (w 0xe0c1bf8c318506 0x3a6609488b69cb3 0x872086cea5021a 0x3a961c0837f061e))) (q (q (w 0x370e11e8dc3122d 0x3aae0c981890e99 0x1b026f2c1211bc9 0xe82758c18f0302) (w 0x43445648d791ae 0x23544658916821b 0x37a43a1886706c2 0x211a759c9210b96)) (q (w 0x21f43c38ea91d5e 0x24347598ead0b96 0x43406e8dff0276 0x37fe74c8105001a) (w 0x26bc389856b1cad 0x245a74cc0771042 0xd846d74ea98cfa 0x234c3a185331d5b))))))) (q (q (q (q (q (q (w 0x26043b24eaf8b96 0x8142e5880b10ce 0x229406e8e991d5e 0x20844f283a09303) (w 0x1af433e89fb1176 0x142428685310d86 0x22946428981186a 0x76c044809d00be)) (q (w 0x37c2452c00d03aa 0x14cc297860508d6 0x11a445dc4e5020e 0x245c33d895d11d6) (w 0x1e1c43383610212 0x20cc43d88d30e86 0x37475985cb0f5e 0x23456748eb8092))) (q (q (w 0x1145ad8dbc9303 0x1ac6f8c0c304f2 0x117445c808d0416 0x178c7544e9990fa) (w 0xbb429986970d86 0x118c74c88469d53 0xbb40b887651d52 0xb2c3334eaf81ba)) (q (w 0x13dc4f2888d0d62 0x14a445c8e991302 0x245a333c80b08ba 0x17842f285ab0c16) (w 0x199c423460b85da 0x132c23d860b08c6 0x3abc26984d90346 0x202c3c3886702ee)))) (q (q (q (w 0x243417688eb0b96 0x4346ff88a501ba 0x14844f289748ccf 0x38ec4234e998a1a) (w 0x3a6428484030836 0x118c3054eaf85da 0x133c23f8677108e 0x134c26c81a30996)) (q (w 0x172c43e87871d5e 0x37fc4528667121a 0xeea333c10d01ba 0x11c42378b5b1b8e) (w 0x19de035808d1be2 0x23046228a610e09 0x243410181f10402 0x3a4c39a48a583ba))) (q (q (w 0x199e45286669b8f 0x562452c1291359 0x2e8a4d6c0f70416 0xc4c5a04ba38832) (w 0x241c448812f1d1e 0x22442698b029683 0x2d043b28171120e 0x2d0640582ed10ce)) (q (w 0x3a64283848f1c5d 0x22940d14df185da 0x37c426984d911a6 0x4342e5868d1682) (w 0x229606e890d0cce 0x36f40de83990021 0x3dc021804516b6 0x1a246f281d49683))))) (q (q (q (q (w 0xeb44604de58e5a 0x7740f882011bca 0x199e333890d114a 0x1d5c09081f50e69) (w 0x16c0ee817f03b2 0x37c66fc8778914b 0x2d6c1dd82c30171 0xf0406380c304f2)) (q (w 0x22e4423820b08aa 0x3aa4258845d08c6 0x5fc47589071122 0xbb443381710eca) (w 0x21f402d805500c6 0x199c48685cb1016 0x224205cc10d01ba 0x3a6428289070912))) (q (q (w 0x172c03182ed0172 0x3740868667121a 0xdd45c588668173 0xa2417f853f1a46) (w 0x14ec4468a5f04b2 0x132c423847b1302 0x117423188b90a52 0x234c30581a30252)) (q (w 0x202c05c84d309b2 0x24340b180dd0b96 0x2e6006810d0cce 0x134c26c84cb0345) (w 0x3ac0728a5e821b 0x2e433385cb0d1a 0x64461b89b28173 0x5fc090872884f3)))) (q (q (q (w 0x7646f444d99182 0x7c40fd81dd09b2 0x16c48680b90402 0x5f43b244d98cce) (w 0x37a40fd85cb0d1a 0x243405c81f109b2 0x82c33b40b98cce 0x2e605c88ac89b3)) (q (w 0x2e404d893d116d 0x19de28984748ccf 0x23061c183111c5d 0x18644c848eb8532) (w 0x14bc1c280f29717 0x1ae4035839f0292 0x23141b086290cea 0x71c3a186391192))) (q (q (w 0x3ce082812914f2 0x45c24c81411c95 0x14351862508fa 0x245400d80d90c0a) (w 0x1b0c23d863f11aa 0x160bb852f154e 0x19d434581b11771 0x71c55b88c908d6)) (q (w 0x6c42a385e8822f 0x264433e88e10ae2 0x17ec36186bb0dda 0x45c08381091176) (w 0x3a08bc17706c2 0x36f406184998086 0x1174045806b0416 0x151e0e38ab7118a)))))) (q (q (q (q (q (w 0x1c7c6b7820b1b79 0x178c1a786bf048a 0x376c2e583a306a6 0x3022b8c9071122) (w 0x1ac1058dbd0932 0x21f417382f50e3e 0x11ac5c580868933 0x25742998a6908c6)) (q (w 0x6c24c85710cf6 0x20cc02482c900ee 0x22446ed85cb10f6 0x12642b845e9920e) (w 0x232446286750116 0x376c2a385e9122a 0x143c3b281170e86 0x1428685110a26))) (q (q (w 0xcdc433817701e6 0x172444889070092 0x21ec41987af0b9a 0xb2079c5cb10fa) (w 0x1434290874313ca 0x12245f585070252 0x1864300411790fa 0xbc41c3801b010e)) (q (w 0x245423a82f505e6 0x1ae41d1839f11aa 0x1acc355867d0c7e 0x1c7a043c17709ee) (w 0x2d1c17a84990116 0x143429485130eca 0x376c086847b010e 0x17842f288d30252)))) (q (q (q (w 0x21ec08b886701e6 0x24842e58de90f5e 0xb2448689071122 0x2e433388eb0092) (w 0x34e069853081e7 0x11742318aa3108d 0x12667538e2e822f 0x14a61d185e30b55)) (q (w 0x14a42a3c2e718b9 0x1b0c35e867d13f6 0x151c5a345718a66 0x45c2b885e10bca) (w 0x3405c890d0b96 0x16ea079c0f300c2 0x318c29e41178902 0x17a60978b868ae3))) (q (q (w 0x3c230cce9d0e59 0x2c0c69c8e8f02a2 0x4bc4488313091a 0x82c0dc4625916e) (w 0x172c312868c8ccf 0x5041b4462581e6 0x18646d58229045a 0x2a842be853a8c33)) (q (w 0x2ff444886bb8b7a 0x3ac07280ed116e 0x3ce31280f31c92 0x37c40fd81f10e99) (w 0x205c0f8877c8c4b 0x1bb629085068d7f 0x1d0e41081f10f0d 0x7744cd87af8b96))))) (q (q (q (q (w 0x7c41008de4908f 0x211e0ee88470f3e 0x1eba43dc3971d49 0x77405c8847075a) (w 0x804394484781e6 0x3a6c452817f03f6 0x1d9243ec7af001a 0x208434681fb19c6)) (q (w 0x211c43e81dd0b96 0x1a2205cc0b901e6 0x7940c2884783e2 0x211c3cf487d8c4a) (w 0x3cc05c87ae908f 0x1ebe02280c28173 0x22b2448c38b0059 0x144c56840b98172))) (q (q (w 0x1db44368e0908aa 0xe8433d895d1492 0x1941c28397098e 0xdfc3c78a7f00ee) (w 0x4d429d8e590706 0x38bc74a8abd0622 0x226c3ee82ed116e 0x22946d686c4914b)) (q (w 0x22b66e68372914b 0x1c9c42786651302 0x117423684630cea 0x144c0b689630742) (w 0x204c3ee82ed0716 0x154c2aa89669177 0x11b44278e570aa7 0x24f43938077013a)))) (q (q (q (w 0x231641482ed0d0a 0x13e42ab8c250d65 0x11c422a84030daa 0x7042868b5b0782) (w 0x1dc03584d901fe 0x2c5c6ca8d6d0e4e 0x14ec44b8dcd1432 0x1f7417688931116)) (q (w 0x22dc00688291136 0x136640981771c5e 0x27ec2c9859712a1 0x364c6b8863b0506) (w 0x162450c45578e4e 0x22d45ad83bb0bf2 0x1ac04688bd00ce 0x15f420e80290aae))) (q (q (w 0x38bc176888b09b2 0x22ec3b688c50f1e 0x1f744148813116e 0x394a26cc89b1126) (w 0x21431d89fb0d36 0x297a2abc4631856 0x23741b8810505fe 0xe8433a88c90cca)) (q (w 0x155c42784d9070a 0xbb4462878f02ee 0x224c3ee8813116e 0x229443688bb0eda) (w 0x136605c889b1052 0x1e3c231808512c9 0x107c09a884f1b9a 0x29245f584030836)))))))) (q (q (q (q (q (q (q (w 0x222c45b8e2f09b2 0x229444d87dd05da 0x297a26cc0b91052 0x22dc717812f0626) (w 0x136605c84d90d8a 0x914008455791d6 0x2f045318a1b051a 0x22dc717812f19b2)) (q (w 0x2e444585570d8a 0x364340455789b2 0x232404388dd0936 0x19d41a9846908d6) (w 0xe840b8892712c6 0xe2c3c788890f7a 0x1b5643685131026 0x340c6ed820d008d))) (q (q (w 0x1c9c122828f00ae 0xb9c17a8cc105c2 0xb24414876d0daa 0x18fc46e40478092) (w 0x1429781050d86 0x21b4409883b0f7a 0x104456946d58f1e 0xf0427b83bb0d56)) (q (w 0x132c267847b0902 0x2a0461f8b28914b 0x1b5426988a5020a 0x1e3c0bb80491116) (w 0x2cd236ac86d1026 0xe842d58389070e 0x1af433e88a593f6 0x2f0a462c5330d86)))) (q (q (q (w 0x115c56783c10822 0x32cc1a748e188b2 0x14ec58b800f048a 0x1b4033828f053a) (w 0x133c240844f0776 0x27c470893f0996 0x15bc1c48606889f 0x1a2c2d583a10362)) (q (w 0x232427189fb0cea 0x4a446e874b0c76 0x2314269844f020a 0x20a4444883b0f7a) (w 0x117449e88131126 0x113e445809f11c2 0xa3c29d8b171a05 0x3304170835b048a))) (q (q (w 0x1444287844f05ce 0x27c49e80470daa 0x1364414889b066e 0x175c71788b70aae) (w 0x2e443688930ba2 0xd6e04d893c808f 0x4143558b6f17f9 0x118c23a8b290d72)) (q (w 0x19c14e8896889f 0x11ec27d8403080e 0x1c9c3558bfd00d6 0x2adc37786b9020a) (w 0x18ea2b7c84f0a66 0x181e4648675114a 0x229627181b11a61 0x133c06383ed07ad))))) (q (q (q (q (w 0x22943a581290416 0xb9c17a872700d6 0x1ef446486750c0e 0x118c44988891076) (w 0x139a452c4d3109e 0x1a2c3548605020e 0x133c1eb83db0c8a 0x237448a81050106)) (q (w 0x1ef42b784d3114a 0x12441488891076 0x144423188930bae 0x113c289876d0a1e) (w 0x1e3c023884f02ee 0x204c45b84d906b6 0x2e4436889b0aae 0x1c9c17a860689cf))) (q (q (w 0x139c03b808b122a 0x5dc22785110a1e 0x21b4023884f08c6 0x226c444883b0f7a) (w 0x155c40988291126 0x136445b835b0f1e 0x14843b640478172 0x213c2318b2902d2)) (q (w 0x141c082841b0a1a 0x11c2448beb1492 0x22dc717835b0f1e 0x204c26c889b1116) (w 0xda2023c0b90aae 0x3c4122832f02a2 0x123469c8b0306a2 0x22dc717812f0626)))) (q (q (q (w 0x2e426c80470d8a 0x1f7433e8d7a808f 0x11ec27b8ea70d66 0x247c1c2888b14fe) (w 0x139e2f9859289b3 0x14ea227c44f109d 0x38bc48f84d909ce 0x66c3b6886d0a26)) (q (w 0x226c41481930312 0x18403181630172 0xb9c4b144d9808e 0x213c529845d05c2) (w 0x5fc3b688bb0a82 0x18402d80631052 0x12cc36a44e79026 0x139c227c78f089e))) (q (q (w 0x1744717805b112e 0xcdc41488b710da 0x226c023816309b2 0x19d2273c0b91126) (w 0xb9c2f583a10f92 0xe2c45d82e10b26 0x20a444d817f0eda 0x18402d806302c6)) (q (w 0x1744273844f1026 0x16c0b188931c5e 0x20a402384d9116e 0x2e443683371136) (w 0xe241c3823e889f 0x1964165846b059a 0xbb431d860d0c0e 0x19d46e182cc847f)))))) (q (q (q (q (q (w 0x2bf433486650cb2 0x4141768a5f05fe 0xbb46b6823f11ba 0x20ec3de87dd1b9a) (w 0x204c0b188931112 0x5fc3c785110a1e 0x113c44b85130eda 0x20a402384d910da)) (q (w 0x191a11fc0b91136 0x29645a381410ada 0x134c08288ab06a6 0x17e430388c511ba) (w 0xb9c36f845d0736 0x190c1708aa31a06 0x20a4444883b0f7a 0x12cc409806100b6))) (q (q (w 0x1bcc647414182fe 0x133c23d83bd09f6 0x237426981050996 0x20ec3de8607118a) (w 0x101c23188131112 0x229455b44e790da 0x118c3c7881311ba 0x151c2734557909e)) (q (w 0x2c5c11f8141109e 0x58c449853b112e 0x136445b8061001a 0x143c286889b1052) (w 0x144c3b6817f0a22 0x21b42278e2f008e 0x134c6b041418172 0x181c462848111ba)))) (q (q (q (w 0x22d42cf845d0776 0x20ec3de85931546 0x16c031888b1112 0x30aa11fc81300c2) (w 0x8fc42784630c0e 0x222441d87bd05da 0x139e3c7886d1026 0x2314271810702cd)) (q (w 0x155c6ed84630e96 0x91411f8d1b109e 0xb8417282e715da 0x50427387dd0b2a) (w 0x1db40bf878f1c5e 0x113c28785130a22 0x222441d87bd10da 0x18c02481631126))) (q (q (w 0x22dc409806100b6 0x226c414804709b2 0x17b473c41418172 0x14ec71784891a46) (w 0x59c2b8859482cf 0x22dc0a081950316 0x11c031806109b2 0x2ff435d8e2e8283)) (q (w 0x3b407280eb116e 0x2e402381410d8a 0x63c0c986c4808f 0x338c34286c48283) (w 0x7c43b687270f1e 0x11c0ee81fb0406 0x3112023c0b91052 0x128466f40b9840a))))) (q (q (q (q (w 0x2eba0b3c4950766 0x172c433423f80ca 0x59e0b38bfc889f 0x14bc0028b1b0d85) (w 0x139e10f877089b3 0xdca077c0ef15e1 0x18644aa45578716 0x18c02d89088adb)) (q (w 0x12cc0ca82788adf 0x3ac07685bc84f3 0x80c10087048ae3 0x1e2465d877c8c0f) (w 0x64c0fd8eb08cd3 0x62443e41e583ca 0x186445b46a98c4a 0x1b560fd86c08d77))) (q (q (w 0x378c3ab81f90e25 0x1e140f8881e8dbf 0x1c160978bea8de7 0x19ac1cf8b2306e1) (w 0x2e5c53a43718cf6 0x2944ac47858832 0x7a439c47c9849e 0xb9413b8e8a8fbb)) (q (w 0xe4267487d85c6 0x304424a8a56914b 0x245f748ab8012 0x23160ca8e769177) (w 0xe0a470c0a71811 0x170c08b48eb8532 0x24361738cc0822f 0x249e189848d0b79)))) (q (q (q (w 0x24fe51b8a331279 0x2546006819b1875 0x23b24aac4150a09 0x4841b448ed832a) (w 0x86c10f8dab06a2 0x24f24b3c22d0452 0x4bc5ff4a5381d6 0x245c176897694f3)) (q (w 0x2a0671b8bd292ef 0x2f3c5f282211831 0x25542124acf879a 0xc440c989a692ab) (w 0x2bcc66249a7999a 0x2b4e7348e7295a3 0x2a7a4a8c41b12a1 0x4cc59c4af1820a))) (q (q (w 0xedc24284249637 0x2cd60968ba69647 0x2ce639181fd0e8d 0x2dbe10d822919e1) (w 0x1ada5c5cc1d113d 0x96a5d3c18f0326 0x220c1dd4baf8532 0x57c19781009773)) (q (w 0xd643f0410182b6 0xcc01784ce9787 0x2f4e0bb84f6979f 0xf5a5f7c8d50d5a) (w 0x4d449e84cf179e 0x1afe35f884097ff 0x307643981f11045 0x225a612c1f11035))))))) (q (q (q (q (q (q (w 0xdc261bc7f30b9e 0x1e0261dc1050d62 0x30743c44c25984a 0x1cd40ef8778983b) (w 0x7a439441df8eae 0x3036606881a987f 0x2b664358ad90f15 0x2ac408f817d0f35)) (q (w 0x80c091871103aa 0x318e3fd81dd192e 0x33166be810b1199 0x14c2666cbcf0159) (w 0x119403e8c8d991a 0x1cfc0fe871c99bf 0x5fc66641fd8c0e 0x181e09181d503b2))) (q (q (w 0x181a666c2010f59 0x1ab465d4607840a 0x18fc16589148d5b 0x5dc5e986b30d62) (w 0x34c661288628597 0x25a623289690e05 0x9445c18cc10ad9 0x30ec65d4d398966)) (q (w 0x5dc43989c31ab6 0x1f464f687d09877 0x1df439c81eb1bd5 0x23dc4474d619082) (w 0x7c45758afe91ef 0x30fe0f18c3e95d7 0xc46b7c5b506a1 0x12cc2b68b49185e)))) (q (q (q (w 0x35f61aa8b629ae3 0x1e226d6c0771ccd 0x338c7344b4d969a 0x24f40d981d89b87) (w 0x118c4354de3826a 0x2b6444a4de5907e 0x7c45528afe95b3 0xa245158372954b)) (q (w 0x21241c581f306c2 0x213c6dd875b0e72 0x4d45fb4a2b902e 0x1db257fcb350996) (w 0x27941c58df18b96 0x22fc1b5837113cb 0x20fc5f7877c9bf3 0x1ac40828df89bff))) (q (q (w 0x22325f7c4f717de 0x7b438b488d9cde 0x23c26fcc8170efa 0x1ac44514e098792) (w 0x2d641b9847b0cd6 0x2124515838b0512 0x20fc40b8dbb0eb6 0x190461b4a2b9082)) (q (w 0x19063558dd71b66 0x270c4df81fb1b65 0x6946e884ce9c6f 0x2ffe45f8bff026a) (w 0x14ec50c85270762 0x8cc2a58b749ba3 0x1dc5984e498a92 0x4d46f18407099e))))) (q (q (q (q (w 0x394e28688bf111a 0x394c227c44f10d9 0x81473486069ca7 0x394e7298e228c0f) (w 0x25e41ad806113c1 0x28ac3d280dd1362 0x15044e149b196ce 0x28ae70a8db3186e)) (q (w 0x35be1288d6f1a51 0x20743b0838b06e1 0x1aac35886b91bd6 0x22449e816309ee) (w 0x2b4c2b6847b0422 0x28ac09a84cb1ade 0x15b65b38b350966 0x395e0b6838b0a55))) (q (q (w 0x21cc3b08d570512 0x399e3058ea89cb3 0x32144b1876d0ed2 0x15044124e699cb2) (w 0x2074737c8230eae 0x2b4c1048d891cd2 0x48c5158d6f01ba 0x26c45b3856d16b2)) (q (w 0x35bc06e456d966a 0xbb46eb8b590246 0x118c01689630e7a 0x1d7c431886b0716) (w 0x26c42b6886d1036 0x35bc265456d966a 0x2d9c59a813515a6 0x15b40ee8e371363)))) (q (q (q (w 0x2cd41b5850d1ba2 0x133c09a89788adb 0x2d664228b5b078e 0x101c23a8b6b0d71) (w 0x374670a8c371386 0x36c41b086070e81 0x2ee4437888b103e 0x133c06e83c716b6)) (q (w 0x14346e881351ade 0x149429187d1166a 0x1442e7874a8c0f 0x229c1de84cf0246) (w 0x1abc35c869b0a5a 0x101c10084f516d6 0x26fc61b89c308c6 0x181c0ee89b11c2a))) (q (q (w 0x148c3e8847b0a1a 0x375a028cb590a4a 0x2d6c1e384cf026a 0x1462b6805110ca) (w 0x2bfc23d8e530ad9 0x1461b580510a76 0x1416585e5010d 0x1e94265804908f6)) (q (w 0x1ce45c18b030252 0xb471189790b9e 0x1df435f884b0716 0x1e8c40b884f0eb6) (w 0x12cc42088431056 0xe2c61d40058b5a 0x21e40e87610f06 0x1d9c44b88910e89)))))) (q (q (q (q (q (w 0x37ac35c86ab1976 0xe2c2f2839e8597 0x1ae423a87691136 0x2a9c35986ab0cfa) (w 0x4a4265847b09ee 0x28ac0438e6f0596 0x78c3c140879aca 0xb2e312881d0ec2)) (q (w 0x1616580870009 0x257408283711bad 0x354c23184751652 0x218c3c0886b0716) (w 0x1441f881b0ebe 0x16028850d0596 0x132c5fb80e70b79 0x2d6c7278d5a810f))) (q (q (w 0x21bc42088730f06 0x393c5ad44f78a1a 0x15b628688451bfe 0x2ee2303cbd31699) (w 0x37ac23a812915ba 0x374430386ab0d72 0x1f4423d84f70ada 0x13de28685250a46)) (q (w 0x172c43888a7111d 0x133c34d83bd1152 0x356c65d81050d5e 0x37a44468177080e) (w 0x13de28684f71c46 0x7a41e38ac10e7d 0x270c40e878316b6 0x7c44df452390de)))) (q (q (q (w 0xf1c26781291332 0x148c3798e9116b6 0x37dc0f888e68a47 0x13dc291856d9bd2) (w 0x372002c00500a2 0x14a417382ed1a72 0x19f44fd8b0310ce 0x1b0c35e8dd70b96)) (q (w 0x21ac612846308ea 0x20fc436881b10c6 0x162868051000a 0x1ac4395812906e1) (w 0x26641c58cbb005a 0x1d343bc878f0f12 0x4740ad40519aca 0x7c46fb44f781ee))) (q (q (w 0x17c457445239bd2 0x1d161b589e48e83 0x21e400287411165 0x10fc50c85268fa3) (w 0x2ed2448cae90a72 0x2cd45ff48a98762 0x2244454836b1363 0x2fbc6f449e5800a)) (q (w 0x27942278d651bee 0x22444548ae108f6 0x11a4f2c0050a1a 0x1d0445f8de3179e) (w 0x1df4231878a95c3 0x2d36714888a95ff 0x11c5acc13716e1 0x1d0445f8b4d16b6))))) (q (q (q (q (w 0x27963e8800513ca 0x189444888a91361 0x1f441b5800513ca 0x148c00287d115c2) (w 0x144f287d10e82 0x7f46e3881c800b 0x189614483748a47 0x22fa3e8ca2b1bad)) (q (w 0x2d5c5a849b19122 0x323c0bd817918a6 0x1e2433485cb080e 0x181c1d4878f0ede) (w 0x396440e460788c6 0x1dbe6f688168cd3 0x25e429786410d71 0xb9c1ce46419c6e))) (q (q (w 0xa0c1a982df0cfa 0x14ac60382510d66 0x37409488711976 0x172c6ab816d0716) (w 0x1d8433489c309de 0x21e44398841103a 0x14254850d1152 0x14bc4ae83708cd3)) (q (w 0x1d6c3b7838b13cb 0x336a3b7c8171b76 0x35c2515c88d169e 0x55457b8c6d0136) (w 0x28ac60382511ade 0x321429686b90d56 0x28ae09484d3155a 0x32ec04087b309b1)))) (q (q (q (w 0xea431f86ab1aaa 0x2a9c02886c30d72 0x28ac1658d650a5e 0xcdc1b585ad0966) (w 0x134c32081290ede 0x1c1c4938c9c80a3 0x58c0b68535127a 0x32ec144858719be)) (q (w 0xbb40b844d9880e 0x1c1e4118767112a 0x1ae435586d109b1 0x1bdc41244d98a5e) (w 0x58c545852b0def 0x7740ec8c4500ee 0xa24203812909b2 0x359418e852e89b3))) (q (q (w 0x37438384d90596 0x1904094876f00a2 0x13bc269850d0cd2 0x14600284a91152) (w 0x17042c982910dfd 0x1db218ecc671bb6 0x258c1ce85ab0bc6 0x27ec18e80dd05da)) (q (w 0x14b436186bd0cfa 0x388c3a2804708c6 0x239c45f8df7115e 0x134c28680511122) (w 0x10fc1dc88a909de 0x1425485270866 0xd3c12780f280a3 0xd5c3f48129180e))))))))) (q (q (q (q (q (q (q (q (w 0x37433e839f06a6 0x2b7c29782ed0d86 0x1d7c43581fb0716 0x144436881b10c6) (w 0x134c28688a909de 0x2592028c0050952 0x378c03b8c9d19f6 0x7a45a2431d9082)) (q (w 0xbb4144831d0f06 0x3a3c43889df01ba 0x355c4e185cf0b96 0x1cfc42085ad10e6) (w 0x160c459431d90f2 0x23941fd83ef063a 0x21e440e887516b6 0x144292800510de))) (q (q (w 0x86410a8586863b 0x5ec0bc867f0bfe 0x32ec1d2801f0d1e 0x1aac36888a716a2) (w 0x2a2c29686b9139a 0x38542a8840708c6 0x7e45f8c3712f2 0x277c2978daf01b9)) (q (w 0x1ce4711820106c2 0x5e640b884f1096 0x101c3b98aa51bd1 0x277c4468df7008e) (w 0x25d41b689a882f7 0x32140fe8aa70a5a 0x1dc64e847b1b12 0x143409a8de3149e)))) (q (q (q (w 0x30ac3038ad88433 0x1ae431f89cd0d56 0x864708852f0d86 0x31521abc50d0966) (w 0x101c54580771bc6 0x3741ab8823104a 0x7c747817902f6 0xf6c1fd83fd07de)) (q (w 0x143425984ef076a 0x7e25484d30b5a 0x27b45a684c11501 0x1400f88e50a92) (w 0x7e18e80510a4a 0x37a410c877301b9 0x1ae423d86ab17a6 0x118c09b852d149e))) (q (q (w 0x22bc7118e8f008e 0xfbc2c188bf1bee 0x143427783b507fa 0x2d320bcc4a909a6) (w 0x5e4472854d15d2 0x1494002831d003e 0x277c6eb401f80a2 0x172c6d8886701ba)) (q (w 0xfbc606873d06c2 0x21ac5ad88e507f6 0x20fc436881b10c6 0x144292801f10ca) (w 0x372002c0050a1a 0x2c9c1d1401f93be 0x1cac0f9874c80a3 0x3a520bcc1df187e))))) (q (q (q (q (w 0x26ca0bdca63114a 0x1f820efc135134e 0xa3437f42198bb2 0x1194584431d8616) (w 0xdb66558afa86af 0xdfa158cb3d0561 0x1ba218ec381063a 0x1ab40e4439d84a6)) (q (w 0x136649d877087fb 0xa96035806f0549 0x132c267847b1661 0x95409b8a628a57) (w 0x1840c2821c8a5b 0x1dda2f1c91f1732 0x1fec40281f118c6 0x19060c08a0e8c0f))) (q (q (w 0x30dc70a8407139d 0x19fe342872c8cd3 0x159a356c3d31271 0xdf2374c3d304a6) (w 0xac449d8185043a 0x258455a42b1967a 0x81c39c81dd190a 0x212c0c0864117ce)) (q (w 0x6240c287a48e0f 0x1d9e29685e28e8b 0xd5a3b7c12709dd 0xa6410e435783de) (w 0xb9c1c28c5e8ee7 0x10cc4dc47b3873e 0x7c423a4433887e 0x1f943fa87eb0eea)))) (q (q (q (w 0x128c2578d8c887f 0x22960f6870290cf 0x22ce44782410fe9 0x382a4b0c29d1c69) (w 0x216c4114975800a 0x173c445485b8eae 0x27b60918bb29353 0x12a42778ab313d6)) (q (w 0x3744203846309a6 0x270c61b8e151c6e 0x22a428689791bae 0x28ae2e7886c93d7) (w 0x266423a896b1bf9 0x270c61b8e151b66 0x27ac16589791456 0x943ba496b8a1a))) (q (q (w 0x1ae43558a8f13d7 0x1f840fd87f508ea 0x1f943a987eb0fe6 0x25ae286896b0fd2) (w 0x323c27a89ed09dd 0x1ae44e686ab16d6 0x27b6203846308ea 0x21d23d9c7b30745)) (q (w 0x25aa515c76903f6 0x36146d8496b9362 0x26c644d878f05da 0x2a2e43c81f10f1d) (w 0x2a963f581f10ee9 0x7746cc8a8b0b9e 0x6d406182fc954f 0xc7417282b70366)))))) (q (q (q (q (q (w 0x15dc1ff8bcf06da 0x94c3568a8307f6 0x36c444d436d8562 0x190438383590b9e) (w 0x173c4d8884e8aef 0xdb406e89c10aee 0xe5c28689a916b6 0x3742698ea88aef)) (q (w 0x118c35c836d16d6 0x1fd421f840716b6 0x1fbc3f587f3004a 0x15dc3f487e50ff2) (w 0x25d41cb850d15d2 0xdb645f85f112d6 0xdb44ba8397154d 0x108c4dc436d92d6))) (q (q (w 0xe5c2928b3d0be2 0xdb61b689be8847 0x203a21fccb90f11 0x2a3c35586b908ea) (w 0x7ec3ff880d0eee 0x2daa292c7fb0eaa 0x11d44f686b90952 0x22a40fd8525101e)) (q (w 0x1fec2868755100a 0x203440187ff080e 0x2b0464b4525800a 0x1ae40238531078e) (w 0x15de2318b6b16b2 0x172c6d8801f1015 0xfec1f7873306c2 0x181c407857709d6)))) (q (q (q (w 0x101c2928b5b100a 0x1ffc40987fb101a 0x1428688091006 0x3ab46b0401f86da) (w 0x205c427884b0e72 0x2e64030891e87f7 0x123429689b28a4b 0x29b46c6853b1c6a)) (q (w 0xc442fa85ed134a 0x248200fc36d003e 0x16002801f0e82 0xd2c0188c6b09dd) (w 0x4d45318e9502f6 0xe144a545778622 0x149417680850bdb 0x186440e88750f06))) (q (q (w 0x5ec0828137008e 0x37474784ef07f6 0x2c74a43fb8aee 0x4a46ed8d1906ca) (w 0x10cc2bb82cb07f6 0x22a444885270772 0x375443383110a1a 0xee61b68005003e)) (q (w 0x25043c382250f15 0x3046268c491b12 0x362c015803109a6 0xa0c06e8a6302f6) (w 0x6cc0da81371a5e 0x178c48f81630302 0xe5c21187671732 0x7c0028dd50772))))) (q (q (q (q (w 0x175444e400586da 0xae50a801f8b9e 0xd4463d812f0439 0xd4c17f8a1c82f7) (w 0x6ce1288c0706a2 0xd1c10f802f05c9 0x9dc62b41b5861e 0xdb617080dc844b)) (q (w 0x16121dcc0391a59 0x23546b343fb880e 0x1ec0e54423838e 0x149e03c81ca8867) (w 0x22ea2bbc40d0c41 0x2f3c5674585805e 0xbb46e789168be3 0x17d604282ed1b0a))) (q (q (w 0x112a303c6110745 0x1ac0dd46118d2a 0x137c271868a8c33 0x101c14489648d2b) (w 0xb9c5dd80dc8e0f 0xe846bd839f06a6 0x2bcc4da823a8e83 0xd4452c8d1d04ee)) (q (w 0x7223b3c251180e 0x1e260b48c0f1196 0x72a3f4c08d08b1 0xbb441346118c22) (w 0x126c25a868090cf 0x1a0609b892c8937 0x118c3a48b151099 0x38bc44e860b09ca)))) (q (q (q (w 0x7c469a885f09a6 0x1e3400f87f7104e 0x214225489190ee 0x117c28885309153) (w 0x224644888989177 0x314a465c12f0d25 0x4dc465492d93ae 0x25ae08386049197)) (q (w 0x27a2479c27711e5 0x1e34748874906c2 0x301c6a081050252 0x22745fa882710ee) (w 0xb7c17389e100ee 0x7c3fb8e2f04a2 0x1e3474889e892eb 0x1fdc08281350252))) (q (q (w 0x26c64138877003e 0x2d1c33d85e11729 0x1c94101846d0746 0xc9c62b82f71132) (w 0xd4c4d8835104ee 0xb7c03b82e712ea 0x2fd4413887713c2 0x1fdc7178251113a)) (q (w 0xadc1124975803e 0x2b2468789e6844b 0x8ec1b780e101d6 0xaec15c881116f6) (w 0x209c443828d0522 0xd4417f89750506 0x7c3fb8e2f04a2 0x26c623188989023))))))) (q (q (q (q (q (q (w 0x13941e68533109a 0xd9413f874913be 0x19944ae881118ae 0x2fd443b86750cf6) (w 0xd3c1a88327113a 0x7c3fb8e2f04a2 0x226423186489023 0x277c74f83cd109a)) (q (w 0x221c1b2827f0ece 0xb8c03b8bf510ee 0x25d41a88327044a 0x1fdc7178251069e) (w 0x2b246874767803e 0x279c11d80e101d6 0xa3414882bb16f6 0xe7c1c2876718ae))) (q (q (w 0x25d441388871022 0xd3c1a8832706a6 0x7c3fb8e2f04a2 0x1e3404a87248577) (w 0xb8c15d81f10406 0xd3c1a88327044a 0x38bc128882710ee 0x8964ba801f0fee)) (q (w 0x3304479823b1d01 0x8944658299053a 0x38bc5fa825112ea 0x72a112c01f0fee) (w 0xaee03c80e381c6 0x217a3b3c13517e9 0x3409d48119a6a 0x4843a4485f800e)))) (q (q (q (w 0x1fdc0f882010f1a 0x23ce4138877003e 0x7c3fb87670f19 0x25d613082cc8ecf) (w 0x292c20e823b0d21 0x1dc00f87f71196 0x1f6c3b38085109a 0x27064088e2f044a)) (q (w 0x224611288910fb5 0xf3422c845d0a66 0x232c0e28877011a 0x1ae400f87f71022) (w 0x4144e081cb1192 0xeba465c76711e6 0x10ac27284e309be 0x26c422485330a62))) (q (q (w 0x22142a888cb109a 0x1d2425988771072 0x7c3fb88110252 0x232435c863b0d36) (w 0x23cc08289c10396 0x29a21d7ce2f0ece 0x1ae40e288771122 0x1c9403c81cb1192)) (q (w 0x41411287db075e 0xebe44c876711e6 0x13c01082610551 0x72416882cf01aa) (w 0xc7c31f897f0396 0xaa62458a9e809f 0x10ae004874f17f9 0x1b3a3a7cb911409))))) (q (q (q (q (w 0x25d436e46cf84d6 0x1d9e11e8a068dbb 0xeec3a48c4706c2 0x1dc4ff88e50942) (w 0x2a7c1e68e450476 0x118c4268691128e 0x22747548bf508ba 0xebc4138877110e)) (q (w 0x8943ed889910ce 0x118c722884c8943 0x209c43b860b17ea 0x22641d782250fb6) (w 0x89644e84a109a6 0x19f41d1804f0741 0x52406881c6809f 0x25fc6e240d1820e))) (q (q (w 0x89471741078cfa 0x5f408f8692844b 0x1dac3928ab10172 0x7ec101878d0e92) (w 0xebc11281f10402 0x7c3fb8877104e 0x6ec4588160803f 0x56c45880ca82c3)) (q (w 0x2ee05d81c2844b 0x37720a9c19302a5 0x3467743af811a 0x6ec0a780ca8943) (w 0x18fc0e5460b80e2 0x1c9623189d08d27 0x1d261fa83ef14e9 0x1e366c7809f043d)))) (q (q (q (w 0x1f6e18780e50705 0x28423fbc98908b5 0x2072408c19901d2 0x290400748278a66) (w 0x112241cc2991906 0x1194646484d921e 0x21de128856690cf 0xb92442ca1b06d1)) (q (w 0x11e2443c35106f6 0x4b43cf4891817e 0x101c44b48998266 0x3c0058d00913b) (w 0x21cc6ca87829197 0x27c67548f38e3a 0xa8e15182a7000e 0x2a8c11f809f00cd))) (q (q (w 0xaac1b949b18836 0x2c9c5e149c1856a 0x27b6072879e93cf 0x281622489d70e05) (w 0x2f84201816313c5 0x2a1c48a4a158a0a 0x64c69f4a1d82ee 0x1dfe04e877e94eb)) (q (w 0x108e72d84231005 0x2a3e004813116f5 0x2a9e2c784311619 0x2d1a556c1e91989) (w 0xa446cf4ab185da 0x2b861de856495b3 0x256a574c4190a15 0xd9a020c041024a)))))) (q (q (q (q (q (w 0x3dc0dd495b8662 0x181e19d86069613 0x2c36118823505f5 0xe140e381630639) (w 0x18fc1d183a10676 0x2140a34b158cfa 0x15920a3c2ed122e 0x9ec03b87938f26)) (q (w 0x2c9e1238ae305ca 0x115c22c840d17b1 0x11b42984b318dea 0x2d3e2318532967b) (w 0x363a5abc51309f1 0xfc01d4b5984a6 0x2dc604b845896d7 0x128c27f80ed0921))) (q (q (w 0x2e562e981a29723 0x2a0c387823d1c3d 0x25fc28c83bb0dea 0x14343fa85310d86) (w 0x1fbc3f5843908ba 0x2ece229845b00ee 0x60c5d88cd703a9 0x7e43ba87310ea6)) (q (w 0x7e60ee81ef03fe 0x25c28d87cf0ee9 0x1fac0fc870f0dea 0x72c3ba41f98fde) (w 0x114c0fc8bb283ff 0x16c3e0850908b6 0x2cda0fcc45b013e 0x2e5c2858a83091e)))) (q (q (q (w 0x16ec25786f48a37 0x8840c880eb0152 0x392428d84ff04ae 0x11e2257c45308b6) (w 0x12bc04980311506 0x11e6229843908b6 0xb4416987211841 0x29242ed81a2895f)) (q (w 0x116c23c805b03f2 0x135426b868a83f3 0x135603d8a0488f3 0x287a28dc16d16ad) (w 0x9a400b82ad0646 0x52c1d180d10292 0xfbc5df40178396 0x141a068c45708b2))) (q (q (w 0x13520cec505033a 0x22544258c85080e 0x78c38047cf8e46 0x93c02388748e03) (w 0x62435b4a0584a2 0x298c7204a1f830a 0xd9442c4b37940a 0x5c1cf4b5786c6)) (q (w 0x1adc5d388ea802f 0x23ae59b812b0262 0xa6416e805b0705 0x2ec61c28b3285bb) (w 0x1dc0bd8e890396 0x220c43e8c791956 0x1e2c0f48353020a 0x20943a3827711d6))))) (q (q (q (q (w 0x2cdc1a2834305ba 0x31da475cb5710b2 0x5ec4914bb38532 0xd144758bb318ee) (w 0x32b2475cb370686 0x2cdc1a188eb051a 0x3902146ca050692 0x252a146c28d0622)) (q (w 0x16c0da434383da 0x21d20dac34705ca 0x14ec53f434983e2 0xa6c5b082510faa) (w 0x4dc35b48eb8532 0x8a417d494b825e 0x78c3b642fb8456 0x5dc4074a059052))) (q (q (w 0x383c40e4b3790d6 0x2ed62448d5e9767 0x2ee64e181350c79 0x7a166c2ed0599) (w 0xe1c5db4bbf8ba2 0x107414e85949787 0x28ee20c8a3a97a7 0x1692426c84d0b51)) (q (w 0x148469345a58862 0x2f861058cb497b3 0xe025f3cd63169d 0x6e25f7c3970302) (w 0xe5c54c4bfd830a 0x2ffe22e8a029533 0x113205dc0bf0175 0x1e44f84c0d810a)))) (q (q (q (w 0x149e0f685269843 0x309617382ed1a79 0x1c0e17a88d90e05 0x1cfc3c181e91765) (w 0x174c40c4bb39d22 0x1d621b80749877 0x37261fce5f10e9 0x275c6064c4785ca)) (q (w 0x1bcc43749d79b42 0x321467d88748de7 0x292c20e823a981b 0x2efc4384c499832) (w 0x1e1c597871e98af 0xc1c5bc4c639042 0x319e25b844a96f3 0x205c3bc8c5510b5))) (q (q (w 0x5dc00081c890b7 0x245c0e3878a98d7 0x112a636c67d0c7e 0xf943674c8588ce) (w 0x9c450d8d4e87cb 0x1a4e03b8692991b 0x33e4741829d13c1 0x15ba64bc0a7026a)) (q (w 0x85a2b7c06113c2 0x116210bcc5b048a 0x3082656c45b0862 0x32d638887771ad2) (w 0xf34246812f09a1 0x8fc55183829973 0x35fc64683509977 0x299415c83111886)))))))) (q (q (q (q (q (q (q (w 0x33166c680ed1732 0x335e01c803714c5 0x24cc2b28a830af5 0x140c2f78b9899b7) (w 0x109c29d8a7f0b72 0x3442281c0070622 0x163448f8383072e 0x336c2818a3510a6)) (q (w 0xbc22c8cad08b6 0xc4401a81370262 0x336e66b8009000e 0x163463b8dd51a35) (w 0xc441a882491a5e 0x163401485b88b1b 0x32b422d85030afa 0x336c1a8803104aa))) (q (q (w 0x3892281ccd70622 0x21f4385458d8062 0x16e42e285ef14b2 0x4dc41e45c58622) (w 0x954711470b94c6 0x2102281c5030e16 0x3482385c503008e 0x1e94292832d072a)) (q (w 0x29b46c685390f42 0xc444c28271108a 0x17bc292487d868a 0x1ed4268883c98ef) (w 0x1e9418889850f42 0xb144e347a18a06 0x31dc3d082951af2 0x1c2c43e83311a42)))) (q (q (q (w 0x2114281834504e2 0x1f6c15c88ce858b 0x1c2c63b87a48e17 0xc44162834b0a06) (w 0xcd470e8a928e17 0xd2c281870b1aa2 0xcd61258311058a 0x14941ca83911aa1)) (q (w 0xcd41258d8d0faa 0xcd618882c50696 0x35ec1d0854701b9 0x78c0e388c90cea) (w 0x1d140c9875b0efa 0x1f6c1c187a502c6 0x151e08288170622 0x17450581d71bf1))) (q (q (w 0x1f743be470b83ba 0x1c2c3d28bcb0df6 0x1bf456382ed11ae 0xa0c1bc88eb01ba) (w 0x212c28183850a8e 0xb141a5823d102e 0x1e9219ac3350622 0xcd437dc9a5119e)) (q (w 0x140c18882c50696 0x1e94097883c858b 0x35140b7883e866b 0x20ac3be885f038e) (w 0x20f20b7c1050f46 0x90c327816f026a 0x288400e85511192 0xbb446b853b0cea))))) (q (q (q (q (w 0x1c2c06e85c51af6 0xcd416e829f00ba 0x9741b2827704fa 0xa0c1bc82b91aa2) (w 0x1bec1c2832d0a8e 0x205c1628a6316c2 0xc4419b88451096 0x1d04413401d8a06)) (q (w 0x1a9c32a867d0d72 0x17bc6c6847b097e 0x292c0d1838509ba 0xda411985c50a76) (w 0x2d842928329020a 0x15ec2b083d882df 0x9761b281291a36 0x14ec525816f1245))) (q (q (w 0xca41b482330b8a 0x217a13ecb610a4a 0x14ec525827d15aa 0x9741b482330b8a) (w 0x19422d88b5077a 0xde415c829f00ba 0x2d841888cbb08ba 0x2ca213ec5250652)) (q (w 0x206c3ab881d0a26 0x9740b742c58ef2 0x16a42cb8593072a 0x18c45a832905da) (w 0xb1463686eb077a 0x58c29281890336 0xb9406e8193020a 0xd4c188838300b6)))) (q (q (q (w 0x23343c5416f96c2 0xb2c162816f073e 0x66c031805b08b6 0xe0c0b181890326) (w 0xe145b0835304fa 0xc4465d845d0a4a 0x246c298416f820a 0x128406e8c131af6)) (q (w 0x19d422e83a105ce 0x144c298425d8d72 0x9f633d895d0f06 0x35ec17384a101b9) (w 0x3aac3c0827d0742 0x97446481c70f16 0x117429283850596 0x66c0c9818902c6))) (q (q (w 0x97416582c484bb 0x58c0c481930336 0x4141888cbb08ba 0x14ec2638a7e84bb) (w 0x348213ec45b1212 0x15742dc8ba90a9e 0x19422d827d0496 0x299455e82b900ba)) (q (w 0x1494188816f04ba 0x323468d89a082df 0x9c41888a650572 0x17bc2dc425d865a) (w 0x32c4352427d8622 0x116c13e855d1a36 0xcb412e806300b6 0x5bc1a8834b04e2)))))) (q (q (q (q (q (w 0x33120b7c3110a4a 0x5bc15cc2210bde 0x25dc3bc42c58a92 0x183416581c90f16) (w 0xd4c03b82d30cb6 0x37474a855d0fee 0x35e40b181990506 0x247c2f18d4d1216)) (q (w 0xcc468d82c51732 0x5bc2a48221198a 0xd441a58271047a 0x15c410d42c58622) (w 0xd44162827d1732 0x872162c16f0622 0xae216ec91f119e 0xb1416e827d0a92))) (q (q (w 0x76281801d02de 0xd2c1a8825d1731 0x28c0ed416f8622 0x31401f820c84bb) (w 0x149416e420d818e 0x1224716853a84fb 0x1fa44ed42b99802 0xb7637682ca858b)) (q (w 0x3a5a19ac00d1885 0x2453c450382fa 0x17160048a5c8a8f 0x269a32ac9dd12a9) (w 0xdac39046a7800e 0x1bf61d88e088df7 0x25a2385c00d1021 0x78c3c441ef83de)))) (q (q (q (w 0x6d61bd81b48e43 0xb122b7c05b0add 0x64c41c42c5800e 0x182e105860a8e8b) (w 0x15ba1dac3b50df9 0x34746456f800e 0x10ae097842a8dfb 0x7223a2c09b0e89)) (q (w 0x1e0603c82eb11b2 0xaea3c4c4d3169d 0x25745a742bb85d6 0x1e960c18a0c8f43) (w 0x1f6e61a805f03a5 0x1f761ca83911a35 0x329c13d80a51c79 0x72a408c3d11272))) (q (q (w 0xf4c1104827925a 0x215617388549073 0x2fac26881911071 0x2a0241cc4891cda) (w 0x2f7a43ecb6707a6 0x39345f248cd8dea 0x306461783cd000e 0x2f5c22b48d7983e)) (q (w 0x5b43b048d9916a 0x13e662c84f891d7 0x13ec27a81631b21 0x242603e872289eb) (w 0x1082485ccb70f0d 0x4bc11544218862 0x6f40bc492d826e 0x1540e1493983ba))))) (q (q (q (q (w 0x204a4aac1a70342 0xac2399c73306c2 0x9ec57142b1872e 0x5dc685496992da) (w 0x2696289802c9343 0x16f24d3ca33034d 0x2bba4eec48d062a 0x255449c4a0d84de)) (q (w 0x16c0d3493983ba 0x2400680aa9443 0x29e61b0873e94bb 0x2a4e0ee81bf0595) (w 0x2b92545ca8b1051 0x135231acc2b0c6a 0x210443a871d19f6 0x210443984070f06))) (q (q (w 0x1f5c36c44d590c6 0x26b608e89ac8faf 0x1df43c189cf0f15 0x2b1e47284f6939f) (w 0x9144da827716c1 0x26d66c18782848b 0x19a64e186691bad 0x2b563c580851095)) (q (w 0x1b0c33e83a3137d 0x2ea608e80f095df 0x7025efc4e50e69 0x6f2029c0531442) (w 0x16d458941bd92aa 0x1e3417249558a76 0x304e1038e648f1b 0x124e28484930a15)))) (q (q (q (w 0x46c5f8829d0f19 0x310e6038d3b04a2 0x1e7a62cc41b1d41 0x1c72636c1950322) (w 0x1b7c3b0881d03ee 0x2094231881683ef 0x28be20f8a2e8dbf 0x1cae39583610f1d)) (q (w 0xd4c1a58d19026a 0x323609a8d3698ef 0x3a520d7c3e3035d 0xe5c0bc43e39a5e) (w 0x329e1418d0c82f3 0x31fa5fec0f717f9 0x31fe189848d1972 0x1d4c38781e10fe5))) (q (q (w 0xcbc0ad41e18fea 0x35943aa4cb182be 0x5ae6a9880302d6 0x1d563ad838b102d) (w 0x1c0a65bc2891091 0x3840dd470383da 0x159218dc31b01d6 0x32ee1258b6104fe)) (q (w 0x78e3c581e30ed1 0x2b3a662c2ed0b51 0x23fc310845900be 0x336e1b0875691ff) (w 0xe7c29881af0a5d 0x18c433a86b90742 0x6be1c586371192 0x12318c1fb10f1))))))) (q (q (q (w 0x80c3934cdf9492 0x325445b4ceb90f2 0x2464a4cef9c5e 0x1db41038726992b) (w 0x336e66d872899f3 0x16aa67dc5e11b01 0xfae1f483eb1222 0x1e0c40e87211009)) (q (w 0x155436747218ec2 0xc4c07289849223 0x342e29c85709a03 0x33c2579caf319e1) (w 0x159c01b8c751936 0x28cc362893104aa 0x22dc5fa8d0b0a72 0xe2c4a287009937))) (q (q (w 0x120427484ca928b 0x5640ee8ab29a1f 0x32fc4e18e4b08c6 0x384681896d0502) (w 0xa8426984c50656 0x330c0438a850b7a 0x1b144ee8927091a 0x1f4c42783bd07a6)) (w 0x14e444583b1081e 0x271c3c880650806 0x2a19136 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,1094496220117393614),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,1188999232510689289),(14,133603213631566),(15,1982578),(18,12215115830),(20,134706483552362),(21,1982646),(22,4464548965583463874585),(30,14027440272),(32,6752269527285920596103),(35,126456119214177),(37,15436529779),(39,71946493676246668789299004826024402958),(40,11806735945873540644896),(41,36558191914900458220800452084559372427),(57,712768),(58,111611974221965),(67,73450582442805770187129014),(92,824246153520562329),(93,66498631664601462463430801),(94,1053944574902657067),(104,8412710712440176369806),(105,136129065524031293014963678090198262218781),(109,299613830707999702000601530415),(110,1425454),(111,321263112565330333312722423503567937839244),(113,14508844018487257410486286),(119,116010826260627),(121,69519986739721033346719776),(122,927841585306673206),(124,64383048328715367900954771),(128,534854175943384603354314457224),(131,1072111387911702669827462397966),(134,945838393240854617),(139,133605092925618),(143,87421443252359),(160,842260551895662712),(161,1072082975572320985181528924174),(163,279798327561762288056119066655),(169,1058448728715944075),(171,1058466873409495179),(174,123615100291544634567647238),(176,37887237359087562859652910133361606792),(178,123615100178952994481725446),(179,599232500292500697545736077446),(181,8043618172539943247899),(183,1094477526070411414),(184,29319808829428677921341469),(188,851283144514666529),(189,64986515114354248252702858),(206,66499000698567076326113426),(208,981886983952629915),(209,1753174),(215,390660774542806199975480254115423709274138),(216,11806208973589042167833),(217,4685689757393953241241532473016346),(218,6899906540717217112215),(222,4462669911486872350414054800654482),(230,10551947470165627813902),(239,73450176483814163774324870),(240,579410950266383153657041829919),(241,711654510548230177),(242,6899798441129268748321),(243,3579078221848289452046),(247,3579082724898160984081),(251,10470162465),(252,4929197528786737898674918973161646),(254,83572547919905),(255,86444911428887246354432014),(262,515036254908655006599934476423),(267,579424854020289055635369484460),(268,12214657088),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(274,37887480728195765903539943364824760456),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(279,932341891634380939),(285,16242262243),(287,114363102224523),(289,10847144912192706764806),(290,8966176068551893704873),(299,8523413684433464967302),(300,599232499111764944048062873734),(301,8486322025257252274310),(302,932332544376094855),(303,14362214489),(316,8080642278820653785222),(318,8965964399369407094918),(325,737839769391406242160554893322),(326,102816619552880),(331,1058472916629209118),(336,601710194387062241091422625912),(337,70730646913613845308473515),(338,8633859946850014077069),(339,1053944578930204810),(340,8523382168583599734931),(343,851283146058317978),(344,1094477525533565062),(348,73450877604221746274427030),(349,19646778751849431402987537),(350,73450766716523544792621120),(354,7674777888649368551563),(357,10604478497),(358,11142342363015744405542),(366,986403777719517217),(381,797232801355219078),(384,11289920813158069854226),(395,950361788171845811),(396,8929066404873044705419),(397,599229476797202399425694245004),(398,73450656103665879947215002),(400,102816485294234),(402,128150416794022560659816468),(404,103916131229862),(410,134156727279763),(416,56524108186547236784939142),(417,19647258394216395255717902),(420,61577013501983),(422,1630361895557636173),(427,3579082724901046706193),(428,10201014327),(429,7932924206644854997131),(430,12987485162342346924063),(438,96768432914478),(440,1059731987518848873676346228762),(462,1040428282691068039),(470,824246703410593939),(471,62871780292669494613074056),(474,118210990121095),(476,109413756493959),(479,12027736550504451858438),(485,8043694749126906568850),(490,1058466322915647630),(496,1094503917571096746),(497,73450729886136926427529366),(498,297137347494756763937762803746),(501,279801350429790208583092281358),(504,1094502817254269129),(509,267427390608980068933149515790),(510,264946977058585738679398121486),(517,15052948530999511834634),(528,1053962173599563979),(529,86446239720617418101612566),(530,8634067138824709456076),(533,8486470661088258408595),(534,120409073991837),(537,10551893412126692392977),(538,129207784546474),(543,8634058098081557733406),(551,15436824666),(560,12987052816778052313120),(570,12987016787981905813536),(571,279806791223248854756226211866),(572,123314123386405015691821122),(574,12470512451469814947858),(585,8929210537655118545042),(588,569521333742899498833608409227),(589,34458075608697675058839570),(591,8966158069548157419667),(592,96768768565387),(594,133605831123122),(599,91282533294879697443012622),(600,1094492921246490777),(605,29319845736439718850330655),(618,579421832443497172223551340570),(620,73450877460084016599351430),(622,10201276503),(627,70729060313450381449445510),(634,856711332602670283501880361034),(635,65289927079803932852248712),(636,27808651518889292021841934),(641,824246153520504977),(650,32947139713123221101887532),(651,247616118703174372530829410332),(653,12765583798203610259485),(657,10201727009),(658,1094478076094898315),(659,10551830369978246414353),(660,911220587444230069240163860512),(661,534855082268526168386226962446),(662,8966158069546815512711),(667,118211795427475),(669,15705358563),(670,16242229475),(671,16443400371),(672,279806791223248854758038175773),(675,8486488680436113793171),(681,31738103154494604124217358),(683,11584848044703789326362),(684,111527207249060129654824974),(694,15436333089),(695,7896138809287613046923),(696,133605830647955),(698,13282196222757367775272),(699,8523382168583667310797),(700,15638249640),(701,15638003880),(704,34156139337730741036646417),(705,1094503917571219657),(706,1089990971020664967),(709,15053002578592818323462),(710,1094477526070321287),(718,1058470169058599051),(721,9003065071243036688555),(722,7564079388915934544008),(735,100617260548153),(736,100616656593031),(738,8486344547653704138899),(739,134706416484532),(750,15053083658781287170102),(753,8965964399369407144070),(755,1020099166546597742856454406176),(756,968376736504135827),(758,57124143269711187126960142),(760,8523368657784717566090),(762,34155069282441135797829663),(765,14351864145614343323654),(766,936862532081139847),(767,14499438098204019736582),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,19647073926784454924361742),(772,247606446115881701997610811420),(773,4462667441652123926058495919726737),(774,3514655),(775,3547451),(776,6775032974612055878588697816588302),(779,3350797),(780,66496823744058005491163275),(781,3481873),(782,3514641),(783,3547409),(784,1040449725382910154),(785,118477903405421912725274630),(786,11585037195888675905562),(788,3449113),(789,3514649),(790,3547417),(791,29319808829438023770046493),(792,65975060013085),(793,133605831155925),(794,18777536180887004683810397234389057567),(798,1753184),(799,3547423),(800,968376734893449369),(801,932341341543014539),(802,14499591248083033849922),(803,2434136767347830231678982132613144),(804,532377691032703401500782886926),(805,932345739992227975),(806,91277847339953085911261201),(808,3350823),(809,3350827),(810,1053963273782313099),(811,8670996655769147531464),(812,3481903),(814,34155991687194967395319822),(815,36225641326465495359313068010533896209),(817,3187015),(818,3383611),(819,56825306493165181198278796),(820,70730204047575460079730702),(822,932345738918355079),(823,65893947393870761792094364),(824,3350845),(825,80273610948675),(827,106389641527147222668673053),(830,3547457),(831,48060594291948071934803992),(832,972895730905047175),(833,14647165200672710262850),(834,87421711687819),(835,14942313105852063088706),(836,711649014735487006),(837,15052993570294320398402),(838,1035908187906162790),(840,1089998118585032911),(841,1950137255880548374),(842,123314123386405014953541657),(843,34155991763778153507848224),(845,3481935),(846,3514703),(848,95667175825457),(850,1035929630799093894),(851,8966085996559346163851),(852,6899793937529641377825),(853,3383643),(854,1044962121572802695),(856,3514715),(858,63169953139549035506647062),(859,80273610948720),(861,1035928529408180358),(863,113260301500449),(864,702641815480746012),(866,80273610948728),(867,1058448728716075162),(868,1022604971449958754996294475818),(871,297137347494716231541116469282),(872,3383659),(873,968376734960574611),(874,47153494035810483368894497),(877,1040449725516931207),(878,411078048925822023393198867443441444667426),(879,113256207884352),(881,279803768576604364068803043350),(882,125359158419656),(883,64685206127272410331078795),(884,1040455773166362759),(886,120410617389210),(887,3579064710499651502097),(888,15638077608),(889,15369224225),(890,1026937277300465809),(891,85769423659067),(892,824246703410585742),(893,8633724777281293246507),(894,8966104026350548803723),(895,1026919683100868776),(896,11806208973589243486237),(897,34155069282443883503108113),(898,73450656243292862095245459),(899,264946674421302480245042307086),(901,8634062628076712550547),(902,932333094467453073),(908,14362476560),(912,56220880485821870491443214),(914,34155733468823776454246414),(917,711652308370792478),(918,684627416971264024),(919,15638143153),(921,837753097937174585),(928,96722588789153246367678496),(929,1035914782559707169),(930,8412557569709665673355),(932,1058466323519627465),(935,240186966941167111731060932625),(938,927827290380279867),(942,126458199769116),(947,50475051297868320851886094),(951,8006855318471485612167),(952,8633918497494601515146),(953,842269349062525062),(959,986402681496264843),(960,19647258389713345988214801),(962,71032804604059206840533146),(964,12987485171139580911648),(966,7637758287067730985106),(968,1094504467595583690),(969,100953866267494516076961806),(971,819735405792378934),(973,837749804301860922),(975,80273610948672),(976,15827815375332908326944),(978,986375740105891990),(979,96218878451851),(980,117659825176744),(981,981864992377716826),(982,80273610948704),(983,62871558931738411075223692),(984,34156139261156903793066016),(985,96720965439677298989531168),(986,73450766883216111613165715),(988,8966144560947828834443),(989,1094502817254269082),(991,24181431311140196295327758),(993,8523422704279586791623),(996,70729798237272470224715911),(997,13577312602188029632529),(998,1657452763560935472),(999,4746593922076138469575270250831898),(1000,70730204047612843475296288),(1001,8966176092744169619654),(1002,116009685147786),(1003,13392746057516965945366),(1004,968361341394993287),(1005,66194592298163197122363531),(1006,124807254859944),(1011,15436791990),(1012,936862535235281035),(1019,8634058125027579117706),(1024,963872582959571002),(1032,127007485976711),(1043,279803768244540444497489870862),(1052,601708682971515293573735243926),(1054,14362984526),(1059,5829828728713110102049),(1062,34156139261164601313984526),(1064,14631485530),(1065,8966135553199758000274),(1066,96218407903247),(1067,117570471175457090184601610),(1068,98967590600816),(1069,4746593926309002129186962813607968),(1071,963857191877664907),(1075,29319845682389374684241934),(1083,1040455772025577647),(1085,6899906528621179781254),(1086,1040455773166231687),(1090,842274846419402904),(1091,56524034363536096271450254),(1094,15705358442),(1096,941364485729689761),(1100,968361341193633856),(1102,1053908289609916491),(1103,1094495120471548102),(1104,783705507583754289),(1105,12765583798204147130397),(1106,10551893430268634284049),(1107,12322934001327489499206),(1108,12322785372643577421855),(1109,8929206034605582499975),(1110,777497073694638756173210673178),(1111,1884272),(1112,125359158403281),(1113,1035927977369919527),(1114,113813011112078),(1115,1884374),(1116,1035907085978312785),(1117,12986944727088460570656),(1118,1058459725644046478),(1119,1884342),(1120,1035930730914726042),(1121,1058466873409683663),(1122,986402128519151755),(1123,1058449279075868826),(1124,3383583),(1125,8412526041763293757582),(1126,8412683688093565460615),(1127,103366643605651),(1128,3383599),(1129,126454038577241),(1130,10551947470165694996502),(1131,571997215260460432665081200814),(1132,8744783628215493673102),(1133,10201464921),(1134,708167595791306944670606041110),(1135,711647912471961630),(1136,7637740263871517638790),(1137,6420237140058287759494),(1138,1026940026482163865),(1139,1884256),(1140,1292568830941724704),(1141,702614324535320603),(1142,990912328437588107),(1143,1094503917638443206),(1144,8412683683694915035271),(1145,4746475079831776750219332352860192),(1146,13893165238),(1147,15436529776),(1148,1094503917571219669),(1149,118207567044691),(1150,1094495670428688586),(1151,8523368657784785199302),(1152,15704342615),(1153,932356186829086859),(1154,8412692695292820635790),(1155,15436791929),(1156,648579924294492175),(1157,126458199785502),(1158,96218408640561),(1159,3023183),(1160,297137346387844030374816833570),(1161,1058448728514674830),(1162,10551947470165694996494),(1163,11806425149669892284448),(1164,1094495670428459155),(1165,981870488190722141),(1166,71635164107590728847581198),(1167,1094478076094898346),(1168,15436562490),(1169,1753200),(1170,786519),(1171,1094498968694874259),(1172,126456320155706),(1173,86441775180659589822799886),(1174,968374536809668746),(1175,1491031),(1176,1753270),(1177,1040440377856114857),(1178,11142315338119512449038),(1179,86871082803233),(1180,4462669911486872341403556407033889),(1181,1094477525801844870),(1182,968374535870169230),(1183,8670987646369057202315),(1184,14508844018487257410519054),(1185,10551974489564368805902),(1186,19647221536763092773609498),(1187,8523422700980246069390),(1188,1044962122311065775),(1189,968374535333167216),(1190,102816283861146),(1191,1058466323519676623),(1192,8929210537655454359691),(1193,932341340871843994),(1194,73450877640251095532560563),(1195,579421832554398342737652990090),(1196,8633913992245169733770),(1197,134702591033512),(1198,3514721),(1199,2892097),(1200,71032767692543465094471831),(1201,29319845686888028321480733),(1202,24181431311148993462222862),(1203,824246152782233734),(1204,1040455770481967273),(1205,1012654900665982928595003195398),(1207,3416379),(1208,1292566082363932698),(1209,102815075917981),(1210,11142090152090762821673),(1211,34154552733070276633559054),(1212,13825917006),(1213,14362787904),(1214,14362542169),(1215,3547439),(1216,1058460275534078091),(1217,1040445877024596103),(1218,1040432131183337622),(1219,1026941125658230984),(1220,70730204160228680669446282),(1221,2892119),(1222,932333094467510411),(1223,932341891634380959),(1224,14315123807345938333762),(1225,14362820666),(1226,10603913246),(1227,14362591262),(1228,12215107614),(1229,788217906391629963),(1230,720663362091032723),(1231,842261101920067731),(1232,104576031409769848825667615),(1233,16309330098),(1234,36573585121556136433262617),(1235,71032730812567764683939986),(1236,1876023),(1237,986391133402873998),(1238,64986551913254707258335368),(1239,716152614697943104),(1240,8080610766818475344011),(1241,824241204979908742),(1242,927828391099752463),(1243,842269348257251467),(1244,1062978718233223343),(1245,932341340804694166),(1246,1982528),(1247,1491008),(1248,1414190210337841178),(1249,1491040),(1250,16242098240),(1251,1094504467595583658),(1252,19647258394225192422604814),(1253,986406526632845459),(1254,3383631),(1255,62265509277638146002239502),(1256,29319698112943135964528654),(1257,3416411),(1258,1094503917571162290),(1259,23879015370789649801011222),(1260,24181431293125797785845777),(1261,62871780463815627174445190),(1262,1094498968694907027),(1263,1044962120432017583),(1264,1040432130981970062),(1265,23879015370781403396653070),(1266,30409133005208674505372812331022811162),(1267,12215058489),(1268,19647110820264355939139598),(1269,12214255646),(1270,698140964632444992),(1271,995409330659524750),(1272,14508844000472858901004302),(1273,70730683825120790760251596),(1274,8486340030308973068315),(1275,842274297670213779),(1276,977394931881607310),(1277,3481969),(1278,6899902026121131114550),(1279,1058460275534569670),(1280,14295900304),(1281,1040445877024571527),(1282,85769960300575),(1283,19647110820272602746191886),(1284,34156139369243293977493518),(1285,6494024117452704669832),(1286,100617193595030),(1287,968361341596418201),(1288,8634062630277010899082),(1289,842273745968193597),(1290,37887460552264118936831550390198853646),(1291,65289669010057027776749704),(1292,133605831139541),(1293,102816753819802),(1294,27506087995559712257204238),(1295,842259452384034928),(1296,8043618172539877081231),(1297,986375739971518560),(1298,71032730812578762820239498),(1299,986391134678106271),(1300,83567246254135),(1301,85769423691809),(1302,837765196256469035),(1303,8966176086146227085451),(1304,73450914551752541345202310),(1305,129207784136843),(1306,1058466322848465038),(1307,129207784038539),(1308,1094478076094660755),(1309,8670996659618042208395),(1310,32644945066126123295170586),(1311,103915594293390),(1312,96218677321870),(1313,3416427),(1314,79169199677487),(1315,134702590918808),(1316,1094495120404332698),(1317,1040449725315760270),(1318,118211594215559),(1319,8412710711340798935190),(1320,8412710711340798976150),(1321,7932924208843878195342),(1322,99517681959056),(1323,968389382498336903),(1324,12416557208),(1325,932356186829086879),(1326,927828394523099279),(1327,8486326530506415587462),(1328,720663361889640587),(1329,1094477526070509718),(1330,1094477526070542490),(1331,1950091627960090650),(1332,12987016787981636993041),(1333,932353984919879819),(1334,1099011914909311159),(1335,1094495120471548054),(1336,129207314784410),(1337,8634058125577939419334),(1338,8412557571358463352971),(1339,118211594494102),(1340,684613670256779321),(1341,7637771781922016583734),(1342,120410617782426),(1343,1094498968359362743),(1344,127008761389254),(1345,127007620407462),(1346,1099011915513651410),(1347,1292583126337929242),(1348,986391685037965471),(1349,10604183585),(1350,109412682498185),(1351,8929061901822569209991),(1352,32342381650910976496230442),(1353,8117414156033902870561),(1354,1292586425275514912),(1355,29319698112917294823981070),(1356,102816283877533),(1357,10551803340134145040406),(1358,601707171482019217629267410998),(1359,1040449725517127830),(1360,1094490172064940138),(1361,114363102093451),(1362,819741997962543137),(1363,8707921672962785812686),(1364,819708463931842614),(1365,129207784661197),(1366,2398346975798534291481),(1367,932332544308986001),(1368,34155991687204313848209440),(1369,29319698112943136233275424),(1370,96718234826095207838384153),(1371,29319698112917294823981078),(1372,13577312604388730871887),(1373,8670996659617572446408),(1374,8966176068551893532811),(1375,73450324183882388303200395),(1376,972895730301067417),(1377,5829855740962542395422),(1378,1022417731398590602),(1379,564565645203929936007949082760),(1380,127008761258150),(1381,1040432130579177622),(1382,1914091971287842864),(1383,8523368657784717525126),(1384,8929264587446643253417),(1385,571993284664942018605995933830),(1386,927828392173494287),(1387,118761685926023),(1388,1058442131310518414),(1389,968389382498762887),(1390,1040450275608436886),(1391,29319845722916825340444701),(1392,127558852329543),(1393,1040428282691272873),(1394,111225344855148633803726895),(1395,103916399558752),(1396,1058466323049865370),(1397,240188176272882659873069162527),(1398,129206173704365),(1399,1589870727778402336),(1400,1040449725517127703),(1401,1040455771153162406),(1402,133605830860978),(1403,824250002012627091),(1404,1040455772629491847),(1405,1040450275608019079),(1406,94904624852840169098043423),(1407,927828391167139870),(1408,7933054830278254051511),(1409,1094493471136735379),(1410,1508759207657734176),(1411,29319845686895725909377038),(1412,66496823744058005826723980),(1413,986403780672577675),(1414,12148154542),(1415,806232304901111955),(1416,9003105606939157643476),(1417,1040450275608510671),(1418,589409439432289817642180869007072496451615),(1419,133605830877365),(1420,8412683685340961161351),(1421,968361891486376071),(1422,981886983818403975),(1423,12322861933837510909966),(1424,1094475876803010707),(1425,8966171583096624423118),(1426,279806791223248859707182989344),(1427,100953829121806994521063503),(1428,29319845686869884500394006),(1429,133605830910133),(1430,1950094376806318112),(1431,2398346971400487747601),(1432,69823878784447326914224270),(1433,1292568831210225696),(1434,1094493471136538771),(1435,981886980864598043),(1436,684626315714240545),(1437,990912328102273183),(1438,12987016787981905428497),(1439,1058449279075721355),(1440,564549020739889268130908872841),(1441,10552217703737335218207),(1442,18943669410329915909079727572120764447),(1443,34155991687204313848217632),(1444,118211594018951),(1445,29319845722916825407553565),(1446,1884389),(1447,12987016787981637378080),(1448,827042477460455760500823244872),(1449,64986515114354246910296094),(1450,103366643761299),(1451,833266547921461360),(1452,1040445325121503367),(1453,125359158263965),(1454,8929264583050610270409),(1455,2744641),(1456,1094477526137757862),(1457,11806353092076122865689),(1458,1026942225773822109),(1459,1040450275608092807),(1460,118761684885575),(1461,59847953079089831810809991),(1462,8929206035155875692742),(1463,1040455768535548038),(1464,936862535235395729),(1465,1040455770481934478),(1466,8560329705972183711912),(1467,1855602349998571552),(1468,1094475326912929942),(1469,8929061901822569136274),(1470,8929264565456209174663),(1471,1441253589946597408),(1472,827009236169709322316370542671),(1473,1040450275608289415),(1474,1094495670428213395),(1475,842273746773524627),(1476,65288746528717261354746001),(1477,601708682971479263127449272524),(1478,1094498968963309715),(1479,109411734719749163661615131),(1480,121510397894811),(1481,10551785325185745502233),(1482,1753203),(1483,8412701700842472407194),(1484,1094478076094898330),(1485,986391685037899935),(1486,53199119357155448965939336),(1487,932332544577454225),(1488,1044962122311327951),(1489,71032730817082911062605962),(1490,932356186828841099),(1491,842260551895662704),(1492,64987511238522682488291475),(1493,62871780391747587306209334),(1494,8412701696994047139994),(1495,69520134529876093897367686),(1496,1292637001266692128),(1497,10604445729),(1498,1035948325248590006),(1499,123616834470152191827386402),(1500,10671546464),(1501,1040432681274704047),(1502,819750800968704143),(1503,1982567),(1504,1094477525197996179),(1505,1012669107979486760398422941730),(1506,12987052816778589241376),(1507,1040455772629557383),(1508,1044962121035997319),(1509,824252750724522122),(1510,1089990971155439762),(1511,118761685377159),(1512,1040449725315375251),(1513,1058470171138973835),(1514,932356186828923019),(1515,1067478470241165512),(1516,120410080764061),(1517,69823878784447326914666650),(1518,7933036814230610911367),(1519,684613670324084800),(1520,65289410557456870878118033),(1521,1103503417291391130),(1522,972895730300936330),(1523,871566008315838952282819870752),(1524,69823878784448976383066262),(1525,8966144560948835467414),(1526,19647258443765338347929626),(1527,102815747006621),(1528,98416425255046),(1529,8412701699742960402574),(1530,1982678),(1531,8966135548799832473746),(1532,8633913992245169840270),(1533,8486470663288824971407),(1534,56826413324833400894414988),(1535,1040445322906624081),(1536,1094498968963571890),(1537,1094498968963571893),(1538,73450582456316567458594962),(1539,1040432681274695830),(1540,788210208669253766),(1541,7933036814229268979851),(1542,13825605713),(1543,11806208973588706598929),(1544,968391031765778567),(1545,824246153520488583),(1546,1040450824424702118),(1547,968361341193633816),(1548,1040455773166624934),(1549,986376289995858059),(1550,128653464518689),(1551,69823804979453883109982342),(1552,14508844000472858901004305),(1553,1094503917570941109),(1554,747675611052908593),(1555,125908511481958),(1556,8412692696942356586638),(1557,86441553765684210439553055),(1558,1044962121573064870),(1559,127008760782983),(1560,57128054056024804384047118),(1561,120410080518298),(1562,120410080534685),(1563,15704965226),(1564,1040455769877831815),(1565,14362239040),(1566,963870386017198219),(1567,117657945636953),(1568,6789226074074862731402),(1569,581901641567992283501677453446),(1570,824246703410593945),(1571,93469629595694),(1572,73148535450834849361936523),(1573,13577312602188029493265),(1574,10604380193),(1575,7600896314770914394139),(1576,837756402579406875),(1577,12322934001327489499150),(1578,927828388952268815),(1579,16242229344),(1580,8412701699742826209419),(1581,8412526042313250930856),(1582,792729753094414482),(1583,846779546095444138),(1584,133055739748507),(1585,69519064447542895225200662),(1586,98967590600768),(1587,12322825909438941618190),(1588,6457076578413041164321),(1589,18943669410329915171187442776304508942),(1590,986375739971518528),(1591,842260551895662656),(1592,8523413693231168536710),(1593,1094503917571063974),(1594,1094503917638443174),(1595,7932924208287813410846),(1596,101716571013289),(1597,968374537145409671),(1598,995415378779332754),(1599,8966171580347039801491),(1600,129207784399021),(1601,842269349196808334),(1602,12322933991431280402446),(1603,716157561896435770),(1604,7933045820878834753671),(1605,981868288160776281),(1606,968374535332282392),(1607,12322906976431257542726),(1608,12322906976431257542670),(1609,968361891486474387),(1610,8966153565948462940307),(1611,8670902060383414247575),(1612,7932924197847889428614),(1613,129206978830456),(1614,7932924197847889485967),(1615,510083890325488161882828259462),(1616,102815948316811),(1617,8966104026349072146571),(1618,102816485359786),(1619,13356212883732445225039),(1620,1040455770549117063),(1621,96768768532615),(1622,113813212414094),(1623,1058466873409249419),(1624,7969808679346279465096),(1625,1053944579802652841),(1626,35560621806667775719124744226172354592),(1627,8634004010904221769771),(1628,8966158069548157690003),(1629,8966158060200966676649),(1630,15638143144),(1631,15638143161),(1632,96768768655499),(1633,71032915316044996990574763),(1634,13577312604387119996975),(1635,73146875099735434166681735),(1636,15771877406),(1637,128104850071694),(1638,5387070839943407607833),(1639,6899884020519520125071),(1640,6936818041062713122950),(1641,7600878300365559554063),(1642,995415926386376732),(1643,1094484123408851079),(1644,968376736571383955),(1645,702645112874147868),(1646,8670996655768945770638),(1647,8966113033551817031834),(1648,101167351849095),(1649,824246703410618515),(1650,1094475325906346131),(1651,73448995838140904985714752),(1652,601694174053664785228046057536),(1653,79172890796065),(1654,702614872478982169),(1655,1035941174060408966),(1656,127008760987814),(1657,720663362090942603),(1658,1035890043547951183),(1659,8707921672960638042284),(1660,725166959234351120),(1661,1621353596187115559),(1662,932341339932188702),(1663,11142189231282564972561),(1664,8966158051953823932563),(1665,98967590600824),(1666,8671005660219421343883),(1667,8412701699739739078795),(1668,8634098664021563957402),(1669,1094503917570711699),(1670,13355924648408021327914),(1671,1094492921246458006),(1673,6715326496793754263686),(1674,128103306305670),(1675,7600770212331275804806),(1676,968375087236792473),(1677,124806650757288),(1678,8412557571359201657000),(1679,1026919682631073959),(1681,1099011914909573335),(1682,1094495120471548039),(1684,127008761110703),(1685,1058466323049701515),(1687,1094477526137757831),(1688,119857371365409),(1689,8634121186418619629703),(1693,1040432681274720431),(1694,96768164479022),(1695,8412557571358463312011),(1696,8523364137141049614495),(1697,8375664084311025746090),(1698,1094495120404078731),(1699,824246153117777944),(1700,810742502202212376),(1701,10551929462364255281166),(1702,846779546028318867),(1703,1026919682631098536),(1708,128658296430698),(1710,1035908187906162743),(1717,14630674522),(1718,225322920576877649162462814222),(1721,1094495120404390089),(1722,7969961829223145488518),(1723,129207314276491),(1725,11806425149670160719904),(1726,11806353092076122857497),(1731,2398328957001978265617),(1732,9664077871),(1733,101716705263788),(1735,932341341542989959),(1737,86441553675605619815735313),(1739,747804643539490373091471999016),(1741,6752197464743610499168),(1742,12214730839),(1744,10551893420373096783894),(1745,86441406191725022686732313),(1746,824254950418817166),(1747,564566551012904980684949651611),(1748,15369650290),(1749,828762946549137542),(1750,968374535937318927),(1752,279803768724178326555694850080),(1753,12215091228),(1754,1585388571379499040),(1755,32342344752912628957028366),(1756,133051376934940),(1757,8043708243427744768027),(1758,8117346603139205382289),(1759,539789009663046241232806699056),(1760,29319808824921777947009053),(1761,7932924198398517813393),(1764,55617266144289887205113992),(1765,63171945428472179177283610),(1766,1053944579064004651),(1769,16242032718),(1770,1094503914618151085),(1771,14631223386),(1772,166029410197518),(1774,62870046285209169762017416),(1775,942176),(1776,106392187177829944342790176),(1778,981897974974726225),(1779,8634098644228005576842),(1780,15436333086),(1781,12987435652984156684320),(1783,33853022344527157685223464),(1784,10469826588),(1785,515043810768819082324989821067),(1786,14362140736),(1787,1884224),(1789,14362288192),(1790,104576031436796394391986205),(1792,1026919682966642856),(1793,10551803340134145040398),(1794,1053944575439527979),(1795,7600896314764337471503),(1797,12483739706),(1798,83570400698401),(1800,711652310518341665),(1801,917559),(1802,1491056),(1803,981883686357368922),(1804,83568722436119),(1805,14362574876),(1808,702645112270495777),(1809,15436726350),(1811,69521167673662056447795350),(1813,66800715464475091397607563),(1815,1982694),(1816,708167595791243854139286085654),(1817,119310770569368),(1818,1022435325195247754),(1820,9664618512),(1821,279803768576604378913216659487),(1822,1049452525919731854),(1823,942192),(1825,15435980912),(1826,1040450275608486038),(1827,1058470170803527819),(1829,968390482211307670),(1830,69823878775441777262977166),(1832,574473094970082798742581854344),(1834,8080381054647694049400),(1835,27808651491859996669722653),(1838,1040455771018895529),(1840,702640713217220636),(1841,15436791920),(1842,824246703410520199),(1843,36574175444396339576037408),(1845,69823878766430176404488331),(1848,15436316700),(1850,927820696128970767),(1851,932332544376094859),(1853,5866771760855215292512),(1854,10551803339584254976022),(1855,842273747645841542),(1856,1040455771018879144),(1858,12987016787981636984849),(1859,1040450824223269030),(1871,8929174493463661822102),(1873,100949475383920686996774982),(1874,6936818045460759527558),(1875,601707774764319385980985639051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c2c18be51591 0x18cc6ba496d8a72 0x2d8a5f2c481094a 0xd663a5882906b2) (w 0x1ca439f81fb0e69 0x34860f987609a23 0xeea693ce851039 0x20a24a7c94f0e92)) (q (w 0x5bc4de4d2d8b92 0x6445744d35826a 0x26be40b89af091e 0x226640f889917d5) (w 0x206469bc5d71041 0x14e45c6897a9a73 0x1e7c63688991a72 0x1e7a4bdc08f0112))) (q (q (w 0x30bc2de81dd161e 0x25ec69c871310ce 0x14344d78077103a 0x34da27ec4fd0806) (w 0x1e7c01880330ace 0x13f42858867891e 0x219c28344fd9032 0x208227ec81909fa)) (q (w 0xc40198df518e6 0x28dc27e486798da 0x20644338d370a72 0x31b4651889889fb) (w 0x13f627e84891692 0xc40198c731bed 0x22662448b4890cf 0x1b1a4bdc36318c9)))) (q (q (q (w 0x168463249af9276 0xcac16d8247138e 0x2a142de8c71015e 0x1e7c2478d0b15d2) (w 0x175c4108539146e 0x2be27e88670966 0x1e7c0738d0b17d5 0x207c29c8a371802)) (q (w 0xcae057881910ce 0x17c3cf85470431 0x12244338a4915d2 0xcac41080af1032) (w 0x2fec3a486568433 0x16c3cf80e514de 0x1224433881f0432 0x2be19580af1032))) (q (q (w 0x8662c7891d0b29 0xf34195c41d1205 0x160c1dd44fd959e 0x1cc40c454791f2) (w 0x7743368bb28b07 0x195e0bb84fa8b1f 0x1d26222801d17e9 0x219e0ee866d1899)) (q (w 0x2d1a1a4c3490f15 0x2466348f986a6 0x17f601785fc923b 0x2c62587c5d70e3d) (w 0x16945ee4bfb826e 0x24c1e788f10dea 0x77473286f3007e 0x3722478c1251822))))) (q (q (q (q (w 0x12a405d4bdd86c6 0x30c37a80fd02b6 0x2ee5ce806f057e 0xec07e83c509d9) (w 0x2c12480411712 0xb2c3798bdd0176 0x24c01f88f10cda 0x10609281dd10ce)) (q (w 0xe6c0e182c70bf1 0xb1e00387c88177 0x295a1e2c2ed0d2d 0x1042c744a9826e) (w 0x3b4074816e8083 0x13b61888a7f10a6 0x163e07480e515d1 0x1a5e003809f175d))) (q (q (w 0x1bce17382ed06d9 0xe023e4c23114a9 0x271c1f085f300c6 0x1ca404486f890cf) (w 0x774165820103ee 0x1db46d98e670e53 0x1ca43b048f18ec2 0x23c423187608e53)) (q (w 0x19ec2f087a091e3 0x1e8623183a3168e 0xd4c66d8129180d 0xb9c3b68e1b0f42) (w 0x1ca402382511982 0x23c43a880070ec2 0x399a394c7571b66 0x23406e81f71cc2)))) (q (q (q (w 0x1ca43ad876d013e 0x386a3a8c7570ec2 0x1ca43ad8e711496 0x336c47447518ea2) (w 0x1d3416586f30846 0x29943ab81050252 0x386c3b58947127a 0x106c73885c91b66)) (q (w 0x1d44031806500be 0x1db43b187290eb6 0x123470d47298ed2 0x1d462f78a388e9b) (w 0x1d342de83131b65 0x1d6e01a8c388e9b 0x2dca3b1c2f5168d 0xd3a3b5cc2f04a6))) (q (q (w 0x33c23d0c25515e6 0x36ca478c56104fe 0x37c43b2875b0f42 0x1d36394874d0d82) (w 0xffe1ff82810af5 0x1ed624687b509a1 0x2e0c1e98e87069d 0x14e43da86c11bce)) (q (w 0x36cc70d87651c6a 0x1d34394876d0b96 0x1b046dc876c8d83 0x93c44381da8d83) (w 0x257c5a747298142 0x4b4362474d922e 0x65c60247658266 0x20e65f588390322)))))) (q (q (q (q (q (w 0x141c5fb8be31a45 0x65455f48878912 0x22fc44588390eca 0x176c0d184890b9e) (w 0x257e2ea801f066e 0x1bf417380511051 0x19f43688587145a 0x100c09186c30d72)) (q (w 0x221c29a841f112e 0x7744af812d1a8a 0x654285805f03ae 0x222c41c87650912) (w 0x68c2ea801f117e 0x257e2e783370bb6 0x14340918deb1385 0x75c0ee841b0a0e))) (q (q (w 0x12240ca850b00be 0x22fc44588390eca 0x176c0d185d5003e 0x20e64af85cf066e) (w 0x2d9a4afc097128d 0x131c5fb4a5589de 0xa8255fc25714ff 0xeec2468a850bd6)) (q (w 0x30bc4b68be50d8a 0x68c2e7888b146e 0x175400f85390bb6 0x76a150c337117e) (w 0x2952579c12d0ae2 0x6944b686c5040a 0x2bcc0ec81db1466 0x118c5a34a558a72)))) (q (q (q (w 0x20a44f381dd10f2 0xb9c44d884f0ad2 0x16745e988ef1336 0x1d942638abf1466) (w 0x120452a81330246 0x2bcc41c85cf17ee 0x7c45f85390542 0xcdc2ed81a30baa)) (q (w 0x1d9414f88668b3b 0x7c2ed81a30b9e 0x167419b88bf0baa 0x76c43e814091df) (w 0x14e4150859d11de 0x7c2ed81a30b9e 0xa8619b88bf0baa 0x22fc2ed887d0345))) (q (q (w 0x5f4362459d866e 0xe2c1ac487d82fe 0x119439382091052 0x1aac33e86b90a62) (w 0x774289851b0d66 0x173c1508897080e 0x270c19b88391bae 0x204c43e8db306b3)) (q (w 0x76c0ec859d0282 0x176c0d18947109e 0xcdc2e7888b117e 0x15a453f855e8b3b) (w 0x176c0d182f5168e 0xcdc45f85d5003e 0x279c4e184651c2a 0x7740918cf91052))))) (q (q (q (q (w 0x176c0d1812d0b9e 0x167419b8359066e 0x1bc21acc5cf1026 0x2e8460f8c0b1996) (w 0xa6415746f18266 0x1c9a157ccd10e8a 0x1d1622e8467018a 0x1a7c33e8ab51051)) (q (w 0xe0402b8745088e 0x34542bd827b0bde 0x225c20381230e96 0x77441c8dd70542) (w 0x16dc1e383bd01ba 0x73c1578257098e 0x213c1ac81331116 0x22fc2ce87650de2))) (q (q (w 0x7c19b85db0346 0x23be2e7889b0baa 0x1a7c33e8ab5137d 0xe0402b8745088e) (w 0x158413782730bde 0x1d2c44d88ef16ea 0xa8444b84070246 0x3740ee88391bae)) (q (w 0x95c26385b7077a 0x4cc44581cf055e 0x1d94378884f06b2 0x176c0d188bf0b3a) (w 0x175400f85cf066e 0x270c0fa87d0839f 0xcdc0fac84f1b66 0x75c0a085cf1026)))) (q (q (q (w 0x1d2c37881cf19e6 0x167409981230eca 0x20e445f85db0346 0x73e2e782a1066e) (w 0x2bbc3688ca70de5 0x226c4278deb0d72 0xcdc4f385cf1052 0x1bcc577853084e7)) (q (w 0x2dc43b2806508ba 0x9cc1e689471496 0x68c0d485130422 0x375c44588bf0bb6) (w 0x14d415088971072 0x270c0ee889b039e 0xcdc4f385cf1052 0x1a413680b684e7))) (q (q (w 0x1b2c30a80490aea 0x1914341859b0d8a 0xd342d48b67166a 0x186c269849d09c6) (w 0x14cc59e86d113f6 0x14457786750cf2 0x33e423682f5168e 0x17643a589e704e6)) (q (w 0x175400f85db0346 0x225c41d8889117e 0x226c0e785350542 0x20a419b89c303ba) (w 0x58c23b40518b9e 0x251c0ed8db3109e 0x176c0d18123040a 0x20e46eb888b117e))))))) (q (q (q (q (q (q (w 0x173c44d82a1112e 0x14419b89c303ba 0x204c52581f480a3 0x21f40a0874b00c6) (w 0x76409981230eca 0x176c0d1805103ae 0xa8419b8839117e 0x7ec33b40518b9e)) (q (w 0x20a41418bef1b66 0x273452186b91a1a 0x213c2038c530d32 0xa8444b88391bae) (w 0x270c02880770b9e 0x50426c40b7866e 0x2dc05380a3013a 0xa842e785d5003e))) (q (q (w 0x127c36240b780a2 0x73e051809d0eca 0x12340ea81dd0c91 0x2843b286c510fa) (w 0x34343b68a2d0136 0x1a644e98a430a36 0x2dc409846318a6 0x213c20380771386)) (q (w 0x68c45f8051039e 0x173c15088970bb6 0x7c19b88391bae 0x77433440b78baa) (w 0x2cd42b884d303aa 0x1dc15087650d8a 0x22fc02881cf109e 0x2dc29a88390b9e)))) (q (q (q (w 0x7c19b85db0346 0x15fc4b241f58baa 0x37423382ef109a 0x22404d826d8e4e) (w 0x23c136427380ee 0x14d413981f50dd2 0x213c2038077016e 0x7c45f8051039e)) (q (w 0x225c2ed81a30baa 0x20e46eb85cf0542 0x2de19b8e15066e 0x2c620e7c5cf0f1e) (w 0x306460f8bbd006a 0x9b665683ba83eb 0x884246812d153d 0x152472680a3013a))) (q (q (w 0xa8661388d684e7 0x9b61e68c2704d9 0x38021a6cb130902 0x2844ac4359864e) (w 0x28341ac44778442 0xb5616a8c4106a2 0xb6603b82d90f25 0x247a1acc90f1895)) (q (w 0x17fc309449f872e 0x146e51d8ba289b3 0x8041b084e50e9d 0x100c2868b068aff) (w 0x14122cec50b0a0e 0x232420186b91b6a 0x16740b181c90f7e 0x16de19389848b3b))))) (q (q (q (q (w 0x184e22d80650fed 0x2e1a30ac96b0d29 0x944023466984a2 0xafc6a14677849e) (w 0x1bc6165885a8d07 0xdf2379cc6f1a69 0x94416f8d3b0d06 0x1d1602d89ec8d07)) (q (w 0x94416f8aed05f9 0x17c0458d3b18f2 0x15a416c474f93c2 0x1d3c3cf42d99896) (w 0x1d3c09785828e9f 0x27544e2474f930a 0x1e7c074825102f6 0x1d3e4c2874f053a))) (q (q (w 0xdc63d8c731389 0x1d3e12889850e9e 0xb7c654827f19d1 0x271a3b2c2511776) (w 0x9ec7008c650586 0x31d429c83070eca 0x1d3e3a78251103e 0x13362ad8cbf0999)) (q (w 0x156e3e2874f1379 0xa9c115811b14b1 0xd661ac8c84854f 0x1e7c2ad8c7f0b05) (w 0x1f144de80a5013e 0x16d426685828e9f 0x32a4019898513be 0x944660879f1956)))) (q (q (q (w 0x352a266c9bd0f8a 0x206c44f8819189a 0xef431f89cd1922 0x312c1ac86eb0dc2) (w 0x119c3bc8569197e 0x349a3b2c713104a 0x273435c88290bc2 0x277c1de8359190a)) (q (w 0x156c41182e70eca 0x9444de8ce70ef2 0x1d3c40b88250f8a 0x339c52e84cd0e26) (w 0x1d3c3e28251137a 0x18fc626843286b3 0x119c3bc8b270d3e 0x301c0828825102e))) (q (q (w 0x339c1ac8bbb05ae 0x1c4c3a78251137a 0x12dc40c44cd8f8a 0x1ae45248c851d0a) (w 0x18ec464881b0d36 0x31344138433057a 0x17c2668c65103a 0x36ac18381050e8a)) (q (w 0xd6469d8c0719c2 0x339c3bc8a5d104a 0x1f14128874f102e 0x206215ec713137a) (w 0x34342e6881b1492 0x321434c8a431052 0xf342c14359877a 0x1840328359102e)))))) (q (q (q (q (q (w 0x277c69d83b917e2 0x283413d82770a6a 0x208c41282fd1cba 0xa0c38989bd0ab6) (w 0xaf417189e1056e 0x37ea15ec7c504a2 0x205a1acc0651496 0x9dc4bd43b980f6)) (q (w 0x1de41e683b8896f 0x283413d813513be 0xee6128807705c6 0x4d440b807b0ef1) (w 0x20a44c2817b06b2 0x160c1dc8c65060e 0x1dc4f082e3056e 0x1f141288713057a))) (q (q (w 0x1f5c68642b7937a 0x337c40d88171272 0x1840328d451496 0x22c3fd89e10506) (w 0x4bc71a827d0ef2 0x156c4118c7b026a 0x12dc4c281050652 0x9444788535065e)) (q (w 0x31944de83071a76 0xadc3e282f705f2 0xa9a15ec8291bf6 0x5ec2c1432f910a) (w 0x33041ce879f0626 0x26f415b82bd05be 0x73215bc7c504a2 0x291c2dd40018002)))) (q (q (q (w 0xaf60b68756839b 0x7a1acc3cd11fd 0x176c39d439d98e6 0x143c28889908773) (w 0x2c6c649872c896f 0x338c33f44cd8d0a 0x13341dc455b9cca 0x38440ee855b0e62)) (q (w 0x7f60fe873f1a22 0x213a1dccc01003d 0x197a266c72700f6 0x1c7443a88411142) (w 0x156e06e8c0d10e6 0x7a2edc6c314d1 0x18c48145bd8b7a 0x197e5e883cd0d8a))) (q (q (w 0x222c0528bfb117d 0x1cb600e8e2e8cff 0x1cee2a88445117e 0x224c5e889851261) (w 0x1cee07280eb0e76 0x1b1432f856f1261 0x745df465f96b2 0x224c22286970e8b)) (q (w 0x1b1433f88b68e9f 0x157a32fc65f0e9e 0x2784717467f9c7a 0x23944aa474f94ca) (w 0x10744458cad0cfe 0x251c52583830272 0xac49888f500a2 0x27c3a787f90d2e))))) (q (q (q (q (w 0x222c003800d0c86 0x2d645e086c48cff 0x1a5e33f88bf0056 0x29412885e90d89) (w 0x29943a78bf51c5e 0x197a33fc67f0d2e 0x270a32fc67f0e76 0x225c3b6886d1bfa)) (q (w 0x281458a86b28cff 0x91c1f088290cfe 0xb943fc802b05ce 0x213c44589e10942) (w 0x6240cd805b0cbe 0x12860c9878f00c6 0x64c2508499117d 0x33ba24cc88b0312))) (q (q (w 0xc4463d86c5025e 0x128645f8e2f116e 0x19fe680858d0d89 0x226c60681ed168d) (w 0x1e3c1a987270ad2 0x28467080910aca 0x2fd42f486c50066 0xadc16f82e70cfe)) (q (w 0x128416489e104a2 0x2f3a34bc65f0932 0x1ab4172827b197a 0x1cee3628c5d04a6) (w 0x3ac5aa85ef0b75 0xac498873b091a 0x197c24c84a10d2e 0x16d401784d08933)))) (q (q (q (w 0x94c37483d305ca 0x24c45e083830d8a 0x197c25084990056 0x347415f88c68d2f) (w 0x4dc63d823b141a 0xb7c2f486c50dd2 0x1a5c532825117ea 0x126432f888b0942)) (q (w 0x301c1a08d028d2f 0x1a6c16c4341941a 0x4140e5863b13f6 0xc0c44d84670682) (w 0x7b41738077000e 0x26c3c7808b0e4e 0xb7c1c182c9056e 0x197c427874f04a2))) (q (q (w 0x20a216cc6970932 0x22c17387270686 0xe1417282df00ee 0xd061ca8d028607) (w 0x7b45938b5f0f65 0x20a439384670676 0x91c17c889b0606 0xc841c0834115c6)) (q (w 0x213c16c87f9039e 0xb6634b84990cbe 0x126416c88c1117d 0x502181c29b05b3) (w 0x261471741418142 0x504187812b02de 0x50604d80a10d8a 0x7140a081cf0ff1)))))))) (q (q (q (q (q (q (q (w 0x122c2478bf48283 0xc0c00681991422 0x24404586c48683 0x2ac02f8b0a8687) (w 0x32a2055c8990912 0x38bc14c821d05ae 0x1266181823b05b2 0x5041a083430156)) (q (w 0x87234bcbf50157 0xb6449782990b1a 0x2ac43086970e77 0x2c7c4e140ab8682) (w 0x14d468686d70d3a 0x12842c688610dd2 0xa0c14c821d0e76 0x101c03b82d90932))) (q (q (w 0xc0c44b80ab10da 0x5040588a5d109e 0xd065e0801e8163 0x12665fa85e90055) (w 0x24416c82db0562 0x1e3c4278db70eda 0x1dc055886d0282 0x1c9c1a18303112e)) (q (w 0x325400f40ab8162 0x2ae05588788163 0x13442dd85ef119d 0xcba0a0c315091a) (w 0x19fc65d8bbb0236 0x50449888b70cd2 0xb6c24c82d70606 0x27c05286c50cbe)))) (q (q (q (w 0x7447a41418156 0xb6c22284990282 0x27c05286c50cbe 0x1d442dc40ab8156) (w 0x1cd20a0c3150ae2 0x242442542d783fa 0xb6e4e3801e85b3 0x7a181cac30f1d)) (q (w 0xc1c00f432f8912 0xc2e185801e860f 0x7a186c30d003d 0x16ec00f43438b72) (w 0x126629c801e8913 0x7a250c5ad0b8d 0x16b411d45399276 0x16c62d8801e8477))) (q (q (w 0x7a2dac5b5003d 0x16b424a45af8b5e 0x16e62e1801e892b 0x7a014c029003d) (w 0x121400f44818902 0x121e243801e890b 0x7a24bc5ad092d 0x123400f448f891e)) (q (w 0x16ce2d9801e891b 0x7a188c311003d 0xc4c00f4315862a 0x16ee524801e8627) (w 0x7a29ec5ad0a79 0x298c00f45c3957a 0x197e550801e8b8f 0x7a334c5ad16d9))))) (q (q (q (q (w 0x12c400f467f9432 0x1a5e590801e8963 0x7a252c4a5003d 0x16b45ae46e98f22) (w 0x1d3e44f801e8e77 0x7a3a8c5ad16f9 0x2c0c00f47659622 0x1e4e3e9801e8f23)) (q (w 0x7a319c633003d 0x301400f47b3970a 0x9662d682588f8b 0x2dea3e8cc03003d) (w 0x16b418c47d38b5a 0x1f5e54e801e8633 0x7a40fc5ad18c1 0x349400f48279472))) (q (q (w 0x2136691801e9073 0x7a3dcc7b9003d 0x29b400f485b9a5e 0x221648f801e90c3) (w 0x7a44fcb61003d 0x351400f48a195ea 0x1eee3dd801e9183 0x7a463cd73003d)) (q (w 0x2cac00f48cf97d6 0xcd619a801e91df 0x7a1f8c3f1003d 0x2c5c00f49099846) (w 0x214e429801e921f 0x7a1f0c3e1003d 0x16b471749199232 0x1a462d68690923f)))) (q (q (q (w 0x7a49cc5ad1ba5 0x249c00f493b950a 0x25565c6801e924f 0x161208bc117003d) (w 0x16b474f45858b5a 0x22ae2d688aa92cb 0x7a0b3c5ad02cd 0x1bf400f496b9d4e)) (q (w 0x1c16382801e8dfb 0x7a4bdc5ad15a1 0x16b44a846a78d4e 0x15c62b8801e92a3) (w 0x7a015c5ad0055 0x14b400f4005800a 0x21e043801e8a5b 0x7a4cdcb23003d))) (q (q (w 0x149400f48fd91fa 0x178e2f1801e8a4b 0x7a18ec31d003d 0x77c00f49bd9baa) (w 0x27165c5801e83bf 0x7a4e3c5ad151d 0x31d400f49d594ca 0x7e60fc801e93bf)) (q (w 0x7a4f6cb99003d 0x5bc00f401d803a 0x9f613e801e82df 0x315a502c5ad1799) (w 0xae400f4a198b5a 0x28b62d68c488573 0x7a2c6c58d003d 0x32e400f49a39346)))))) (q (q (q (q (q (w 0x291e66b801e9473 0x7a249c5ad0925 0xac400f4a499976 0x28be517801e8563) (w 0x7a18dc5ad0635 0x277400f4a5598fe 0xf8e1f1801e93bb 0x7a122c245003d)) (q (w 0x127c00f486790ce 0x25b64b6801e893f 0x7a52ccd0b003d 0x151c00f47b58f6a) (w 0x9ce139801e8a8f 0x2472057c0af003d 0xd3400f45ad8b5a 0x24764d7801e869b))) (q (q (w 0x7a4d7ca6f003d 0x340400f4a5d9a1e 0x13b6276801e94c7 0x7a443c887003d) (w 0x226400f4a6599ca 0x28c6518801e9133 0x7a0e6c1cd003d 0x2de400f41418282)) (q (w 0x29b637b880e803f 0x1ca2537c0a7128d 0x17bc1a14a7f8266 0x73c0124a858fba) (w 0x29fe53f8a8f838a 0x7140ef81cf13f9 0x27f20efc18f14fe 0x1a340b38b530bb2)))) (q (q (q (w 0x87c0cb88e1038a 0x29fc0c7819303be 0x86c114822119e2 0x59e0c7819314fe) (w 0x40a0efc32f1421 0x53425681b70666 0x209c24684cb01e2 0x3c609686d3062a)) (q (w 0x2e1a081cc990f2d 0x76c012830f199e 0x29fc05b8103025a 0x36a4157410382ce) (w 0xc644db8a7f065e 0x5360b3810306b6 0x319470b89a51a91 0x2904157888b15ce))) (q (q (w 0xe1415883950d82 0xc641c08321029a 0xd6c04d829914fe 0x40c4db812302ce) (w 0xbe417b800e8207 0x6442458be8829b 0x6de23d89a082cf 0x1db428980d30c5d)) (q (w 0x22243de88791052 0x228c3b640d39026 0xf942d3431990f2 0x8040fe43338b52) (w 0xd6e58d8e7a83fb 0x38ca1f2c4631565 0x53c06148e18762 0x368c26d8a94829f))))) (q (q (q (q (w 0x231c2188472934b 0x2a943f0443191fa 0xd6449849b7804a 0x18c43b649fd917e) (w 0x33ac41446319052 0x5fe0bf81d49423 0x8ba318c5cd0c61 0xaf440d422f851e)) (q (w 0xaf64758862851f 0x26da475c5cd0345 0xfbc60a4a418baa 0x1a1458d879e94ff) (w 0x8046904a959926 0x2a74676881c953b 0x65c2c24a9d85ae 0xc42e38c3b1a6a))) (q (q (w 0x2dc3f04aa1805e 0x2752550caa1154b 0x2a9463786f31876 0x2a86550879f00ba) (w 0x1fbc4e285cb0fe1 0x1fc42a388be8fe3 0x1fe43f785190a3a 0x15c407388ce8fe3)) (q (w 0x22fa073c7c50772 0x13bc1f885638ac6 0x49c01a874f0c66 0x39c283819b0fae) (w 0x1f1619784d10fde 0x293c31f8105038d 0x1fac297851d0d86 0x1f5c3ba883909a6)))) (q (q (q (w 0xcbc4db819b032e 0x2a9628687ef01ce 0x1eec52680370ac5 0x158e19787ef119e) (w 0x158c3cb88c1110d 0x1fbc07383b9062a 0xc540b18aa4862b 0x1fac5548ab2862b)) (q (w 0xf3c26985638fca 0x66c1de87d71072 0x23f428387c50806 0x1fbc4db80e7062a) (w 0x1ad45014315865e 0x141c0b18499084a 0x295c1de85628d6b 0x100c19789b709a2))) (q (q (w 0x158e41c84d311fa 0x10643f28b4f0fe9 0x1fac41c84d311fa 0x1dd40e388c90d72) (w 0x158c08289b70266 0x1f16197850702c6 0x1f1429d88e10d69 0x49c09987750fd6)) (q (w 0x20e42698563020a 0xcbc18a89b71132 0x334c4ac87c08ac7 0x1f9415c89e300ee) (w 0x12ac1dd840d0826 0x26bc24483bd07de 0x394075877509a2 0x158c3cb89190322))))))) (q (q (q (q (q (q (w 0x141c201816300c6 0xcbc3f789b711fa 0xfbe3f786e50573 0x66c1108a4d1a65) (w 0x1c0128138881b 0x1fc4385840d03be 0x293c27583f1062a 0xcbc15c83ef0762)) (q (w 0x39f44f543f18fde 0x1b0c31f85210ea6 0x134c3f287eb169e 0x4142758731136e) (w 0xae41f783b1149e 0xfc43ef87ef065e 0x2a6c66a43ef8fea 0x41409681fe87e3))) (q (q (w 0x140420d88cf0442 0x14bc361863f062a 0x134c4db87ef0fd6 0x1dc1f782b90a1a) (w 0x6443ba41ff9132 0x58c55181c90442 0x1dc44c81ff0b76 0x18fc458831501a2)) (q (w 0x1fbc3f5852f0d86 0xae428684d3136e 0x2ca43ba40d187de 0x1e5c5d5819508ba) (w 0x1fac574858f02c6 0xcbc4db8b130a76 0x20e415c850d062a 0x7fe06889af020a)))) (q (q (q (w 0x232435c8de10fd5 0x1f7c3ba87531536 0x1e5c6958195145e 0xae428689b701ca) (w 0x1f944d781051072 0xfbe19780d103fe 0x20c04086050d29 0x111c226852f08be)) (q (w 0x18ec464869b0d72 0x24741f887de881b 0x1fb42068da10f82 0x14344db87e30f2a) (w 0x1f9408283bd0572 0x33420181ff0e9e 0x4b43ba811d0e62 0x16ec20f83150442))) (q (q (w 0x34441c89af07de 0x1f0c29d40cd8fd6 0xae418a87ef019a 0x1822066c0d10e9e) (w 0xf1415a826b063e 0x118c57289171af6 0x1af44fd86c30cfa 0x58c54b40d1969e)) (q (w 0x1744150804a83ff 0x28463487ac8543 0x1b543cf42b98136 0x1eb4101879e862b) (w 0x88463842038026 0xfc65bf8c0687df 0x36a2206c2c7008d 0xc5e11c89a3062e))))) (q (q (q (q (w 0x21344228ea310c9 0x196c3d4869d1742 0x157c11e83bd059a 0x152c2a785490ac2) (w 0x8e41198c6510de 0xa245a68883046e 0x15342a48cf710fe 0x8ce11b80dd1012)) (q (w 0xc5c11989491699 0x16b2119c54b0a92 0x222a11bc047026e 0x4dc45542398b92) (w 0x8ce11c8232862f 0x153c2a4823910c1 0x26a43f742338466 0x211c3d642338466))) (q (q (w 0x111e626808d0473 0x1e3a22fc02f008d 0x1884646845d0afe 0x1c243bc845f132e) (w 0x33f406e868900be 0x125a22fc0e9005e 0x12ae222801d12a2 0x1e3a280c16317d9)) (q (w 0x265c24085498b92 0x1bd41ac80468a97 0x1e3a2a6c2330d02 0x278406e854f9cce) (w 0x17c2a688df008e 0x2ecc3c1877900ca 0x1a242a5878b0252 0x265c07484c30d02)))) (q (q (q (w 0x1e0c22f845a8a9b 0x117e4cb84c70a9a 0x157e04686f508a9 0x1a242a5854d08be) (w 0x265c2618681098e 0x1b1222fc23301d2 0x234567868d0b96 0x130c34080e908b6)) (q (w 0x165c22e85a88a97 0x24d4446859308a6 0xb2452288e31242 0x72c31d865913f6) (w 0xbf416f454d80ee 0x1f5410e8229125a 0x130c34080e9013e 0x1534023881c85fb))) (q (q (w 0x4a434081051766 0x22bc06e8445003a 0x27ec3e68c2c8a9b 0x38c31d823d017a) (w 0x2ecc22e81cb13e2 0x742a6835907c2 0x238c03b8129020a 0x3746c484c30d02)) (q (w 0x117c2a5844505fa 0xd645418b968a9b 0x27c411e891f0466 0x153402d8669189a) (w 0xbf406e80a91b12 0x152c2618681020a 0x152c500807708be 0xb9c4f442fd88a6)))))) (q (q (q (q (q (w 0x15363a287fa8a97 0x2a1a17ec2fd08b5 0x1c44718856382ee 0x106c3a2857f8e36) (w 0x100c22280130e3e 0x174449a880a8b1f 0x14a448845ad9ab2 0xeec1ed80bd0b56)) (q (w 0x85422e85ad0902 0x28743d545ad8466 0x16b420e84190f36 0x111415d8c210e5a) (w 0x361c18f840308f6 0x232433a865913f6 0x18ec30d80b30566 0xbac22e80790a4e))) (q (q (w 0xace23d858f165e 0x1e440d8a1d0a99 0x1e7c38988210836 0x100c23d84450566) (w 0x1fec696801c8567 0x1c4c40d8079143a 0x106c201847b088a 0x32b462682b3159e)) (q (w 0x414074845f08b2 0x149e17e84c30d02 0x15445168a830699 0x163e1758c208a9b) (w 0xd1c2c783830afd 0x18c293854d047a 0xacc567841b00ca 0x1164626840308f6)))) (q (q (q (w 0x130c34082fd195a 0xace08280e908be 0x2484293c56311a9 0x113c69f8c4d08f6) (w 0x19403189e10c86 0x130c3408c090836 0x100c15980dd01d2 0x8cc082845f05fa)) (q (w 0xd4c2a582de8567 0x8743cf80a91b56 0xacc03b805f0faa 0x117c0748105189a) (w 0xace17e84c30d02 0x3a4114822d06d1 0x152e09484c30d02 0x158e40d85270ff5))) (q (q (w 0x1bd42a6891f0901 0x2341a284c308b2 0xd16119854b0566 0x1a0434880471431) (w 0x1bd4240823b0986 0x1074159808d08b2 0xd146d5823305fa 0xace07484c30d02)) (q (w 0x12141dd42fd916e 0x17f4656823b1506 0x8cc0178567146a 0x25f4299863c868b) (w 0x1154464845d0d72 0x21444c9842711aa 0x124424b83b7073a 0x1d240178125068a))))) (q (q (q (q (w 0x41417e85670442 0x1f54159845f01d2 0x7c46cd8bb285fb 0x117c074858305fa) (w 0x11c45cb42fd8566 0x62c2238c4d08aa 0x8cc003841b0596 0x1ac53581ba88ab)) (q (w 0x7740038447189a 0x18c0dd44718596 0x129c238454b80b2 0x115622a8c7d0922) (w 0x11c43185271009 0x1c23d810513c2 0xacc255845f08aa 0x17c032840301d2))) (q (q (w 0xa242ab447185fa 0x206c43488030ebe 0x18dc4b789d309f6 0x158a0b5c42302d6) (w 0x82c1c2857f165e 0x3740b5854b0382 0x107402c806308e2 0x115423d81050806)) (q (w 0x129c63e845f10be 0xacc17e84ab0922 0xa1c304416b81d2 0x308415d831f04c2) (w 0x1c4459782eb1b0e 0x1e643fd880d174a 0x98648180dd100e 0xaec2eb80011035)))) (q (q (q (w 0x606e80790512 0x2cbc1c2805308b5 0x240c06e80011046 0x9840d183370e32) (w 0x318a000cba50352 0x14c1f083850bae 0x2e94000845b11c6 0x240c06e81a3000e)) (q (w 0x21b418c89928003 0x68c2e6847b00a7 0x4211863713a6 0x125c25384ab02d6) (w 0x11540828c7d0922 0x3a422f82b305fa 0x14c4390871c8003 0xb1422d845d00ee))) (q (q (w 0x5ae48180dd1b12 0x116a0d4c2330abd 0x14340b586c30d26 0x106c0d48bd50a12) (w 0x9860c58c3282d7 0x1154082848502d6 0xacc07484ab08be 0x174c17e80010836)) (q (w 0xaea000c2b30346 0x1c6441483e11b9a 0x5ae0d185cd116e 0x23404f805d01ba) (w 0x13fc20d8bf30836 0xebc62642878466 0xb2c62c83ed07e6 0xa1e119828703ba))))))))) (q (q (q (q (q (q (q (q (w 0xb2c45b8b3102d5 0x16c030818b01ba 0x121414385090ade 0x68c2e982330836) (w 0x3a422f81050956 0x1862143c001098e 0x7421142b38416 0x11140e381630566)) (q (w 0xbf6222801c8577 0xe1418cc8ad1325 0x6841f0820b037a 0x58c2b7806300c2) (w 0x14a0d0c5cd05fa 0xbf42e681a10566 0xf640d184a708f6 0x31f424b84910766))) (q (q (w 0x68654582ba80a7 0x173402986b30c7e 0x125c24881a3094e 0x18340d0405398fa) (w 0x68c2e680530cd6 0x124424b84a718fa 0x5ac201852680a7 0x8fc06e88511326)) (q (w 0xecc23d8a010dce 0x125c02982fd189a 0x117c08282870922 0x131c07480370276) (w 0x8a43d440538002 0xdc029822d0456 0x60748001098e 0xdc01a83450fce)))) (q (q (q (w 0x14e00080e9027e 0x1f9a09dc8dd1051 0x109c01a816b873a 0x116c0038491076e) (w 0x14c24b802f006e 0x14e00080e9027e 0xeec02285790801 0x1fa44ff81390452)) (q (w 0x3a437a88cd06b2 0x120426384c30002 0x394209fc23300a6 0x165421a857908a2) (w 0x8cc10e82290442 0x18ec56688b28343 0x1dc22381cb13e2 0x9042b5865c845b))) (q (q (w 0x1dd43c3878b0f1e 0x165c6c48077045a 0x114c2c980dd08ba 0x68420e809f00ba) (w 0x126412b41a18902 0x2f5c2c9422d89fa 0x276c471841d07f2 0xd0a054c2330152)) (q (w 0x8845f885910bd6 0x906074809f043a 0x41412080a90341 0x8b409f848101d2) (w 0x14c26184c7024e 0x35743cb40a98002 0x2a422d841d027f 0x40748127045a))))) (q (q (q (q (w 0x2a602984c70986 0x131c01a839d117d 0x3a400080a90272 0x401540a980a6) (w 0x12a054c0a90343 0x4116c7d51832 0x14c054832f0476 0x90448182a08483)) (q (w 0x8ec23f84c70002 0x9060548053065e 0x8ec120841b0459 0x2a40298001065e) (w 0x17c4541826c845b 0x130c47f85510faa 0x44cc4241898e 0x7742a582ca84db))) (q (q (w 0xa862da8382850f 0xd3403283f71742 0xace47f855108b6 0x27c02e82a1183d) (w 0x29aa150c2b3000e 0x130c45f82a100b6 0x402984c70342 0x41168dd68543)) (q (w 0xdd419e870e8567 0xaee2d586fb05de 0x1fd444a833d15f9 0x8f461685690576) (w 0x5dc5258077095e 0x196448180dd117e 0x18ec201896f13f6 0xaee46a85270c6e)))) (q (q (q (w 0x149c15d84030351 0x120423d82b31c16 0x2a413681a10542 0x4140008053098e) (w 0x9b422e89fc84db 0x9b600080530986 0x104402c87af0775 0x8cc37a808d0352)) (q (w 0x9b40ee8c4d0353 0x407480070272 0x14c0d08481098e 0x4fc01787f684db) (w 0x8b4263800101d2 0x120413682410152 0x68a029c0530342 0xa8a054c053026a))) (q (q (w 0x263c171822f04a2 0x341c24841a1814e 0x2244373422d8466 0x68411683b3076e) (w 0x325c255856f03ae 0x4c407480a71812 0x21b20d0c053026a 0x2a423d85cd01a6)) (q (w 0x3a409a84ab08ba 0x14c0908685153a 0x8be11986f5090a 0x4d411788ed092d) (w 0x14c37a84a301d2 0x654116422f8466 0x3a41178a010922 0x1a32116c053026a)))))) (q (q (q (q (q (w 0xf142b485d70ac2 0x1eb435b84db0402 0x1f546a38ac50b06 0x14c09a813101d2) (w 0x8be0d080dd0152 0x1174117809d0459 0x262c25f422d80a6 0x774492897d0a66)) (q (w 0x116455183bd03ae 0x2a4090847b020a 0x14c1168135013a 0x11b43178cf88483) (w 0x1374491899310a2 0x2a8c0eb81dd0b9a 0x2a4090847b0efe 0x3a409a84ab013a))) (q (q (w 0x2ee41208053045a 0x81c03a40a980a6 0x115c54680c50192 0x11b4009809708b2) (w 0x8a435b82fb045e 0x8b405487ad0456 0x4c409080e90342 0x2b3c09f401380a6)) (q (w 0x14c099801301d2 0x399c3fc40758986 0x27402880248153 0x146009805300ea) (w 0x4c3f383451311 0xdc02980a3006a 0x3a4009813d187a 0x125c0b5407580a2)))) (q (q (q (w 0xd401b80750832 0x4c0748051027a 0x48c0098930806b 0x1f9a01ac053006a) (w 0xbc12b4037976a 0x24c2028c01308b6 0x88203ac013098e 0x14422d802f013a)) (q (w 0xd403a8a5b01d2 0x3a409f402f80a6 0x116a009c02f0026 0x14c01a8075013a) (w 0x4c051845a805f 0x1d401a8053005e 0x131427489048027 0x1254002402f8466))) (q (q (w 0x1b471581be806b 0xedc28f803480a3 0x1b611983ba80a7 0x294203ac23311c9) (w 0x8cc37240c58466 0x46119801081d3 0x2a007c233001d 0x8cc458400b8466)) (q (w 0x4fe1198b64827b 0x2d6a0b5c2330f25 0x8cc58c41a18466 0x8ae11989468453) (w 0x1bfa116c23317e5 0x8cc4c3422f8466 0x9b61198be88483 0x2f6a150c2331851))))) (q (q (q (q (w 0x8cc62d42a38466 0xaee1198d1c8567 0x293a17dc2330f71 0x8cc46742fd8466) (w 0xd161198da6867b 0x39aa1a6c2331a9d 0x8cc5d643598466 0xebe119870486eb)) (q (w 0xc721d9c2330f09 0x8cc4e2431d8466 0x89611982248777 0x232a1ecc2331429) (w 0x8cc0b043f78466 0x10061198a7482c3 0x1bd2208c2331c01 0x8cc51d44238466))) (q (q (w 0x11461198aba884f 0x85a22dc2331199 0x8cc68f42178466 0x11c611988d688bf) (w 0x3162248c23311b1 0x8cc59844978466 0x12ae1198cdc894f 0x7d2257c2330a8d)) (q (w 0x8cc4af41f58466 0xb5611982d4897f 0x146a157c233055d 0x8cc4a744c58466) (w 0x13f6119896a898f 0x53227fc23314dd 0x8cc0b3414d8466 0x146e1198b4082cf)))) (q (q (q (w 0x39a28fc233158d 0x3ec0dc40e78466 0x7240d580688467 0x1a630e860d0166) (w 0x1a432d8cfb05a1 0x1a2c32286170d96 0x16ac2a2859b0b32 0xbbc1f5849d0b52)) (q (w 0x35426c801880d3 0x72405a82130042 0x187c0a182d10396 0x1a4375897f0c7e) (w 0x661778a690a62 0x193c2aa833f0485 0x8406a82630c06 0x72405a85ab0426))) (q (q (w 0x187c4fd82d10396 0x1b0c35e897f0c7e 0x20ea00cc2ef0032 0x173c41d40218b92) (w 0x2c4c0098e4480d3 0x2d60f888308167 0x3561d483a70cad 0x50e06281051651)) (q (w 0x20c20d5c24d0739 0x1312121c69b114e 0x18cc23842638932 0x2c1219fc4990166) (w 0x1d64453846303f6 0xe9428685211062 0x117c678439d874e 0xa6c4778c8112d2))))))) (q (q (q (q (q (q (w 0xe2c5f644d98932 0x1ff43ac82890a8f 0x6540cd818b0596 0x152e41a881502c6) (w 0x153641685cd1075 0x19cc3bd835d0f21 0xe74283865504f2 0x273435c8463102a)) (q (w 0x20ec2e588330db6 0xe941d38831114e 0xcbc03487e3106e 0x107c1f0435d8a9a) (w 0x12644aa86731182 0x172c41986db06ba 0xcbc03487e31076 0x11740a1435d8a9a))) (q (q (w 0x23245bb41438a1a 0x1dc33981c90f22 0x7c40a183d51546 0x14340b182790ef6) (w 0x10644618ae915b6 0x20c403487e3102a 0xd74415854d065e 0x1f1c176854a873b)) (q (w 0x1dec16581431362 0x58c13c80550316 0x19cc20d86550b76 0x20ac1ce8a550952) (w 0x20dc2a6832f06ba 0x20c403487e3102a 0x50e2e6882c80ab 0x118c0fe84db1565)))) (q (q (q (w 0x20541d383a51062 0x1f1a1aec737106e 0xe5c0bc84fd13ae 0x4d413e86730ef6) (w 0xe940948137025e 0x41403487e3074e 0x1f8a0bcc83b0286 0x5e60bc8069003a)) (q (w 0x1f7429287b51bcd 0xc441a582710932 0xe54292439d8b8e 0x2774487867308be) (w 0xd2c1388255073a 0x1f8c0bc85c70622 0x172c419417980d2 0x50c41d817907ab))) (q (q (w 0x7b438a41439076 0x184a0bcc77b143a 0x20cc1e689e10656 0x1a43f1809f0b96) (w 0x20ec2a6882b00aa 0x4d406a877a83db 0x20cc36b822b0d62 0xe9c14485cb0b0e)) (q (w 0x1ff403487e30756 0x20ac02a882f0286 0xcae3e3883b0a9a 0x20d420e8a4b07a9) (w 0x20ec2a6882b0656 0x2340bc41ed83da 0xe9c0f68077013a 0x15441788150752))))) (q (q (q (q (w 0x27641581430ffa 0xea41d380b51439 0x1ff402a882f102a 0x28e452f40b58286) (w 0x29c05186730626 0x1dc05a877b026a 0x153441580690fc6 0x38d454040b5813a)) (q (w 0x20cc05983cd0456 0x20ec04e80b50b96 0x1a43f1882b0a9a 0x35412186ae813b) (w 0x15441783a7074a 0x20dc04e81430ffa 0x81409081d0816b 0x1d6449e882d06ba))) (q (q (w 0x274c27d88a302c6 0xe9441888a70d32 0x50c3fe83a9074e 0x20dc04e8055105e) (w 0x1a43f180b50ef6 0x20b405c835c816b 0x1dec0b180690fc6 0x13ec0b6875901aa)) (q (w 0x20bc0a187fd0752 0x113434c89d300aa 0xe9404e80b500ee 0x139441d4069874e) (w 0x283c39b81fd07ca 0x1dec3ac883100d2 0x13ec06a816302da 0x1dc226869913a6)))) (q (q (q (w 0x50c3fe809d016a 0xe9402a882f106e 0x8440a83a9074e 0x2cc09e86208043) (w 0xe8c42a81ca80ab 0x67a034c67d0c7e 0x5d40e4409d8ae2 0x1a143cf40b58102)) (q (w 0x36b206ac5031826 0x150427c86f103ba 0x209440e85130dbe 0x13c41478757080e) (w 0x17340d184450afa 0x71a0a1c9bf1052 0x23a40e441759666 0x67e146880e82f3))) (q (q (w 0x41433e8c2507e1 0x2a5c55b86c300ee 0x94416482b7169e 0x104c03641d188c6) (w 0x95453f847f06ea 0x1f620f6cb830db6 0xef41f241fd832e 0xea121c4d1021a)) (q (w 0x123410e428f87fe 0xd7605182288657 0x370a07cc48301f1 0x25c40e34375840e) (w 0xaa609782a8874b 0x340048503193d 0x2b721d3c12b02fa 0xcaa1d4c06d095e)))))) (q (q (q (q (q (w 0x5aa195c4cb15f6 0x5ae00383d312da 0x330c67b82470699 0xf561d88cc28757) (w 0x270c70a83e512f1 0xa0413f815903ba 0xeac4ef83d5069a 0x134418680e1077a)) (q (w 0x12344ee89270b7a 0xcac10e88e109a6 0x1ba4201840f082e 0xea41d884350b3e) (w 0x3860b584990cfe 0xf4c54085b509a1 0x1b44686427f95f6 0xc361ca83808503))) (q (q (w 0xcae34f8c670a65 0x32921a6c4db0a65 0x26021d4c00b0576 0x262452543ab8846) (w 0xfc62968e1487ab 0x1ada207c3cd1501 0x392a20bc1990336 0x17543fa4117822e)) (q (w 0x251419d83a4883f 0x58c2ea8a59017a 0x29b43b4880f0f16 0x64441281e30332) (w 0x16fc4a243a5830e 0x3940b18a59017a 0x1da4407878b01d6 0x61c0c888250332)))) (q (q (q (w 0x38fc06e83a50fea 0x241648a5e874b 0x212a226c0eb01ca 0x2bb43918419114a) (w 0x380c03b82e115b2 0x1c0414886751192 0xd4c198827108be 0xa46412834b06a2)) (q (w 0x1224148844d01b9 0x3940b189550a76 0x203c3c580ed01d6 0x20940f187690332) (w 0x223c2e881870322 0x261470a419191ee 0x64407580e5074a 0x6441d789228323))) (q (q (w 0x122c4a5826c83c7 0x1fd40f185d310ba 0x78e7098191001a 0x398c47b8e43075d) (w 0xbf20c8c1e30322 0x261402341e3823a 0xa4605b87f484db 0x5545a58cd914d9)) (q (w 0x246c3b4882509a6 0x391402342e18322 0xb8643a800905c2 0x2d2c1c28ea514d9) (w 0x2094006800904be 0x64443a891b0ed2 0x20944dd86a105c2 0x2e41d682090232))))) (q (q (q (q (w 0xbfc533425f8522 0x9b43618a6d02da 0x2b4298828d033e 0x1da448d825f181a) (w 0x77410481db10ea 0x2414883ad0172 0x4640c8886b001a 0x7ec08689e4815b)) (q (w 0x20943b4880f1236 0x46443a889b14da 0x245d380ed02c6 0xa44056817d0322) (w 0x4361288a64815b 0x14ba08cc12d01c1 0x390a0bec91b1c42 0xd4c3b3419f89fe))) (q (q (w 0x2ce4350807704bf 0x12fc11580ef12ca 0x67c06e8e43153e 0xdac056841f104a) (w 0x29542be865e81df 0x2a7c47b848d0626 0x324a077c0ef091a 0x3bc491419f83ba)) (q (w 0x21d461f817c81df 0x21740958d9c85c3 0x2c2077c0ef025a 0xe9c71f812b021a) (w 0xbf607780b70fea 0x19f41a986a10745 0x174c3618697021a 0xbf442e8e63069a)))) (q (q (q (w 0x7741038875181a 0x209407780ad0e8e 0x1fd467180b70fea 0x22841b440ef816e) (w 0x5f447d88a2840f 0x1da4435887505c2 0x7cc1b886b112ba 0x1d1c095882514da)) (q (w 0x1da40b6836b015a 0xa440c8886b01de 0x63c2ea80f081df 0x284a078c0ef101e) (w 0x5b6077880f031e 0x14ac32984090515 0x5f445d84d30d2a 0x19ec468895d05a6))) (q (q (w 0x212c0b6839f0cea 0xba428180971236 0xd4c11e8a071b12 0x1fd466c85e90de6) (w 0x3740ee807701e2 0x4b408186d303b6 0x64443588810012 0x203c0c780ad0e8e)) (q (w 0x3c6010887501de 0x63c09585d302dd 0x3c442e80ef101e 0x19f46be88248257) (w 0xe1454c82e10d86 0x1fd42e98539104e 0x21d4078885d0256 0x1d1c0c8800d0012)))))))) (q (q (q (q (q (q (w 0x3bc407818f015a 0x240c2887a815b 0x8ac49140ef801a 0x22bc4c280dd15aa) (w 0x19d446481c900ee 0xc4c1a58353073e 0x2b43c5882503e2 0x2252078c11b10ea)) (q (w 0x28e4070884b168a 0x7c419b819110d6 0x21d4056878b104a 0x9b402380dd0aa2) (w 0x242f1880f1246 0xe1408d831310ea 0xe74491412b81e2 0x5bc14686a5013a))) (q (q (w 0x4ac53689f7170e 0x34004811b01e2 0x45a04ec0ad0322 0x274189848d025e) (w 0x2ea204ece151246 0x8430140f1891a 0x4ae0108604822f 0x1a1a0b6c0210a2d)) (q (w 0x844c8417d8042 0x9b6010868a83e7 0x17ea145c0210c89 0x842ff42918042) (w 0x576010815c85a7 0x36a0b2c02102c9 0x8442b40db8042 0xba6010851485c3)))) (q (q (q (w 0x1a52027c021009d 0x8400b42fd8042 0xd360108646802f 0x6ba1b8c02108f1) (w 0x8425b41af8042 0xe960108614873b 0xaba00cc0210031 0xd8444d40218326)) (q (w 0x2ec46d042af904a 0xebe082813704fa 0x19d40b188c90391 0xebe1d7839f02de) (w 0x71a204c4170679 0x18b400b8943009a 0x28a4361867d0c7e 0x14343fa87470a5e))) (q (q (w 0x141c0828137024e 0xcbc3db8881067a 0x5e0f8883909a6 0x1ae40a481ad0a5d) (w 0x2e4c31c88c90c52 0x7c41aa810b155a 0xc4409b8350809b 0xbe43e88858835b)) (q (w 0x83429d80dd05ee 0xf6421b841315aa 0x147421882410e46 0x212c1de83d30dde) (w 0x49c03a8a5709a2 0x1da40268747076a 0x7c400b8163031a 0x226443a8825038a))))) (q (q (q (q (w 0x6b43fa883909a6 0x1e2a00bc32f149a 0x5e44c801703fa 0x1d1c1c2802d1135) (w 0x21d441281231736 0xcbc283850d0812 0x105c0c886b71182 0x53437e402d802e)) (q (w 0xef44eb80dd0642 0xd5c03a87230992 0xb43c583490272 0x106c28689d51096) (w 0x29f408288c10806 0x102435b850b0a0e 0x209443a8017082e 0x1e2a00bc191065e))) (q (q (w 0x28ac70681f10c82 0x22ba016c875104a 0xff43c541ad87e2 0x2e9c44a8ad51236) (w 0x38406e8163143e 0x3854457828d02de 0x5c435884b035a 0x385200bc02d10ea)) (q (w 0x5c016c445003a 0x7a415783ae802f 0x1d1c3c58ad5070a 0x4a409a827d01ba) (w 0x212c70a828d026e 0x5e4128017005a 0x1ed2016c4a91911 0x4c439441ad825e)))) (q (q (q (w 0x7960f286a883d3 0x219a01ac03518f9 0x7ac4d241fd853e 0x860038020841b) (w 0x65446280130a15 0x108c55142af8836 0x1e2c53687810e46 0x15bc06e8163104a)) (q (w 0x19d433283188693 0x68c2e680dd1af6 0x1b041c588128633 0xc660d185cd0632) (w 0x1de440e80790031 0xc6400cc7131046 0xf8422b84a708ba 0x58c20d8049116e))) (q (q (w 0xb2c1a4805b00c2 0x7415784850316 0xcbc2b780dd088a 0xe2c3c08b0e80f3) (w 0x68c3ae892902d2 0x68c1658d371216 0x11b400c431981ba 0x8b404680af0e26)) (q (w 0x20742eb8821056e 0x16ec0d182af0092 0x30a00cc8250836 0x108c24b806b07e6) (w 0x31341658455088e 0x34003801903ba 0x142c24285bb055e 0x108c6f940198836)))))) (q (q (q (q (w 0x125c49b8bb3088e 0x3400381dd0596 0x2be20d8c328093 0xe2c4bb8cdb0ed9) (w 0x8f465a89c90dee 0x4f41fc8a830202 0xc6435083c308a6 0x3403b809f01ba)) (q (w 0x8b2080c445003a 0x83c08043198836 0x16ec0578319011a 0x121400c80490002) (w 0xabc20d85090a16 0x106c45a400185f6 0x1e4120800100b6 0x962000c41b0002))) (q (q (w 0x1c28580198026 0x126000841b001a 0x66c2848055123d 0x1e6000841b12a2) (w 0x124c28480550091 0x1e4000841b001a 0x11641fa84c88093 0x2be40f80e90782)) (q (w 0x292c05780190a09 0x420d800d000e 0x2e54024805b00f2 0x278448f40198002) (w 0x6404f822d00c2 0x96a000c41b0002 0x106c525800100c2 0x106c116809f000e)))) (q (q (q (w 0x44984019813e 0x15402540198032 0x420d85bb0a12 0x142c00080368093) (w 0xa8c0fc40378836 0x124c00c8001006e 0x14242518049001a 0x23f200cc41b0a16)) (q (w 0x341429e84910a32 0x18420d84270b26 0x1f9a01bc01900b6 0xdc29d804b01ce) (w 0xde00c819b0002 0x402d8a4b1261 0x601b80190836 0x141a00cc1050395))) (q (q (w 0xfc2d24037865e 0x12e05282288093 0x15629d85b50db5 0x33fa02dc47b1439) (w 0x154c2d5407985d6 0x9f41a540af8ab2 0x1b32080c31110b6 0x16640fcc57502fa)) (w 0x83e2d585a904d6 0x199a114c1370451 0x116c14d01f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14698537099),(2,995415378846400626),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,14161666199),(11,118210050277488),(12,1288112508703596558),(14,102816619053134),(15,824258247879999602),(16,842269348257259659),(18,12215115830),(20,134704066871402),(21,1491059),(22,968389380887666823),(23,8006855315719552426126),(26,8154442781860782784658),(27,990912328974418034),(30,14027440272),(32,113811735502881),(35,126456119214177),(36,61964938354003734032400519),(37,968387731083411591),(38,240186966387719739778397323289),(39,8782530966035846037480816169443342),(40,507612241893141447603477659787),(41,66801084584032741841150098),(42,70730536237639808068935794),(45,63774194625391914270318606),(52,1072108970650359255324858507286),(54,14228750536),(57,712768),(58,119311441690777),(60,11142189240628413808657),(67,68312278770055771986509938),(78,80821755969562),(84,450644330033311207345061486624),(85,102816082419832),(86,10671513712),(87,34155954793723862473629710),(88,8486470661086043594866),(89,127008090284239),(90,10551947481160811274251),(91,1302583),(92,824246153520562329),(93,9003001995006777204884),(94,1053944574902657067),(98,995413729243439254),(102,986406528108871734),(104,153824247165823129813666153551805991354396),(105,56220806536713242571046944),(106,824246153520488512),(109,36573953939340721308172335),(110,1425454),(111,321263112565330333312722423503567937839244),(112,1058472920454709362),(113,14508844018487257410486286),(115,8338914727845095194738),(116,14832853192),(119,102816619405459),(120,64986330538815023928729714),(121,69519986739721033346719776),(122,927841585306673206),(124,64987621918987124745617555),(128,846779546632380530),(129,118210050777247),(131,1072111387911702669827462397966),(134,8523220017003560591474),(139,1823976541990764550),(140,8671010164365583343730),(143,87421443252359),(149,1841990940500246534),(157,86446239720618523519361046),(158,14832836817),(159,121510733349021),(160,124257364500594),(161,47152054978073312753049647),(163,279798327561762288056119066655),(166,810745251450986635),(167,537328847096122236276697055372),(169,1058448728715944075),(171,1058466873409495179),(174,15089702383366206349318),(176,4239479217460481894408915371786376),(178,15089589791726120427526),(179,8523382168580378509459),(181,1058472920454586482),(182,30226576990133590396829724),(183,842273745968218226),(184,29319808829428677921341469),(186,19647258430245742634549270),(188,19647110820264355939172366),(189,64986515114354248252702858),(190,1824012830304206920),(191,720663362091008139),(200,14698045552),(206,66499000698567076326113426),(207,968361341596360737),(208,14832697501),(209,1753174),(212,64080706283422559432220811),(213,8671010155020405497970),(214,1040449723704696946),(215,47688082829932397421023843468236267546),(216,11806208973589042167833),(217,4685689757393953241241532473016346),(218,6899906540717217112215),(219,104579868404599722252656671),(222,4462669911486872350414054800654482),(230,7748465774756885626994),(231,450590),(232,38385170492560083569136931201177870362),(239,70730241089747271422132338),(240,579410950266383153657041829919),(241,8154429269961918849171),(242,842258351462817825),(243,3579078221848289452046),(244,842273747377578119),(246,581901642010853752857947226247),(247,3579082724898160984081),(249,1747451636638908488),(250,69823804979453883109982376),(251,10470162465),(252,297137347494842347175700660264),(254,1058472918575571058),(255,46849454574777929994330126),(257,657604719695413281),(259,8338761585115591278706),(262,29319661219454987001913369),(263,500915584819735427168524935864474682204208),(267,70729023460508926341406892),(268,581900130225930512271197724686),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(274,4482848325663525781442146834940040),(275,14905419600110310195234),(276,968387731620216967),(277,1040449725315334286),(278,3813531289156718643737033710862475),(279,98968060395688),(281,56826191963904516446953612),(283,69521167565563020402647137),(284,711649014735487009),(285,15705333875),(287,114363102224523),(289,4361238044940791857438637930659872),(290,8670811988390866919538),(299,8523413684433464967302),(302,932332544376094855),(303,55918980662457585532928014),(304,120410080518283),(305,71032915284523648158122098),(310,1837523629186318408),(313,571996912696964135681015406706),(316,8080642278820653785222),(319,8523364134390055624818),(320,15237492543926395592746),(323,8117481710027910766625),(325,1769969634775760968),(326,102816619552880),(327,8597074542344403009671),(328,1751918947952836614),(331,1058472916629209118),(336,977399330801049742),(338,8633859946850014077069),(339,579412160262289608932135616646),(340,8523382168583600005267),(344,842269348122902642),(345,810744701695393960),(347,127005874454574),(348,788217355763310625),(349,842273747646120104),(350,981870487116668955),(354,7674777888649368551563),(355,8634008573885799587975),(357,10604478497),(358,11142342363015744405542),(361,1769933346462318598),(362,453139555803097756709925568650),(363,10200817688),(364,927820695592099855),(365,1062978720179241074),(366,986403777719517217),(368,14351814606019314769930),(372,4021867640762111950892),(382,15052993577442018426905),(384,11289920813158069854226),(385,711652310518538270),(387,100617462112370),(389,102816485367922),(390,102815948423322),(392,102816619585650),(393,100617327632498),(394,5756041752418271895585),(395,8043748803868984664179),(397,544749838977813500052443857011),(398,6936818041063652671602),(400,102816485294234),(402,128150416794022560659816468),(404,103916131229862),(405,1069686582993754852333218693134),(407,120410953375858),(409,61146921975065661993044060364001869858),(410,134150553231474),(414,986406526230118514),(415,71032915266509249380204658),(416,842266599142613106),(417,134155586650226),(418,65893098771575330949005467),(422,297135835857889432578000748568),(428,8523364149783822516363),(429,64985666478548567410745440),(430,968387730009669767),(438,96768432914478),(440,15052993577442018517068),(442,968374535870193809),(462,14315123814493904920648),(466,16617317561419300461217300369379508230),(467,7600882812768327278739),(468,6899906536868590977159),(469,1058462474557333643),(470,824246703410593939),(473,8670956116774760267930),(474,118210990121095),(476,1017933926738837618),(477,69823546729544850863652978),(479,12027736550504451858438),(482,279805884528870633537433624608),(485,8043694749126906568850),(490,579425761895389517357620773002),(496,1058472919582457970),(497,69520134538887693346193522),(498,34155733468823776722993184),(501,279801350429790208583092281358),(503,69823362217041175029825670),(507,810744151738220686),(509,267427390608980068933149515790),(511,1908873),(512,842273746907816075),(517,15052948530999511834634),(518,70730646882077102843486305),(519,1040455773300908239),(520,98967926169768),(528,1053962173599563979),(529,116562259992721),(530,8634067138824709456076),(533,8486470661088258408595),(534,120409073991837),(536,8117553798962124275826),(537,10551893412126692392977),(538,129207784546474),(543,8634058098081557733406),(547,7637663695530825400353),(551,15436824666),(552,1058470171474780360),(557,968390482009923719),(559,98967590600871),(560,12987052816778052313120),(568,69823804979456633566838958),(570,12987016787981905813536),(571,579424551788798115483334361226),(574,12470512451469814947858),(576,118211795902578),(579,117112149532786),(580,134154512908402),(582,118211661160562),(583,120410684416114),(586,981901281160478835),(588,129208120270962),(589,34458075608697675058839570),(591,842273747042017394),(592,134704402956403),(594,124259109585010),(596,968389382498607239),(597,1058466322848104590),(599,1058472920589369458),(600,968391028410359922),(605,29319845736439718850330655),(610,8670987648569691291822),(611,1058466323519627468),(614,927820696128839695),(618,579421832443497172223551340570),(620,1058472918575865970),(622,10201276503),(627,70729060313450381449445510),(630,8338910223695779127410),(634,856711332602670283501880361034),(635,65289927079803932852248712),(638,56524034363531698291957874),(640,46848273857044879218393120),(641,824246153520504977),(653,48362825755862776908226697),(655,64987289796530653948436616),(657,10201727009),(658,846779546564911218),(659,27506087995559712257204246),(660,911220587444230069240163860512),(667,118211795427475),(668,842271545871089778),(669,15705358563),(671,16443400371),(675,19647221500734295821754394),(676,10604142622),(679,391223208147612954149433638942),(683,11584848044703789326362),(685,70730204155709134499217450),(694,15436333089),(698,13282196222757367775272),(699,8523382168583667310797),(701,15638003880),(704,34156139337730741036646417),(705,1753152),(706,981902925864427635),(709,15053002578592818323462),(710,842273745229897842),(718,542281209391555010140188172302),(721,9003065071243036688555),(727,134705409843314),(728,134705409581170),(729,134704335839346),(730,124808731189362),(731,8523229028602338467990),(732,16443416690),(733,986406529451376754),(734,124258908258418),(736,100616656593031),(737,8670811988389457387634),(738,8486344547653704138899),(739,842273746773524594),(749,15938495839775165251601),(750,15053083658781287170102),(753,6936818045460960821362),(755,1020099166546597742856454406176),(758,57124143269711187126960142),(762,34155069282441135797829663),(768,14315123789751604543522),(771,19647073926784454924361742),(773,4462667441652123926058495919726737),(775,3547451),(776,6775032974612055878588697816588302),(777,8634058125027579355278),(784,1040449725382910154),(785,118477903405421912725274630),(786,11585037195888675905562),(789,3514649),(792,10469695521),(794,18777536180887004683810397234389057567),(798,1753184),(799,3547423),(800,968376734893449369),(804,532377691032703401500782886926),(805,932345739992227975),(806,91277847339953085911261201),(808,3350823),(810,1053963273782313099),(812,3481903),(817,3187015),(818,3383611),(822,932345738918355079),(823,65893947393870761792094364),(824,3350845),(827,100617059360865),(830,3547457),(831,124259244089458),(832,972895730905047175),(833,69823841746828046554751146),(834,87421711687819),(840,1040455773166624883),(843,828762947421626482),(845,3481935),(851,7932942225441410867314),(853,3383643),(854,1044962121572802695),(859,80273610948720),(861,1035928529408180358),(863,113260301500449),(864,1277980),(866,80273610948728),(867,1058448728716075162),(868,1022604971449958754996294475818),(871,297137347494716231541116469282),(872,3383659),(873,968376734960574611),(877,1040449725516931207),(878,411078048925822023393198867443441444667426),(879,113256207884352),(881,279803768576604364068803043350),(886,120410617389210),(889,7932942225441410826304),(892,824246703410585742),(897,34155069282443883503108113),(899,264946674421302480245042307086),(902,932333094467453073),(908,14362476560),(914,34155733468823776454246414),(917,711652308370792478),(919,15638143153),(921,837753097937174585),(925,8523377665534265466995),(928,96722588789153246367678496),(929,1035914782559707169),(934,279803768576604373966018437152),(935,986407080079966322),(936,8523233532200489115763),(938,927827290380279867),(941,127008760848519),(945,34155991687204313848086545),(946,9003029041347177382002),(949,127008761045127),(951,8006855318471485612167),(952,8633918497494601515146),(953,842269349062525062),(964,12987485171139580911648),(966,7637758287067730985106),(968,972895729294139506),(973,837749804301860922),(975,80273610948672),(976,1040455771018674311),(978,986375740105891990),(979,96218878451851),(980,117659825176744),(981,981864992377716826),(982,80273610948704),(984,34156139261156903793066016),(985,990912325082046578),(989,1049459124130234482),(991,24181431311140196295327758),(996,12148154512),(997,13577312602188029632529),(999,4746593922076138469575270250831898),(1001,6863013045421294633075),(1005,66194592298163197122363531),(1006,124807254859944),(1019,8634058125027579117706),(1024,963872582959571002),(1032,127007485976711),(1052,986407080079450226),(1054,14362984526),(1064,14631485530),(1065,8338910223695174844530),(1069,842274297670066290),(1071,963857191877664907),(1072,1099002566443196530),(1083,1040455772025577647),(1086,716158662817661048),(1090,846779546565165170),(1100,986406525491798130),(1102,1053908289609916491),(1103,842274297670320242),(1104,124256962101362),(1106,10551893430268634284049),(1107,12322934001327489499206),(1108,12322785372643577421855),(1111,1884272),(1115,1884374),(1116,1035907085978312785),(1117,12986944727088460570656),(1118,1058459725644046478),(1119,1884342),(1120,986406527370879090),(1123,986406529921523826),(1124,3383583),(1128,3383599),(1129,126454038577241),(1130,10551947470165694996502),(1133,10201464921),(1135,711647912471961630),(1136,14564303000),(1139,1884256),(1141,1753209),(1143,124257364779122),(1144,127008761127078),(1145,4746475079831776750219332352860192),(1146,13893165238),(1148,55916988589755603762937888),(1150,990912328974811250),(1152,15704342615),(1153,932356186829086859),(1155,15436791929),(1156,1058472918307479666),(1158,96218408640561),(1161,1058448728514674830),(1162,10551947470165694996494),(1163,11806425149669892284448),(1164,990912327095312498),(1167,1884275),(1168,15436562490),(1169,1753200),(1173,86441775180659589822799886),(1175,1491031),(1176,1753270),(1177,1040440377856114857),(1178,11142315338119512449038),(1180,13825368142),(1181,1099007517198532722),(1182,968374535870169230),(1183,8670987646369057202315),(1184,14508844018487257410519054),(1190,102816283861146),(1193,932341340871843994),(1194,1017933924591100018),(1195,579421832554398342737652990090),(1196,8633913992245169733770),(1197,134702591033512),(1198,3514721),(1200,71032767692543465094471831),(1201,29319845686888028321480733),(1202,7785363769252576936051),(1203,824246152782233734),(1204,1040455770481967273),(1209,102815075917981),(1210,11142090152090762821673),(1212,13825917006),(1213,8523413677836462268531),(1214,14362542169),(1215,3547439),(1217,1040445877024596103),(1218,1040432131183337622),(1222,932333094467510411),(1225,14362820666),(1226,10603913246),(1227,14362591262),(1228,12215107614),(1229,8634067138824910782578),(1230,720663362091032723),(1231,842261101920067731),(1232,104576031409769848825667615),(1235,71032730812567764683939986),(1237,986391133402873998),(1238,64986551913254707258335368),(1239,986407080079573106),(1241,824241204979908742),(1242,927828391099752463),(1243,12214255649),(1244,1062978718233223343),(1246,1058448729051603058),(1247,1491008),(1248,1414190210337841178),(1249,1491040),(1251,6863013045421898522739),(1253,986406526632845459),(1254,3383631),(1255,62265509277638146002239502),(1256,29319698112943135964528654),(1257,3416411),(1258,842273747041992818),(1260,24181431293125797785845777),(1262,1017931725836279922),(1263,1058473471284396146),(1264,1040432130981970062),(1267,12215058489),(1268,19647110820264355939139598),(1270,846779546565034098),(1271,995409330659524750),(1272,14508844000472858901004302),(1273,70730683825120790760251596),(1274,8486340030308973068315),(1276,977394931881607310),(1277,3481969),(1280,14295900304),(1281,1040445877024571527),(1282,981904029939548275),(1284,34156139369243293977493518),(1285,6494024117452704669832),(1286,100617193595030),(1288,9664659489),(1291,65289669010057027776749704),(1293,102816753819802),(1294,27506087995559712257204238),(1296,8043618172539877081231),(1297,986375739971518560),(1298,71032730812578762820239498),(1299,986391134678106271),(1304,71032915262005098922950770),(1305,129207784136843),(1307,129207784038539),(1308,8523364149785433104498),(1310,32644945066126123295170586),(1311,103915594293390),(1312,12214755361),(1313,3416427),(1315,896319142465953906),(1316,8523287577596651708530),(1317,1040449725315760270),(1321,7932924208843878195342),(1322,8634044614227690414194),(1324,1058472916428152946),(1326,968391028141899890),(1328,720663361889640587),(1329,8523220017003292156018),(1330,824250001945419890),(1332,12987016787981636993041),(1336,129207314784410),(1337,8634058125577939419334),(1339,118211594494102),(1340,684613670256779321),(1341,7637771781922016583734),(1342,120410617782426),(1343,127008157278374),(1344,127008761389254),(1346,851283145856974962),(1348,986391685037965471),(1349,10604183585),(1351,1491103),(1352,32342381650910976496230442),(1353,8117414156033902870561),(1354,7932820615057198161984),(1355,29319698112917294823981070),(1357,10551803340134145040406),(1358,10470228001),(1359,1040449725517127830),(1360,842260551291756608),(1363,8707921672962785812686),(1365,129207784661197),(1366,2398346975798534291481),(1367,932332544308986001),(1368,34155991687204313848209440),(1371,29319698112917294823981078),(1372,13577312604388730871887),(1376,972895730301067417),(1378,1022417731398590602),(1380,127008761258150),(1381,1040432130579177622),(1385,571993284664942018605995933830),(1387,118761685926023),(1388,1058442131310518414),(1391,29319845722916825340444701),(1392,127558852329543),(1393,1040428282691272873),(1394,111225344855148633803726895),(1396,1058466323049865370),(1397,240188176272882659873069162527),(1400,1040449725517127703),(1403,824250002012627091),(1404,1040455772629491847),(1406,94904624852840169098043423),(1407,927828391167139870),(1408,7933054830278254051511),(1412,66496823744058005826723980),(1414,12148154542),(1421,968361891486376071),(1422,981886983818403975),(1426,279806791223248859707182989344),(1428,29319845686869884500394006),(1430,1950094376806318112),(1435,981886980864598043),(1437,990912328102273183),(1439,1058449279075721355),(1441,10552217703737335218207),(1442,18943669410329915909079727572120764447),(1443,34155991687204313848217632),(1444,118211594018951),(1447,12987016787981637378080),(1448,827042477460455760500823244872),(1450,103366643761299),(1451,833266547921461360),(1452,1040445325121503367),(1457,11806353092076122865689),(1459,1040450275608092807),(1460,118761684885575),(1461,59847953079089831810809991),(1463,1040455768535548038),(1472,827009236169709322316370542671),(1473,1040450275608289415),(1475,842273746773524627),(1476,65288746528717261354746001),(1479,109411734719749163661615131),(1480,121510397894811),(1482,1753203),(1487,932332544577454225),(1488,1044962122311327951),(1497,10604445729),(1499,123616834470152191827386402),(1500,10671546464),(1501,1040432681274704047),(1505,1012669107979486760398422941730),(1506,12987052816778589241376),(1507,1040455772629557383),(1508,1044962121035997319),(1509,824252750724522122),(1511,118761685377159),(1512,1040449725315375251),(1516,120410080764061),(1518,55315034689386229911437448),(1519,684613670324084800),(1520,65289410557456870878118033),(1523,871566008315838952282819870752),(1526,19647258443765338347929626),(1528,98416425255046),(1532,8633913992245169840270),(1534,56826413324833400894414988),(1535,1040445322906624081),(1539,1040432681274695830),(1542,13825605713),(1543,11806208973588706598929),(1547,968361341193633816),(1548,1040455773166624934),(1549,986376289995858059),(1550,128653464518689),(1554,747675611052908593),(1557,86441553765684210439553055),(1559,127008760782983),(1560,57128054056024804384047118),(1562,120410080534685),(1563,15704965226),(1566,963870386017198219),(1569,581901641567992283501677453446),(1570,824246703410593945),(1571,93469629595694),(1574,10604380193),(1575,7600896314770914394139),(1576,837756402579406875),(1577,12322934001327489499150),(1578,927828388952268815),(1582,792729753094414482),(1583,846779546095444138),(1589,18943669410329915171187442776304508942),(1595,7932924208287813410846),(1597,968374537145409671),(1598,995415378779332754),(1600,129207784399021),(1601,842269349196808334),(1603,716157561896435770),(1605,981868288160776281),(1606,968374535332282392),(1607,12322906976431257542726),(1608,12322906976431257542670),(1609,968361891486474387),(1611,8670902060383414247575),(1613,129206978830456),(1614,7932924197847889485967),(1616,102815948316811),(1621,96768768532615),(1623,1058466873409249419),(1624,7969808679346279465096),(1625,1053944579802652841),(1627,8634004010904221769771),(1630,15638143144),(1632,96768768655499),(1634,13577312604387119996975),(1636,15771877406),(1637,128104850071694),(1638,5387070839943407607833),(1644,968376736571383955),(1648,101167351849095),(1649,824246703410618515),(1658,1035890043547951183),(1660,725166959234351120),(1668,8634098664021563957402),(1670,13355924648408021327914),(1673,6715326496793754263686),(1675,7600770212331275804806),(1676,968375087236792473),(1677,124806650757288),(1684,127008761110703),(1686,942144),(1688,119857371365409),(1693,1040432681274720431),(1694,96768164479022),(1696,8523364137141049614495),(1697,8375664084311025746090),(1702,846779546028318867),(1717,14630674522),(1718,225322920576877649162462814222),(1723,129207314276491),(1725,11806425149670160719904),(1732,9664077871),(1733,101716705263788),(1735,932341341542989959),(1737,86441553675605619815735313),(1739,747804643539490373091471999016),(1744,10551893420373096783894),(1746,824254950418817166),(1752,279803768724178326555694850080),(1753,12215091228),(1757,8043708243427744768027),(1758,8117346603139205382289),(1759,539789009663046241232806699056),(1760,29319808824921777947009053),(1765,63171945428472179177283610),(1766,1053944579064004651),(1771,14631223386),(1772,166029410197518),(1774,62870046285209169762017416),(1775,942176),(1778,981897974974726225),(1779,8634098644228005576842),(1780,15436333086),(1783,33853022344527157685223464),(1787,1884224),(1789,14362288192),(1793,10551803340134145040398),(1794,1053944575439527979),(1795,7600896314764337471503),(1797,12483739706),(1802,1491056),(1804,83568722436119),(1805,14362574876),(1809,15436726350),(1811,69521167673662056447795350),(1818,1022435325195247754),(1820,9664618512),(1821,279803768576604378913216659487),(1823,942192),(1827,1058470170803527819),(1834,8080381054647694049400),(1835,27808651491859996669722653),(1842,824246703410520199),(1843,36574175444396339576037408),(1850,927820696128970767),(1851,932332544376094859),(1855,842273747645841542),(1856,1040455771018879144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cdc1c285c913d9 0x19ec0e38b6302c6 0x7ac313862b1192 0x248a120c82509e2) (w 0x1e2c59b85c9002e 0x143c6f7425989e2 0x14bc15682690a22 0xc8c33a86b90746)) (q (w 0x71c0ba83e71192 0x52c0a48259156e 0x13943c581eb0482 0x7c43bb4149904a) (w 0xe6c0e1414b8ff6 0x118c2ce41c780de 0x2cc47084c683d7 0x4b609681668483))) (q (q (w 0x2d3c18f83e90d9d 0x19d435c83a10746 0x9662db8c0682cf 0xe3212dc1050bd9) (w 0xbf41d286710446 0x7ca111c1090a22 0x11241df84050cc6 0x14c435c89cd0896)) (q (w 0xe8c1cf82f10446 0x24540e58109028a 0x137c33e863f016a 0x42623181e709c6) (w 0xbc42ba82e91571 0xad40b3414585e6 0x5141d085ab0b52 0xefc46480030cea)))) (q (q (q (w 0x13cc33186cb0392 0x22ec29881f30516 0x1bac22584491922 0x137c084869f0d86) (w 0x1fea001c46309c6 0x188a084c81b02ee 0x245446a808305a6 0xfc6584083816a)) (q (w 0xc9c24440b5824e 0x204406e41458662 0x7ce649835a8397 0x1b4c6438a610f59) (w 0x672111cb1b06d6 0x26bc1e3811d01d2 0x2ca134c32f0e9e 0x1b2017c22b005e))) (q (q (w 0x73c4db427d878e 0x120401a80ba8547 0x2f3c0a8800b0b66 0x17041a8802d138e) (w 0x1e9432082a3069e 0x23c0e2800903ee 0x77409980a30062 0x70c22085f8805b)) (q (w 0xe640d0815912b6 0x1d40fb80fb17ba 0xb41188cb109d6 0x9c047813303ba) (w 0x133c50284d0804f 0x32421e80c0805b 0x77401381d88063 0x2c6c29140278266))))) (q (q (q (q (w 0x1d2013c02703ba 0x23f45d98c4d0092 0x226441c802703ba 0x4fc2758bb2806b) (w 0x9c1658839006a 0xd42e48a8a806b 0xafc0054035804e 0x12606581bf04ee)) (q (w 0x1b400583c9142d 0x30a047c07100de 0x31340ee803f179e 0x2ee0138bb3004e) (w 0x23a064c0271765 0x2d40af815b01fa 0x3240938c4d007e 0xb2c01381dd0176))) (q (q (w 0x1d0c438408f804e 0x69c0248ce08177 0x2c3400480070b1a 0x77406180910196) (w 0x12662682cb00e2 0x26da064c14b1009 0x14c02481338b9e 0xd40048b490b0a)) (q (w 0xfc06180931516 0xb2c03a807103ba 0x2ecc013808f189a 0x9c6264035804e) (w 0x12401f8bb28093 0x9dc208403f804e 0xd9a024c2e305ca 0x17e425085b306a2)))) (q (q (q (w 0x12413b8d8b057e 0x14c01c843b0062 0x2b5c5e784cf00da 0x56c07e8423076a) (w 0x240ee80b502be 0x3134165803f006a 0xc60138bb3024e 0x69c1b2802b0861)) (q (w 0x70c19683970016 0x7740a881c70376 0x4f41658009000e 0x13a403a843d0846) (w 0x2ecc0188035189a 0x17040994053804e 0xe6c0058a8b1766 0xb2c0ee815901f6))) (q (q (w 0x172c05d408f9766 0x17e425085af1502 0x14c0ac80fb011e 0xb2c01f81dd0982) (w 0x10ec545813d024e 0xc401a84e900ea 0x15b2018c0271766 0x49c01884d107a6)) (q (w 0xb72013c0271766 0xc6165848b030e 0x9c01882610471 0x4a452040358596) (w 0x114060827702be 0x36f403a806d001e 0x105401b80fb01fa 0x1ac143818b00be)))))) (q (q (q (q (q (w 0x77401882390a42 0x31341658bb3004e 0x305c3d24031806a 0x1eb43cf820105ae) (w 0xc40ee89cb004e 0x77409187da806b 0x77460d8522807f 0xd60188035007e)) (q (w 0x74c04483150f59 0xd454e81f70246 0xc40ee89cb004e 0x60c18a8a22806b) (w 0xc44e58035032a 0x1db2018c02703ba 0xd62e48d2d03f6 0xfe57b855d0b79))) (q (q (w 0xfc029c0b7136d 0x25c01a80b109a2 0x2a7409181f703ba 0xc40d280ed01d6) (w 0x2a7409181dd03b2 0x48c0ee81d8806b 0x134401f89c2811f 0x172407680eb0162)) (q (w 0xd4047809710f2 0x7dc01881dd034a 0x7740ea8a9d0246 0x76201aca9d0246) (w 0x7dc09180350112 0x14a01ac1dd153a 0x1b201fc03506ea 0x67c101405394ee)))) (q (q (q (w 0x48c0ee817f004e 0xd601a803f0a46 0x10e421e8b090929 0xedc239403f876e) (w 0x3b428d408f892a 0x23c07040b589ee 0xe6c1cc800e811f 0x1a644e984f5016f)) (q (w 0x23c60e8c8f080e 0x2e2405a823900d6 0x11740ee847b0982 0xc46988c4d0596) (w 0x9c1eb83bd0d7e 0xd45d9812907da 0xbfc31280dc811f 0x1840a88d1913c2))) (q (q (w 0x2a4c0de81631442 0xc40ee8acb016e 0x10f409480c90596 0xd411c8bb300ea) (w 0x172430781ad004e 0x34c422e8c8f0d3e 0x3141de86bf0062 0xf5c04784cb1516)) (q (w 0x2ecc09483ed004e 0xc1418d40b5806a 0x2a9c2ae83510fa6 0x10ec05a8c1d01c2) (w 0x132c0628075087a 0x2ecc0ee8129011e 0xf5c01a80310596 0x1252047c3ed004e))))) (q (q (q (q (w 0x2a2a01fc03f01da 0x23c05ac9b70b9e 0x2dc2fc408f806a 0x2a042da85af1266) (w 0x8e42e789b70ada 0x774268803f091a 0x4f454582cb004e 0x2ecc03a843b09d2)) (q (w 0xfc0948132807f 0x2ecc545808f0062 0x2b0405a403f806a 0x23c01a803f1766) (w 0x26dc0948a5c807f 0x2cc05d85d90ba2 0x3134237842300ea 0xfe01f80351766))) (q (q (w 0x15b2047c09901b9 0x10c05b40bb806a 0x70c51080c58186 0x13ac5f040eb8376) (w 0x37453181328297 0x101c2218597147a 0x3452c8c1d0852 0x172435f8d3102c6)) (q (w 0x2f441c280c91516 0x68403881bb0386 0xc40ee814b00da 0x14dc08e803f006a) (w 0xd462680f70176 0x682099c0350596 0xc416580050e76 0x52e01a80bb0166)))) (q (q (q (w 0xc401f81dd01d5 0x9c099823900d6 0x52c01a8c4d0596 0xd409480b481d7) (w 0x32c13b815e816b 0x77405a80b70086 0x4cc11c806b007e 0xd41658c4d004e)) (q (w 0x1b416180de816b 0x31c0218045001e 0x2d45498a210186 0x52c07580fb01fa) (w 0xb2c626823900d6 0xd4018802703ba 0x53a05ac133007e 0x77454981c31442))) (q (q (w 0xfc0d08c4d0596 0x8e4035803109d6 0x313416580270266 0xfea05bc035016a) (w 0x182c60e859705ce 0x172400283e10886 0x22c51086bf01ba 0x1dc223805f00ba)) (q (w 0x34c406480bb007e 0x13a4275806d0062 0x4cc11c806b1516 0x2d462682cb004e) (w 0x1ac05b80c5006a 0x4cc1658c4d0472 0xfc01a802703ba 0x3772018c0351766))))))) (q (q (q (q (q (q (w 0x8e402288c700be 0x16ec53e81e3027e 0x7740c6832f006e 0x31341658bb3004e) (w 0x140df40358062 0x7740c483ab00d6 0x3dc078403f8062 0x9c11c8539030a)) (q (w 0x1161658bb30062 0x313401a8397007d 0x12c401882cb008a 0x2a4a01fc2cb1766) (w 0x2de00280b5872e 0x340138067088e 0x1140358189006a 0x2ee1658031189a))) (q (q (w 0x31607d838f0371 0x58407e8423016d 0x10c50580c304ee 0xd4149805d001e) (w 0x624626806b018a 0xc45d982cb008a 0x3f40b040b783ba 0x30421082770846)) (q (w 0x1b2060c0430186 0x1407e81a90782 0xe4c0df81b900a2 0x2ec02f80c1001e) (w 0x1ac01f80c5016e 0x77401a80450312 0x31341658bb30062 0x2ff46508238806b)))) (q (q (q (w 0x9c0ee806f0726 0x31341658bb30062 0x1161c08030807f 0x112028c1291711) (w 0xc41658189072e 0xfd40288a40808b 0xd46268bb303ba 0x1b421c80b4806b)) (q (w 0x9dc0b080fd006a 0x11402e8a0b0186 0x624062800f0086 0xb2c5d9803103ba) (w 0x892007c03f189a 0x4402189ad04ee 0x47407b80c50376 0x7740078239030a))) (q (q (w 0xb2c5d98031004e 0x3e2007c03f189a 0x10c03680110612 0x61408e80f717c2) (w 0x1c411c80750a3e 0x313401f800f00d6 0x9c0ee8bb30596 0x7940ea400f8062)) (q (w 0x2a740fb81230446 0xc4007802703ba 0x7cc1008a94804f 0x9c32082d70a46) (w 0x3e0ee8031001e 0x9e3c588db152d 0xc626782a109a1 0x1c4c183d112ad))))) (q (q (q (q (w 0x9bc13d8564806b 0x10e08e8220807f 0x372022c26712e9 0xe241d040519906) (w 0x1be3b580dc80bb 0x372038ccb306d1 0x24411040b589b2 0x25ec74040918116)) (q (w 0x2ee0c886b6816f 0x204c4368dc10ed9 0x3060d185cd0c7a 0xcaa061c049180d) (w 0x1ec464863f0d72 0x2742062c4650866 0x30a063c4b9097a 0x68a061c25104b2))) (q (q (w 0x326082811501c2 0x1d2a065c5c91025 0x21e455b80750216 0x86c60c40df89a6) (w 0x27c30989e081d7 0x27e16388770442 0x100c03b805b1601 0x188422c83b1076e)) (q (w 0x10a02dc3cd13e6 0x287423d8a9f1692 0x2384201807708e2 0x18841628459076e) (w 0xf3405981c513e6 0xf3451c809e8087 0x3c60078b94813f 0xc28883eb0699)))) (q (q (q (w 0x2a5c17a81ef093a 0x222426687271136 0x15445ca84b30b92 0x377c49c8c0d02ee) (w 0x30c4b089e08007 0x38d44b2864881ef 0x34a407b80770116 0x8ec2318b9504a2)) (q (w 0x3ee71f80f9816e 0x16ac16782ab02cd 0xbb431a89fb0cb2 0x18ec46487bd08c6) (w 0x21461585c91c7e 0x24e42a880fb01ba 0x32c6b580031bbe 0xf7c36740038056))) (q (q (w 0xe241c389fb0f96 0x2764381863b02f2 0x1c9c48a82f508ce 0x3ee3de8177099a) (w 0x3f617a846d0bcd 0x11b4085c077152d 0x134c43c872713f2 0x3de04c80f6822b)) (q (w 0x14bc199850f05d1 0x13c23586c30dd6 0x38d2099c2ed152e 0x4fe1158a4b083a) (w 0x19d409983870e81 0x35b40bc88c9050a 0xbb409f8077122a 0x15f408a80f701ba)))))) (q (q (q (q (q (w 0x1a440bb84d30476 0x21b443c80b3079a 0x2e5471f88890f7a 0x32c00185510b92) (w 0x23245a180c28007 0xe8c0bc867500ee 0x4fc34840f782ee 0x3c4001802a8267)) (q (w 0x4fe03b802e8007 0x2cc01784d30215 0xe0018d2c8217 0x1ec0708129004d) (w 0x71460687230f9e 0x248c70a88751096 0x301c12c8070804f 0x38444a8b4501ba))) (q (q (w 0x1d1c1b08149020a 0x203c0018551038a 0x248c70a887510d6 0x882038c89b0b9e) (w 0x23c403dc0550116 0x94460389850186 0x38444a8b4501ba 0x173c01380710252)) (q (w 0x212c2a88e151246 0x27444d886b101e 0x1b0a013c003166e 0x1ccc5f3806980d2) (w 0x16d4203824280e3 0x301c4c2880d11e2 0x276128881301c2 0x274082812900e1)))) (q (q (q (w 0x118c73380dd04a2 0x1ffc40988051326 0x118c0b385aa80e3 0x2edc1b885dc813b) (w 0x1d041c48387013a 0x232428889fb0cea 0x23545948ab70c76 0x118c0bb83370aa2)) (q (w 0x37403b80c28293 0x15442038b450f7e 0x3720a5c177066e 0x1dc042814f8186) (w 0x225c07081a3018e 0x118c0a481050296 0x22243de884f10f2 0x15f4153814a818f))) (q (q (w 0x2eec17482df1982 0xbc45c18ab904a2 0x134c2f080dd05ce 0x118473385e70a1e) (w 0x68c2318475169e 0x1ae431d89fb0b9a 0x1eb20a4c8d51192 0xa0c36d89e10116)) (q (w 0x13544d08d0d08f6 0x6b429a849910e6 0x22e0bb81c51a52 0xd8407081290e7d) (w 0x3745a2891710e6 0x290c33a81490116 0x235431b88c913a6 0x17340d183370aa2))))) (q (q (q (q (w 0x3302045c071018e 0x15410f85f90586 0x32cc18985b1045e 0x9644c2838511e2) (w 0x37412881b3180e 0x3840bb84631cce 0x1ea0a4c5cd0346 0x261406188f10626)) (q (w 0x2d1406e8251180e 0x3840a4887309aa 0x15440e2808b020a 0x68c0028177066e) (w 0x22e03880c70b9a 0x33041b082e701ed 0x9440948e350e72 0x261403d80c28293))) (q (q (w 0x34a40d684990292 0x89c287817c80f7 0x11ac2f2835f0a5e 0x374733891708d2) (w 0x1c5c1c4838700f6 0x19d435c80fd0e82 0x198203dc7a31086 0x36c06b8301022e)) (q (w 0x374176807f15fa 0x41407088490186 0x245446a80770036 0x210403d88c90cca) (w 0x17340d1808b0f46 0x1c619b8071018e 0x1ac14e8a3700cd 0x149c36289a70806)))) (q (q (q (w 0x5ac043847b091a 0x323a033c1c50932 0x19c44b89a116d2 0x134c4e9869b1b66) (w 0x2adc31b863b0a26 0x24c44e188d51652 0x2d3a033ce0b02ee 0x1a6c35c8c8f07ba)) (q (w 0x11f44d086af0d56 0xb84095839d0d46 0x2bac3df850f0102 0x44c0878897080e) (w 0x17d406e80670192 0x22243de87f901f6 0x270c231892f0aa2 0x19e705817712f2))) (q (q (w 0x179c0ba8bc304d9 0x143c28885e509c2 0x23545948ab71192 0x36424d407b82ee) (w 0x1ae44d08b4f08c2 0x20631b88c913a6 0x229c1c3869b0649 0xef406b80cf176e)) (q (w 0x133c5a3808304da 0x177c2f284e509c2 0x4142e784d30bc2 0x2bac288850f00f6) (w 0x6dc268408388c6 0xf9435c83bd0d56 0x14440408083169e 0x3843f9840715d6)))))))) (q (q (q (q (q (q (q (w 0x1fb43ca807b020a 0x382c23180670b9e 0x270c4bc8931125e 0x1264694406780e2) (w 0xd840348b4e80e3 0x1a6436873d1916 0x15410f890d13d1 0x1dc1a988f10626)) (q (w 0x4a40618c07130a 0x156038825100d2 0x1dc47885b50c91 0x4140618c07130a) (w 0x399c06e825100aa 0x218c4288dd71bca 0x156033883f10da 0x152033c07101b9))) (q (q (w 0xc2013c0270006 0x31ac55b8077020a 0x27c02d80dd08ba 0x134c5408499112a) (w 0x248c43a80b3079a 0xcdc2a8880f166e 0x1c44049879a8063 0x11742368459058a)) (q (w 0x126404f80dd1cce 0x2cc1e68a391502 0x15640988051326 0xccc141859705b5) (w 0x245c1c483870dba 0x27ec32c86750e82 0xcdc2a8863b1192 0x2e243d4406985da)))) (q (q (q (w 0x143410589091b7a 0x326c25784bb1c32 0x38445e81a30182 0x364c08280770e4e) (w 0x374034813b1256 0x22243de887900e2 0xc013803100aa 0x103c0594069838a)) (q (w 0x1a42e681a300f7 0x1a601380030932 0x29a407b84d7041d 0x27ec2a882f508da) (w 0x143c46486b90c76 0x8b442f40818976 0xb8c4ac806100ae 0x1c9c04c89e10186))) (q (q (w 0x94404f81a30102 0xe1444b8889038a 0x19d43a0838b0eda 0x1b7448b40819192) (w 0x20406e8dcd05da 0x19d43a08389070e 0x154431d88c90cb2 0x2063de8889066e)) (q (w 0x180423585730789 0xa441c48387073a 0x444176807f17da 0x3746e684b90976) (w 0x6c11580c30346 0x4ec495810500ee 0x22243de88790102 0x9c018805502ee))))) (q (q (q (q (w 0x6e03481c50006 0xf2c02c81c10ec1 0x292c1ea83850716 0xa24256807717da) (w 0x23cc439842318d6 0x11741768e67027a 0x28e404f805b01ba 0x17340d180b3079a)) (q (w 0x1540bb80690036 0xc2a881c50062 0x373200dc027066e 0xc603b81050186) (w 0x116438d80930f55 0x399c22e846d058a 0x126404f886301ba 0x2cc1e68a391502))) (q (q (w 0x6c436886b10a2 0x6e0138003038a 0xbc1ea800d0271 0x3604c80350456) (w 0x1dc387846d152d 0x385408a89f90b9e 0xd64e184d311ea 0x11bc73380df0ff1)) (q (w 0x3406e804308ba 0x38540e289c3006a 0x5dc49880b311ea 0x2cc54084991bae) (w 0xc4988e0b11ea 0x2f7a006c01b004e 0x38440e8b4f0252 0x208c46481a30d72)))) (q (q (q (w 0xadc5a28c2b0b9a 0x1fec40d8551066e 0x20a40018817137e 0x207200dc00d104a) (w 0x1dc11584591b96 0x134c24c882318d6 0x154405983cd00f6 0xc47582b7066e)) (q (w 0x20a43fd81091036 0x344df801b001a 0x7c4007863c8007 0x217c1948232801b) (w 0x30c0a6806100d6 0x944171895913c2 0x9e00680028037 0xb6a01ac00f1261))) (q (q (w 0xb3422f82830b42 0x10e484823d0496 0x23aa02ac0990035 0x16e4148059801e) (w 0x272001c003004e 0x122c36240278dc2 0x186657850703da 0x38e404280f901b9)) (q (w 0x1840b188a50392 0x148401388c9172a 0x15441c4838b0eda 0x2702030c89b0f7a) (w 0x10bc174816d02d2 0x11d45a783e9093a 0x19944fd895d0b56 0x1ec433a86790cf6)))))) (q (q (q (q (q (w 0x15f427880610e82 0x18644d84631112 0xbd406e80f90e4d 0x172444d806105da) (w 0x24e401580cb0006 0x1a7c62940619bbe 0xbb410c804f0806 0x22243de889b08c6)) (q (w 0x19fc1dd4069810a 0x126455584af11d6 0x1c406e80690006 0x9a034c0610932) (w 0x24c2013c67500ba 0x1a4001849901ce 0x29e44f4405d80c2 0x18f407081050252))) (q (q (w 0x1c406e808505da 0x1744e1887510f2 0x28cc3dd405d80c2 0xee41a38bf113be) (w 0x1a624c80e102d6 0x18402e8003107a 0x7fa02ec05d12f2 0x13ac1d9807708ba)) (q (w 0xf34099862109a6 0x2e5420c82410166 0x172402e800310f2 0x296457440618056) (w 0x131457c821d091e 0x4030849907c2 0x176001805d0832 0x1a42c140619a5a)))) (q (q (q (w 0x26fc030805d0006 0x58c085405d80ba 0x188427583b308ba 0x18620c80b3079a) (w 0x17402d800d00b9 0x1b6c72a850680b7 0x2784032895880bb 0x2a6c018837280d3)) (q (w 0x19d446486651c06 0x204c0b4838b0e82 0x9c46882ce8063 0x226c6e6808505da) (w 0x1ef4427881310f2 0x2dc2e4806b81ba 0xac02d823b0aa2 0x2e52038cd2d01e2))) (q (q (w 0x8ec5e386c50552 0xac02d80030002 0x3064154821a80ff 0x1fa040cbc70002) (w 0x2e52038c0710b92 0x11742bb407f8d22 0x195402e408380ea 0x24400d405d865e)) (q (w 0x25f406287190416 0x6e0d181c50972 0x14243a08403171d 0x1ae40b1867d0da2) (w 0x6c5a781d10d86 0x148429a87b300ba 0x1ac018876d1a52 0xc2a8884f1136))))) (q (q (q (q (w 0x204c0e28a8b00e2 0x6e02d889710f2 0xcbc0408e35153d 0x2f1c362405d8002) (w 0x1bb2035c00112aa 0xb1c110848f14c6 0x102c2c340818002 0x250436c817302ba)) (q (w 0x25f41e24087809e 0x280c01d845d024a 0xee5e4856907a2 0x1dc5048599010d) (w 0x2f242b483ff0076 0x1ecc3628de7002a 0x3746e682ed0a42 0x226c018876d0102))) (q (q (w 0x402e806b0a6a 0xc278801b088a 0x2a2c3de888900e2 0x225c43c8813038a) (w 0xcec596401580b6 0x134c5a78ab70d86 0xe2c556874b04d2 0x204c0e2876d02d2)) (q (w 0x6e49884630ff2 0xf4c56b876f09a1 0x109432a86c50762 0x1484197899b0f66) (w 0x213c43c89310036 0x2a2c03880031136 0x6e00a805b038a 0x13455b80830e95)))) (q (q (q (w 0x2bc405984d302d2 0xc63fc8931065e 0x1b1455b889917fd 0x148437687b302c6) (w 0x41405984d30002 0x1db4498832f153e 0x21e400a801b0062 0x1c40e28a8b1026)) (q (w 0x23044ac40158006 0x381c06e825113c2 0x714197859d00ee 0x203c23189930ffe) (w 0x1c402d87ff100a 0x29fc1dd401b8006 0x195428e80e90a32 0xcbc0d686db0442))) (q (q (w 0x94469488eb0063 0x380c28681ae8077 0x6443b48c51033a 0x167423187b71102) (w 0x2fb2026c1c5010a 0x1d54425828905da 0x7140268849189e 0x87c11083b8809b)) (q (w 0xcbc29087b30caa 0x23ac19786db009a 0x16c001803b01ba 0xee00d801500e2) (w 0x94469480310c79 0x4140b1833c809b 0xbb407189410c7a 0x2060e289b50512))))))) (q (q (q (q (q (q (w 0x21d4040804d01b9 0xc00d803b10e6 0x36006807100b6 0x6e49885cf0199) (w 0x3400a80710006 0x84c16687b6801b 0x13602e88ea8077 0x540018071001a)) (q (w 0xc03880150036 0x167419781a2801b 0xc03886df00e6 0x71462a8817103a) (w 0x20a402c800d056e 0xc038804d001a 0x344df800d1052 0x362898e568007))) (q (q (w 0x3cc0498229008d 0x6e11b80dc802b 0x247a02cc95901b9 0x103406e405b8006) (w 0x1c6001892080bb 0xc0388177089d 0x148401b88b680e7 0xde0b481630eda)) (q (w 0x172c19786ed13e9 0x1c401b8163120e 0x714001805b00e6 0x1c609b8046806f) (w 0x2a5a039c46d0ec5 0x20603b8bcf09a6 0x31ec1a783070091 0x2ba041c137049e)))) (q (q (q (w 0x213c44d82ed010a 0x22e04180dc810f 0x11c2318081010e 0x21e4427889b1126) (w 0x226c22d8114810f 0x12a43408481079e 0x22dc0438879008e 0xdc02d8003117e)) (q (w 0x118c0408082810f 0x14a2040c871008e 0x22bc2e582ed19ea 0x20604080dc8107) (w 0x172c4578e230106 0x18ec46489fb0cea 0x388c04280808107 0x20c0e485cb115e))) (q (q (w 0x16c01b80870006 0xc45f8003116e 0x399c00a88b8806f 0x11c038804b01ba) (w 0x21c42e588af120e 0xdc04380030b96 0x37200ac003117e 0x192c06e4037858e)) (q (w 0xc00a8df68097 0x3c00188b6802b 0x37640274003802a 0x4bc058401592fe) (w 0x1b0c31f8610809f 0x85a02dc6b9139a 0xfda038c14d0f4e 0x9f2040cad91b4a))))) (q (q (q (q (w 0x20e26584cf08fe 0x3aa043c24d08bd 0x1d404140918442 0x474093809080eb) (w 0x134c05988d28107 0x8845b7409392fa 0x27614d80dc8133 0x372058c24f01b9)) (q (w 0x94c06e40a5814a 0x28605080dc8183 0x372061c2df01b9 0x94406e40c58532) (w 0x26e04d80dc818f 0x37204ac09501b9 0x91c06e40a7814e 0x32e17c80dc8193))) (q (q (w 0x372066c2f701b9 0x26e406e40cf947e 0x366164877081af 0x37206dc2c904ad) (w 0x317c06e40df95c6 0x39e62e80dc81c7 0x372074c91301b9 0xacc06e40eb98f6)) (q (w 0x3de65580dc81e7 0x37207cc9e101b9 0x350406e40fb9996 0x4266a680dc81fb) (w 0x372085cd4301b9 0x363c06e410f9a52 0x44e48180dc8223 0x2b4a08ac2c90b89)))) (q (q (q (w 0xb2427341178592 0x49e18e80dc823b 0x372094c2c90549 0x5ec06e412b8d5a) (w 0x4ee164842a826f 0x37209ec3f701b9 0x254c06e41498d8e 0x53614680dc8297)) (q (w 0x3720a8c1b501b9 0x34ec06e415996b2 0x57616482c482b7 0x3720afcc9701b9) (w 0x1e3406e41619886 0x5a616483e282cf 0x3720b6c96901b9 0xb240fa4173848a))) (q (q (w 0x5de16a80dc82eb 0x3720bdc47701b9 0x298c06e40218042 0x5fe0f480dc82fb) (w 0x3720c1c2c90ab5 0x2ac06e41878d06 0x62e27e80dc8157 0x3720c8c2b101b9)) (q (w 0x1dcc06e41958cee 0x40e08180dc833b 0x3720cfc2b901b9 0xb2419f41a197f2) (w 0x69e16483a6834b 0x372086c10d01b9 0xb2413140498092 0x20604080dc8353)))))) (q (q (q (q (q (w 0x372034c06901b9 0x2dc06e409f813e 0x1c603880dc816f 0x68a02ac05501b9) (w 0x26740fb40dd801e 0x6ce51283e0835f 0x6d6407874d0ffd 0x169a0dbc27108bd)) (q (w 0x8f457041b985da 0x67c0d785228377 0xea04ac09503ba 0x9cc059419f842a) (w 0x6f6177864c835f 0x1e0a0dfc003039d 0xc0df877500ba 0x70e0018de880bb))) (q (q (w 0x2c402581770221 0x239a003c0070012 0x57c003804b808e 0x1e0df81c3004a) (w 0x12a058c1bf0049 0x1c02e80b1006e 0xde0018cc8800f 0x29c058815f029d)) (q (w 0xaa02ec007006e 0x1c02e823b016e 0x19c012829680bb 0x6fc02687748223) (w 0x13404f8996809b 0x17408887750f1e 0x1360df8003000e 0x14cc402409f8162)))) (q (q (q (w 0x19ec332895d06de 0xbfc1c283a10cea 0x12407f815b0382 0x8444f787c91402) (w 0xb9c4be845d017e 0xa0c02b823f0296 0x1a469e81350242 0x53c07c80590342)) (q (w 0x27c06382b7021a 0x174088804d014e 0x1360df8003000e 0x15e04a815f03b1) (w 0x23c040836302c1 0x15c0208c4d1766 0x154165404183ba 0x10400781dd189a))) (q (q (w 0x52a02ac1bf136e 0x10402a80950342 0x7744db8007018e 0x22fa003c1bf009a) (w 0xd7445b40418096 0x22fc0e180410262 0x260c0ae80908083 0x1e2c733845d11be)) (q (w 0x265c52a8783079a 0xdc3ba878f0b92 0x1c00180410ef2 0x3c4cb404b837e) (w 0x12e001804b009b 0x1c01581a51261 0x28cc73b40558082 0x1d94009848712ce))))) (q (q (q (q (w 0x2f1c03d80291276 0x15f400384990352 0x1c9a009c04b0082 0x25c26981070bb6) (w 0x4cc059813500ee 0x17245ca82ed10f2 0x1540098d2d1c7e 0x4e0258041000e)) (q (w 0x12a014c87d0171 0x8ec03f40558162 0x166020801300af 0xd6411580a31365) (w 0x1b2202ec13514aa 0x303c4b186750a1a 0x386c38c838b08da 0x73203dc7a5155e))) (q (q (w 0x1a5c2478a650496 0x28c147407f8626 0x379c040cbc907a2 0x2b1403d807f0d8a) (w 0x174000806b0a6a 0x1ae44d88971052 0x34c01482050cd9 0x484557871908da)) (q (w 0x21442a884b50126 0x20a444d82ed00d6 0x68c2e680071c0a 0x16402e863d1326) (w 0x104025801300aa 0x245c0d886dc80f7 0x1b0c2cd867d12fe 0x1d2c38c8a690b02)))) (q (q (q (w 0x222443e8029173e 0x202014c2ed0f7a 0x386c01482550262 0x1ac428807b02e2) (w 0x15440df889b05da 0x381441489930c7a 0x68c2e68897000e 0x12c02a805900ba)) (q (w 0x1c32003c0130082 0x7740fb8a9d0242 0x338c4c689668027 0x26dc0ee866d0026) (w 0x1e0df804b000e 0xd0a009c0010175 0x2a7a014c221043e 0xc3ba4041826a))) (q (q (w 0xc3bc404b837e 0xb440dd844a80ab 0x1df4231854e80b3 0x1ae3c5805d8f06) (w 0x68a03dc0550006 0x1e0c4ca80b70036 0xdc11d804b0006 0x1e2c3c184630a9e)) (q (w 0x1c02a80030efa 0x264038870880ab 0x2e0c0398c8d003e 0x17942f084e50606) (w 0x37a40d6877909a6 0x1e2c3c785cd0346 0x27ec612852880e3 0x1b0c35e80770cfa))))))))) (q (q (q (q (q (q (q (q (w 0x10fc0388b4f139e 0x6543bc810f0062 0x1e3c2e681a31bd2 0x1df43c5878308c6) (w 0x1c01b80550096 0x1ac3bc40318006 0x1c03d8030806f 0xef439289388063)) (q (w 0x132c26880ad09a6 0x53c4b287d300ee 0x1c00d8135018e 0x6e018802b172a) (w 0x960df80250061 0x24f200dc01b1bbd 0x4b413c86c51aee 0xb42ae893e8097))) (q (q (w 0x12c09a87d30d8a 0x69c6df40558ea2 0x204c003804b00aa 0xc4012801b0ea2) (w 0x1f4c52983508097 0xb34167823d00ee 0x9c468804b1c0a 0x118c40987bd05da)) (q (w 0x1724696891f0ba2 0x4d4003801b1272 0x1ffa00dc0250062 0x2fb2025c007196e) (w 0x1ffc6dd804b0eaa 0x1e245c04055800e 0x6e00d8b9480d7 0x1dc64e8d89020d)))) (q (q (q (w 0x6c71f4071826a 0xadc6fb401b9bbe 0x22a039c1bf0fc2 0x5ea03dc0470142) (w 0x3f40a788f10136 0x1ec03380c7021a 0x6c012807b826a 0x26c4d940258062)) (q (w 0x1fe203fc14f0142 0x940d181bf0b9a 0x22e01288b68103 0x1b042868adf1325) (w 0x1ae2047cc350a12 0x21445a788970502 0x1374047883d0b9a 0x68461281210506))) (q (q (w 0x26c0a780f900d2 0x1cc087853502f6 0x43406380250346 0x22c04080670062) (w 0x388a012c0070036 0x389c26983530e9a 0x19e09a832f135e 0x39d449e83751639)) (q (w 0x399c44980af00ee 0xbb40338e2308c6 0x6c45f80471bee 0x22dc00380250062) (w 0x45c102814280cf 0x26bc5b387351036 0x208c26984e50f22 0x9e2034c13501c2))))) (q (q (q (q (w 0x1ce197833d0db6 0x1c4c06a81431036 0x2d3c361897f037a 0x4d4070882300d2) (w 0x1fec40b87e11052 0x2a2034c007037e 0x1c0df808181ea 0x1d54280833c8117)) (q (w 0x399c606837500aa 0x1c3ff884f0096 0x22c09a80e105da 0x6c018802500d2) (w 0x994558404b80ce 0x23446cb82cd008a 0x177470280270ca2 0x118c73388130f7a))) (q (q (w 0x22c09a80e10096 0xc40df806905da 0x19c2a880250036 0x4d403940458966) (w 0x15602285828097 0x20f2034c0250116 0x8243884073800e 0x41c03b807d03b2)) (q (w 0x6d43998bc50d86 0x68c00388131002 0x1cc231803105da 0x94022805500d2) (w 0x33e40b1855680fb 0x1e403b81d903b6 0x9c4688665126a 0x17343de8e05112e)))) (q (q (q (w 0x1ef4013407985da 0x28c2013c4630bce 0x1c24c87a10086 0x1f401388d100f2) (w 0xbb40d185510036 0x15403480730062 0x9e0128067008a 0xa0c14482db1201)) (q (w 0xc7c1c485970dba 0x27ec6bd819f15ca 0x1af42a1867d12fe 0x2d3c1e287330d86) (w 0x9c09084dd0e9a 0x6fc034807308c6 0x19c2a8801b0062 0x15417680450346))) (q (q (w 0x1ec4914025804a 0x6fc01287f50036 0x9445740278062 0x362416c87068087) (w 0x343b48375181a 0x21ac44a80bd080e 0x1fd409a804b01c2 0x212c4078825037e)) (q (w 0x6c0218923000e 0x360138031004a 0x2ee403f402591ce 0x343f58031021a) (w 0x9e012801b037e 0xdd43b082bd0a8d 0x38443982890306 0x21d417681350096)))))) (q (q (q (q (q (w 0x207401280270c7a 0x340df87eb100a 0x1e00380310036 0x259a001c003009a) (w 0x372006c5030d0a 0x774732800d0c62 0x6fc00389b70006 0x3742e68a108007)) (q (w 0x3332001c003000e 0x148c16b8e650d0a 0x4d419e400783ba 0x6e1b58002801b) (w 0x22140b983111509 0xc04e88bf123e 0x9e1858002804b 0xa018c3910005))) (q (q (w 0xa7c0014043852a 0x12e04e8002808b 0xa026c5390005 0x66400140558336) (w 0x1a60c6800280cf 0xa039c1970005 0xdec00140798326 0x1f60c4800280f7)) (q (w 0xa03fc1810005 0x614001408b831e 0x24e1be8002811f 0xa04ac3810005) (w 0xe5c001409786fe 0x2761c180028137 0xa04fc3110005 0xc3c00140a1818a)))) (q (q (q (w 0x29e1bb80028147 0xa054c3950005 0x267c00140af86f2 0x2de2e180028163) (w 0xa05cc5c70005 0x2cfc00140bb82ae 0x2fe06b8002817b 0xa062c3410005)) (q (w 0x36400140d396aa 0x35e00d8c8681ab 0xa06cc0e30005 0x14400140dd81d2) (w 0x38e216800280a3 0xa074cb870005 0xaec00140f99436 0x3fe430800281fb))) (q (q (w 0xa088c66f0005 0x4240014117913e 0x4b647780028213 0xa085c10b0005) (w 0x336400141439232 0x45608a80028297 0xa08ec11d0005 0x178c001414f8a4a)) (q (w 0x49e093800282af 0xa0adce470005 0x54c001415f93aa 0x5260a4800282a7) (w 0xa0b0cb3b0005 0x53400141718802 0x5ce4f68002829b 0xa0a8c1510005))))) (q (q (q (q (w 0x1f74001401d803a 0x5ee640800282ef 0xa0b7c16f0005 0x163400141819512) (w 0x61652380028307 0xa0c4ca490005 0x5a4001418d93ba 0x63e0fe800282d3)) (q (w 0xa010c0210005 0x13b4001417f82fe 0x65635380028327 0xa0cbc6f30005) (w 0x61c00141418282 0x6661908002830f 0xa055c0ab0005 0x62c001419b937a))) (q (q (w 0x67e4b980028317 0xa0d0ca270005 0x64400141a783ca 0x6a642d80028323) (w 0x3420cec19d0005 0x40c001401b8036 0x40e550800281a3 0xa05ac0b50005)) (q (w 0x127c00141ad9cfe 0x6d64d580028363 0xa0ddcbd90005 0xea400141bd861a) (w 0x3be0778002837f 0xa00bc0170005 0x253400141018202 0x27c1dc88b68007)))) (q (q (q (w 0x9445f853b123e 0x29401c87f68383 0x24c069804d02ce 0x6740d8818a8073) (w 0x1114075804f0d76 0x247c00e809f0326 0x22fc0e080250a76 0x440548108804b)) (q (w 0x9406888b68023 0x13e0d380d6804b 0x4f2003c0071539 0x1441b68c4704de) (w 0x33407e40518332 0x123449840a58196 0x67404b85ef0912 0x2a6012802b0396))) (q (q (w 0x77c6eb85131521 0x24c44e18c3712f2 0x12241a1847b0a6a 0x52400185ef0d82) (w 0x2a401580970142 0x3da001c09d0506 0x24c413f83d3007e 0x29c015804d024e)) (q (w 0x29e00180250142 0x7846eb40a9837a 0x6444cc85cf12f2 0x3240b380cb0156) (w 0x16c4014805f1a12 0x31406f803f0066 0x8bc0b680b500a2 0xac00180270152))))))) (q (q (q (q (q (q (w 0x24c2001c0a7004a 0xc0e5819d17a2 0x3ec65e4029804a 0x24c441c88990256) (w 0x940018067033a 0x30942d5403f8056 0x1b443df86e100ee 0x375c2318d0d080e)) (q (w 0x26fc4e18c3712f2 0x4ac29a85691332 0x375a028c0c100de 0x270c61b8979164a) (w 0x132c26884d3077a 0x1440ce80e501da 0xc1418163002e 0xac01280290096))) (q (q (w 0xa601a8931007e 0x94047807d0131 0x36401880f2807f 0x9c018809280a3) (w 0x14411a8010804f 0x4601280df01ce 0x9403380550131 0x18c47a81128063)) (q (w 0x3b42f7848880a3 0x14402680990072 0x2d401481590062 0xe600180250056) (w 0x4600180290021 0x32c06680270689 0xc40148011007e 0x1322013c02b0006)))) (q (q (q (w 0x1b468983c709d6 0x17e429f85b900a6 0x24c401e80050886 0x44404982c30582) (w 0x311c064845f019e 0x9c68b80110f92 0x94018803f0072 0x16014802b0006)) (q (w 0x15943978bcf1261 0x3040738c470066 0xa400180050012 0x17cc05f4003804a) (w 0x28346708bf100be 0x25415f8d1b0216 0x61c06180a50f92 0x43c11d80dd0096))) (q (q (w 0x160128003018e 0x30342b28569168d 0xd3c0198353189a 0x59c00281511a2e) (w 0x61c17380a50146 0x8ec02580dd0186 0x43c0a680c7056e 0xcd2002c0250006)) (q (w 0x1240c1821d0bde 0x45c05c817301f2 0x168a008c0a1018e 0xcc42bd8b910762) (w 0x1240c48565028a 0x2bc10e8183030a 0x28409b801102fa 0x126404f8117030e))))) (q (q (q (q (w 0xc063810f000a 0x3444984003804a 0x3445ca40058006 0x841f740118006) (w 0x43405c844502fe 0x140638011003a 0xe012800301a2 0x1610a803b0f39)) (q (w 0x15a446889cd00b1 0xbb448b8ab10cea 0x8653880748023 0x5d2012c0610481) (w 0x9e60c8ba104ea 0x26423a850d0175 0x122c2318b8300b6 0xf6c2c5402983d6))) (q (q (w 0x1436084ef02ca 0x58c4bf81bb0042 0x2a5c36180230806 0x1b8c5a787251c76) (w 0x11fc01484d30986 0x1544001846303d6 0x21e400180850346 0x17242e98e3f1272)) (q (w 0x2e0c36240058056 0x52c04d84d3017a 0x79c1a9876d0036 0x1ef4444886d0022) (w 0x21423185c91a5a 0xac6ef80031272 0x165ca8e3f000a 0x3e4125804308bd)))) (q (q (q (w 0x6e1a58351013a 0x4bc074825f0295 0x1de402e80028043 0x1648f80050f16) (w 0x166413583e903f1 0x14c466285ab093a 0x1b0c37580110a66 0x222443c801508c6)) (q (w 0xbb404285c9112e 0x34b448f89390aa2 0x1671f80050006 0x4631f8019020d) (w 0x160018005006d 0x150c2a281b91101 0x29a40468e38802b 0x134c18b86c50d86))) (q (q (w 0x2cc01280210022 0x34b443c82ed0266 0xc2e48e3f172a 0x2e52008c02b000a) (w 0xac00880770266 0x6b406a4011800a 0x15a00cc0030002 0x56a002c0050022)) (q (w 0x1448f4011883a 0x472002c0f10a92 0x8600181d70112 0x76a011c3d30059) (w 0x4741048089187a 0x25a010c0030042 0x2b2012c1a11862 0x4d4083807105da)))))) (q (q (q (q (q (w 0x1dc012402980ee 0x21e4231806a804b 0x172449c869f0d86 0x2e5409a893d0052) (w 0x34b400280030053 0x92016ce3f0056 0x4c0d684ab05da 0x600180010032)) (q (w 0x8ec50280a30035 0x10434880b3026a 0xb4000891f172a 0x601580051a5a) (w 0x76c081825d0051 0x471f80090262 0x601580050006 0x1cc0458023123d))) (q (q (w 0x22c4b38b950262 0x14000802b00f2 0x1c081400181e2 0x7740eb83ad188a) (w 0x12641e380da800b 0x4e2003c0010006 0x22fc24c80e1031a 0x5ac45f40138002)) (q (w 0x4e49880010026 0x50404c875b0f41 0x660008499031e 0x6e3c183030e99) (w 0x5e4141816302bd 0x7400d8085028e 0x8e00182ed0002 0x5a4080808504b5)))) (q (q (q (w 0xbb401183530e56 0x22bc000801d0006 0x5ba011cbb31bee 0x36840e4810502c6) (w 0x214000801d0006 0x96000801d0006 0x4e00980190045 0x205c39a86df0419)) (q (w 0x1d3c40d4023903a 0x14cc64883bd09a6 0x8c0d140299152 0x401480028047) (w 0xae04089c28053 0x400b80030bea 0x26fc5d9893112f2 0x1b7c014402d9332))) (q (q (w 0x400e8003010a 0x232435c863b0d36 0x208c0118029804a 0xb40098003103a) (w 0x8f408b40139766 0xbb448b82d106a6 0x5a011c0010006 0x8c018c9230002)) (q (w 0x232432c86750026 0xc01280850c76 0x2ecc000802d003a 0x31dc00d878a8027) (w 0xb400e809f0006 0x4c3bc8bb30002 0x8a009c013132e 0x18ec46486590cea))))) (q (q (q (q (w 0x740018025010a 0x63c04c401b8002 0x37dc011c11902d6 0x5ba012c0010026) (w 0x27c03981a11796 0x12646fb402d8002 0x54c01680250326 0x44df809f0026)) (q (w 0x9246f38206804b 0x65c05c834b0012 0x37ec04f8195026a 0x26fc0098829004a) (w 0x401140098002 0x9600988bf0047 0x76c429807b0365 0x264617875b036a))) (q (q (w 0x424c818f0282 0x9400988bf0067 0x322c733889c804b 0x1a3c5a8840302c2) (w 0x10bc24e83e90516 0x2b945a78b470a1a 0xbb425984631b62 0x19ec4ae8675139a)) (q (w 0x245c33c89fb002a 0x15444e18979001e 0x9400180090026 0x22fc000801713ce) (w 0x1d3449140159262 0x92c08b83531772 0x400e817112fa 0x17dc07f853b0006)))) (q (q (q (w 0x3405b806502c2 0x6840c0816f000a 0x240098073005a 0x360008015013e) (w 0x6fc46882830599 0x245c11e82490cea 0x4ec00b89b30172 0x714001813518ee)) (q (w 0x40cd809f02a6 0x31f42fc40258032 0x5dc19881450b12 0x4541248369037e) (w 0x2b1402380b90696 0x64012819311ce 0x4c00181530336 0x400a809f0012))) (q (q (w 0x9c41034025801a 0x2e41a5808b1bce 0xc0ca813501aa 0x400a809f0026) (w 0x248c3a6863c805b 0x92c0bb403792fa 0xdc1a981170202 0x9401681930a76)) (q (w 0x5400e80090006 0x12004c00d0002 0x4c0048a9d00fe 0x69445f4005802a) (w 0x4222801d0006 0x21c06d4009800a 0x5ec22883c31592 0xc24c88a1094a)))))))) (q (q (q (q (q (w 0x360008445003a 0x13411783d10355 0x34096801102f6 0x24c2006c0010932) (w 0x140008445003a 0x744df40098012 0x22640484011888a 0x29cc0ae84590286)) (q (w 0x14cc297845d0a1a 0x245c4e1867b12ba 0xc00b88e10022 0x279c05984d3079a) (w 0x40028445003a 0x7445f40098012 0x240008005088a 0x14222801d1262))) (q (q (w 0x745478bb30002 0x160008005088a 0x264f8833913d1 0x26403680450869) (w 0x5ac0c6867f000e 0x22fc49880010932 0x4600d8df6800f 0x21d45ab81a9008d)) (q (w 0x6a2009c0050002 0xbb4023856b11f2 0x1e0c3c3878f15fe 0x6400980110ef2) (w 0x1c00e84450336 0xd4003c0030002 0x46c092821c8023 0x7c0db4013800a)))) (q (q (q (w 0x10c00980b90696 0x404f81b1008a 0x1c1658011000a 0x4fc3038008800f) (w 0x38542fa82ed12f2 0xc00289bf1262 0x20c2468a9e8013 0x1884017805f14f6)) (q (w 0x1c3c49880050002 0x399c22e80f508da 0x1f843f587f90fea 0x266445f80030012) (w 0x173401488188013 0x111440e88291046 0xc2008c001003a 0x1c00480110036))) (q (q (w 0x1e2c57f8e668023 0x400e84450f1e 0x443bc87830006 0x4601a80098012) (w 0x1484549812901c5 0x313400380030136 0x5600482cb00d2 0x4c0c1818516d5)) (q (w 0x53c0ab88531bce 0x1404d80ef002a 0x27c626800f000e 0x2416580110362) (w 0x8c01940078002 0x9a004c007001a 0x73c015400d835e 0x48c00b8a5d001a))))) (q (q (w 0x71400280010006 0xe4df8931000e 0x7dc08f804f0041 0x774058800f033e) (w 0x2400380050006 0x66c29d4003917e 0x1be40aa8ac10326 0x2c0c1818504aa)) (q (w 0x1cc045836512ce 0x5bc1a5801f00f2 0xc04f81210172 0x28001000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h112 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,Z796,Z1850,Z3323⟩,⟨⟨Z315,(R Z4145 u120 120),Z315,Z315⟩,(R u82 Z1012 82),Z2093,Z3632⟩,⟨(R Z510 u66 66),Z1259,Z2311,Z3875⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4073 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1899 u97 97),Z3417⟩,⟨Z343,Z1070,(R u98 Z2145 98),Z3697⟩,⟨Z544,(R u18 Z1302 18),(R u126 Z2365 126),Z3913⟩,⟨Z667,(R (R Z1630 u31 31) u64 64),(R u126 Z2788 126),Z3991⟩⟩,⟨⟨⟨Z175,(R Z4105 u112 112),Z175,Z175⟩,Z935,(R u98 Z1950 98),Z3488⟩,⟨Z400,(R u82 Z1114 82),Z2198,Z3763⟩,⟨Z565,Z1369,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z722,Z1777,(R Z2990 u62 62),Z4017⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4122 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z972 18),Z2016,Z3560⟩,⟨(R u65 Z440 65),(R (R Z1179 u95 95) u119 119),Z2240,Z3826⟩,⟨Z617,Z1413,(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z779,(R u34 Z1803 34),(R u59 Z3079 59),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,Z1867,Z3333⟩,⟨⟨Z328,(R Z4149 u124 124),Z328,Z328⟩,Z1038,Z2102,Z3639⟩,⟨Z517,Z1267,(R (R Z2326 u111 111) u125 125),Z3897⟩,⟨Z652,Z1502,Z2733,Z3976⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4077 u96 96) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),(R Z1904 u97 97),Z3434⟩,⟨Z347,(R u18 Z1081 18),(R u98 Z2154 98),Z3726⟩,⟨Z548,(R u82 Z1319 82),Z2446,Z3918⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z3996⟩⟩,⟨⟨⟨Z194,Z4109,Z194,Z194⟩,Z951,(R (R Z1982 u47 47) u55 55),Z3496⟩,⟨Z404,Z1129,(R (R Z2217 u111 111) u123 123),Z3774⟩,⟨Z588,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨(R (R Z748 u31 31) u47 47),Z1781,(R u63 (R u59 Z3019 59) 63),Z4022⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z982 18),Z2025,Z3594⟩,⟨(R u65 Z447 65),Z1184,Z2253,Z3831⟩,⟨Z621,(R (R Z1446 u96 96) u124 124),Z2647,(R Z3957 u120 120)⟩,⟨Z783,(R u34 Z1813 34),(R Z3097 u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z829 u96 96) u112 112),Z1882,Z3341⟩,⟨⟨Z332,Z4155,Z332,Z332⟩,Z1053,(R Z2112 u97 97),Z3651⟩,⟨Z525,Z1274,Z2331,Z3902⟩,⟨Z657,(R u126 Z1533 126),(R (R Z2748 u119 119) u125 125),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4085 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u98 Z1932 98),Z3452⟩,⟨Z353,(R u18 Z1089 18),Z2166,Z3739⟩,⟨Z555,(R u82 Z1329 82),(R (R Z2459 u47 47) u64 64),Z3923⟩,⟨Z695,(R u98 Z1735 98),Z2947,Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,Z961,Z1988,Z3506⟩,⟨(R u1 Z411 1),(R (R Z1154 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3801⟩,⟨Z607,(R (R Z1393 u95 95) u123 123),Z2594,Z3943⟩,⟨(R Z771 u95 95),Z1791,(R u63 (R u59 Z3029 59) 63),Z4026⟩⟩,⟨⟨⟨Z288,(R Z4135 u112 112),Z288,Z288⟩,(R u82 Z998 82),Z2044,Z3604⟩,⟨Z455,Z1197,Z2276,Z3855⟩,⟨Z631,(R (R Z1470 u31 31) u61 61),Z2664,Z3962⟩,⟨Z787,(R u98 Z1828 98),(R u128 (R u126 Z3217 126) 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4068 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z840 1) 18),Z1892,Z3382⟩,⟨⟨Z336,(R Z4162 u120 120),Z336,Z336⟩,Z1063,Z2117,Z3682⟩,⟨Z539,Z1285,(R u126 Z2361 126),Z3907⟩,⟨Z663,(R u126 Z1545 126),Z2756,Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u98 Z1942 98),Z3463⟩,⟨Z391,(R u82 Z1107 82),(R u59 Z2180 59),Z3758⟩,⟨Z559,(R u59 Z1350 59),Z2525,Z3928⟩,⟨Z718,(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,Z966,(R (R Z2009 u111 111) u119 119),Z3540⟩,⟨(R u1 Z421 1),Z1161,Z2229,Z3809⟩,⟨Z612,Z1404,(R u59 Z2614 59),Z3947⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1796 u97 97),(R u63 (R u59 Z3036 59) 63),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z308,(R (R Z4139 u112 112) u124 124),Z308,Z308⟩,(R u82 Z1008 82),(R (R Z2063 u112 112) u120 120),Z3617⟩,⟨Z489,Z1214,(R (R Z2300 u47 47) u61 61),Z3861⟩,⟨Z637,Z1481,(R (R Z2695 u120 120) u124 124),(R Z3966 u96 96)⟩,⟨Z792,(R u98 Z1838 98),(R u126 (R Z3228 u125 125) 126),(R Z4048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4055,(R u1 Z10 1),(R u1 Z10 1)⟩,Z797,Z1852,Z3325⟩,⟨⟨Z318,(R Z4146 u120 120),Z318,Z318⟩,Z1023,Z2094,Z3633⟩,⟨(R Z511 u66 66),Z1262,Z2320,Z3881⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4074 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z887 18),(R Z1900 u97 97),Z3424⟩,⟨Z344,Z1071,(R u98 Z2148 98),Z3706⟩,⟨Z545,(R u18 Z1305 18),(R u126 Z2374 126),(R Z3914 u120 120)⟩,⟨Z668,(R (R Z1631 u31 31) u64 64),(R Z2802 u120 120),Z3993⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,Z941,Z1955,Z3489⟩,⟨Z401,(R u82 Z1115 82),Z2200,Z3764⟩,⟨Z574,Z1370,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨Z723,Z1778,(R u126 Z2997 126),Z4018⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4124 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z973 18),Z2019,Z3568⟩,⟨(R u65 Z441 65),(R (R Z1180 u95 95) u119 119),Z2241,Z3828⟩,⟨Z618,Z1423,(R Z2644 u123 123),Z3954⟩,⟨Z780,(R u34 Z1810 34),(R u59 Z3080 59),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,Z1874,Z3335⟩,⟨⟨Z329,(R Z4150 u124 124),Z329,Z329⟩,Z1048,Z2103,Z3641⟩,⟨Z518,Z1268,(R (R Z2328 u111 111) u125 125),Z3899⟩,⟨Z653,Z1503,Z2736,(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),(R u34 Z1910 34),Z3437⟩,⟨Z348,(R u18 Z1083 18),(R u98 Z2157 98),Z3733⟩,⟨Z550,(R u82 Z1323 82),Z2448,Z3919⟩,⟨Z680,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4110 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,Z952,(R (R Z1983 u47 47) u55 55),Z3498⟩,⟨Z405,Z1132,(R (R Z2219 u111 111) u123 123),Z3794⟩,⟨Z590,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3938 u124 124)⟩,⟨(R (R Z749 u31 31) u47 47),Z1782,(R u63 (R u59 Z3023 59) 63),Z4023⟩⟩,⟨⟨⟨Z275,(R Z4129 u120 120),Z275,Z275⟩,(R u18 Z985 18),Z2028,Z3595⟩,⟨(R u65 Z449 65),Z1190,Z2258,Z3832⟩,⟨Z622,Z1447,Z2652,Z3958⟩,⟨Z784,(R u34 Z1814 34),(R u128 (R u126 Z3214 126) 128),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4063 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z833 1) 18),Z1886,Z3352⟩,⟨⟨Z333,(R Z4156 u124 124),Z333,Z333⟩,Z1057,(R Z2114 u97 97),Z3668⟩,⟨Z529,Z1277,Z2333,(R Z3903 u96 96)⟩,⟨Z658,Z1534,(R (R Z2750 u119 119) u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),(R u98 Z1936 98),Z3458⟩,⟨Z377,(R u18 Z1093 18),Z2170,Z3741⟩,⟨Z556,(R u82 Z1331 82),(R (R Z2460 u47 47) u64 64),Z3924⟩,⟨Z701,(R u98 Z1736 98),Z2948,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4115 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z962,(R (R Z2005 u111 111) u119 119),Z3525⟩,⟨(R u1 Z415 1),(R (R Z1155 u31 31) u55 55),Z2223,Z3803⟩,⟨Z609,Z1394,(R u59 Z2602 59),Z3944⟩,⟨(R Z772 u111 111),Z1792,(R u63 (R u59 Z3030 59) 63),Z4027⟩⟩,⟨⟨⟨Z289,(R Z4136 u112 112),Z289,Z289⟩,(R u82 Z999 82),(R (R Z2058 u112 112) u120 120),Z3613⟩,⟨Z459,Z1200,Z2285,Z3857⟩,⟨Z632,(R (R Z1471 u31 31) u61 61),Z2666,Z3963⟩,⟨Z789,(R u98 Z1829 98),(R u128 (R u126 Z3218 126) 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4069 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z859 65) 82),Z1893,Z3395⟩,⟨⟨Z340,(R (R Z4163 u120 120) u124 124),Z340,Z340⟩,Z1064,(R u34 Z2119 34),Z3684⟩,⟨Z541,Z1286,Z2362,Z3908⟩,⟨Z664,(R u126 Z1546 126),Z2757,Z3986⟩⟩,⟨⟨⟨Z139,(R Z4099 u124 124),Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3464⟩,⟨Z395,(R u82 Z1108 82),(R u59 Z2186 59),Z3760⟩,⟨Z560,(R u59 Z1351 59),(R Z2537 u97 97),Z3929⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,Z967,(R (R Z2010 u111 111) u119 119),Z3542⟩,⟨(R u1 Z423 1),Z1167,Z2230,Z3813⟩,⟨Z613,Z1406,Z2623,Z3949⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,(R u63 (R u59 Z3037 59) 63),Z4031⟩⟩,⟨⟨⟨Z309,Z4141,Z309,Z309⟩,(R u82 Z1009 82),Z2064,Z3618⟩,⟨Z497,(R (R Z1230 u96 96) u120 120),(R (R Z2302 u47 47) u61 61),Z3864⟩,⟨Z638,Z1490,(R (R Z2699 u120 120) u124 124),Z3967⟩,⟨Z793,(R u98 Z1839 98),Z3317,(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4056 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z804,Z1854,Z3327⟩,⟨⟨Z320,Z4147,Z320,Z320⟩,Z1025,Z2096,Z3635⟩,⟨Z512,Z1264,(R (R Z2323 u111 111) u125 125),Z3895⟩,⟨Z650,Z1500,(R (R Z2724 u55 55) u61 61),Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4075 u96 96) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z891 18),(R Z1901 u97 97),Z3427⟩,⟨Z345,Z1072,(R u98 Z2151 98),Z3716⟩,⟨Z546,Z1311,(R u126 Z2375 126),Z3915⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z3994⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,Z948,Z1958,Z3493⟩,⟨Z402,(R u82 Z1120 82),Z2205,Z3767⟩,⟨Z575,Z1375,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨Z724,Z1779,(R u126 Z2998 126),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z974 18),Z2020,Z3589⟩,⟨(R u65 Z443 65),(R (R Z1181 u95 95) u119 119),Z2242,Z3829⟩,⟨Z619,Z1428,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z781,(R u34 Z1811 34),(R u59 Z3081 59),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z826 u96 96) u112 112),Z1880,Z3337⟩,⟨⟨Z330,Z4153,Z330,Z330⟩,Z1051,Z2106,Z3642⟩,⟨Z519,Z1271,Z2329,Z3900⟩,⟨Z654,(R Z1525 u62 62),Z2745,Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),(R u34 Z1918 34),Z3439⟩,⟨Z349,(R u18 Z1087 18),(R u98 Z2158 98),Z3735⟩,⟨Z551,(R u82 Z1325 82),(R (R Z2456 u47 47) u64 64),Z3921⟩,⟨Z690,(R u34 Z1720 34),Z2912,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,(R (R Z1984 u47 47) u55 55),Z3500⟩,⟨Z406,(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3799⟩,⟨Z604,(R Z1391 u123 123),(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨(R (R Z750 u31 31) u47 47),Z1789,(R u63 (R u59 Z3024 59) 63),Z4024⟩⟩,⟨⟨⟨Z282,(R Z4131 u124 124),Z282,Z282⟩,(R u18 Z986 18),Z2031,Z3596⟩,⟨(R u65 Z450 65),Z1191,(R (R Z2270 u112 112) u124 124),Z3842⟩,⟨Z628,Z1455,Z2653,(R Z3959 u124 124)⟩,⟨Z785,(R u98 Z1826 98),(R u128 (R u126 Z3215 126) 128),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4065 u96 96),Z88,Z88⟩,(R u18 (R u1 Z836 1) 18),Z1887,Z3375⟩,⟨⟨Z334,(R Z4158 u120 120),Z334,Z334⟩,Z1058,(R Z2115 u97 97),Z3670⟩,⟨Z531,Z1280,Z2342,Z3904⟩,⟨Z659,(R u126 Z1535 126),(R (R Z2752 u119 119) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u98 Z1937 98),Z3460⟩,⟨Z378,(R u18 Z1094 18),(R u59 Z2173 59),Z3745⟩,⟨Z557,(R u82 Z1332 82),Z2488,(R Z3925 u96 96)⟩,⟨Z706,(R u98 Z1737 98),Z2958,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,Z963,(R Z2006 u111 111),Z3536⟩,⟨(R u1 Z417 1),Z1156,Z2224,Z3806⟩,⟨Z610,Z1400,(R u59 Z2603 59),Z3945⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1794 u97 97),(R u63 (R u59 Z3031 59) 63),Z4028⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4137 u112 112) u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1000 82),(R (R Z2061 u112 112) u120 120),Z3614⟩,⟨(R Z483 u2 2),Z1202,(R (R Z2297 u47 47) u61 61),Z3858⟩,⟨Z633,(R (R Z1473 u31 31) u61 61),Z2671,Z3964⟩,⟨Z790,(R u98 Z1836 98),(R u128 (R u126 Z3219 126) 128),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4070 u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z862 65) 82),Z1894,Z3397⟩,⟨⟨Z341,(R Z4165 u124 124),Z341,Z341⟩,Z1065,(R u34 Z2128 34),Z3686⟩,⟨Z542,(R u18 Z1293 18),(R u126 Z2363 126),(R Z3909 u112 112)⟩,⟨Z665,(R (R Z1628 u31 31) u64 64),(R Z2778 u62 62),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4103,(R Z165 u2 2),(R Z165 u2 2)⟩,Z917,(R u98 Z1944 98),Z3465⟩,⟨Z398,(R u82 Z1109 82),(R u59 Z2190 59),Z3761⟩,⟨Z562,(R u59 Z1356 59),(R Z2538 u97 97),Z3930⟩,⟨Z720,Z1746,(R (R Z2964 u123 123) u125 125),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4120 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,Z2011,Z3543⟩,⟨(R u1 Z424 1),(R Z1176 u95 95),Z2233,Z3817⟩,⟨Z615,Z1407,Z2636,Z3950⟩,⟨Z777,(R u34 Z1801 34),(R u59 Z3042 59),(R Z4032 u124 124)⟩⟩,⟨⟨⟨Z310,Z4142,Z310,Z310⟩,(R u82 Z1010 82),Z2088,Z3619⟩,⟨Z498,(R (R Z1234 u96 96) u120 120),Z2307,Z3866⟩,⟨Z645,(R (R Z1495 u95 95) u125 125),Z2700,Z3969⟩,⟨Z794,(R u98 Z1840 98),Z3318,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,Z1866,Z3328⟩,⟨⟨Z323,Z4148,Z323,Z323⟩,Z1027,Z2100,Z3637⟩,⟨Z513,Z1265,(R (R Z2325 u111 111) u125 125),Z3896⟩,⟨Z651,Z1501,(R (R Z2726 u55 55) u61 61),Z3975⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4076 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),Z3432⟩,⟨Z346,Z1074,(R u98 Z2152 98),Z3724⟩,⟨Z547,(R u82 Z1316 82),(R Z2377 u112 112),(R Z3916 u124 124)⟩,⟨Z670,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3995⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4108,(R Z191 u66 66),(R Z191 u66 66)⟩,Z950,(R (R Z1979 u47 47) u55 55),Z3495⟩,⟨Z403,(R u82 Z1121 82),Z2211,Z3773⟩,⟨Z581,Z1381,(R u34 (R u18 Z2561 18) 34),(R Z3936 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z1780,(R Z3015 u124 124),Z4020⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R u18 Z981 18),Z2021,Z3591⟩,⟨(R u65 Z446 65),Z1182,Z2247,Z3830⟩,⟨Z620,(R (R Z1442 u96 96) u124 124),(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z782,(R u34 Z1812 34),Z3091,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4061 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z827 u96 96) u112 112),Z1881,Z3339⟩,⟨⟨Z331,(R Z4154 u120 120),Z331,Z331⟩,Z1052,Z2109,Z3644⟩,⟨Z524,Z1273,Z2330,Z3901⟩,⟨Z656,Z1532,(R (R Z2747 u119 119) u125 125),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u34 Z1922 34),Z3451⟩,⟨Z352,(R u18 Z1088 18),(R u98 Z2160 98),Z3738⟩,⟨Z554,(R u82 Z1328 82),(R (R Z2458 u47 47) u64 64),Z3922⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2946,Z4005⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4112 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,Z1985,Z3505⟩,⟨(R u1 Z408 1),(R (R Z1153 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨Z606,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨Z751,Z1790,(R u63 (R u59 Z3025 59) 63),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,(R u82 Z997 82),Z2041,Z3602⟩,⟨(R u65 Z452 65),Z1192,(R (R Z2275 u112 112) u124 124),Z3854⟩,⟨Z630,(R (R Z1469 u31 31) u61 61),Z2654,Z3961⟩,⟨Z786,(R u98 Z1827 98),(R u128 (R u126 Z3216 126) 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4067 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z838 1) 18),Z1888,Z3380⟩,⟨⟨Z335,(R Z4160 u124 124),Z335,Z335⟩,Z1059,(R Z2116 u97 97),Z3680⟩,⟨Z536,Z1282,(R Z2354 u62 62),Z3906⟩,⟨Z660,(R u126 Z1536 126),Z2753,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4095 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u98 Z1938 98),Z3462⟩,⟨Z379,(R u82 Z1103 82),(R u59 Z2178 59),Z3756⟩,⟨Z558,Z1341,Z2512,Z3926⟩,⟨Z709,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,Z964,(R (R Z2008 u111 111) u119 119),Z3538⟩,⟨(R u1 Z420 1),Z1158,Z2228,Z3808⟩,⟨Z611,Z1401,(R u59 Z2609 59),(R Z3946 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1795 u97 97),(R u63 (R u59 Z3035 59) 63),Z4029⟩⟩,⟨⟨⟨Z300,(R Z4138 u112 112),Z300,Z300⟩,(R u82 Z1007 82),(R (R Z2062 u112 112) u120 120),Z3616⟩,⟨Z486,Z1211,(R (R Z2299 u47 47) u61 61),Z3860⟩,⟨Z634,Z1478,Z2683,Z3965⟩,⟨Z791,(R u98 Z1837 98),(R u126 Z3222 126),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4072 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z864 65) 82),Z1898,Z3399⟩,⟨Z342,Z1069,(R u34 Z2132 34),Z3688⟩,⟨Z543,(R u18 Z1299 18),Z2364,Z3912⟩,⟨Z666,(R (R Z1629 u31 31) u64 64),(R u126 Z2787 126),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,Z924,(R u98 Z1948 98),Z3467⟩,⟨Z399,(R u82 Z1113 82),(R Z2192 u47 47),Z3762⟩,⟨Z564,(R u59 Z1361 59),(R Z2539 u97 97),(R Z3931 u112 112)⟩,⟨Z721,Z1770,Z2965,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z971 18),Z2013,Z3553⟩,⟨(R u65 Z437 65),(R (R Z1177 u95 95) u119 119),Z2236,Z3823⟩,⟨Z616,Z1412,(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨Z778,(R u34 Z1802 34),(R u59 Z3074 59),Z4034⟩⟩,⟨⟨⟨Z314,Z4144,Z314,Z314⟩,(R u82 Z1011 82),Z2091,Z3620⟩,⟨(R Z509 u66 66),Z1235,Z2309,Z3868⟩,⟨Z646,(R (R Z1496 u95 95) u125 125),Z2707,Z3970⟩,⟨Z795,(R u98 Z1841 98),Z3319,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
