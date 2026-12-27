import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 17044242358287) (lf 133057014022256) (lf 17044242358287) (lf 17044242358287)) (lf 103916399648923) (lf 14832803997)) (node (node (lf 112710479093899) (lf 86871619387416) (lf 112710479093899) (lf 112710479093899)) (lf 56628540137479) (lf 56630687899719) (lf 130307900334283)) (node (node (lf 3422740499) (lf 1335386) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 14832771277) (lf 1693419988130136120)) (node (node (lf 88520954929301) (lf 131954281152576) (lf 88520954929301) (lf 88520954929301)) (lf 4094074901) (lf 14564368595) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (lf 53328528793625) (lf 12685107357) (lf 827491)) (node (node (lf 81605370651179753903570950) (lf 136349643374616) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 2751782921) (lf 963883583378350214) (lf 16175177933)) (node (node (lf 15944596496403) (lf 11677491246) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688749) (lf 936862535504150670) (lf 1702423338423107642)) (node (node (lf 7969822190145161576584) (lf 13825253454) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501828646) (lf 1540278906820018198) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521223381137) (lf 1499311) (lf 127558852821158)) (node (node (lf 7600842271574581174410) (lf 10603487262) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8560118009301034123400) (lf 13490512009) (lf 132506990739632)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 132505178595533) (lf 3293443)) (node (node (lf 50031738740763) (lf 786522) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023607) (lf 66526963769429) (lf 3227973))) (node (node (node (lf 5033517067) (lf 95667175669776) (lf 5033517067) (lf 5033517067)) (lf 1384611) (lf 869298094524989600) (lf 136904835915977)) (node (node (lf 114910844559503) (lf 133051511095326) (lf 114910844559503) (lf 114910844559503)) (lf 8633913990596238000266) (lf 129206509461643) (lf 2007157)) (node (node (lf 118209782145171) (lf 12483076154) (lf 118209782145171) (lf 118209782145171)) (lf 133602945179827) (lf 102158438020455122562727954) (lf 3375385)) (node (node (lf 121506572230805) (lf 15436914790) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184553) (lf 6241869907) (lf 3539279)))) (node (node (node (node (lf 548883) (lf 3162467) (lf 548883) (lf 548883)) (lf 1288047087694561294) (lf 35738222026805) (lf 53332555800609)) (node (node (lf 918828892453707914) (lf 102264782405656) (lf 918828892453707914) (lf 918828892453707914)) (lf 100616656707719) (lf 98531217785703672605851654) (lf 129758144512202)) (node (node (lf 10134659219) (lf 15436374118) (lf 10134659219) (lf 10134659219)) (lf 26941189316623) (lf 14832738445) (lf 136904835801273)) (node (node (lf 101715631349911) (lf 14362001475) (lf 101715631349911) (lf 101715631349911)) (lf 12685058227) (lf 14832836821) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 35736342732825) (lf 12953559213) (lf 1876195)) (node (node (lf 87420906365063) (lf 100066027552796) (lf 87420906365063) (lf 87420906365063)) (lf 7046897705) (lf 5436416071) (lf 8855504637150434525356)) (node (node (lf 117108257235091) (lf 11677728814) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 1712209) (lf 15906611389)) (node (node (lf 17044376608779) (lf 131955220676686) (lf 17044376608779) (lf 17044376608779)) (lf 12416639155) (lf 118211661586583) (lf 3506487))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 92919001325703) (lf 92919001325703)) (lf 864779649745649816) (lf 1581121) (lf 66528037642343)) (node (node (lf 44532435656719) (lf 102265185058846) (lf 44532435656719) (lf 44532435656719)) (lf 58827831894059) (lf 15638143177) (lf 1990771)) (node (node (lf 47832446984199) (lf 15369420854) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607913) (lf 132505178595473) (lf 3482023)) (node (node (lf 102814874558603) (lf 15704342618) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 136903762043093) (lf 3162439))) (node (node (node (lf 13624254603) (lf 9664225296) (lf 13624254603) (lf 13624254603)) (lf 1482921) (lf 811075) (lf 136905372803241)) (node (node (lf 114910844559497) (lf 12214255651) (lf 114910844559497) (lf 114910844559497)) (lf 7315234859) (lf 1679437) (lf 136905641320661)) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213631667) (lf 133605092909203) (lf 3244315)) (node (node (lf 121506572181645) (lf 16108003440) (lf 121506572181645) (lf 121506572181645)) (lf 9150449853405433594008) (lf 6107586635) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (lf 720663361889681550) (lf 35738221912093) (lf 1585320401323032608)) (node (node (lf 43433863553039) (lf 117657945423896) (lf 43433863553039) (lf 43433863553039)) (lf 127005875298439) (lf 113812943986823) (lf 129207784521898)) (node (node (lf 10403111059) (lf 16107462768) (lf 10403111059) (lf 10403111059)) (lf 1360112928808026126) (lf 1504246261309063182) (lf 136904768684216)) (node (node (lf 101715094446217) (lf 15435874371) (lf 101715094446217) (lf 101715094446217)) (lf 12416622741) (lf 14832803989) (lf 3440943))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (lf 53330676293661) (lf 7084401006900703232156) (lf 1892455)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 11342766217) (lf 7047094345) (lf 1657386792527921200)) (node (node (lf 954862087519248530) (lf 128654538260526) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446953) (lf 62127843434569) (lf 15839494332)) (node (node (lf 50029725442067) (lf 14362083414) (lf 50029725442067) (lf 50029725442067)) (lf 12282388631) (lf 118211594469526) (lf 3375425))) (node (node (node (lf 900803498022609030) (lf 3219847) (lf 900803498022609030) (lf 900803498022609030)) (lf 417827) (lf 1441187618913452064) (lf 66528037642313)) (node (node (lf 79724190736521) (lf 117658348077086) (lf 79724190736521) (lf 79724190736521)) (lf 102815948431499) (lf 1663051) (lf 134706483716307)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320616) (lf 941365585509941392) (lf 3211529)) (node (node (lf 837755303000948874) (lf 827488) (lf 837755303000948874) (lf 837755303000948874)) (lf 136902151184567) (lf 136903762043033) (lf 3162443))) (node (node (node (lf 11476885643) (lf 9664462864) (lf 11476885643) (lf 11476885643)) (lf 1876149) (lf 1745097) (lf 8855486620552901755048)) (node (node (lf 7674638247921714299016) (lf 12885426211) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 7315529805) (lf 16712114389)) (node (node (lf 7896026205551422750854) (lf 113262583201856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8929043885775664726162) (lf 5973385299) (lf 3408159)) (node (node (lf 8117288054694580748428) (lf 16644874360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094124075) (lf 1810525) (lf 3277145)))) (node (node (node (node (lf 89070240874630) (lf 3539303) (lf 89070240874630) (lf 89070240874630)) (lf 35736342749213) (lf 103916399665309) (lf 133606435250403)) (node (node (lf 25840603750407) (lf 126454038577176) (lf 25840603750407) (lf 25840603750407)) (lf 8486322024707295297670) (lf 127008023109831) (lf 132507057873101)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 11879702671) (lf 114912858300559) (lf 942139)) (node (node (lf 6789122479188201341064) (lf 16643981379) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154581) (lf 48934106587159) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (lf 53330676293649) (lf 1581215) (lf 1612345848116068390)) (node (node (lf 113810124955783) (lf 128653330300956) (lf 113810124955783) (lf 113810124955783)) (lf 15637815465) (lf 7047028745) (lf 132507057856689)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 62128917192781) (lf 3187075)) (node (node (lf 32437673615379) (lf 128657222615126) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 66526963769431) (lf 3506497))) (node (node (node (lf 1812062219) (lf 83572547584016) (lf 1812062219) (lf 1812062219)) (lf 1466531) (lf 12953559217) (lf 108807751488355205353373736)) (node (node (lf 97316511015049) (lf 15369224222) (lf 97316511015049) (lf 97316511015049)) (lf 129204361715851) (lf 99740291233316286277107722) (lf 134156727894226)) (node (node (lf 100615582834823) (lf 113262180548666) (lf 100615582834823) (lf 100615582834823)) (lf 1466419) (lf 1728595) (lf 3490065)) (node (node (lf 85837127663781805736280084) (lf 16107044960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 977398781112287384) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (lf 56628540153895) (lf 1876181) (lf 7315742819)) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 14027432139) (lf 2039929)) (node (node (lf 48929945346057) (lf 12885729344) (lf 48929945346057) (lf 48929945346057)) (lf 7852171315) (lf 5973385237) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3959775259) (lf 51133398229021) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 10551681742394114621454) (lf 136355548954736) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 12550824107) (lf 14832738461)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 56630687948871) (lf 130307900334251)) (node (node (lf 5570224147) (lf 786467) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 15906513101) (lf 1693419987324829752)) (node (node (lf 84122774184073) (lf 133053792796736) (lf 84122774184073) (lf 84122774184073)) (lf 7852236853) (lf 14832804051) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (lf 35736342749201) (lf 106115557138589) (lf 860261)) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (lf 3825606697) (lf 1035941177416278150) (lf 16175177901)) (node (node (lf 29139004497941) (lf 113261375242286) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 114363102478478) (lf 16443613405)) (node (node (lf 7969822190145161560200) (lf 15369617486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501828630) (lf 119311441748167) (lf 3359031))) (node (node (node (lf 9740205152083120300038) (lf 3375481) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677893785) (lf 1499295) (lf 127558852591782)) (node (node (lf 7600842271574581174406) (lf 10940039198) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1400875) (lf 14564335817) (lf 132506990543024)) (node (node (lf 30238650327047) (lf 12214550582) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607917) (lf 114912858316945) (lf 3326211)) (node (node (lf 85232590957988797898440714) (lf 827482) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279136297) (lf 66526963769417) (lf 3260741))) (node (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (lf 1417379) (lf 581699) (lf 136904835915945)) (node (node (lf 97316510998665) (lf 136350046027806) (lf 97316510998665) (lf 97316510998665)) (lf 1417261) (lf 128656686547147) (lf 66528306159701)) (node (node (lf 118208171532423) (lf 15369453626) (lf 118208171532423) (lf 118208171532423)) (lf 102816485367955) (lf 133605092925651) (lf 3424537)) (node (node (lf 121506572230797) (lf 15704342629) (lf 121506572230797) (lf 121506572230797)) (lf 136901614182553) (lf 6241869899) (lf 3244369)))) (node (node (node (node (lf 9518817198302440800262) (lf 3228003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1288046537603203086) (lf 35738222026797) (lf 53332287299617)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (lf 127005875314855) (lf 98531217821732469624815622) (lf 129758144512170)) (node (node (lf 10403094675) (lf 15704342563) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417126) (lf 15906480269) (lf 136905574121688)) (node (node (lf 119307817394327) (lf 737347) (lf 119307817394327) (lf 119307817394327)) (lf 12148170901) (lf 16443449557) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (lf 53328528777241) (lf 12953559197) (lf 1908965)) (node (node (lf 96216999387271) (lf 102265050841116) (lf 96216999387271) (lf 96216999387271)) (lf 7046766601) (lf 5973286983) (lf 1974385)) (node (node (lf 99516339658901) (lf 11677769774) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688721) (lf 53331750412365) (lf 16376496348)) (node (node (lf 32437673631771) (lf 133054732320846) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957927) (lf 118761685926086) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (lf 864779649745649808) (lf 35738222010417) (lf 62129454243913)) (node (node (lf 44533509398537) (lf 105563719991326) (lf 44533509398537) (lf 44533509398537)) (lf 90068884532266470469812234) (lf 14564270217) (lf 7852679219)) (node (node (lf 84023517546404981246148614) (lf 126456051843126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030800529) (lf 132505178579089) (lf 3514795)) (node (node (lf 711654513434574986) (lf 16107044954) (lf 711654513434574986) (lf 711654513434574986)) (lf 66524816023577) (lf 119311441764505) (lf 3211591))) (node (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (lf 1876137) (lf 696397) (lf 132506789159081)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (lf 4094042157) (lf 6241755211) (lf 136905641320629)) (node (node (lf 7896026205551489900690) (lf 133053390143546) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 133602945163411) (lf 117661972979858) (lf 3391773)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 9150449853405433495704) (lf 6107586587) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (lf 1318945) (lf 11658617006051033448476) (lf 1585320401054597152)) (node (node (lf 25840603750411) (lf 10201284632) (lf 25840603750411) (lf 25840603750411)) (lf 6715398561535624495238) (lf 127008023060679) (lf 1941613)) (node (node (lf 12013723795) (lf 16241279011) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 1504246261309030414) (lf 1121530463204868280)) (node (node (lf 119307280490633) (lf 15704342595) (lf 119307280490633) (lf 119307280490633)) (lf 16443187381) (lf 16443416725) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (lf 35736342700049) (lf 1581243) (lf 57731273252903)) (node (node (lf 96217938911371) (lf 10469720092) (lf 96217938911371) (lf 96217938911371)) (lf 15637749927) (lf 5436416009) (lf 1657386792527724592)) (node (node (lf 1237015) (lf 131953073193006) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 62128917192783) (lf 134156258083004)) (node (node (lf 32437539397643) (lf 14362124374) (lf 32437539397643) (lf 32437539397643)) (lf 12282290327) (lf 1777753) (lf 3408193))) (node (node (node (lf 900812294115631238) (lf 3342715) (lf 900812294115631238) (lf 900812294115631238)) (lf 811043) (lf 1441187618913386528) (lf 66528037642281)) (node (node (lf 97316511015053) (lf 10603937822) (lf 97316511015053) (lf 97316511015053)) (lf 129205167038635) (lf 50033081294923) (lf 134706483716275)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 8855234388183685070992) (lf 1080978823360118928) (lf 3326217)) (node (node (lf 837756402512576650) (lf 1876064) (lf 837756402512576650) (lf 837756402512576650)) (lf 101717107875993) (lf 136903762026649) (lf 3244363))) (node (node (node (lf 13624369291) (lf 15369109520) (lf 13624369291) (lf 13624369291)) (lf 1026919682631073954) (lf 1876169) (lf 9150634525732254580904)) (node (node (lf 7674638256168252850316) (lf 12886237248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234829) (lf 5436448781) (lf 16712114357)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 7852433491) (lf 3440927)) (node (node (lf 8117414157133615939732) (lf 128658296356966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124059) (lf 53332555817045) (lf 3359067)))) (node (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (lf 53328528793629) (lf 12685107381) (lf 1053968771944571042)) (node (node (lf 43432789794823) (lf 128653061865496) (lf 43432789794823) (lf 43432789794823)) (lf 1384489) (lf 118211393151111) (lf 132507057873069)) (node (node (lf 14161436819) (lf 100067235512366) (lf 14161436819) (lf 14161436819)) (lf 792729753094504590) (lf 114912858267791) (lf 876635)) (node (node (lf 7969714099905612644488) (lf 117661569302606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9002857885867424759956) (lf 1540279456911474758) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (lf 88521357631633) (lf 1532087) (lf 1612345298024710182)) (node (node (lf 113811198697607) (lf 131951865233436) (lf 113811198697607) (lf 113811198697607)) (lf 12416524425) (lf 14027399367) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 62128917192777) (lf 3195139)) (node (node (lf 50029859659795) (lf 131955757547606) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136309) (lf 53332287348761) (lf 3522881))) (node (node (node (lf 2885804043) (lf 85771570872336) (lf 2885804043) (lf 2885804043)) (lf 1859747) (lf 12953526449) (lf 136905372803303)) (node (node (lf 114908697059465) (lf 126454441230366) (lf 114908697059465) (lf 114908697059465)) (lf 129205167022219) (lf 129206509478091) (lf 134156727894194)) (node (node (lf 118207768879239) (lf 117660227125306) (lf 118207768879239) (lf 118207768879239)) (lf 32439284424723) (lf 50033618231379) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 16241279072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184565) (lf 1117012018962530456) (lf 3440975))) (node (node (node (lf 86321394720907) (lf 133050571571216) (lf 86321394720907) (lf 86321394720907)) (lf 30239724199943) (lf 125358554317000) (lf 7315742795)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 14832738507) (lf 66527500640313)) (node (node (lf 48932092846103) (lf 15369502784) (lf 48932092846103) (lf 48932092846103)) (lf 4094107701) (lf 7852499029) (lf 3178789)) (node (node (lf 1302559) (lf 131957099724906) (lf 1302559) (lf 1302559)) (lf 12685107379) (lf 53332555767837) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 1288047087694594070) (lf 136355683172466) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 846779546229620890) (lf 121510263619740)) (node (node (lf 112710479126669) (lf 95667712540696) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196615) (lf 56630151012359) (lf 130307900137643)) (node (node (lf 3422773267) (lf 1335392) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 14027432077) (lf 136905641238713)) (node (node (lf 101715094462613) (lf 136352327729216) (lf 101715094462613) (lf 101715094462613)) (lf 7852171285) (lf 16443416787) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (lf 53328528793617) (lf 12953559221) (lf 893029)) (node (node (lf 96216999387275) (lf 10940022812) (lf 96216999387275) (lf 96216999387275)) (lf 3288670217) (lf 1035945575462789254) (lf 132507057627309)) (node (node (lf 10182981059645553156114) (lf 117659421818926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62125695688745) (lf 114363102445710) (lf 16443613373)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 119311441748119) (lf 3424567))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106113677893777) (lf 1433759) (lf 127008761233574)) (node (node (lf 7600842271574514024582) (lf 95668115193886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 32438747504683) (lf 15638077641) (lf 132506722107568)) (node (node (lf 47830836371463) (lf 12214599734) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833297) (lf 132505178595529) (lf 3350935)) (node (node (lf 87421711769739) (lf 1876058) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136281) (lf 66526963769369) (lf 3293509))) (node (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (lf 1482915) (lf 614467) (lf 128108608430249)) (node (node (lf 114908697043081) (lf 11677319203) (lf 114908697043081) (lf 114908697043081)) (lf 3288703019) (lf 113263389532298) (lf 13724904574675183108148)) (node (node (lf 118209782210711) (lf 126456320278586) (lf 118209782210711) (lf 118209782210711)) (lf 133603213615283) (lf 118211795902611) (lf 3490073)) (node (node (lf 121506840682637) (lf 15705350250) (lf 121506840682637) (lf 121506840682637)) (lf 7084382990303170461848) (lf 51133398212635) (lf 3342675)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (lf 10805829783) (lf 35738222026781) (lf 1585320401323098192)) (node (node (lf 25840603766799) (lf 10201096216) (lf 25840603766799) (lf 25840603766799)) (lf 127004935774343) (lf 118211393167559) (lf 129758144315562)) (node (node (lf 12013707411) (lf 15704809578) (lf 12013707411) (lf 12013707411)) (lf 1360113478899417102) (lf 1695823) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 786499) (lf 101715094462601) (lf 101715094462601)) (lf 16443154611) (lf 14564368533) (lf 3309867))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 35736342732817) (lf 12685058205) (lf 1941733)) (node (node (lf 113809185431687) (lf 105563585773596) (lf 113809185431687) (lf 113809185431687)) (lf 11879653543) (lf 7047028807) (lf 62129454063665)) (node (node (lf 117108525703317) (lf 15369355310) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 62127843434573) (lf 16376496316)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957911) (lf 118761685926038) (lf 3277117))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 110511187435657) (lf 110511187435657)) (lf 319523) (lf 35737953509409) (lf 62129454243881)) (node (node (lf 82209907429036952849072140) (lf 10603749406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816082665643) (lf 15638012041) (lf 7718330419)) (node (node (lf 87421443301523) (lf 128655075131446) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 132505178546321) (lf 3547567)) (node (node (lf 837756402579759250) (lf 16241279066) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 136903762043081) (lf 3293511))) (node (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (lf 1482925) (lf 11953940565911115726914) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 12482723875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702989) (lf 7315497035) (lf 16443662549)) (node (node (lf 7896026202252887867526) (lf 136351925076026) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 133603213598867) (lf 133055135768722) (lf 3522845)) (node (node (lf 121508719730829) (lf 16242221170) (lf 121508719730829) (lf 121508719730829)) (lf 1531963) (lf 6107521051) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (lf 18144022470681) (lf 106115557187741) (lf 1859683)) (node (node (lf 43432789794827) (lf 10201333784) (lf 43432789794827) (lf 43432789794827)) (lf 8486322024707362447522) (lf 118210990497927) (lf 13429720636300764741676)) (node (node (lf 14161207443) (lf 16241680498) (lf 14161207443) (lf 14161207443)) (lf 97318524510351) (lf 1504245711217672206) (lf 942187)) (node (node (lf 119309428007061) (lf 16107044931) (lf 119309428007061) (lf 119309428007061)) (lf 12685058197) (lf 9003002018649834406036) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (lf 53328528744465) (lf 1581239) (lf 1612345848116297798)) (node (node (lf 113810124955787) (lf 10469769244) (lf 113810124955787) (lf 113810124955787)) (lf 12416589993) (lf 7047159881) (lf 1657386792259289136)) (node (node (lf 17044108140563) (lf 133052584837166) (lf 17044108140563) (lf 17044108140563)) (lf 91882494582086001678942224) (lf 53331750412305) (lf 134156258083004)) (node (node (lf 50029725442059) (lf 15369683030) (lf 50029725442059) (lf 50029725442059)) (lf 828762948696850582) (lf 53332287348821) (lf 3440961))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368227) (lf 1441187618644951072) (lf 108807456308923179341512744)) (node (node (lf 114908697059469) (lf 10603986974) (lf 114908697059469) (lf 114908697059469)) (lf 129204227498123) (lf 58829979639883) (lf 134706483585203)) (node (node (lf 100615985504407) (lf 105565599039546) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320592) (lf 1080978823360086160) (lf 3211535)) (node (node (lf 1286173) (lf 15435874400) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 136903761928345) (lf 3342667))) (node (node (node (lf 13624500363) (lf 126453501706256) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 1745101) (lf 9150666052578913616040)) (node (node (lf 7674638256168252850312) (lf 548899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686315) (lf 7315628109) (lf 16443416757)) (node (node (lf 31338296188951) (lf 12885639232) (lf 31338296188951) (lf 31338296188951)) (lf 3825639475) (lf 6241853525) (lf 3473695)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 3959840811) (lf 53332555817037) (lf 3391835)))) (node (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (lf 18144022437905) (lf 103916399599773) (lf 1089997568963535010)) (node (node (lf 43433863536647) (lf 131951596797976) (lf 43433863536647) (lf 43433863536647)) (lf 3288670247) (lf 127007486173319) (lf 15906726093)) (node (node (lf 7748434236364146507923) (lf 102266258800686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 113813078204559) (lf 876603)) (node (node (lf 7969822190145161576596) (lf 13825163342) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 1540279456911474710) (lf 3277107))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (lf 88521357598865) (lf 1532079) (lf 128108608643271)) (node (node (lf 113811198828687) (lf 133051376877596) (lf 113811198828687) (lf 113811198828687)) (lf 15637881001) (lf 14564270279) (lf 132506789224625)) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849705) (lf 62128917192721) (lf 3227907)) (node (node (lf 32437673615371) (lf 133055269191766) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558569) (lf 66526426882121) (lf 3547567))) (node (node (node (lf 5033287691) (lf 86871082516496) (lf 5033287691) (lf 5033287691)) (lf 434221) (lf 106115557171377) (lf 132506789404873)) (node (node (lf 97317584773263) (lf 128653464518686) (lf 97317584773263) (lf 97317584773263)) (lf 6862972516324592599178) (lf 113813212455051) (lf 134156727763122)) (node (node (lf 118209782161559) (lf 12482986042) (lf 118209782161559) (lf 118209782161559)) (lf 63225610002451) (lf 47834460741651) (lf 3293461)) (node (node (lf 121506840682651) (lf 16643981408) (lf 121506840682651) (lf 121506840682651)) (lf 136901614280857) (lf 1117012018962432152) (lf 3457359))) (node (node (node (lf 112709673787531) (lf 136349106503696) (lf 112709673787531) (lf 112709673787531)) (lf 56628540203047) (lf 1630279) (lf 7315742763)) (node (node (lf 3422724115) (lf 14362632278) (lf 3422724115) (lf 3422724115)) (lf 11879686285) (lf 15906480331) (lf 1693419988130267224)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639445) (lf 6241820693) (lf 3195173)) (node (node (lf 18144022454287) (lf 133056611369066) (lf 18144022454287) (lf 18144022454287)) (lf 12685107371) (lf 53332555702301) (lf 3375457))))) (node (node (node (node (node (lf 548875) (lf 3539297) (lf 548875) (lf 548875)) (lf 1288047087694594062) (lf 1548349) (lf 53332555800657)) (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338443943) (lf 98530627489893313900199942) (lf 129207851638955)) (node (node (lf 5570453523) (lf 1876131) (lf 5570453523) (lf 5570453523)) (lf 1433647) (lf 15906611405) (lf 136905641107641)) (node (node (lf 119307280507029) (lf 13825065027) (lf 119307280507029) (lf 119307280507029)) (lf 12416622771) (lf 14295916693) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (lf 53330676293663) (lf 106115557073053) (lf 958565)) (node (node (lf 113809185431691) (lf 95667980976156) (lf 113809185431691) (lf 113809185431691)) (lf 7046832169) (lf 1646665) (lf 15906480301)) (node (node (lf 86321931657363) (lf 11677679662) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 113813011087502) (lf 16443482301)) (node (node (lf 17044376608787) (lf 128656685744206) (lf 17044376608787) (lf 17044376608787)) (lf 1396146124410372118) (lf 119311441649815) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 106113677861009) (lf 864793395251757214) (lf 1908841)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 32438747488267) (lf 14027399305) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 12214640694) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 114912858284177) (lf 3449251)) (node (node (lf 102814874558611) (lf 15435874394) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 103972048106303450790821912) (lf 3342661))) (node (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (lf 1417385) (lf 680003) (lf 136905372803273)) (node (node (lf 114910844559501) (lf 11678277678) (lf 114910844559501) (lf 114910844559501)) (lf 4094009387) (lf 128656552321162) (lf 16712114419)) (node (node (lf 118209782145159) (lf 128655343566906) (lf 118209782145159) (lf 118209782145159)) (lf 133602810945683) (lf 133604958691475) (lf 3522841)) (node (node (lf 121508719763613) (lf 16107044965) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405433594024) (lf 6241869851) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 10671546511) (lf 35738221977629) (lf 1585320401323098144)) (node (node (lf 43432789811215) (lf 113259898847256) (lf 43432789811215) (lf 43432789811215)) (lf 127005338427527) (lf 127007486189767) (lf 1062978719843958954)) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (lf 1360113478899384334) (lf 1504246261309063238) (lf 136905573990584)) (node (node (lf 119307817394325) (lf 827459) (lf 119307817394325) (lf 119307817394325)) (lf 12685090997) (lf 16443482325) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (lf 53328528777233) (lf 12684992669) (lf 2007269)) (node (node (lf 113810124972175) (lf 113260167282716) (lf 113810124972175) (lf 113810124972175)) (lf 12416524455) (lf 5973352521) (lf 1657386792527921232)) (node (node (lf 954862087250813074) (lf 126455514972206) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416572945) (lf 53331750412361) (lf 16376365244)) (node (node (lf 32437539397651) (lf 14362034262) (lf 32437539397651) (lf 32437539397651)) (lf 12416639143) (lf 118761685827734) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 352291) (lf 1441187618913452080) (lf 66527500755017)) (node (node (lf 82209907429036952849072136) (lf 113260301500446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129204361732267) (lf 8560262142083443769480) (lf 7718199347)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 1080978823360118984) (lf 3178761)) (node (node (lf 837756402579759242) (lf 16643981402) (lf 837756402579759242) (lf 837756402579759242)) (lf 136901614297269) (lf 119311441666201) (lf 3342663))) (node (node (node (lf 13624270987) (lf 9664413712) (lf 13624270987) (lf 13624270987)) (lf 1876141) (lf 1679561) (lf 9150666052579048063144)) (node (node (lf 7674566190327676371080) (lf 12483584058) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 6241787981) (lf 16443662517)) (node (node (lf 7896026205551489900678) (lf 12885450816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6863008549520194945170) (lf 1744981) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 16643981413) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 12765561280206010400794) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 18144022470673) (lf 12953559227) (lf 106994141370980030466244642)) (node (node (lf 43433863536651) (lf 15369175064) (lf 43433863536651) (lf 43433863536651)) (lf 8486285992611741450374) (lf 127007083520135) (lf 16175177963)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 114912858300615) (lf 942171)) (node (node (lf 119309428007049) (lf 16241279043) (lf 119309428007049) (lf 119309428007049)) (lf 16443220149) (lf 1761367) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 53330676293657) (lf 1581231) (lf 1612345848116297766)) (node (node (lf 113811198697611) (lf 15369207836) (lf 113811198697611) (lf 113811198697611)) (lf 11879653513) (lf 5973286921) (lf 132507057856721)) (node (node (lf 30238650343447) (lf 136351119769646) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 62127843434513) (lf 3162371)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 66526426882133) (lf 3473729))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (lf 1400995) (lf 12953559225) (lf 108807751456828358694338600)) (node (node (lf 88520417992841) (lf 10604027934) (lf 88520417992841) (lf 88520417992841)) (lf 129205167055019) (lf 50033081278475) (lf 133605898215603)) (node (node (lf 118208171548823) (lf 12482797626) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497287824) (lf 1080978823225868432) (lf 3457297)) (node (node (lf 51131384569877) (lf 15704342624) (lf 51131384569877) (lf 51131384569877)) (lf 136901614297241) (lf 1117012018962530504) (lf 3375437))) (node (node (node (lf 7453250302387237781643) (lf 128652524994576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724216359) (lf 1876173) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 13825064995) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992683) (lf 100344827939109294114947084) (lf 9150688575524852891828)) (node (node (lf 48930482233367) (lf 12885688384) (lf 48930482233367) (lf 48930482233367)) (lf 4094074931) (lf 7852466261) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 133056342933606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 3959840795) (lf 53332555816989) (lf 3539291)))) (node (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (lf 35736342749209) (lf 12685107373) (lf 1089999767986790562)) (node (node (lf 43433863667727) (lf 133051108442136) (lf 43433863667727) (lf 43433863667727)) (lf 3825541159) (lf 127008023044231) (lf 15906726061)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (lf 35737416622125) (lf 114363102478534) (lf 745531)) (node (node (lf 7969822186296669536392) (lf 13825212494) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772698647) (lf 1540279456911376406) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (lf 106113677910161) (lf 1532063) (lf 127558852821190)) (node (node (lf 6420178585566483398790) (lf 136349911810076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15637749897) (lf 15638012103) (lf 132506990739664)) (node (node (lf 47830836371475) (lf 113261912113206) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849681) (lf 101553310987325458780586000) (lf 3285391)) (node (node (lf 50029859659787) (lf 136353804124246) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558553) (lf 66526426882073) (lf 3178821))) (node (node (node (lf 2885902347) (lf 10939924496) (lf 2885902347) (lf 2885902347)) (lf 10773348927599370633250) (lf 106115288670369) (lf 132506789404841)) (node (node (lf 114909770817679) (lf 131951999451166) (lf 114909770817679) (lf 114909770817679)) (lf 8633859947400709554314) (lf 129206375243915) (lf 133605831098546)) (node (node (lf 118208171532435) (lf 12483035194) (lf 118208171532435) (lf 118208171532435)) (lf 92487031319405306755432466) (lf 50033618214931) (lf 3211543)) (node (node (lf 86322065875085) (lf 15435874405) (lf 86322065875085) (lf 86322065875085)) (lf 106115288604825) (lf 1117012018828214424) (lf 3490127))) (node (node (node (lf 95118293049483) (lf 85772107743256) (lf 95118293049483) (lf 95118293049483)) (lf 56628003266567) (lf 56630151028807) (lf 7181262891)) (node (node (lf 1812127763) (lf 737315) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 13758980237) (lf 1693419988130267192)) (node (node (lf 84628054252200188107210760) (lf 128655746220096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852204085) (lf 7852433429) (lf 3227941)) (node (node (lf 18144022421519) (lf 136355146301546) (lf 18144022421519) (lf 18144022421519)) (lf 103916399648939) (lf 12839352759550854397980) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x281e438832b1251 0x247a504c6250d29 0x219a505c32b0666 0x283650588610652) (w 0x11ea507c5330a1d 0x12ec2914a118986 0x283435a4a138a4e 0x285e046830c942b)) (q (w 0x1dba50cc8571021 0x286e3d8876f90ae 0x211c3c84a1d840a 0x2772510c813143f) (w 0x2262511c9d50c92 0x289e3248a258b8a 0x2272514c8570f61 0x28ae50189d90b8a))) (q (q (w 0x2fa516c1c10409 0x150c2914a2f80da 0x1eea519c0b11463 0x28d622a87bb8e9a) (w 0x28de40988470ee5 0x28964fc8a2513a9 0x1ddc22a874b0f71 0x28ee42388449473)) (q (w 0x28fe37f8a3d8f6a 0x211c4174a4188aa 0x7044af4a43908a 0x291e26185de948b) (w 0x11ea524c6190c7d 0x215c3c74a4b8b9e 0x211442387fe949b 0x1c04528c613149f)))) (q (q (q (w 0x2956113861294a7 0x1ff252bc6490df9 0x296e1048a598ede 0x1c0252ec8571085) (w 0x1ff252fc747108a 0x28644214a6190ae 0x192452b863514c7 0x1f143fd878294cb)) (q (w 0x29a62368a6784be 0x1e3a535c7491029 0x29743d1478f9452 0x297615986749453) (w 0x2842536c0350a49 0x29c62928a6f89f2 0x11ea539c8571059 0x11ea53ac5430a8e))) (q (q (w 0x1d343bc4a7789ba 0x29ee420882494f3 0x29f612f86950efe 0x11b434a8a7b0f81) (w 0x1d66402875894f7 0x1a2253fc27d0615 0x29344164a818da2 0x2a1619484549507)) (q (w 0x2a1e4e585f71175 0x2a263c988330ee9 0x16ba545c47d0a49 0x1c744ae4a8d82b6) (w 0x7041034a8f8e36 0x29c653885269523 0x21c250ac6491429 0x1ad2549c2270446))))) (q (q (q (q (w 0x20b422a86130df6 0x6254ac7b10ffa 0x271a54bc25906da 0x1e6a54cc9af0932) (w 0xf041d0479b909e 0xc9432986b09537 0x12ec26185ae864b 0x2a7653988108ca7)) (q (w 0x150423d4a9f8d5e 0x81a550c4bb0946 0x4dc1044aa39512 0xe1c1b74aa58442) (w 0xbdc17c872c954f 0x2aae34b86be9553 0x29ba556c6970d19 0x21043e04aaf8b02))) (q (q (w 0x2ace2e887109563 0x82255ac6e70db9 0x255255bc4531436 0x1c2a55cc42b0842) (w 0x10dc4624abb8cce 0x23f400c4abd8872 0x2b061e98198957f 0x1ee4561c8051005)) (q (w 0x114c563c611158b 0x2b2e41987dc9593 0x1e543efc8050fbd 0x2b3e3a387a4959b) (w 0x80c568ca590c21 0x1fce42b87f28407 0x724480c9010031 0x62569c95d038e)))) (q (q (q (w 0x241400c48f391e6 0x23be4778018920b 0x292a56ac4990a3d 0x2b142294a4b8b96) (w 0x1e4e3a4879295af 0x1cb256cc7b7061e 0x9c4316862f0862 0xedc1d24adb84de)) (q (w 0x73c00981cc95bb 0x11ec4838018839b 0x241e42b87a2839f 0x1c0256fca290749) (w 0x241c3d84ae1947a 0x1ea2572c3a515c7 0x1ddc1d28ae78e96 0x18b4317872a95d3))) (q (q (w 0x2bb642387e895d7 0x2bc62cf8aef8ee6 0x210c579c8570fcd 0x2bde567877295eb) (w 0x2be635a874d106d 0x2bee3bb8ae7074d 0x6257ec791061d 0x1d343cb48eb91d6)) (q (w 0x167c57687da8e9b 0xf044df4aff8a26 0x254a580c9731282 0x2c0e4a289410b72) (w 0x1dda582caf30ff9 0xf044ee4b078e96 0x1842584c94512ee 0x1e723a5c74b1006)))))) (q (q (q (q (q (w 0x1cfe3c0835f0e7e 0x23f64da88fd04e5 0x1cb2585c7bf08d9 0x1e12586c62d0c5e) (w 0x299a3a2c25f0e8a 0x1c3a1bec46d06fa 0x18bc36d47858dce 0x29343fe4a678c52)) (q (w 0x2d44794b0f861e 0x2d405989229623 0x2c4658889708167 0x1a2a589c6e70db5) (w 0x2b642294b158c32 0x2c6642b87d8962f 0x21543fa4b1b8ffa 0x2c7624685248feb))) (q (q (w 0x1c2a58fc8130c71 0x2b2c3ba4b218dce 0x2c7e3a38b1e9647 0x190a592c6a10d85) (w 0x1faa593c2870cbe 0x287c3d24b2994d6 0x16440f581308f4b 0x1bc05f4395872a)) (q (w 0x82250fc5250a3e 0x1c7c4e44b2b95e2 0x1f6a596ca8f12ce 0x2bfc4674b2f908e) (w 0x192431c4aff91a2 0x2cce51c82089663 0x1f742cf85131335 0x1dd43a387490fd2)))) (q (q (q (w 0x1d1e57f82090ee6 0x4c23eec8e70031 0x1fa6085859103c2 0x82247cc8f90031) (w 0x1b1257fc30f1512 0x15942d64b359542 0x95414b45658b96 0xab415986c4852f)) (q (w 0x1b042628672966f 0x18bc3864b398d86 0x13243624b3b8c56 0x1d244184b3d8986) (w 0x1cc346861e967f 0x24942dc89369683 0xbdc180868c9687 0x1abc5218702968b))) (q (q (w 0x2d2624e8524968f 0xfa61f5826907d1 0x3b21f5c32708a9 0x14925a5c06700da) (w 0x9b41f34b4d8936 0xabc14a4b4f84ce 0x2d4613e89c6852b 0xaf42674b539286)) (q (w 0x2d5e294852496ab 0x1cda3d2c7a50621 0x2c3bd8b59909e 0x191c37f4b5b84be) (w 0x1b8e371870096bb 0x256446480af10c9 0x2d862e2870096bf 0x2d8e186878f08a5))))) (q (q (q (q (w 0x1cde39c87370015 0x149239cc4bb0949 0x28a43814b65807a 0x1ce42914b67874a) (w 0x101c22847398a4e 0xefc1e088a096d3 0x246c1e0891e96d7 0x2dbe2a2847a96db)) (q (w 0x2d825b8c3c50e01 0x9f431d4b61878a 0x96c314861c96e7 0x2dd63a487a68c3b) (w 0x2dde036806f0d21 0x1ad25bcc3c108a9 0x1c0a5bdc53d0656 0x1a5c3454b7d8c92))) (q (q (w 0x29ce53987d896ff 0x1caa3a4c7490f6d 0x1d244184b818dc2 0x1cba5c1c4550e93) (w 0x1caa5c2c6e1080e 0x1a5c2ab4b878d2e 0x2e2e1e088ca9713 0x11445c6cae30745)) (q (w 0x2e461c6872e971f 0x2e4e2f886e10e5d 0x2e5639883970e55 0x1cb240acb751029) (w 0x14925bac6930dc2 0x197435f4b978a8a 0x2e6e2c787309733 0x1f723e8c84f0fa1)))) (q (q (q (w 0x1cba05ec0b9017a 0x1bc43974b9d882e 0x130425f82c0973f 0x24cc19388789743) (w 0x2e9618383291747 0x20b25d1ca0d1745 0xf144c24ba795e6 0x2eae24785249753)) (q (w 0x204a5d6c48d0b5d 0x12642934baf908e 0x2b7e56f86fe9763 0x2ece01d803f0b61) (w 0x16b45dac58908f5 0x147a5dbc5010ca6 0x2e45884bb9891a 0x2abc2d74b1192e2))) (q (q (w 0x1b0c15c8672955f 0x162c23d4bbb8d7e 0x2efe17d8430977b 0x11ea5e0c49b0b61) (w 0x160c23d4bc3897a 0xd5c1338354978b 0xd5e483882c86ab 0x2f1e31c88150749)) (q (w 0x19c25e4c38707c9 0x2f2e385870f057a 0x623cbcaf90f2d 0x2b3c1d148839106) (w 0x2f3641786b495f3 0x11b40058b590f7d 0x1fc21381ee96b3 0x9861308018979f))))))) (q (q (q (q (q (q (w 0x1b6a5e8c4c508f5 0x162c3954bd38c2a 0x246c1df888497ab 0x186e314861a97af) (w 0x13e135804f08f5 0x184a5eccad70c1d 0x201441a4bdb8a7a 0x2a365258a8c97bb)) (q (w 0x183a5efc58f0db1 0x17343854be18b76 0x11ec2b58be38cda 0xaf43874be58b06) (w 0x12f42d64be78e16 0x2344314be98b62 0x97a5f6c91b17d7 0xde4365873f8e7e))) (q (q (w 0x2fc638f89ca97df 0x2fce280850901e1 0x16725fac3fd0e59 0x2fe61028bf795de) (w 0x183a179c2f314d1 0x2ff61028bfb94b2 0x2ffe26984d716b1 0x300626284bb0c85)) (q (w 0x822601c6190db1 0x9ca602c3a315ee 0x2f9c395838f0602 0x2b842284c078e1e) (w 0x191c37086fc9813 0x1b12605c63f0db2 0x2c143094c0d8cb6 0x1f8a608c59f181f)))) (q (q (q (w 0x14fe29f846d1562 0x1f8e2af855b16b1 0x1c0c18e86470d89 0x184a558c3cb08aa) (w 0x30561038c1394b2 0x81260bc08f0a6a 0x29443814c198356 0x152528c6490b8a)) (q (w 0x15607b80f3005a 0x287a60dc4990b61 0x148a60ec525006e 0x1a2260fc07300d6) (w 0x200a610c4db0d3a 0xda436d4bdd97ba 0x184c58d850e9847 0x2b9e57387ec984b))) (q (q (w 0x1924613c6971265 0x30ae57b83a29853 0x1672616c69b04e5 0x1f9c617c2050bd6) (w 0x1ff43de88570ef2 0x30c60a38779900e 0x1aba619cc130409 0x2bc41024c358a66)) (q (w 0x18d261bc14715e3 0x1b62614c8171852 0x30ee30c8c398dda 0xa5a61ec52f0c25) (w 0x185c31a4c3f855a 0x1a0461c4c41901a 0x311638f891c9887 0x17dc623c421114d))))) (q (q (q (q (w 0x312e2f8872f1893 0x11b2626cc310c1d 0x67444247c78f8e 0x6620bac1750426) (w 0x5744424c4f808e 0x314e1b48c4498a3 0x2f2a62ac6ed0dba 0x30b61b28be7185a)) (q (w 0x44c6168aa70e1d 0x1ba42e486dd0b5a 0x18d45318702985b 0x315e49789330c92) (w 0x315a3d1ca610f45 0xf142d8847d0d2e 0x5a405a852694c3 0x298408985a70032))) (q (q (w 0x239c2d985cb110a 0x1b6430a86dd1236 0x10cc5b64a618dda 0x11f4622869718ae) (w 0x22c1044c598b56 0x1abc294860b0a46 0x20443bb8857105a 0x19246148635100a)) (q (w 0x1a5c49786931266 0x17144428157118a 0x16b423e813318b2 0x1b6430a8a610b56) (w 0x24b461689370dda 0x1dde4938c5511ce 0x1924530ca9f0c69 0x1dde3bb8928953f)))) (q (q (q (w 0x31141108c4b1899 0x2bc5c44c29918a 0x16cc2e988851852 0x2f2a5c4c6e908ea) (w 0x1adc3854c2d925a 0x24945c48c2d189b 0x1c325c4c91b0dd2 0x29c2ab86b70752)) (q (w 0x24a45c4836b0032 0x11d447386e90dba 0x2e26252851f0a4e 0xedc41987a70745) (w 0x23140cc8831028e 0x2bc06f80db0d5e 0x24bc49985570c92 0xd6434986970a52))) (q (q (w 0x64059817081b7 0x3112059c8e70226 0x30c430940df952e 0x37c0538861044a) (w 0xfa206fc529118a 0x9cc02882c10872 0x1a6c35b86bb01b6 0x642ab810d06ce)) (q (w 0x2cc06f80b5015e 0x24b4473891b0532 0x2d0c49b89250a1a 0x1bb423a86dd18a6) (w 0x2e24252851f0a4e 0x14649387771252 0x2ce3248533168d 0x1a4c48d83c5184e)))))) (q (q (q (q (q (w 0x1b7449b8c53110a 0x162c2e585c91252 0x36e49785ab0b66 0x37e44285d31795) (w 0x2f2a3bbc92d1852 0x24b43bb8b478b66 0x4ec11b8c108eef 0x120c49680df1713)) (q (w 0x1ba448d89330a66 0x2af448f8b47125e 0x1ba4496877703f6 0x24a462986971236) (w 0x298206fc6e90dba 0x1fb25a3c6490a66 0x2d1c61347ed900a 0x30a63498483184f))) (q (q (w 0x1bb436c8615184d 0x2a5a613c6930906 0x309c4924c3185b6 0x249406f8929126e) (w 0x14449184a301b6 0x146621892f124e 0x192452b8a430d5d 0x1eaa06dc92f1266)) (q (w 0xf42d640df8f7a 0xe428f47ab8b56 0xd42934c278a46 0x16c262acbc10936) (w 0xf1423e891b02ce 0x221449b80b3168e 0x172c2e489231252 0x2ce3d58c550b66)))) (q (q (q (w 0x174c48f8b891109 0x24b43bb8bcb0872 0x2a7c49b47778d2e 0x2b4293847d0eee) (w 0x1a4c61385290aae 0x1a5c499892f08ea 0x1ddc49b4a9f9252 0x248c2418c290a66)) (q (w 0x24cc497891b153e 0x1b7462989290d2e 0x1b6430a80b3124a 0x14434b89330dda) (w 0x2d0a3bbc693125e 0x24a43bb85b31796 0x1b6430a80b3125a 0x14434b89330dda))) (q (q (w 0x310c493892f0d26 0x24cc29980da80a3 0x1abc5ee860c8167 0x2a7e06f83a68eef) (w 0x16aa028cc3b00a1 0x247a5c4c7ab0946 0x2bc4624c29957a 0x309c2524c4390c2)) (q (w 0x29641034c538a3e 0x70429e82250c22 0x2d405388c510c2 0x148c613808b0032) (w 0x247a52cc91d11ce 0x14cc3594c59886a 0x1b461882dc98b7 0x317e5b686fe98bb))))) (q (q (q (q (w 0x144630c69d08f5 0x16145e54051925a 0x24b434e847b0b02 0x2e9c2cd4c6380a2) (w 0x319629984830d5e 0x184c1db813302e9 0x1fac40087030b3a 0x1abc41888331092)) (q (w 0x248c629852902eb 0x16044928b4318ca 0x1a7423d85630b0e 0x24cc63189370c92) (w 0x1442ac8693125a 0x318e34b8929125e 0x1442c285811859 0x315c1bf86e4985b))) (q (q (w 0x20f423e861714ca 0x2b43fd8525101a 0x14e423688610f8a 0x2484294853b0a7a) (w 0x24cc497892b11ca 0x248c270801902ea 0x24dc5a1864918ca 0x1b244738933185a)) (q (w 0x15bc2ac86930cee 0x24942c085870ace 0x24b427e847b0ac6 0x318c34b892f00a2) (w 0x51c10241759252 0x202442787be985b 0x1fec41e47bf88da 0x315e23686e50f8a)))) (q (q (q (w 0x1c42631c6490c69 0x319e3318641055e 0x1902634c3a90db5 0x31b63318c6b8516) (w 0x16042c18c070e5d 0x14434e86e708f6 0x11b2603c8e7125a 0x30c41b747c18f82)) (q (w 0x24b46304c6f8516 0x6427084a098e3 0x1a4431f8641007e 0x31ce13382f90cea) (w 0x19041b0849d0525 0x31d633a82730c7e 0x18fc320849d18dd 0x1832637c2690c32))) (q (q (w 0x296442b85290ffa 0x12742cd8c310fce 0x31bc159864508fa 0x24cc49688e718ea) (w 0x128252cc6190d22 0x31de31f8641007e 0x248c29987770c8e 0xa3424e864498f3)) (q (w 0x296463dc4e10032 0x15643498c7918ea 0x1b6c5a189251266 0x159c2b18c730b0a) (w 0x1864603805118e2 0x2966473892d02ea 0x7c43fe82130c25 0x1c403388570a52)))))))) (q (q (q (q (q (q (q (w 0x317400c87e70a46 0x191423e849d0b36 0x18643488c6f0566 0x317630c8c7518f6) (w 0x11f441987eb0b35 0xacc35786451062 0x14cc63b86470cea 0x17dc4538c5d1246)) (q (w 0x2d0c36d8c7314b2 0x161c2c28583124a 0x239c63885670ac6 0x1442ac8693125a) (w 0x301c49981750c32 0x18fc52e864480a3 0x24a4028892682eb 0x20c632d870a80a3))) (q (q (w 0x1b62028c69700a1 0x1b9c3954a598dce 0x89411c8c2894bb 0x31761fd8c44980f) (w 0x144373872d0dba 0x301c4304c6f924e 0x192c3fd8c4098e3 0x8c00587e30e82)) (q (w 0x166c2cf84d70abe 0x1f643f38a0f0a26 0x1ff44028857102e 0x14cc241860d1006) (w 0x3106159867089af 0x31ce2cf8b050c19 0x16ac2d8815d0bbd 0x1f163e2846c98eb)))) (q (q (q (w 0x10ec370843318bd 0x210c6228c310dba 0x2fa62fc81110ae 0x177c2a1806d02ae) (w 0x16ac2d8851f0a4e 0x185462f863508fa 0x136c62a868d0d12 0x24dc496847b00a2)) (q (w 0x18342f18a0e98ab 0x215c42387fd0fb6 0x204629988111026 0x211c5e6c2ef1799) (w 0x2cc41188450d2a 0x2024370884f0dfa 0x248430a86170db2 0x19dc364892b11ca))) (q (q (w 0x24cc299892f0c92 0x192440886348167 0x2e0234ac933125e 0x210c3068a570be2) (w 0xb6c34648458ffa 0x6426f871f123a 0x11f42d8815b02a2 0x16cc2ef80b30d2a)) (q (w 0x24a462a89231712 0x11ec274805111ce 0x31bc49b8649125a 0x311226fc92f1266) (w 0x1a34280873107fa 0x315626d8c531703 0x248c24180b30d29 0x24bc0288b4318aa))))) (q (q (q (q (w 0x2494493893709d2 0x11ec49384df1252 0x29ea059cc6f125a 0x170c2e084df85de) (w 0x20b442286af0d6a 0x1a56324892b1242 0x310a422ca4f0df9 0x221253dc2270472)) (q (w 0x16cc2e285ad02a2 0x1afc33482729887 0x13ec2808389168a 0x1b9c52e86dd0e5a) (w 0x2eec27c8b8098ab 0x11ec02888e718aa 0x1842059c0b3125a 0x2e0604785111636))) (q (q (w 0x7040d68c471239 0x157c2ad8bfe988f 0x143c2cd864f0052 0x1f643f386350c76) (w 0x1ff44028857102e 0x120c3068c731006 0x2ce05989268fb3 0x23123f3cc5d0e59)) (q (w 0x191c31a4803887e 0x2ffe0a383a290af 0x30a2059c6ed0165 0x165262ac221046e) (w 0x1443f34c5d825a 0x2ce49380b30dba 0x1a2c344807509c9 0x24bc63189328fcf)))) (q (q (q (w 0x2db41e58c5098bf 0x2cbc4094c51923e 0x24cc62f8a0f1027 0x1f642f8872a965f) (w 0x31be49588e51242 0x1b0263cc1471235 0x120c5074c7b8c8e 0xffc17b82dc98fb)) (q (w 0x320624c85aa98ff 0x1cc261dcc3b0165 0x24b461d847b09f6 0x1b7c344807518fe) (w 0x1440598b150c32 0x196c35f40b391ce 0x30ee57a859a91cf 0x144a63fc08f040d))) (q (q (w 0xefc22a4c8388fa 0x321e1e8870e990b 0xa4a30dc25b0c35 0x95414c429384aa) (w 0x1bde31786f68533 0xdc230fc25b0c3d 0x95c16e437184b2 0xb8612b82e085bb)) (q (w 0xdba16fc25705bd 0x18b4354436f84b2 0x19be315866e8d53 0x19d2338c62b0ce1) (w 0x18ac33946758c56 0x2a9e12c8aa68ce7 0x2f25d1c4491745 0x95414a40bd816a)))))) (q (q (q (q (q (w 0x19563118654852b 0x122a372c6270dc9 0x119426c448b88c6 0xb2e12782ca89b3) (w 0x196232bc6230cad 0x9441af46598c46 0x1586233856086bf 0x1222141c24d0505)) (q (w 0x118c243448988c6 0x185e1298616890f 0x2e4a2b2c1510ac9 0x189c5f74b93880e) (w 0x2d0612d8b4097df 0x2f923f1c4670fc5 0x16e43ec4be584d6 0x1d063a0800a8fb3))) (q (q (w 0x2a3a1c7430015 0x1cf4005473b8e76 0x1cf63bd825e8017 0x97a3bdc77d04bd) (w 0x1e0412f477d8efe 0x97e3c1825e8eff 0x13da236c7c308d9 0x214c39044f78fae)) (q (w 0x1dae42a876a8e43 0x1d5a3b1c8470ec5 0x20143b247579066 0x1d9e3de87668ecb) (w 0x20223b6c7bd0ed9 0x213c3e44781909e 0x1e2642787888f07 0x1dea39dc8510e75)))) (q (q (q (w 0x2104405477b90a2 0x1f0e420881c8f7b 0x1df2005c8410015 0x21043e0477d9082) (w 0x1dfe415877e8f83 0x1d72236c82b08d9 0x1fec3e6475d8ff6 0x1d063fd87408f93)) (q (w 0x1d4a3e2c7fb0f89 0x1ebc3d047538f5e 0x1d0e3d787428f43 0x6212ac2550031) (w 0x96c00c426584ca 0x95e12b801884b7 0x6212cc2590031 0x230c00c426384c6))) (q (q (w 0x1f3648480188f5f 0x623ebc9150031 0x229400c47fb9222 0x202648c8018900b) (w 0x62405c90d0031 0x44139401990be 0x5600a82728023 0x185a00bc01704e5)) (q (w 0x187a139c62108d2 0x9445f746178c52 0x20760388b408c3f 0x1f12415c225182d) (w 0x1f72419c5bd0b6e 0x295a420c52300da 0xeb455348479876 0x540088258875b))))) (q (q (q (q (w 0x21462068450909f 0x114a429c5070d85 0x110c46248558f76 0x22963a0879e90bf) (w 0x230e3808af50b39 0x2eea484c1ad1859 0x160c5ef490d8d42 0x1b6c2c286de9223)) (q (w 0x24665918206922b 0x139a5a0c2071189 0x149428f8bdf80de 0x1cbc18086a897df) (w 0x30ee23e8174982f 0x1aca644c5631901 0x46c2b54c8b967e 0x323e03682de991b))) (q (q (w 0x115451eca3d0e05 0x1afc18e86471923 0x443ee4c938d86 0x1b7264ac015002e) (w 0x144264bc3590ab2 0x3c0e849199232 0x23c29b891883a3 0x2f4e1ac8bd29933)) (q (w 0x31e655e843518f1 0x247264dc49f0fb9 0x1eec2284c9d8e3a 0x230e09d88c2993f) (w 0x24b41ed83e11929 0x3425285249943 0x314c2738ca380de 0x329e50d8450994b)))) (q (q (q (w 0x29ce3578a730a1d 0x1cba654c2051189 0x1a4c3574cab8842 0x230e1e288c2995b) (w 0x1c02657c6970fcd 0x210c5c2c451170a 0x1fbc57987bb1963 0x1dec40d86549967)) (q (w 0x32d603787dc9037 0x2a2e2cf808b1515 0x1bc460bcc170e55 0x11543a486b4996f) (w 0x32ee1cb87309973 0x16c265ec3970ded 0x32f43984cbf8072 0x13ec3444cbd8e56))) (q (q (w 0x330e29486be9983 0x24bc5dd852918dd 0x24b430a86190da2 0x31be0598051126e) (w 0x2f6264ac92d1929 0x109448f8cc58462 0x197c18e82fb192a 0x101c35f86c3114e)) (q (w 0x1cac39685010c06 0xbec64a4cc78d42 0x2eec2808b869993 0x1cc2665c6190da2) (w 0x5d2666c5f11892 0x2c5430c82db1936 0x2cc2b48051125a 0x197c3778c949937))))))) (q (q (q (q (q (q (w 0xb4c5dd86bf170e 0x1a2434584f909f6 0x333e028892d0fce 0x1c0a668c0270915) (w 0x334e1a6864716da 0x16b266ac451123d 0x180c23d4cd782ae 0x229c3988cd98c02)) (q (w 0x311e49681ad188e 0x3176376856318b9 0xbbc1bf82a314f9 0x19243bb87030d6a) (w 0x16245ea4cdb94ae 0x337662a860e97ab 0x221265ecbd51979 0x8dc2284cdf846e))) (q (q (w 0x16ac08a856c99c3 0x197431f4ce38b5e 0x124c31f4ce58926 0x33a624985ae99cf) (w 0x3392675c46f0fcd 0x12ec35f4ced8c32 0x13143604cef897e 0x55c2d74cf18d86)) (q (w 0x1444668850e99e7 0x33d618e845499a3 0x11ea67bc34d0d89 0x18643444cf98d42) (w 0x11bc61d8a0e99f7 0x186434487e709a2 0xdfc3724c3b8a1a 0x158c36c4cfd8e06)))) (q (q (q (w 0x33f437e4cff8dda 0x3406215846099fb 0xd84681c6ef0db5 0x17401187429a0b) (w 0x30a2011c5130a1e 0x1f92614c21b0462 0x167c08185610046 0x1fe42ff41038b36)) (q (w 0x108c00a45ff8f82 0x143c02e84d88847 0x13fc07747f98a26 0x4cc0ab8ca89a0f) (w 0x1ad427a84de9953 0x16ba26fc6490d5e 0x1d144104d0988fa 0x217e42f8b6c9a17))) (q (q (w 0x183a686c7230d7d 0x34462288d0f958a 0x16aa64fcc9f100d 0x2cc2498a490992) (w 0x345617b82dc9a27 0x1abc23e86471491 0x20045798b3f0b36 0x15646054d178ffa)) (q (w 0x167c2ce8a3b08fa 0x295465981470ffe 0x247c5b688c5044e 0x10ec219891b087e) (w 0x12fc3204c0b8c32 0x10ec5b64cb38c8a 0x346e21d891a9a33 0x33c4377866b1991))))) (q (q (q (q (w 0x1a5c5c38aab0e62 0x332629485331266 0x347617c807505bd 0x2e1a68fc40d1989) (w 0x2d62540c6971502 0x1f644974d21812a 0x33243f38c0b0c2a 0x24844958697199a)) (q (w 0x11bc493850d11ca 0x18345278cfc9993 0x348e38b85e10ab6 0x1ffc3998c490c19) (w 0x319457686e10d26 0x20e4691859b108e 0x204431a82730f02 0x302c49784830c92))) (q (q (w 0x2cc66489330a66 0x1c5c49a871f123a 0x1cce493871b1262 0x14346648c6f199d) (w 0x24745a18925126e 0x24c438b89350e3e 0x1832408c9270e36 0x2b2c3ff850f0bc6)) (q (w 0x211e2cd87eb15da 0x24d438f8c0b1239 0x14cc38d89310e2e 0x249c49b88111266) (w 0x24ba605c9251686 0x14cc4238c0b0906 0x1ccc2ac88111266 0x249c5a18925126e)))) (q (q (q (w 0x1b446758cce8e67 0x324a408c697170e 0x1f644628529044e 0x24bc21f891f16da) (w 0x1f9c30a86190866 0x248449586970876 0x302e493850d11ca 0x186461d87230db1)) (q (w 0x135c2698c7c9877 0x1ff458c8c3b125e 0x302c49985330c1a 0x24ac49680b308de) (w 0x249449b88e51242 0x24d438f891d1686 0x249c38d89310e2e 0x1f9a26bc7330be2))) (q (q (w 0x302e30c8cfb09f6 0x1b0c430884319a5 0x14a429a8af31556 0x24bc24188470b36) (w 0x143434b843b1816 0x1c5c49a871f123a 0x30ee493871b1262 0x24bc60586931a2d)) (q (w 0x14cc30688470906 0x135c2ac8c3b1266 0x2d0c49289370a1a 0x1c6c4988717126a) (w 0x135e39985f1124e 0x1cce23e81330b61 0xdc261dc49f0b5d 0x12542d74c498712)))))) (q (q (q (q (q (w 0x2a3424a847a98cb 0x14cc555893298df 0x334e67785aa9993 0x20fc504846b19f9) (w 0xa8c1bf87451052 0x1ad452b870305de 0x20043ff8b3f1476 0xdfe324860d0eee)) (q (w 0x2aaa414cad10409 0x334c68bc4c30992 0xf141d14cd38d2e 0x19e45974d239236) (w 0x24ac1bf87770cf6 0x24bc324853311ca 0x28ec67e46799266 0x137c3e2882f107a))) (q (q (w 0x19241bf85f50be6 0x9cc26987be965f 0x14cc3248b4714e6 0x29ce51f84508f7f) (w 0x229c48f8b6d0436 0x1b842038421082e 0x1a4c5a3c72b0e62 0x335c0ae88c50f7e)) (q (w 0x16ac2d6888508fa 0x2cbc2d985c10b8a 0x24bc49986490a66 0x2cc68984a719a6) (w 0x249c47289211256 0xdfa692c9351262 0x1c5c472892b199a 0x14cc38f891d0e36)))) (q (q (q (w 0x5745a388c49a4f 0x2ebc5e64d2982ae 0x1efc5e6cc5f1412 0x9cc69485af08fa) (w 0x1f14442880d104e 0x16cc2e185c10b8a 0x24bc27486491a4e 0x24b464d805108f6)) (q (w 0x14cc2b189211256 0x135c69288111266 0x24d438d8931126e 0x249c38f891d0e2e) (w 0xd9436d4c5f8a1a 0x3254694c6ef1a4f 0x29243f386650d3e 0x34ae23786190926))) (q (q (w 0x114437f8b930c21 0x10cc48f8c51044e 0x20d456188370f76 0x32a25c9c82f1476) (w 0x7d2304c5e70c12 0x21840e4807b0842 0x84c6148225114e 0x29e456186090c22)) (q (w 0x1a4c3578837106a 0x55c462871f123a 0x5743ee88c5168e 0x24b42d78a8d02ae) (w 0x24d42b4871f123a 0x22142d989270e2e 0x1b443f346098b8a 0x11f43df86930e56))))) (q (q (q (q (w 0x192459785c10c12 0x11bc2538d2b125e 0x2044499853318be 0x2394490892b1a4a) (w 0x247426b89370a1a 0x24c438b89350e3e 0x11ea304c9270e36 0x2cc66785631996)) (q (w 0x1cb2408c697125a 0x1f9c2108b2f8da2 0x11bc2388cd30c0a 0x32a2408c6971022) (w 0x1a540d6821b0ede 0x16bc4428157118a 0x180c2d985c5114e 0x24bc23d837f09d2))) (q (q (w 0x2cc64d80510ac6 0x24dc472892b125a 0x24cc2f889351262 0x1f9c5c98cac8d2b) (w 0xb6c0e484050dae 0x55c54688c50fba 0x16ac2d788850ad2 0x19241bf85b30b8a)) (q (w 0x34ac302892f0842 0x24b434a846f08e2 0x249c49b88e51256 0x24c440889330be2) (w 0x9cc5e6437f926a 0x1efc3e2880d104e 0x19242e185c109d2 0x158c497867908f6)))) (q (q (q (w 0x24ac49680b31936 0x1c7c48e89371242 0x1c5c49a871b1262 0x1f9a34ac9330a66) (w 0x724202872d0da6 0x310a413c42105b6 0x1a4c41387dd0ad2 0x24bc33c85c10f7e)) (q (w 0x129c69584950c0a 0x11f434a846f08e2 0x2044499853306fe 0x24dc28689211256) (w 0x1c6c498871f123a 0x135c4938717126a 0x1f721bfc6090be2 0x1f9a26bc15b02a2))) (q (q (w 0x4c2b54609965e 0x197430e467989ca 0x1a5634b8aab0fce 0x6840d181090261) (w 0x204620f8c948f7f 0x324a413c71b124d 0x1d1441f48e58d2e 0xdfe1bf8928965f)) (q (w 0x2c2a5a3c1631875 0xa4a5c9c7f90fa2 0x1a843954bcd807e 0x19045e6863e9853) (w 0x310e34c8688979b 0x3482628c66708f5 0x172423d4c5f8a56 0x198431f45c98b9a))))))))) (q (q (q (q (q (q (q (q (w 0x32a63308ce69937 0x32b631f84bd18ed 0x332e2ea85d308f5 0x333e2c485011421) (w 0x3252673c2b51929 0x31843984d21871e 0x34ae21587309a4b 0x34b634f841f0e61)) (q (w 0x34be379841b0e5d 0x24ca698c7870505 0x34ce32386670d5e 0x1c3a69ac6470c71) (w 0x10bc3984d37879e 0x1c4269dc69f1a73 0xad43884d3d87aa 0x34fe34b86690d82))) (q (q (w 0x247a6a0c04b0341 0x4ec48d4cdf99be 0x3516294874a9a87 0x351e216842f1929) (w 0x1cba623cc471189 0x17c42fb88a71a8e 0x17dc69d88a69a93 0x14a46644d3b8be2)) (q (w 0x352e29486c49993 0x353649a8717124d 0x12f465685a30165 0x34da656ca490c32) (w 0x319c5e64d378dd6 0x1446058a5c9a9f 0xc043974d518cc2 0x35565ee86109aa7)))) (q (q (q (w 0x229c2148231123d 0x355e1c78d47192a 0x11ea6acc1370409 0xd9436e4d5b8a02) (w 0x10ec5eb4d5d8dd6 0x247420b891f08a2 0x183c40387bb0e3e 0x180c20388a70456)) (q (w 0x297439689270be2 0x17242e8869d110a 0x1b9c2d98929125a 0x18d25ebcd4d06fe) (w 0x1b6c3f5861514d6 0x15ac241811b0b36 0x2cc49785590b02 0x143432384c91aa2))) (q (q (w 0x357e49286e70b66 0x175444283691a85 0x31cc2ac80b30dba 0x1c7c423891d0bc2) (w 0x332449784830b66 0x24a42868d5f195a 0x24946a6837f0dce 0x24c2423c92717ae)) (q (w 0x211e4238bd78e36 0x2bcc1d18c970b39 0x31ce22887b1120e 0x337a423c847124d) (w 0x325e64a8ca107ba 0x200a650c08301d9 0x1a6c6734803844e 0x1812656c6bf0d8a))))) (q (q (q (q (w 0x1b9c52e872d0842 0x1abc64b8d549993 0x11c466486930d3e 0x24746a88bcb08de) (w 0x249c38d871f1262 0x1c3c5f38929125a 0x1aac373870b0c8e 0x211c494850d0a66)) (q (w 0x1cb266fc37f1a9a 0xe3c4084ce78d46 0x24c448e86970e5a 0x2f9c493871b0e3e) (w 0x353442386e70e1e 0x1a8452e481186fe 0x209c4984d4388f6 0x337c4088932904f))) (q (q (w 0x1cbc1808d209023 0x1c3c40885f114ba 0x353442386e717ce 0x323436d437f86fe) (w 0x186465448118db2 0x32363c0873c908f 0x18fa654c2b90ce1 0x12f46294cdf8932)) (q (w 0x2f45a04d218a3e 0x136c23d4b418116 0x357e17c82dc9aa3 0x29b624d8a6d0b5d) (w 0x11ec6b0c6f11795 0x35862388d609ac7 0x359605680a70fb9 0x355c6b3c69f0e59)))) (q (q (q (w 0x16ec66e4c97992e 0x32de65b847a99bb 0x2b545368cb50a49 0x8244624cb58932) (w 0x35a65ee86b29aaf 0x126465a81150b5d 0x7041054cb59902 0x31e42198a79123a)) (q (w 0x166c48f88c50fde 0x11f40458a7b015e 0x355a6b5c51f0a46 0x355e0458133041e) (w 0x338a6b6c585170d 0x148a6b7c471091a 0x13843488d7180da 0x16bc26b88849ae7))) (q (q (w 0x310a26bc5b30b8a 0x29b43ee4c4389b6 0x35ac6384d759ae6 0x29ec62c829298e3) (w 0x18fc29282b3006e 0x293c3074c598c8a 0x35ae2388604949f 0x35de19683310e89)) (q (w 0x2ca6bcc1470411 0x159c23d4d7b891a 0x127424787dd0166 0xdc1494d7d925a) (w 0x11ec26d8cfa9aff 0x24b44238cff00a2 0x34cc38548478c32 0x34ce34980510b9a)))))) (q (q (q (q (q (w 0x1b7426d856917c9 0x107c1fd868d192a 0x29743968bf50836 0x355c2924be58dce) (w 0x173424685290b5e 0x89c5f280511a66 0x10cc21f891f118a 0x1b9c493871f123a)) (q (w 0x30ba5f2c37f1246 0x246c4628147044e 0x10cc21d843f123e 0x249c5fac71f123a) (w 0x2cfc5f28c2f924a 0x1ff44008a7915e6 0x2f9c64b4be5900e 0x136c6384c978e1e))) (q (q (w 0x2cc23d89270ab2 0x17442ea85d3124a 0x31542948885192e 0x24b45f2860f0c1a) (w 0x2f96373837f1246 0x209a638cd5714e1 0x24a46a6893717ca 0x10cc401891e97cb)) (q (w 0x325e38e891d1007 0x35d2699c4fb1769 0x5d42b484c50992 0x24b430c8d131492) (w 0x35d64138d138932 0x248c6a68be50df2 0x2bcc5fa4d8186fe 0x249440387fd14f2)))) (q (q (q (w 0x14426d868897eb 0x35cc62c848f1afa 0x2fd4307860d0a52 0x2f5c1bf89230c32) (w 0x35344948d81124e 0x24742198d1897eb 0x1ffc51d871f0e06 0x31164018c4498b3)) (q (w 0x24bc3248c590c1e 0x24c262cc9271266 0x2fd462c4d198e3a 0x148a5f2c92917ca) (w 0x12fc28f4bf58116 0x3606270852298b3 0x16b26c1cd650fba 0x21826c2c56902c2))) (q (q (w 0x14a429e8a6d1b06 0x35ee6bd85aa9b0f 0x151c29284911b05 0x160c52e4d899aca) (w 0x211c60180511022 0x362e37386610c32 0x1a7c3408d271929 0x249c38f891d1992)) (q (w 0x11bc25f84c50a3e 0x24b46c58d611796 0x1c2c5f3837f1246 0x2f942d98d4d0dce) (w 0x2d0a693c827126e 0xdfc49186f91aea 0x28c626d8a309aeb 0x24b46c48d6508f6))))) (q (q (q (q (w 0x285411c8d549b13 0x10cc48f8d8910c2 0x249c6c3871f123a 0x248c6bd85630ad2) (w 0xac2434a1586fe 0x2854413402b8c6e 0x1be45a18d75125e 0x24cc5f285b31a4e)) (q (w 0x1afa50acd4d1252 0x150432d8ad509fa 0x349e26d851e97cb 0x21025b7c54116dd) (w 0x11ec346854114da 0x15a42b1892d00a2 0x15145dc48419af6 0x35d62b485ac9773))) (q (q (w 0x361e23784db18a5 0x1c2c38886eb1959 0x199c2708840995b 0x15a45368cad0fba) (w 0x35ec2b18b6f1af6 0x41439b4841925a 0x2f6448f4cad8e7a 0x1cb418e840708b2)) (q (w 0x15043508c550d86 0x24b42e885c9110a 0x186c4084d898b66 0x331e23a8cc71b0e) (w 0x1a5c68b8bd508f5 0x363651a88069b17 0x116c62a8cdd123e 0x1c3418e8885076e)))) (q (q (q (w 0x31563338b3d0baa 0x1c3466ec2b50d89 0xe2430d8c950cb6 0x1cbc36e86d90d46) (w 0x11ec2c4858117aa 0x16cc4968cc71b16 0x33526c7c6e71b12 0x1eec38683b708ae)) (q (w 0x201c60386b7080e 0x18344308a5d0e5e 0x363c2948549199e 0x16cc6c4892518aa) (w 0xdfc49186e7125a 0x209e420882688af 0x2ca420c37f1246 0x139c62acb870b06))) (q (q (w 0x331c629847b1946 0x2442629c6e7125a 0x11ec52e8c550c36 0x20c44968541189a) (w 0x3156373870b0cce 0x199c418884118a5 0x115c62a86e70e16 0x1cb2420c37f1246)) (q (w 0x325435186c305f6 0x24942dd888507ba 0x2f9c62a8841104e 0x24dc37384570e1e) (w 0x248c50a8d4d1252 0xdc322445786fe 0x2f7c29247dd8fba 0x2ca413c49915aa))))))) (q (q (q (q (q (q (w 0x2106496847b0ac6 0x2f7e23784750bad 0x320465a856316dd 0x12345f74c53925a) (w 0x1492651c46f18ab 0x11ec6be85670fba 0x24b430c8c431ae6 0xe241b747dd8166)) (q (w 0x31e45458208996b 0x346c48e4a8b957a 0x82449381c1028e 0x2af6292808b040e) (w 0x2f45a086a1188d 0x158c2b4847b124e 0x201c53c8d570b62 0x147c03784d70c1e))) (q (q (w 0xdfc491892d0a4a 0x186c67f847a817b 0x12645dd80510d42 0xdfc491892d017a) (w 0x348c44240bd8df2 0x306c52581330762 0x1b7430d83591902 0x1bb42b18cff01be)) (q (w 0x184423d8841100e 0x24b405e85290a82 0x2eea05ec37f1246 0x1f7649686970fba) (w 0x2bcc4038a79185d 0x2f45a1860f0ffa 0x1f7468c40bd8df2 0x301c48e88610a92)))) (q (q (q (w 0x248c37c80bd1006 0x362c5f740bd86fe 0x201c53c8d570b5e 0x147c03784d70c1e) (w 0x11bc496848d0a4a 0xdfc49180bd0a8a 0x239455e885e89af 0x1f7648f837f1246)) (q (w 0x2fba401c43b1939 0x2bcc545846f0fba 0x183c4038a790ffa 0x1be45a180bd0a8a) (w 0xdfc49184d7124a 0x11544018b6c8fbb 0x2aac59a8931063a 0x1f7424784bf0922))) (q (q (w 0x29e45798a8b123e 0x183c40387fd0f76 0x24b426b89251686 0x2f42a284710df2) (w 0x33c226bc37f1246 0x2fbc1a687dd8d2e 0x11bc2928a7b123e 0x325c49848038a8a)) (q (w 0x218440184bf1556 0x2f42a284d7180e 0xdfc4918a1508ae 0x2f1205ecd4d1252) (w 0x1f1441e445789f6 0x200e5ee861289af 0x11f45ab48418d5e 0xa4424e864290bf))))) (q (q (q (q (w 0x247e2c0856c91cb 0x12642d781151901 0x360c6b28b4c9263 0x1a2c27082dc942b) (w 0x1a5c69d8ccd0d12 0x181c2e184de94f7 0x18fc26481749517 0x21164228612957b)) (q (w 0x2d0633183e30e21 0x11ea5a6c48f1935 0x211c6894b578a06 0x23140a38bf8908f) (w 0x247421d843f1236 0x2db62f085e70e3e 0x186452e8b4d00a1 0x211c5b6892480a3))) (q (q (w 0xdfc491861914f6 0x35344948927017a 0x12346388be8980f 0x24b40598d7b08e2) (w 0x29ec3688b86985f 0x2854430853d1266 0x14a42f88c2f0ad2 0x295c06d884d14f2)) (q (w 0x1a4c34b89371266 0x312c66686e10dce 0x1c7c5b6891d124a 0x2f4494837f1246) (w 0x2aaa06dc92f1a9a 0x351c059866b0a8a 0x1a5c5c387310da2 0x17dc45385f114f6)))) (q (q (q (w 0x249c60380da8167 0x1a8452e8bba81b7 0x186c67f8ca308f6 0x249c06d8bd690c3) (w 0x1444238b4281b7 0x17c46a680db17ae 0xdfc4918929017a 0x2f9c6a44051924e)) (q (w 0x314c02848478dce 0x249c2d988471686 0x24a406d80bd1a9a 0x18d2028c37f1246) (w 0x20b450c802b8056 0x170c2dc8a8b04e6 0xdfc499871b0c92 0x1e044978d4d0d92))) (q (q (w 0x24842e18b0b0f06 0x24a42fa85f31256 0x2dbc430491d817a 0x221462e891d0166) (w 0x24dc5a185c500a2 0xdfc491892d108e 0x17dc4538d4d0be2 0x16cc49480bd124e)) (q (w 0x2f7435a405181b6 0x2f629e8bdb0167 0x14206dca4b19e5 0x1464938929188a) (w 0xdfe24685690b55 0x2fba423c48d0b55 0x218623784bd1a2e 0x1c32442c6f30e1d)))))) (q (q (q (q (q (w 0x1bcc38648a78b16 0x24a609b8c04923b 0x1afa495c6ef0e59 0x2f6a496c47b0a0e) (w 0x5d2497c53d1ad2 0x2c2437f41758c32 0xec08a8254926f 0x29ee24d85ae942b)) (q (w 0x2a2e39e87890595 0xbb4279857906f9 0x76e0ed81d90546 0x16ba176c3cb12a5) (w 0x1a421becb191906 0x160453844f38c32 0x2f0424d85af1687 0x17141e58d1096db))) (q (q (w 0x301e3c7830c97af 0x30be0dc81bd0e85 0x31160dd81bf0e81 0x97a592c54b1649) (w 0x28ca623c31f0646 0x544754a3389b6 0x312e0088949002e 0x314e2c585810db1)) (q (w 0x2dc2934c718c32 0x320e2c0856a98f3 0x1cba64bcb0514a9 0x4e45954c9b885a) (w 0x327614386409657 0x1442597cb2f0dc9 0x11c42ee4b1b9636 0x135c67e45db8bb6)))) (q (q (q (w 0x17764a48c4a89af 0x312e21081c703e5 0x324619486491921 0x298e3818a630c71) (w 0x328e0fa810b03f1 0x3dc15f84cd00a9 0xbec17f873080ab 0x3336264847a998f)) (q (w 0x33561b286eb0db5 0x81a679c2fb0d85 0x20f43724d11835a 0x13b43574d1386f2) (w 0x205c3ef852d0a1e 0x2252276ca19105a 0x34661df8b090ba2 0x148268dc22f1145))) (q (q (w 0x1492691c49b015a 0x147a69dc49b015a 0xe341b84d478a8a 0x16ac50a85ae9a93) (w 0x191c13a8b669a9b 0x18ea6abc63f0c8a 0x1e5c1874815902a 0x154627c85508f2f)) (q (w 0x16ba572cae508a9 0x58c482491f923e 0x35a608982589acb 0x1b7c36c838d06dd) (w 0x2abe55785249af7 0x16b46bec4bd0945 0xb9c5ad4d838b62 0x2b961df8ae49b13))))) (q (q (q (q (w 0x18fc32282b30525 0x364611b88929b1f 0x16ba68ccd191289 0x364e24d8bc10b02) (w 0x363a6cac0b91691 0x357c3444d978926 0x13243214d5f8d22 0x22440af88829b33)) (q (w 0x367624c86449b37 0x363a6cfc49308f5 0x141c3024da18932 0x21926d1c72f0e5a) (w 0x2cec4f84da58656 0x36a63c4873c9b4f 0x27826d5c32915c9 0x2786314862b19be))) (q (q (w 0x306a642c3291909 0x2abe24c8bb1155e 0x337e2c085a314e1 0x2d6a3c7c78f0615) (w 0x190a310c4690c42 0x12fc2d74dad9532 0x241c1d04daf8992 0xe245c84db18f62)) (q (w 0x16b401c8d7c9723 0x16cc6844d7d8b62 0xdc01c86449a13 0x11bc3298c549b67) (w 0x34009816c98ab 0x36de13e89d49b6b 0x229a5cbc491172d 0x19045e68d4f055e)))) (q (q (q (w 0x36662478d98914f 0x7626dcc4bd0949 0x1afa090c1b10242 0x1a7c42741b18cce) (w 0xe1c31584030d16 0x1c3c5f3870b154e 0x18b42e488109b77 0x1b9c36d84030d16)) (q (w 0x9c4666870c9b7b 0x36ec6de836f154e 0x1b9c36d86d90236 0x1a3c1ff836e999b) (w 0x1cac39684fb0712 0x107c39643ff8d3a 0xe1c315884f0d3e 0x1c3c5f3870b154e))) (q (q (w 0x1a3c6298ccc8d1f 0x1b6c36c811b07fe 0x13f434843ff8dce 0x27c42e468f8d16) (w 0x2344354ccd8122 0x21026ddcccd119e 0x36dc4a248418a66 0x14cc58d86129b6f)) (q (w 0x36f60a3859c9637 0x219a6dfc08501ed 0x37064bb88cb044a 0x37026e1c1371665) (w 0x371610980f71526 0x14426e3c1471809 0xca44b84dc98a66 0x372e35786b10a66)))))))) (q (q (q (q (q (q (q (w 0x31f458fcb1f0fb5 0x27c4654c7d8906 0x443eb4dcd92e2 0x23ba6e7c9ed002a) (w 0x37464b180150022 0x37421bec37d0ff9 0x17c43984dd1802e 0x4400a87ae9ba7)) (q (w 0x375646c801711b2 0x375e396858f0ded 0x4400a801711e5 0x293c3804dd992f6) (w 0xe1c1d583e69bb7 0x32cc2504ddd855e 0x378630c86449bbf 0x378e4be848312e5))) (q (q (w 0x34b26f2c6190c81 0x375e20f869f1bae 0x1bda6f3c5830ad5 0x354c3954b9b9736) (w 0x37a634f868a9aa7 0x14f44d44deb859e 0x17144494ded8a6a 0x14f45284def939e)) (q (w 0x17dc4554df1846a 0x1a4c6e94df392be 0x37de58c85109beb 0x360a6fcc6970d81) (w 0xf840084dfb8ad2 0x1b9c3964dfd87b6 0x3806241893e9bff 0x3b407a85050111)))) (q (q (q (w 0x1cbc28386a89c07 0x8d44974e058e5a 0x1eac0b44e078b8a 0x2943d74e098b5a) (w 0x1adc2a74e0b8156 0x356a706c503098a 0x13246204d5b8b1e 0x112620c70d0e1e)) (q (w 0x1552010c4b70042 0x1b0225bc55308de 0x2b43d74553856a 0x14cc3084555814e) (w 0x384632486b09c1f 0x12ec59b4e138652 0x385633586410c7e 0x385e1a2834b1ba9))) (q (q (w 0x66a70cc6d30c39 0x1c5c4694e1b809a 0xab42304e1d91c2 0x245423d4e1f855e) (w 0x1a5c65d8b869c43 0x1cb46ad87309977 0x388e32d86c09ab7 0x234a712c6a319e5)) (q (w 0x1cb2713c8c90e3e 0x2372714c6f30836 0x1a5c715c8d30e36 0xad43634e2d9c52) (w 0x1c4439185528d8f 0x3372717c66917ce 0x23646678cdd8cd2 0x38c4686870c9c63))))) (q (q (q (q (w 0x19a446c8e2f199e 0x2b0c6a586129a1b 0x220411b84510f72 0xf8c15a84071196) (w 0x1c3439783b707c2 0x23726a5c5b30cd2 0x38be47086970e2a 0x1ee45618cc30c25)) (q (w 0x114c18e86c09987 0x108445182311986 0x16cc7178731080e 0x34346a586e70cd2) (w 0x330c21988ca9987 0x1c544704cc391aa 0x34fc5f388dd0dce 0x330e7168dd51986))) (q (q (w 0x389a686c6970e59 0x153423d4cc39986 0x38b618e8a349a97 0x15b4671800f0945) (w 0x338e2e48c828adb 0x31a630c8c6907fd 0x1c2415e84c90ce9 0x132425e8a488e13)) (q (w 0x1b7c6188e269c5f 0x33ea718c6190d1e 0x2322719c4db0d3a 0x13843488c310e3e) (w 0x24542b388d30f5e 0x19d45e64c318c32 0x30e2167c267059e 0x123c719847b1862)))) (q (q (q (w 0x30c630c88d9093a 0x1d46188e3109c9 0x375261cc00f0236 0x197c39886c305f6) (w 0x99c22082dc9c63 0x1bbc1b78e310cea 0x139423a84f91022 0x127c63b86851816)) (q (w 0x1d461c87af092e 0x30e620186191862 0x38c6250800f0ad5 0x38ce24f85690f5d) (w 0x24547198ceb1c61 0x1a1403a8c390dbe 0xc3a61ccc310c32 0x33345068515159a))) (q (q (w 0x1a41b780f10866 0x1394268801316ee 0xab41458287118a 0x1a5c34f88df1baa) (w 0x19e436c86df071a 0x124c2608cb304ea 0x233c23e84710976 0x30e4347868b1862)) (q (w 0x33fc25046798c32 0x19e423d84e5001a 0x186446c8c390d1e 0x186467f46799862) (w 0x19e467d88d918c2 0x14c429684d6959b 0x2bcc59f88430d5e 0x22042df859b0fd6)))))) (q (q (q (q (q (w 0xaf42ac8587033e 0x1bb446f86750db2 0x31842b78c710d2e 0x12843238033007a) (w 0x236456688d118ee 0x186436488d7119a 0x238c61888cf08fa 0x128633c8cfb0d26)) (q (w 0xc2c6dd831d01e1 0x14d446a45318622 0x3c442e8ccd0a26 0x37546828bcc91af) (w 0x1e543ef88d7055a 0xb6403388c50a62 0xbe4467847d16ee 0x19e434882c319f6))) (q (q (w 0x30c426084bf0976 0x18642508cb304ea 0x230e2df88c28a63 0x2854087819f1102) (w 0x357c1b686df0ab2 0xabc1458287118e 0x33ec17c86ef1baa 0x204437086190d22)) (q (w 0x32cc46885310f5e 0x12f424984970982 0x238c33c84a108e2 0x2aa458a42878c32) (w 0xd846368dd50d3e 0x186437383ff0db6 0x34146ea4287850e 0x3416c82d51b1e)))) (q (q (q (w 0x292430c86450566 0xa3c16e42d5850e 0x1b6c08d83650f5e 0x191413686ef0db2) (w 0xb5616a82870c32 0xb546ea82d31c4d 0x292430c86450566 0xd9471342d5850e)) (q (w 0x1a7c6ea86ef0db6 0xa1c52486450566 0xa1e30c82d50d16 0x1cd216ac3b30b5d) (w 0x221a1d9ccd9085e 0x225224bc9530b7e 0x2772250c5b90b7e 0x128625088a10b76))) (q (q (w 0x26fc4d885c51121 0x16ec4cd45318942 0x12fc5c44679911e 0x29ac31b47358b56) (w 0x227c2dd89da918b 0x194285808691af 0x28560f981f90e62 0x284a143c28711c1)) (q (w 0x3562566c46f09ce 0x5c4054c31842a 0xf6c4f28dfd002a 0x110c4644c3987c2) (w 0x8e446a4c6d8876 0x326a549ca9310ba 0x1c7c4a14c778dde 0x1a743984c9b9272))))) (q (q (q (q (w 0x253c299893e999b 0x3566281873099d7 0x24fa6eac58b0e5d 0x246c04f8bed0a86) (w 0x35566aa86b49237 0x24fa6fec12b0345 0x1bd423d4e31813e 0x2ef2719c5030e5e)) (q (w 0x333c6ad872f0a06 0x8c45644bbd8986 0x332c1ee8dfc9c6b 0x11bc23a85d89c6f) (w 0x2a4e5498dc09c73 0x1552010c2a10041 0x5c42742a1815e 0x213e3658d128aab))) (q (q (w 0x20720d8c5450361 0x172c62e481d8c52 0x2186261886098bb 0x1882689c4491a31) (w 0x9b46eb462184a6 0x11e623c8d609a33 0x31026b0c1fb1b89 0x9bc1d94c419676)) (q (w 0x37061388e368767 0x30a6e2c62d1c65 0x5ba060c0c1001a 0x3172061c16b001e) (w 0x17346b7416b8c02 0x1a56237869482df 0x1aa25ebc23717ad 0x91c06146a985f2)))) (q (q (q (w 0x258c6e8423f847e 0x32fe01a8cbe98bb 0xb820e8c00d03a1 0xb86342807505f2) (w 0x13926e8c4830c71 0x18b43f34dd789f2 0x38de31484771c67 0x38ee315862d0d81)) (q (w 0x310271ec6e70e19 0x8ac4564c418dce 0x390640985129c7f 0x390e3208cb30ce9) (w 0x1a2c344807505b9 0x391e22e872c9c8b 0x1f8a685cd0b0cad 0xe5c38647e38902))) (q (q (w 0x21c429b899e872f 0x27dc3248a048a6f 0x5400b88089c93 0x1912404c9f10022) (w 0x138439c4ddf9bbe 0x293c3814739801a 0x392e08881ca949f 0x39363518b9b19cd)) (q (w 0x4400a801704b5 0x5c12a4e4f8c52 0x1eb63bf87ac9ca3 0x2502729c4c50ce1) (w 0x131462c4497892e 0x192437f4c598ce2 0x6a40d387429cab 0x2e6e5cd872c9caf))))))) (q (q (q (q (q (q (w 0x16b42d884bd1769 0x1bc42c4870e9cb3 0x397624188ce9cb7 0x2d9a081c4830205) (w 0x397e1e285bf0276 0x39861e783d51c9d 0x196c6a788a71785 0x353e1f2870e914f)) (q (w 0x366e2cb81631b35 0x225c00a80171105 0x202a441c8970022 0x279400b80150022) (w 0x5c0088256912f 0x5400888f89cc7 0x24fa47cc9a3002e 0x1b024d1c9a504fa))) (q (q (w 0x1b12732c70d0e4a 0x19a4733c711177a 0x399a734c26b0692 0x1b0a733c6f91b4e) (w 0x1bc423d86a11ab6 0x1a8472d847a9cd7 0x199c735872d0e5e 0x399e37c8da71cce)) (q (w 0x39ae39686b90e19 0x18da736ca21061d 0x6ac4594a219442 0x2a461038a910357) (w 0x225a735ce6b1ccd 0x373c12b8b7f0e2a 0x393c00b80150022 0x39ac31786e70de6)))) (q (q (q (w 0x399e73383431cd2 0x317264ac4371929 0x2c4c6e784170e32 0x369c00b8e4f0aaa) (w 0x399c21284290df2 0x399c3348e649b4f 0x1c4a6d3cda70692 0x7040d54e659996)) (q (w 0x399e38f89008357 0x225c38e843318b9 0xf841ed86970d46 0x2dfc61c4e699b4e) (w 0x39ae5898dcf0e2a 0xf84727825904ae 0x39aa737cda707b6 0xf441f68aa705ba))) (q (q (w 0x369c1ed83e11c9e 0x105c3964e6b860e 0x18bc73589631ce3 0xf841ed8e6f0022) (w 0x37e2735ce691b4e 0x373c38a8c391c8e 0x18ac7388aa71626 0x39a473580150c5e)) (q (w 0xf6c1f08e4f07a2 0x117436043d19b4e 0x39a41e880170c56 0x1cb46d383db07c2) (w 0x39a41e880170c5e 0x32546d383e107b6 0xf466d383e107b6 0x339a22ecbc50f55))))) (q (q (q (q (w 0xd0c6d386c10e0a 0xf4673483d10852 0x2f1638c871512cd 0x30e60a381371121) (w 0x16b25e3c27d178d 0x444824c958266 0x21626d3c015002e 0x21a723c22f0456)) (q (w 0x39a60fc81f300ca 0x6de0db81c11145 0x2502735c1ad1155 0x39be61c88870272) (w 0x87610e822110e1 0x373a6d3c9d31b4d 0x9f457f4dcf802e 0x232409b808d1ce7))) (q (q (w 0x39d6444886512ca 0x39de4a9827d13f1 0x296a73cc5490d89 0x145252dce0f013e) (w 0x39f62418e7b813e 0x384a73fc1470749 0x2f4a5c1c3291706 0x1bfc54d86370dc2)) (q (w 0x2f4e51d8acf175e 0x114a6f4c2d31bd1 0x87c2284e818652 0xd6c1d34e83877e) (w 0x5440ad82569d0b 0xf741e781689d0f 0x267a744c013001a 0x27c57f4e8b813e)))) (q (q (q (w 0xc9c0468b329d1b 0x1e863d0883e9d1f 0x3a46317862b0e15 0x28365d28a0d1301) (w 0xd425d2c2b506a1 0x3a4e07980ef056e 0x3a561ee83e311f1 0x2e361df8b8d1909)) (q (w 0x144a74bc1130b59 0x2341034e998906 0x3a7604688d09d37 0x20fa74fc7bb19c1) (w 0xb2a6bbc6e51aee 0x3a86185830f00b6 0x249261ec5c31879 0xeec3a24ea38652))) (q (q (w 0x71c55f4ea58786 0x3aa6659847a9d4f 0x2952755c3d31c9d 0x2b45a44ead8b66) (w 0x3abe58084549693 0x1cda758cdb31bbd 0x1a142914eb3837a 0x3ade26d868c9d6b)) (q (w 0x20c47e4eb98d32 0x3af611389b09d77 0x3afe36f89150ad5 0x37e2760c1430e6d) (w 0x33c466c4ec38cbe 0x1842762c6a30e62 0x2cfc56186b31bea 0x2d726fac7b70f72)))))) (q (q (q (q (q (w 0x1c7c4d74b5d8dc2 0x2dbc3624ec792b6 0x1dbc1fb82049d93 0x1dcc1f78af89d97) (w 0x332c3884af9840a 0x3b3e1df8b8e9d9b 0x1cba768c6e1170d 0x310c4534ed38dce)) (q (w 0x1962453c6191492 0x12b631b863b095a 0x1b0c59e850708f5 0x3b561a68e788cb3) (w 0x3b02759c1b91d65 0x170c3064ec1827a 0x3b663788b6e9daf 0x26f476dc61907fd))) (q (q (w 0xd5c54d4edd9372 0x1b6a1abc27d1c26 0xc741874edf86de 0x26404987409dc3) (w 0x3b96376872e9dc7 0x3aa2773c6970d85 0x2342754c6190dda 0x162432c4ee99cde)) (q (w 0x3bae544830c8cb3 0x1a326efc6191bbd 0x3142776c2f505fe 0x1a9636186c50d4a) (w 0x1a94628c54b1a95 0xd2c1a288fc8d4b 0xe4c1c7872c9a97 0x3bc60a78abe9ddf)))) (q (q (q (w 0x1e1471e84c91951 0x3b4c2648cd89953 0x31aa779c7851c7a 0x18646824c6b857a) (w 0x3aa634e8ea89deb 0x1bfc38185770dc9 0x26e438e895a9def 0x19742a686c49df3)) (q (w 0x327e1db8c9e9df7 0x3bf62ec84bd0c85 0x38125cfccd9173d 0xf346fe4eff8de6) (w 0x2296452835e9e03 0x39e25bcc32716f1 0x1da40e14f038cbe 0x2a2418841c38016))) (q (q (w 0x253a544c2090ed3 0x1682782c5dd0cd2 0x70a783c46308ce 0x4144524f09820a) (w 0xcbc22a425184a2 0x30ac616432f877a 0x16cc5ec48a5828e 0x104e3d684129857)) (q (w 0x104a3d6c5e117f1 0x23455b4f0b86ee 0x3c3e2418b729e1b 0x388a788c04b033d) (w 0x3c32789c30105f6 0x13340294f0d864e 0x21ac29988789e2b 0x6b45fe4ded9bda))))) (q (q (q (q (w 0x3c6604c8c449e2f 0x3c6e1df813b171d 0x1c342c484c90bb1 0x21423d4f1d8e1e) (w 0x38c671888c69e3f 0xbb65b582ed110d 0x2ea65b58ba91115 0x165c737813b1101)) (q (w 0x3c8e04f82089e43 0x398a453c65b114d 0xf743874e63802a 0x3b6c4a64f258de6) (w 0x1b9c4084f2792a2 0x3ade34e8eb69e53 0x2fea795c3291401 0x27f25fdc9090bee))) (q (q (w 0x1a22796c7170e36 0x369a797cc611aa2 0x2c2a798c41f0836 0x3cd60498f339d82) (w 0x3cde1a2834b0aa9 0x275a78bc5f71e2d 0x1c544d54f398e36 0x27b46e74f3b934e)) (q (w 0x267438d89a69b9f 0xc9c0488b62934f 0x3cfe2948ee69e7b 0x3d0643e83c110c5) (w 0x3d0e2298451064e 0x1b127a2cc8b0ee9 0xca462d4f478cd6 0x316c5ee8e0e98b7)))) (q (q (q (w 0x383c5ee8c349e93 0x14cc0598e0e97bb 0x22ec0d689ca8167 0x383c5628a849e97) (w 0xb9c14f84129e9b 0xb9c2094f4f86f6 0x3d4e3498f449ea3 0x3d562fe85fb0f8d)) (q (w 0x3d5e4c5871b1325 0x11443e3840f0e89 0x3d6e3a18f549eb3 0x18e27aeca791a21) (w 0x41c30f4f5f9cda 0x189c31186fc9ec3 0x3d9615686c09ec7 0x250a7b3c65b0e21))) (q (q (w 0x39fa7b4c9af028e 0x179c3d64ae395c6 0x1c6c38b8f268f5b 0x150c04280ee9e4f) (w 0x2b8c22a4f6b9996 0xef47a84f6d844e 0x1eb43074f518772 0x152477347798ef2)) (q (w 0x2640498f088f5b 0x3dbe2fb88bc9e13 0x3cb44e487151399 0x3a9e0e48ea69e5b) (w 0x70a7b8c08303e9 0x49c6254f7380be 0x3dde0e089389eeb 0x3dc27bcc08503e1)))))))))) (q (q (q (q (w 0x4ac0cc4f71885e 0x4ac21681f29ef7 0x3dfe254848a9efb 0x11ea7c0c65f0d89) (w 0xf4c6a04f8382d6 0x3e161c184129a83 0x37fa0a5c75f0295 0x3c0a3afc69f085e)) (q (w 0x71c4824f038696 0x1a743464f878392 0x3e2e01d81a09f13 0x3ba3d2c7a5074d) (w 0x8e442d4f8d80f6 0x185431d4f8f8462 0x1cb4283872e9f23 0x3b5e2978ed69f27))) (q (q (w 0x40e58c8af30205 0x1c0a6e8c27d1ba1 0x66a7cac3c10b72 0x272a7cbc5890b22) (w 0x356a7ccc9fb0e36 0x37e47738697098a 0x3e7666781f09f37 0x26b27cfc41911f9)) (q (w 0x20227d0c93f0782 0x2cb2404c5dd0782 0x3e8e60486e1170e 0x3e961f186630e19) (w 0x3e9e217842d18b9 0x5400880170ff5 0x3eae11888ae9f53 0x270c47f898b14d1)))) (q (q (q (w 0x279c4ca8a689f5b 0xbfc0764a69921e 0x3ec623e8d8e9f5f 0x22b27d9c2b10341) (w 0x107c2aa4fb59572 0x16743f1859e9f6f 0x33f63278cfc8fc7 0x398a7dcc21b1159)) (q (w 0x3ef615c8fbb85ea 0x27f27dfc21b1155 0x2f165e2896b0e3a 0x326626a81ad1931) (w 0x22cc04f821b1521 0x3f064ae899d11a6 0x25944b48e5512d9 0x10a42128e4e9f87))) (q (q (w 0x17dc5688d109f8b 0x86c112885a9f8f 0x27fc38d89ce9f93 0x27cc38d89c693ff) (w 0x3afe2aa8ebe9f97 0x346e7e48d1b10b9 0x3f264ac809f1191 0x3f1a6d2cda512d1)) (w 0x85c45a4fcd8a66 0x2fee10d8bfa9f9f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14647012050793696149510),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(16,1188999232510689289),(17,8296332496021207130562548075782162),(21,886463599420017561080559157320),(39,954875282531164297),(40,1425454),(42,70427603630808318149271692),(89,34155991763780352463994912),(94,34155991763778151360233489),(96,927837191354318991),(97,963870386419859607),(109,8412683683694915084441),(111,3547447),(129,562165413741641321675455296180960576946210),(144,703177750965524787600633831443),(165,118477903405421912725274630),(181,1094492921246490777),(183,1121529362552316105),(186,614091710584585833374241325254),(213,85765866643483),(216,1121528814205788361),(219,711654509138894875),(225,1825580289944514897476308764278790),(230,102265185861787),(231,7822338331537795268742),(232,102265051635847),(237,212523165492200682788326650029407069528578917757329434),(257,240188175866838093827227697166),(270,79167052046361),(287,7896075758342134489233),(296,282270278373146871828672757766),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(313,194621209395299),(321,10847144907794660253702),(323,1058472916629209118),(329,819750800968704134),(330,1035929631336022183),(331,1035923583082487942),(332,1035927981531652230),(336,932325396946477086),(357,10994736881380184383498),(359,5030631863957386563715866889134251),(362,972895730301067431),(366,837765199746654346),(367,1053937981860438154),(368,130305752514731),(374,1116992773347090489),(377,18112759891526742782501742838389424141),(402,13577348635934796931113),(407,11806208971389213605905),(426,1080969475564880016),(427,299615645646426766220475121711),(431,11289920815357093109778),(439,837769598330101906),(440,1089971177462849682),(446,106695673542787255820214286),(447,8966090515553747280019),(458,121508719665298),(459,1121523863249158325),(470,837771247530205330),(473,1099008064873668765),(488,16712081601),(500,1116998273120780440),(501,11806208971939372072977),(511,1121529913650462902),(521,247606446115881701997610811420),(529,68915893012521213693763723),(555,1026942225236975816),(558,68916926151810173283926151),(566,14794739153262386675778),(572,1121528264047395029),(579,12027664488512367419398),(580,12027736546106405347334),(581,12027736550504451858438),(587,9150548930945954291766),(592,136349643120727),(598,891425031574052344718489354278),(603,131955422773392),(619,62476170255734852596722090179832643650),(620,12175328519691929477130),(623,500915750973232424705161973518060919259202),(630,13245271208861257801798),(633,1094503917571096746),(635,124523344331401877609070604),(664,136353804386393),(667,927820695659610193),(671,2028478670243140771177216585777168),(680,941365585442832528),(681,1085497268139139241),(682,1026919683100868776),(688,12470512453668838203410),(690,118211795427475),(694,599232500218713724553526886600),(740,1121521666105204940),(749,136354006220952),(750,819754099772031030),(767,247616118703174372530829410332),(772,73450951463253438006657212),(779,16242262243),(781,15705358563),(782,16242229475),(783,4316799350066922192914),(784,29922832695026112912244742),(809,118211527385238),(810,13282160193960348811304),(811,13282196222757367775272),(812,8892357585753643548848),(823,1117024664621465768),(824,1080992019110232232),(825,1117020816129196200),(826,1117024664621220008),(828,7896134288640320413774),(839,129207784546474),(842,8929309628392195866825),(850,75264524628591469214933137),(852,1080994218401956011),(867,8892393620597372297385),(881,13872496542212319518776),(882,1675403390463148084),(891,1117027414004367540),(900,131957033476281),(912,1837531327244222522),(921,118211593429015),(922,8597218685024632193230),(923,14351864145614343323654),(924,8671005660219421343883),(925,14499438098204019736582),(926,14315123789751604543522),(927,2312442300355490579888528234397714),(928,14942159955973048975366),(929,15089733908562725388294),(930,15089887040847405711394),(931,4340945734233459909459250740641806),(932,3023169),(933,1932097572630560800),(934,3547439),(937,3350793),(939,3481873),(940,3514641),(942,3318037),(943,1121529913650028701),(945,3449113),(946,3514649),(947,3547417),(948,1292558934397468686),(949,3416349),(950,3547421),(951,3383583),(955,34156139369260889183813712),(956,29319808829440770737168406),(957,14499591230488700059682),(958,14647165183078376472610),(959,14794739135668052885538),(960,3187043),(961,3187015),(962,136905506881720),(964,3186987),(967,1445681871819456550),(969,3481903),(971,34155991687194967395319822),(973,3186995),(976,3055923),(977,2892087),(978,16624574905800796888285198),(981,118761685926023),(982,1085496716705530001),(983,711649014735487006),(989,3547457),(990,3252579),(991,534854176828936409132123234440),(992,14647165200672710262850),(993,3252585),(994,14942313105852063088706),(995,15052993570294320398402),(996,3318087),(998,1035908187906162790),(1000,3187019),(1003,1089951383434608754),(1004,1349335297463611990350640413746811213680492578),(1006,132506923376816),(1007,3514703),(1009,465523393786755840861655188370248951742470),(1011,1062978719843991756),(1012,121508115734677),(1014,3514711),(1017,3383643),(1018,3416411),(1020,827043686533867342118183862342),(1021,1080944184179867760),(1025,1661881594719895584),(1026,702641815480746012),(1028,74960116241692341310070841),(1029,1053922586415644778),(1032,1099011914909532372),(1033,2941263),(1034,1400676115538296870),(1037,2271889873848535090615370251567138),(1038,1090000867430719627),(1043,8634116676221453066444),(1044,29319845686869884500394006),(1045,3579064710499651502097),(1048,1121530463808970968),(1049,122408203798455938494070850),(1056,34156139369260888915304480),(1058,36574286156395326617550880),(1059,972895731106570441),(1063,222109201236019),(1064,11806208973589243494429),(1065,1085489020191482032),(1066,1950094376806252576),(1067,1612416766616289350),(1071,113808983597127),(1072,132505715466441),(1089,810742502202212376),(1090,136903694680245),(1099,1053941280395296874),(1106,26296202859679909463449626),(1107,5050921703014810272329389951074478),(1121,4464634531228745654297),(1122,1914087023150120998),(1131,1089954680358510679),(1138,1044962121035997319),(1139,1121528814205984976),(1141,819735405792378934),(1143,837749804301860922),(1145,864771402066083904),(1148,927840490828922958),(1150,963869287847886934),(1152,80273610948698),(1154,80273610948704),(1155,3383607),(1156,86441553801710807428620317),(1158,74962293182703809416765640),(1160,133605831188693),(1162,133605831123122),(1164,24181431311140196295327758),(1165,63173938059685388611739663),(1166,136904768422069),(1167,8929192521607073153170),(1172,16926990841650492131713038),(1173,133606502006965),(1174,72846340947973834312122568),(1175,34156139337730741036646417),(1176,1040450275608486035),(1179,931005870027791519697861410912),(1233,8486430115490425069607),(1235,15705161806),(1264,125908511481958),(1279,16644915320),(1283,783705507583754289),(1284,1639370194860736556),(1285,864786793550454801),(1286,8855301942176215605295),(1287,12322934001327489499206),(1288,1026940026280878284),(1289,113813011112078),(1290,66497856829283426775498896),(1291,11142049619144025038865),(1292,3383655),(1293,2629919),(1294,1445673074652561430),(1295,62871780463815627174445190),(1296,1364647868610920486),(1297,1117019159009239136),(1298,1117019161626460249),(1299,69518842983037269615321177),(1300,3088695),(1301,1117024659184681049),(1302,10551947470165694996502),(1303,6420237140058287759494),(1304,1058459725644046478),(1305,1058459725644292241),(1306,1950094376537817120),(1307,2941215),(1308,1292568830941724704),(1309,3449209),(1310,1445722007819452472),(1311,1445722008624889912),(1312,36574286156377732283760672),(1313,3088753),(1314,837722313356206107),(1315,1117012018828288152),(1316,1094503917638443206),(1317,1026940026482163865),(1318,3383599),(1319,36573843403009611417452576),(1320,299615645461932312132019552281),(1321,36574286124865180886564896),(1322,12986944725439260139551),(1323,13872496542763753201752),(1324,136905506963666),(1325,279803768724178316658479456278),(1326,136905507045596),(1327,1896081971361808440),(1328,34156139369264188121284678),(1329,36573843430029008950460454),(1330,36574286196931022469922886),(1331,16309330098),(1332,594245071879327059109264850984),(1333,3481959),(1334,972895730972352647),(1335,1026940026280878283),(1336,8412692695292820635790),(1337,36574286156377732552261664),(1338,1026937277300465809),(1339,8412670174545636294795),(1340,3547423),(1341,972895730904776839),(1342,269902968788123804504984715298),(1343,11142297321521979711530),(1344,8966203116540420317386),(1345,3023151),(1346,11806425149669892284448),(1347,1080949679992873053),(1348,14206428078128464511811598),(1349,2150183023526277184971203076702218),(1350,8412683683694915035271),(1351,1523819),(1352,10552240204141474078734),(1353,105563720646689),(1354,1020099166546597742856454406176),(1355,1094477525801844870),(1356,932354531118497878),(1357,11437526296992653131814),(1358,3023207),(1359,1950088878576943126),(1360,72846267160992591470190726),(1361,1364608281359892494),(1362,10551974489564368805902),(1363,837771247731761298),(1364,16375980203),(1365,132506923630800),(1366,132506923385002),(1367,8523422700980246069390),(1368,7626978365443625745080110658355225),(1369,1121523864993988761),(1370,136905506832562),(1371,19647258394216945615552526),(1372,103914385440826),(1373,1121530463808848073),(1374,74962256293719262833090758),(1375,963850593868234838),(1376,55314591967526261657600136),(1377,3514721),(1378,2892097),(1379,1445708812874547232),(1380,29319845686888028388589600),(1381,3481935),(1382,1053956125748215946),(1383,3449143),(1384,1292586425543950368),(1385,707150362641645626),(1386,1040449725382910154),(1387,1589806406616612896),(1388,1445681871819423758),(1389,125906967806108),(1390,1396217593001721878),(1391,36574286156372784414244886),(1392,1445722008624758840),(1393,11843201539279130247199),(1394,19647073926779507122053142),(1395,2810167),(1396,1292563883072208918),(1397,1876188),(1398,3449175),(1399,2810143),(1400,26599578080260235488083990),(1401,3383639),(1402,3088727),(1403,2547999),(1404,151046518514938761147261861910),(1405,1292563332980850710),(1406,1891538234929102862),(1407,14508844000472858901004302),(1408,9150548936445525671993),(1409,1117010367546597430),(1410,2892119),(1411,3514655),(1412,1116998272918749241),(1413,14315123807345938333762),(1414,1876156),(1415,1589797059895279630),(1416,7084265876919165763648),(1417,136905506963634),(1418,1094504467595583658),(1419,19647258394225192422604814),(1420,3383631),(1421,34155733468823776722681870),(1422,968388282987126926),(1423,1508763056686546982),(1424,136905507012824),(1425,2744607),(1426,132504909906065),(1427,1085494517078286505),(1428,2941271),(1429,26599578080260235488075790),(1430,1917114),(1431,289712427268365146958739079202),(1432,13208413754460270542886),(1433,19647110820264355939139598),(1434,596757225119620152176533700742),(1435,132505111175335),(1436,74962293209726508034556072),(1437,16711983288),(1438,132505715417264),(1439,3481969),(1440,1121523315305160857),(1441,8412692694743064821902),(1442,129206173802669),(1443,1040450275608092807),(1444,1040445877024596103),(1445,6494024117452704669832),(1446,1121523315976560841),(1447,1116998273120780461),(1448,1035877396009836583),(1449,1035927975893524519),(1450,65289669010057027776749704),(1451,1067478470241165512),(1452,2028448957264014187361744988487686),(1453,2028404384168011861222355525255174),(1454,1693488165703065656),(1455,6862832853051513225232),(1456,13872496542762679066649),(1457,19647258394225192691040270),(1458,936862532081139847),(1459,36573843362457421347078166),(1460,1441255788969918496),(1461,1116976274834137143),(1462,8412683685340961161351),(1463,1085492868750647503),(1464,13872496542762075086873),(1465,13208332681418425950255),(1466,12617425005),(1467,129207784038539),(1468,96718529974000387191210001),(1469,13577312602189237444625),(1470,13872496541113814548536),(1471,132506923581610),(1472,240188175867049786649616834577),(1473,299615645646426766220542205984),(1474,931027631725287513428106608672),(1475,134156593750236),(1476,8486475169637500305608),(1477,7084261359569871495198),(1478,279794095952431733781381193750),(1479,19647258430258388293386262),(1480,14765433011),(1481,454634856505781752285016908601761049657410),(1482,15839494325),(1483,1085481323139809415),(1484,1085497268072218825),(1485,1117025764334076084),(1486,134155184119995),(1487,9187505486533808849053),(1488,7416487435123968778406),(1489,1080959577744744497),(1490,8855301948225745174700),(1491,3023191),(1492,1116998270905163831),(1493,1040445877025054862),(1494,972895730905194646),(1495,3449191),(1496,1040449725315760270),(1497,118211594215559),(1498,1026942225639637192),(1499,8412710711340798976150),(1500,1085485721589465289),(1501,74962293209726508034818248),(1502,125358889902268),(1503,7084401006900703273116),(1504,968389382498336903),(1505,1026940026280837319),(1506,16242262202),(1507,31435871654542306642878486),(1508,7084382990303103352984),(1509,75264635363109006095352008),(1510,8560329705972183711912),(1511,58337054090517623562469515),(1512,1049464071731683532),(1513,8539496118570289373311757392994342),(1514,15839469781),(1515,4464548965583463874585),(1516,29319845722916825407553568),(1517,12987016787981636993041),(1518,34156139369260889183739936),(1519,136354006221005),(1520,12986944727638752886809),(1521,1121530462063894697),(1522,9187564043225576104141),(1523,136905573990569),(1524,118211594494102),(1525,6715263390866586460175),(1526,6715398548333900587023),(1527,1053956675907190982),(1528,16107044923),(1529,8154384215269987958920),(1530,114363102478351),(1531,1292581477406097430),(1532,26599578134303431016529942),(1533,29319808829440772280672285),(1534,29319845722898681519357974),(1535,11437373169657520209951),(1536,127007620407462),(1537,1099011915513651410),(1538,16926990841650492131688462),(1539,1445681871819456526),(1540,36574286084320138514333728),(1541,8966180598543021744334),(1542,1121528813870252208),(1543,1544788004408262688),(1544,29319698144468883111936022),(1545,1292586425275514912),(1546,29319698112917294823981070),(1547,1099010266179010764),(1548,10551803340134145040406),(1549,1040449725517127830),(1550,62871780463815627778539664),(1551,114363102093451),(1552,129207784562893),(1553,1099011914909311159),(1554,29319698112943136233275424),(1555,114363102478471),(1556,134156593627341),(1557,65587804796810836253736992),(1558,10551929453568162258970),(1559,123615100291544634567647238),(1560,10551785325185745502233),(1561,29319698112917294823981078),(1562,13577312604388730871887),(1563,26599578080272879938953242),(1564,963853886832238615),(1565,1040450275608019079),(1566,12987052816778052313120),(1567,1035925232752582790),(1568,9187573055373639614631),(1569,1085496717980852429),(1570,122407096840658888262115334),(1571,122105197422654854925770786),(1572,1089975025887764626),(1573,8117409653533988520083),(1574,9187577559523492823249),(1575,55616491349509745386070151),(1576,1085492868750647441),(1577,133605831155925),(1578,1053960524197863574),(1579,289712427268365160154757873716),(1580,8855486620551492485288),(1581,111225344855148633803726895),(1582,837768498281513018),(1583,1115169303443433507736411460740919381498912774),(1584,1067482319605629128),(1585,13208413754460270772294),(1586,972895730502123655),(1587,1121523315976634537),(1588,9187577560622870356153),(1589,1040455771153162409),(1590,12281397278),(1591,8412683688093364199559),(1592,1094503917571219669),(1593,40546382714877364928629657437309501462),(1594,74961333870937287085834423),(1595,133605428207773),(1596,932356186829086859),(1597,132506990280809),(1598,279805884750272098667825020966),(1599,10551893412126692425745),(1600,1040450275608510671),(1601,119311374639250),(1602,96718234826095207838384153),(1603,1121530462130938039),(1604,8966158070098450620623),(1605,1914091971287842864),(1606,13097638680886774136866),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1610,118761685925911),(1611,12654903332112488210463),(1612,279806791001833856837592784913),(1613,12483739702),(1614,1044962122311000233),(1615,1589872377649922080),(1616,53199119357155448965939336),(1617,8117414157133615882380),(1618,70730646913614396473835720),(1619,1292568831210225696),(1620,9187573055373639614641),(1621,134155184070813),(1622,16616688715106468934918845048620662790),(1623,1085496717980844236),(1624,1020159314553834893220843552800),(1625,127008761258150),(1626,851282596369686674),(1627,75264487762133718606119112),(1628,34155991687204313848217632),(1629,132506923532469),(1630,1117025764334338265),(1631,118211594018951),(1632,1062978719844114637),(1633,1121528809910419486),(1634,29319845722916825407553565),(1635,14765400237),(1636,9187573053173408563387),(1637,1121521666105114777),(1638,129207381893308),(1639,125359158403281),(1640,827042477460455760500823244872),(1641,1085496717242679497),(1642,1121529913046163637),(1643,972895731106177177),(1644,125359158263965),(1645,34349391979108191297809778255867320902750264983586),(1646,1121528812326559913),(1647,8412692696942356586638),(1648,11806353092076122865689),(1649,9187505488733570433170),(1650,1085494518957662409),(1651,134156593365165),(1652,1040450275608436886),(1653,8855364996965891448886),(1654,8966203116541158547657),(1655,132506990485703),(1656,132506990485680),(1657,1085497266528559277),(1658,1441249191900151840),(1659,1085495067505336465),(1660,1085497817626738888),(1661,1094504467595583690),(1662,931043344108455660063375917129),(1663,133605831139541),(1664,869295894964732061),(1665,133605830860978),(1666,133605830877365),(1667,62871706699349633019265160),(1668,118207567044679),(1669,2434149150677748454006948261855266),(1670,134156593750204),(1671,1445708812874612768),(1672,10551947455322220896270),(1673,8006855301971831169081),(1674,851282595832750218),(1675,132506923507913),(1676,1117025764266959021),(1677,711654512695975969),(1678,1067481768171782315),(1679,29319845722916825340444701),(1680,8486479672687237652682),(1681,7933036814230610911367),(1682,8670996656319037505724),(1683,1058460275534569670),(1684,133605830910133),(1685,129757137608861),(1686,129207381745837),(1687,136903963140277),(1688,14462706746241732370438),(1689,1026942225639629000),(1690,1612416766616059942),(1691,1121529912375042229),(1692,129757137445021),(1693,968388282986668167),(1694,1121523865061089449),(1695,1121528814138753193),(1696,65288746528717261354746001),(1697,75264598474123358255087816),(1698,1932159145617358880),(1699,1085481323207401670),(1700,1103514961828012178),(1701,8892294512816187121750),(1702,972895730300936330),(1703,616567892008974100318041473176),(1704,8670996651920655474888),(1705,16376365229),(1706,34155991763780352531103776),(1707,571996609764109550677930729494),(1708,120960306487484),(1709,1062974870412394684),(1710,1121529911972421813),(1711,8670987639222433071242),(1712,62871226962395530910769183),(1713,75264487744119319828201672),(1714,7932816107058786025568),(1715,134156190711981),(1716,98416425255046),(1717,121509726724252),(1718,1085496717578248403),(1719,1089989871509561545),(1720,936862535503929483),(1721,1058470171206344843),(1722,1094493471136465043),(1723,2373324208112046637570627813646370),(1724,10551929453568162258958),(1725,8966135548799832473746),(1726,8486470663288824971407),(1727,819750800968704143),(1728,1058460275534053515),(1729,8486470663288824971398),(1730,1094493471136735379),(1731,8671005660219488985293),(1732,16616688737389691836617105506075492358),(1733,1085496718115152076),(1734,1589806406348177440),(1735,8523413684433464967302),(1736,684600475714592801),(1737,968391031765778567),(1738,1040445877024710791),(1739,69823804979450584575099014),(1740,1040450824827379878),(1741,7932816107608877383704),(1742,1040455773166624934),(1743,8523422700980582056135),(1744,69823804979453883109982342),(1745,134154647208092),(1746,8855274904080005603375),(1747,98967590600800),(1748,11031603344631304355874),(1749,279794095952418218034696757270),(1750,70126220865746935122444374),(1751,128107534688406),(1752,1445686270402904102),(1753,127008760782983),(1754,963870386017198219),(1755,1035927976296177703),(1756,1035947225669755014),(1757,927828394320977935),(1758,12617969311018801094687),(1759,62871706577752443885592712),(1760,75263159357832243644145800),(1761,160949132097932079029763121166),(1762,8744747597768737390773),(1763,26296202859679909463449614),(1764,12322934001327489499150),(1765,911186135677808726171221499951),(1766,7600923336362504347663),(1767,1089970077414260850),(1768,108202698242195238399959087),(1769,15839232093),(1770,120960843423932),(1771,114912791191690),(1772,864790096045736000),(1773,36574286124867380446691360),(1774,1116998273120755879),(1775,73450914551752541345202310),(1776,1094503917571063974),(1777,8486466149785069477952),(1778,1094503917638443174),(1779,121510397894802),(1780,129207784399021),(1781,129207784300717),(1782,1080977169931051089),(1783,1116976276981891161),(1784,36574175471427282584936465),(1785,837755298839748666),(1786,97023233508805795637493792),(1787,1860030631871332366),(1788,132506923630768),(1789,73450730012249808406995078),(1790,65288783476248604570755208),(1791,136905507045564),(1792,7600878270131204579382),(1793,435806883542358030672054009992),(1794,1099010266178748588),(1795,36574175493945280184918033),(1796,65289927304997658451706002),(1797,6457072074813548388382),(1798,130307765969102),(1799,12987016787981905813536),(1800,13577348635934797389872),(1801,111225640025577860217970735),(1802,1085494518957547689),(1803,8892141388778314014750),(1804,134705611301043),(1805,65289410570967669760229521),(1806,16241639454),(1807,869298093518282912),(1808,8966144564796388343986),(1809,1121528814205984944),(1810,132505111339181),(1811,12483543070),(1812,136905036882101),(1813,15704768542),(1814,1950155949793017888),(1815,1094503917571219657),(1816,7600878300365559554063),(1817,1058471821681737932),(1818,29319845686888028388589597),(1819,15772459214),(1820,119311374590104),(1821,16175112368),(1822,136905507012792),(1823,7084252339176946802713),(1824,1616836251993292814),(1825,9150666051479267508390),(1826,8707921672960638042284),(1827,684626314707345437),(1828,9150675058121249792105),(1829,711654513434615946),(1830,9150675064173530349741),(1831,124806650757288),(1832,68915413320611904489603206),(1833,1080992019110305960),(1834,13872496542763753201720),(1835,123615100178952994481725446),(1836,8412710711340798935190),(1837,136904030462136),(1838,7600770183740147687454),(1839,4464580488031405129753),(1840,1121521114201645228),(1841,1026919682631098536),(1842,75264635327079107953885337),(1843,80273610948667),(1844,544755279439118145865691332752),(1845,6862891406993494630427),(1846,1616818657659502606),(1847,963870386016215063),(1848,134156257861819),(1849,255032272593907155633241767950),(1850,38219077798237607464932362195090923552),(1851,9150620988537844391975),(1852,1085495067438088337),(1853,12322780866295170981919),(1854,100949106358957323512569887),(1855,11437373169657520111647),(1856,11806425149670160719904),(1857,11806208974138932191257),(1858,11437247068317056942099),(1859,968367938397724810),(1860,9187311814154826997899),(1861,927794302950825999),(1862,23878056036510077672480790),(1863,19647110815760756311769105),(1864,16711983320),(1865,4868293345967603203088656224075916),(1866,9187406391946964574286),(1867,972895731106341011),(1868,12322888959833724805134),(1869,10551749296938616569873),(1870,7895918079570966880271),(1871,15975317252734481530905),(1872,747805852612901954708832616486),(1873,7895990152011029422129),(1874,123617129618052973334986786),(1875,7896048723000072126550),(1876,74055672636498179599925414),(1877,8375655076012594921625),(1878,12987485162342346924063),(1879,6490985156112635803088851235635232),(1880,8523413693231168536719),(1881,117570471193471488694116358),(1882,8744815151213861757070),(1883,129206509478058),(1884,1085496716705767594),(1885,64684172933940255078326358),(1886,963817603619627039),(1887,601707776203305038068497842322),(1888,117570471175457090184601610),(1889,1085496718316142761),(1890,8892357567608949940381),(1891,14362820694),(1892,8892375604000108175536),(1893,15237276345301798739990),(1894,9187523509178923942041),(1895,19647258425752038678929430),(1896,132506923532405),(1897,136905506914492),(1898,1085495067438227601),(1899,12987052816778924777545),(1900,9187582063122516156623),(1901,1121529913650503862),(1902,75264155630643103404998742),(1903,73753441132027985081565330),(1904,1360184397399375886),(1905,122406174417886809864421391),(1906,133605428469948),(1907,132506923434160),(1908,7896026205551489368087),(1909,1292559484488859662),(1910,129206173704365),(1911,15839207605),(1912,64684283546847403920375894),(1913,9187573048773751275677),(1914,1094503917570941109),(1915,113652751966364216383176756),(1916,128657223270486),(1917,1085494517279621265),(1918,70126220910809327057813656),(1919,9187559541273404022956),(1920,65288746582760457151651976),(1921,1085494517682217105),(1922,75264229273503114548084790),(1923,188022327369750),(1924,14955153735230604675867090717352615951),(1925,247606446115877198397983440924),(1926,19647258389713345988182033),(1927,108202661326189092844003375),(1928,65288783422201560281809041),(1929,1121528813870096557),(1930,1049431081818857606),(1931,29319808829410534100279318),(1932,1002758937318736161087940681743),(1933,26296534923593984359268377),(1934,9187577548526832779416),(1935,8412670170694258139277),(1936,6715326495140123959319),(1937,10551893420373096783894),(1938,136903694655641),(1939,1121523313022820406),(1940,1121529913046384852),(1941,8929305058262517162031),(1942,1982698),(1943,8670996659617572446408),(1944,103916399558752),(1945,16617053857906804222961999335368351754),(1946,136126905203972540194504757103782497804303),(1947,8892357563211104788625),(1948,15704260699),(1949,133056612122702),(1950,23878683284360327426474001),(1951,132506923171921),(1952,9150404794861318774800),(1953,792356585258722879859044245536),(1954,1292595222710714416),(1955,1085481872895901865),(1956,279807093454708262015361998880),(1957,1080949679992332315),(1958,279803768724178326555694850080),(1959,247606446115904219445924741148),(1960,2028401911008532970001525452849180),(1961,1292663392767180848),(1962,123314123386407213708361757),(1963,1916995),(1964,29231147898225489307122973059942490050185186770973),(1965,16617317571321613030285861654378921990),(1966,15975290212992829071374),(1967,31435871654537908059422734),(1968,4316911943906366947368),(1969,206716307021912),(1970,1085497268139008167),(1971,1121528813870317752),(1972,963870381855465495),(1973,41376846295523683989673003941455052936),(1974,240186664156269352916145717279),(1975,8928926755895965884507),(1976,8117346603139205382289),(1977,1825580289944846965891783660290054),(1978,8117409653533988561043),(1979,6863008500583537827867),(1980,66498483964537087903039633),(1981,55617266144289887205113992),(1982,8117382631936224346265),(1983,12027736550505055838214),(1984,1085494517749383337),(1985,73450656225272417412685977),(1986,289708194589033360018655952924),(1987,842259452384034912),(1988,129206375235754),(1989,65288783413198209518993543),(1990,62870046285209169762017416),(1991,702640713217089569),(1992,1612413468081176614),(1993,16376242364),(1994,113643491624268673533354039),(1995,8154420235271450837128),(1996,16108044400),(1997,1085496718114914480),(1998,564566249851307184059699069068),(1999,64684505060910222651138134),(2000,9150512902143969075257),(2001,4888605464316853259990842873413664),(2002,1121530463137374361),(2003,851282595429982266),(2004,8855464075063215849584),(2005,7600761173241754034209),(2006,27203930336646697224339496),(2007,71635238106271946609098888),(2008,8523413675636834746439),(2009,65288783422209257534333078),(2010,864795036599402524),(2011,8412566580757546819752),(2012,7084252339176946802719),(2013,1026919682966642856),(2014,1049464069583937707),(2015,6862891410292029530143),(2016,708163969013848120574291427375),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,29319808793381737081315342),(2020,7600896314764337471503),(2021,15705358438),(2022,279803768687284820264656019470),(2023,702614320642777105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26027e8cf1d0e5d 0x25aa7e9c89d046e 0x222a4b5c7170e3e 0x27327eac2270442) (w 0x3f5e4b5895d0e32 0x3f6611382371101 0x3f6e449871f1111 0x3f764498717113d)) (q (w 0x1de609c85bb0ef1 0x3afe00b8e4f1d7d 0x5c00a80111201 0x88410d887e9fbf) (w 0x220411588a29fc3 0x27a47d44fe19fc2 0x3ea624189f493d3 0x3f8e44785c51359))) (q (q (w 0x3f7a7e6c09f1f99 0x17144b64fdf938a 0x22161e788849fcb 0x391c43f823510b5) (w 0x13cc17c8cfa90b7 0x391e7f2888890ff 0x3f9611282351101 0x3f9442e822110b1)) (q (w 0x2674048886e9fcb 0x3f9c195830e9fcf 0x22ea7f3c9cb10de 0x11827f4c89d0456) (w 0x2c4a122c2450682 0x19b42ec4feb8aaa 0x3fb671e878518a6 0x3912595c4831655)))) (q (q (q (w 0x27c5954fef8d2e 0xc1422f81f89657 0x1da22fc42700fe 0x109c1224ff189f6) (w 0x3fce33482c0848b 0x209c56a84fd0d85 0x1b5c55e85ae9feb 0x18c460d849913c2)) (q (w 0x109c03f81f693c3 0x219222fc45f00e2 0x814046886f0382 0x11d42ef4ff78412) (w 0x108e21384229ff3 0x109e4d5853510f5 0x7ca58dc09f1635 0x18ac31f4ffb880e))) (q (q (w 0x1ff429a8df68c7f 0x3ff624c85ae9bef 0x356a7ffc2db0d21 0x4472850018ca6) (w 0x7044ce4e51802a 0x824102809f1f92 0x359e2148d66a007 0x40164ac871f1339)) (q (w 0x280c4e78fcd117d 0x2fc44b44fcd935a 0x16c425e85dea00f 0x126453845df8b5a) (w 0x37ce6f9895ca013 0xd4a805c4cf08f5 0x108c230500d85fe 0x6b44ae500f8486))))) (q (q (q (q (w 0x2dee3248b7aa023 0x22ca05ec32b0179 0xc32809cc19145a 0x16ec4dd4aa39546) (w 0xc1c5065015913a 0x366e0ab8d9a941b 0x3e9a790c39d1e41 0x38ec59c4fa78842)) (q (w 0x342e3118d0a9673 0x3aa2726c26d1c99 0x88c7864ea98c5e 0x3a3e1118e8e9e1b) (w 0x2cd264cc2171931 0x9bc3524b359c76 0x3b161378ec48d4b 0x196226bcf6309ad))) (q (q (w 0xd1435246599c76 0x3c5e10d8f168d4b 0x3b127e3c21b1f8d 0x14d42884ec5885e) (w 0x32fc01c891ea02f 0x406670889ca923f 0x21ba80dc2f91cc5 0x2dec4e5501d8a7a)) (q (w 0x407e4e3886f139e 0x222272ece5d11b5 0x21ba810c89b0e3a 0x3a62811c8650e3e) (w 0x85c68850259596 0x409e08a86de842f 0x257a783cf071311 0x22624adc95b0b72)))) (q (q (q (w 0x2352814c9b70b7e 0x346e68d88711f9e 0x293e4b68a4f12bd 0x148a10ac2151169) (w 0x273a18ac68d062a 0x1c7c4e34fcfa032 0x155436d501992ca 0x359c3968e4f0c5a)) (q (w 0x26ec2dc89d8a057 0x256c4b6502d9406 0x257c38e89d6a05f 0x40ce1128bdaa063) (w 0x324281ac47d18c5 0x3f6446550378796 0x1ec12450399faa 0xa5a81dc0f501e2))) (q (q (w 0x8d443342978562 0x255411b8888846b 0x5742cf8ec6a07b 0x29c39c503f8266) (w 0x410e38d8974a083 0x8221e9c3d31e21 0x14cc04f8a950ede 0x2c6454a4f118652)) (q (w 0x4116299809f0a26 0x411e4d587171339 0x114a778c15d1de1 0xf2c7ed478f8f1e) (w 0x1c7c4ba50499922 0x1c7c6f7504b92aa 0x412c80c90491c8e 0x413621d8051086a)))))) (q (q (q (q (q (w 0x413e81190411659 0x2f47138f11200a 0x412c2dc90190c92 0x41340aa815d1d8e) (w 0x10ec02884350266 0x200e40186b482ab 0x4014788c0a71b01 0x2cb440185290a66)) (q (w 0x192419480bd2046 0x14f47889022a09b 0x3182828cb2d0a52 0x318c30a86890c5a) (w 0x12348288a951432 0x3186596847d09c2 0x158c63090452009 0x16bc23e8fd71c4e))) (q (q (w 0x16cc2dc8ec70b5a 0x412c80c8329209a 0x5542218051086a 0x110c71341558876) (w 0x41168258c61844e 0x25fa11ac2351115 0x41140aa504d8e3a 0x412a0aac43b086a)) (q (w 0x23ba822c43b086a 0x3b8c1874e679cce 0x1044403825f0e9a 0x37cc455860f17b2) (w 0x4146476895712c2 0x414e09382410331 0x1e3c2fd82c51f59 0x1c7c459840d1a3e)))) (q (q (q (w 0x9d414b905320a2 0x3e41b5814f076a 0x3f5c8118fdb1cce 0x14e429d80511c4e) (w 0xedc1e583c9078e 0xca464880bd1006 0x2f602884430c92 0x3b1c7eb8d851ccd)) (q (w 0x406405e85b30b72 0x318482281550876 0x3b1a05ec43b208a 0x5562d985b90b5a) (w 0x401a14bcfb91195 0x2f605e82c58876 0x40122fdc04b0029 0x167c04584830e72))) (q (q (w 0x1ff453c8af30412 0x318680c8b2d100e 0x7ba6c2c5630db9 0x110405e4fb98482) (w 0x8c411388a2817b 0x89c4674297852e 0x89c46d48a392e2 0x89c3d7505192fa)) (q (w 0x89c825505591e6 0x416602680eea0af 0x273c38f843b12d9 0x1c7c4e740bd817a) (w 0x17d43e3505b92da 0x35c603a8d70a0bb 0x2c2a82fc04b01e1 0x4fc39b883919fa))))) (q (q (q (q (w 0x255c4768c6d028a 0xf1c6234cfd9ec6 0x2436486847a9ec7 0x2a84486506198aa) (w 0x5542d7856319de 0x2dbc830415582ba 0x2dfc17b8e4ca0c3 0x95c5bf50639fde)) (q (w 0x13f45dd506584b6 0x2fbc28f846f08ee 0x41a621d896aa0cf 0x14a45b787d92009) (w 0x191c4068aab04e6 0x51409f86fd0e82 0x183c3ff8c611476 0x1cc437086ed0be2))) (q (q (w 0x406438d87170e5a 0x23b44ab896112c6 0x15c59686970e3e 0x11443a08f628fb3) (w 0x31843dd8145027e 0x15c3078bd9100e 0x2134623885498c3 0x51409f8cfd0e82)) (q (w 0x17d47d18bf9078e 0x17c42f085f30bce 0x15c3ec840718c2 0x255c4b090190e2e) (w 0x14438f8c6d11da 0x30fc6fc47d98882 0x1bf41db8647076a 0x183c3ff8a3b0e02)))) (q (q (q (w 0x1cb439886e10be2 0xaf41da48558d2e 0x37e459c8bf98566 0x3bbc7554c478d2e) (w 0x30fc17d83b51fde 0xdac0a78855188e 0x1de47ed87d91cce 0x1a5c21a904b1d8e)) (q (w 0x2f45968c6d0882 0x57480047d98e3e 0xf2c3238fdb1556 0x1ffc51d87010dfa) (w 0x1cc437085f10c1e 0x1bf659686970e5a 0x99c2a58f830861 0x2ce4678902304d2))) (q (q (w 0x3f6c18e83270d86 0x1a5c8258bd717b2 0x311a42ac407165a 0x57461fc3b5187e) (w 0x3fbc7ed8e1902bb 0x3e8c21783b70796 0x21542f88df3170e 0x412c3ec86fd080e)) (q (w 0x14438f8963086a 0x1f6605e8b2d0882 0x16cc81781551c8d 0x2cb44b186970fb2) (w 0x2f438f90690876 0x311e21d8fd68fb3 0x264049813f16b5 0x115455182050792))))))) (q (q (q (q (q (q (w 0x201c18e87bb14f2 0x17c466c860f19e2 0x102c20487311166 0x101c1f883f3081a) (w 0x271447f89c31316 0x2f5c2f88fa298db 0x53c5fc4cfd8796 0x399c6fc8b3906d6)) (q (w 0x1a5c5ec8c61063a 0x110c713844100a2 0x33f47ed8ec7165a 0x2bb481f4bf9817a) (w 0x401480184830ee6 0x389c0998f0d209e 0xbdc7f74c619d8e 0x31847334df396fe))) (q (q (w 0x37cc70c8c3f029e 0x2e1c3988fa3076e 0x33f47ed8bf90be2 0x10d44ba8ec718da) (w 0x271c47f89c31316 0x1104028869712ba 0x2f459684431c4e 0x38641db815c829f)) (q (w 0x33f45c38fa31fb6 0x21542038df30be2 0x10d44ba814f0dfa 0x2cb42208051138a) (w 0x554763414f817a 0x53c2d985b91bde 0x311c21d8b2d0d2e 0x53e05e87d9138a)))) (q (q (q (w 0x55625e84c1033d 0x133a0aecde312e1 0x147a37ec66b009e 0x111402847d996de) (w 0x30fe38b898297f3 0x1b7a630ce2d100d 0x2cb2636c1170232 0x14642724cfd8876)) (q (w 0x8e411b88589c33 0x30fe61f89749c5b 0x2aaa755d0571c4d 0x3aaa7b1c90d1b5e) (w 0x53c21a84430876 0x3e0e2c0847a829f 0x3e3c456822f10cd 0x2364113897a9f1f))) (q (q (w 0x247e007891e9f47 0x14926c2c6ed1b09 0x15a436f500180de 0x161c0cd500386d6) (w 0x413e16b834ea07f 0x18ae315862d0d7d 0x415e542832915b1 0x360231fc63f1579)) (q (w 0x96c6ce4abd816a 0x360624c89311a9a 0x3602774cf211dd1 0x3c865368ad509c2) (w 0xa4a834c6931705 0x133c59b83170062 0xc5e32e86c50c86 0x41ae56a84fb104d))))) (q (q (q (q (w 0x2a6a836cd7105b9 0x101c604506f84fa 0x6bc0d987369813 0x253c83789f4835f) (w 0x35d60af8d748367 0x41be43c82331139 0x95612a82611c85 0x3bc07a82fd0111)) (q (w 0x24ce0d98932a0e3 0x1c3c5f38bc90db5 0x9ac1f28b3aa0e7 0x1a0428f4b3b84e2) (w 0xae417a904ea0eb 0x413e361868b0d7e 0x4c283bc2db04ad 0x41e60cd81a10722))) (q (q (w 0x24ea5d4cba91275 0x232c6e6897d1ce6 0xe401a85aea0f7 0x225410e88d4a0fb) (w 0x228c4cf421d9fca 0x275c113897e9147 0x41fe11389749fcb 0x267c4b8823910d5)) (q (w 0x21bc11c8974a103 0x41fe83f88d2a107 0x22ca7f2cfe511b9 0x25d2842c8d30432) (w 0x58c6b44d919b22 0x42261e28d56a10f 0x422e74181371439 0x3cf2719c6291c65)))) (q (q (q (w 0x1842164c86f0592 0x24629a80911bee 0x38b444a823310e1 0x38b683f89c09bef) (w 0x423629a8ad118fd 0x423e1a583451fbd 0x142429c50110a5 0x141c5dd5091886e)) (q (w 0x3bb442950938a02 0x19a469e509589f6 0x425e2b4836e9a7b 0x9e61e182790749) (w 0x2f2a1d6c1130759 0x18f436c4bcb9d22 0x4dc52d50998e16 0xf6c84b509b8442))) (q (q (w 0x321c38786d90db6 0x425e84c85aa990f 0x272a84cc2dd0d19 0x2a3284ec99d0a66) (w 0x86446a509f892a 0xa5e14b8977116a 0x16b46bd81130dbd 0x428e1f68b2ca143)) (q (w 0x66a852cae90409 0x2402853c12702a2 0x110c6cb50a980f6 0x141c67f844508f6) (w 0x302c30c8b470c5a 0x141c67f8604968f 0x27026cbcc0b0c32 0x11bc6b550ab8e3e)))))) (q (q (q (q (q (w 0x3d8c70789ca9ad7 0x224c3dc81571586 0x10341e08bd708a2 0x273c4ba88b31286) (w 0x17c4221871f133a 0x160c302850108ee 0x428c6cb8d6b1712 0x11c5f94f63a156)) (q (w 0x16bc54884a30116 0x201c18e813314f2 0x383c32480b31052 0x224c48689cb0a66) (w 0x6ac8468bd72046 0x22cc4e388d3081a 0x1c7c4ce89cf12ea 0x181423b85011ec6))) (q (q (w 0x365c6b58b890b06 0x42ac85183ed0be2 0x18a43178ede9523 0x2f5e2218cd904e2) (w 0x7a45a78ba501ed 0x37bc42a4edf8342 0x33bc304805101b6 0x11cc34b844519a6)) (q (w 0x3d345fc4855939e 0x273c1e088551396 0x412c38f90051936 0x35d45a38bd70886) (w 0x42ac85183ed0be2 0x250a42aca910c06 0xb544038133153e 0x383c1ac85af04ea)))) (q (q (q (w 0x272c36d84931966 0x1a5c391899d19b2 0x302c30c871f0c5a 0x1c7c4e242d58be2) (w 0x233c29988de9ec7 0x2adc0479022a15b 0x101c2168133211e 0x33bc304831d0b5e)) (q (w 0x267434b8cd30fba 0x11441e3873ca15f 0x4cc41483f31d66 0x318c23e84850b5e) (w 0x1abc34987e70c2a 0x286459f8331065a 0x1ff440080b30f76 0x14cc7078649100e))) (q (q (w 0x271c46990af1396 0x23fc4ce89cf12ea 0x336438f898b1386 0x180c1f685f11ec6) (w 0x42ac548885505aa 0x59c63242d5a146 0x2a46134843090ab 0x2e2484985830c09)) (q (w 0x25d411888b298cb 0x42ac16a871f1d67 0x68c6fb82349ec7 0x393c15a82b70696) (w 0x182421681eb085e 0x38cc23d8cd30fba 0x180c10986970fce 0x35d45eb41eb8c02))))) (q (q (q (q (w 0x37f25ebccd91f46 0xacc6ee8555009a 0x1b6c54990391492 0x124c322869f0e46) (w 0x84c6058619168e 0xca42274b4788e6 0x194c76f819a9aeb 0x55c02684450886)) (q (w 0x1c7c6c8908320fe 0x42ac7b181eb17ae 0xb5410990a307da 0x2f5e3738c6885ab) (w 0x115c1c78b450861 0x1b9c1f68d6b1b46 0x31a62c187851d22 0x25dc4ec85371971))) (q (q (w 0x412c65c8bf09bbb 0x2fc61f68ddd1bda 0x8d66fb823512ed 0x7bc03d8a0d17e2) (w 0x96c2168391038a 0x14410683ff07ca 0x111406d816502c6 0x11420b2c569076e)) (q (w 0x20a440387bb07e6 0x272c46985331c1e 0x42ac38f899d12ea 0x393a106c133076e) (w 0xf741eb83ff0ebe 0x59410690ab2072 0x336433384bf1b5e 0x2f5c39a8c690c06)))) (q (q (q (w 0x3a443c285f12146 0x1b9c385864717ce 0x1d246e5416585aa 0x38dc632420d950a) (w 0xb5634b8c0b1ad6 0x32cc2d7803b1b1d 0x3f9a39ac6190926 0x2b42541d01f1506)) (q (w 0x10e44698fc10436 0x270445989cb0a66 0x17c416a871f133a 0x594851843700a2) (w 0x334c23d42d587da 0x2b4634b8e330c12 0x9c4135862f2055 0x14cc7208c6297e3))) (q (q (w 0x272c46989c7013e 0x1c7c4ce89cf1382 0x428423e86150872 0x2b441f680510b56) (w 0x10ac5f8847b0e6a 0x10dc16a86030c02 0x30d2632d0a302ca 0x1cb450c8693105a)) (q (w 0x31a630a86d10c6e 0x372e1b78aa71bf9 0x372c36d87230c11 0x2a0c121804d18d2) (w 0x426c13e86491126 0x272c4698943138e 0x1c7c4ce89cf1382 0x1cd463285690872)))))))) (q (q (q (q (q (q (q (w 0x10ac5688bf108f6 0x17c416a86030c02 0x594851843700a2 0xb560b2843507da) (w 0x16aa304cd5b1775 0x198431e847b0b06 0x359c6ff861b0a0e 0x321c1ed8e4f1f8a)) (q (w 0x1e14748870b17ce 0xfb40b282d50dce 0xb567d5897082cb 0x2a0e6b58d972125) (w 0xfb456d8605165a 0x279256dc1650b12 0x38cc6c549e58e36 0xfb456d8603165a))) (q (q (w 0x11044a14adb82ca 0x1eec22883c117e3 0x183c194880700a2 0x272c118840d1a3e) (w 0x273c4ba89c11166 0x5942d985f10e3e 0x38bc5964c6595b6 0x224c1e58a51138e)) (q (w 0x336452585331b22 0x273c4ba89c11396 0x180c38f89c5133a 0x5941f68adb18ca) (w 0x3196176845495b7 0x321e6c586031505 0x18144e384e919b5 0x19dc47f89c31b2e)))) (q (q (q (w 0x1ffc51d8801167e 0x17c44ce85330c1a 0x2dd43bb4cdb9382 0x38bc4e3864914ae) (w 0x28ec66d842b19b2 0x272c299860d0ffe 0x273c4e090a3190e 0x2b6c38f89c5133a)) (q (w 0x5942c485b30be2 0xb542998fd28eef 0x196256dc60f0c1a 0x2f6418e86050a02) (w 0x17c42d988b30456 0x16246d184071382 0x1ddc2e888930dce 0x2fc25bac97502ca))) (q (q (w 0x1eec0288ce1077e 0x2f644e588070652 0x16cc4ba8b7515b6 0x224c459822b080e) (w 0x368c38f89c10ba2 0x1ddc2f886e70b12 0x6bc0ec4b7582ca 0x1df43fc8123090a)) (q (w 0x282441188250fa2 0x191c61a80b305de 0x38f43b68b19167e 0xf8440387fd1002) (w 0x3f7c2998e0f0536 0xf446b384251396 0x22cc4e3822b16ea 0x23fc4ce89c11126))))) (q (q (q (q (w 0x101c38f898b1386 0x365c3028da309d2 0x174437385890be2 0x428c33b81650eee) (w 0x180c7198cd8835f 0x1ddc2e690a3035e 0x6b4618416582ca 0x228445f88e312a6)) (q (w 0x121613e8b16835f 0x1dde43a827d10c5 0x2e025bac4d50121 0x3a5c7044b818a6a) (w 0x25fc5ba886697e3 0x160c72c4b7592e2 0x50c0e14cdb88f6 0x71c12d4ce1827a))) (q (q (w 0x25dc6898ddc9a3f 0x127c14786449a27 0x191616f8404851f 0x223c11b8d0f1909) (w 0x267c4b889a9127e 0x347e0e48d1e9a1f 0x2ca6c8c2af0c85 0x2b5c5ba4dcb8652)) (q (w 0x4dc42c4ad78c22 0x8945c04b7590c6 0x2f4e1e08bd29703 0x38ce2c185891711) (w 0x38de4fa827d129d 0x390611b83bf1e99 0x163c6ae8be71a9d 0xefc74f4d4f8b06)))) (q (q (q (w 0x368c4448807080e 0x16cc2c485d10c1e 0x257c45582310be2 0x259c38d895c9d2f) (w 0x1eec7ac4e9f82ca 0xcb419885c10b86 0x383c0598a4f100e 0x13a454189690c92)) (q (w 0x256447689630be2 0x8c44b6895712c2 0x365c4b2895f1156 0x38cc3024edf82ca) (w 0x2cb46b58d971dbe 0x25b449c89550782 0x191c5ee4edf82ca 0x1a4c5a38a4912d2))) (q (q (w 0x302c717849319da 0x258c66c89590be2 0x391c5ec4b4782ca 0x7ac203831d01b6) (w 0x1a5c56887dd19de 0x180430189550be2 0x36e0b2896319b2 0xca435a8bd3105d)) (q (w 0x25a42998c0b8c92 0x1114028827d01b6 0x25944aa896d12b2 0x3e9a06dc165168e) (w 0x2b443ee8447067a 0x3d667c28fc299db 0xcc43dd8a3b08a2 0x2cc40387ff065a)))))) (q (q (q (q (q (w 0x33b44b486491c1e 0x256447688c9044e 0x24e44aa83c112c2 0x33b64b281d512da) (w 0x292c4b4903d2091 0x36c02885b3190e 0x24e42f88ced088a 0x3364300895512da)) (q (w 0x2d1c4b2860312c6 0x5944af8b2d1dbe 0x23247e48fc681b7 0x2a0c4b485330872) (w 0x38cc21b860500a2 0x257c4ac895d12c6 0x5946cb88ab1ad6 0x1cd2676c0db165a))) (q (q (w 0x4cc1be4edf9c5e 0xdf62998a5b1c1e 0x194c035818503dd 0xc7423080f701da) (w 0x429c477807b0f2e 0xdf41128865009a 0x222412185cf213e 0x10e44648fc92136)) (q (w 0x3b7c4b2827d0c92 0x2b4402889690a66 0x24e44ac85f1086e 0x180c4af896d165a) (w 0x5944b18cd90c02 0x36e06d8ced0856 0xbec3dc8d451dcd 0x3bbc203843108a2)))) (q (q (q (w 0x2f2c1db86971bfe 0x22ac74b82310f0a 0x1b9c4af85f11ad6 0x2f744b44ced92aa) (w 0x191c3338693207a 0x1e143858eef07ba 0x1d7c2e48be31c9e 0x17c4676860319b2)) (q (w 0x1b9c4af893912c6 0x7625eecedb07fe 0x1cdc3be81b50246 0x28241408823104a) (w 0x2cc420863705de 0xa6c1f08e3d0c8e 0x8ac3b68a190242 0x201c3fe84071f8a))) (q (q (w 0x18346d1888909d2 0x16cc2c485d10b92 0x17c46b588ab1796 0x25844ae88ed12c6) (w 0x259430a86e712ae 0x257c1e889690a66 0x3bcc1ed902a8243 0x48466c842b17c6)) (q (w 0x1b9c1ff8edb17ba 0x24e4596867701b6 0x36e0b2896312b2 0x3c8a090c9e51389) (w 0x1c6c4bf412395d2 0x8ae3b187b4836b 0x1d0a140c43d1245 0x1f1c04a809b027a))))) (q (q (q (q (w 0x17042e18d11040a 0x23744eb876f035a 0x1c6c3d8890b13c6 0x214c649831d08aa) (w 0xf0427485010a0e 0x50c09e8c5e85df 0x8146888ed70c22 0x1ec43dc876f1586)) (q (w 0x27c7e343db835a 0x1b143cc8529066a 0x225c14d865f0efa 0x101c208840f19ce) (w 0x3cdc1ed845508a2 0x275c0d6908d10ee 0x1c6c48589e311ba 0x15bc2c78d8506ca))) (q (q (w 0x10fc35582ef0c0a 0xbbe1e085f11eae 0x27fc177871b1171 0x10fc14b8121036a) (w 0x21ba177c9a701b6 0x18441b98535211e 0x20f451d8ac31dee 0x11543e287b50f72)) (q (w 0xc7432385c30b82 0x141c42986bf1926 0x262c2f884e90a02 0x32541d143359386) (w 0x273c1e087b1120e 0x195477b43db86b2 0x294c3ff85c31476 0x20fc29486e50c22)))) (q (q (q (w 0x197c3a286c51042 0x103c6738fdf0536 0x114418e84070822 0x16241b283db08aa) (w 0x15bc2c1858f1b0a 0x27041e083350c0a 0x23fc45989cf12ea 0xa5c4d382ef1386)) (q (w 0x1b242f886ab087e 0x36a177c63101b6 0x103c39e4335887e 0x1154228832d0662) (w 0x201c04a87bb1d82 0x14cc70788291f8e 0x22e446e89fb035a 0x3ce438d890b13c6))) (q (q (w 0xa5c0da89ff0782 0x10f449343db9eae 0x272c4e083c11e9a 0xf6c14b89cf12ea) (w 0x17c41778335134e 0x1c6c4a142ef81b6 0xbbe1778655929a 0x25c08085c116b1)) (q (w 0xe94327860f013a 0x2f4c561830f1536 0x1ed43dc8a4d120e 0xf0413e84550f62) (w 0x22e4118897e8c9f 0x4846b5890c8d57 0x186c67f86050a02 0x10fc1ed476d85de))))))) (q (q (q (q (q (q (w 0x170c2e08fac87b7 0x28ec2288703081e 0x1ffc19683310f76 0xf0470780b3100e) (w 0x271c4e589c10c92 0xf6c45989cf12ea 0x1e6621f829687b7 0x33fc30284e907b6)) (q (w 0xbbc3b689a70c36 0xbbe32a85f101b6 0x268c5428bd30f69 0xf6e4d28649127e) (w 0x26a23b6c64917a5 0xf6e4d68fa107b6 0x3b5c20785c114d1 0x1ed43ff84510c1e))) (q (q (w 0xcc83e8bf29043 0x1c02411c5af0946 0x40441185b30c3e 0x2b3c0d983a50266) (w 0xc8c18f88211476 0x9f4327831d141a 0x22ec4fa89d90782 0x280c4f3890f132a)) (q (w 0x193e1ed84e90be2 0x1ed4410c27d17a5 0x3d3454289d51446 0x3f3447148238782) (w 0x193c41189dd087e 0xf6c6b581650be2 0x20f63248dca8c9f 0x21064a2894b129e)))) (q (q (q (w 0x2a0c1ed864f12a6 0x10f4302805108ee 0x365c06d85f11c66 0x267a23bcd6b05de) (w 0x8c44ec42d585aa 0x1e6423b464f9176 0x1ef4412447781b6 0x18dc61a82731412)) (q (w 0x20041908a19167e 0x192470780b30ffa 0x13a4541827d1302 0x38cc21e860500a2) (w 0x35ac33b86c90be2 0x26144be897112f6 0x11dc49d879912ee 0xbbe1778d9701b6))) (q (q (w 0x38aa23bcf391381 0x1ec4526830f013e 0x48a274c3c108aa 0x2cf442e85af0266) (w 0x13a418e83271df6 0x197432182750782 0x269c21f89ff0926 0x3e623ccc43d00a2)) (q (w 0x11dc4ff83c11e9a 0x33642f889a70f32 0x1441778421161a 0x1e6632a80db087a) (w 0x4cc3298daf0d89 0x9f42748123063a 0x10f402888dd13e6 0x42a407b48258782))))) (q (q (q (q (w 0x9040268569213e 0x21bc3298e591126 0xc741938133026e 0x234c13e84e90246) (w 0x10fc412871b138e 0x2c3466c86030782 0x27fc21e80510842 0x36c3cc82ef134e)) (q (w 0xa061ed828089d3 0x27fc2f888231f31 0x13a4140843d00a2 0xa0632a879901b6) (w 0xd6413988150365 0x7243a08405101a 0x1fec23e805705b6 0x15a42e7909f0b5e))) (q (q (w 0x50c09e8e59113a 0x9f40918133026e 0x243c4ca89f511be 0x1b242f883c11046) (w 0x27c58741b38cee 0x39dc47183291c1e 0x2102274ca0313ba 0xf6c21f84e90366)) (q (w 0x2b4421e80511dbe 0x180430185f10502 0x36c2108b0d19b2 0x89c71541b385de) (w 0x89c471428188ee 0x89c46343db93ba 0x10fc14044e9928a 0x2bf2140c1b301b6)))) (q (q (q (w 0x9f4194809f0eda 0x1db64ea89d911aa 0x42b446f827d1815 0x3b7c3b6822720a2) (w 0xa04568843d00a2 0x10fc45183db09d2 0x180c5868cd90366 0xbbc06d84210c02)) (q (w 0xdf42e7888a8367 0x26044658dcd2136 0x180c2f88ad1087e 0x25dc4b884210c02) (w 0x10f4028897b19b2 0x24ec4ba80db036a 0x6d2140c2ef0366 0x31a42d541b58e6a))) (q (q (w 0x3b46b08b770976 0x14cc3248797063a 0x1c6c4bf81eb1302 0x1ec0da897d04fa) (w 0x429c02888f31b9a 0x173c84f804d087a 0x10fc54988cb2072 0x25dc66c82810426)) (q (w 0x25d44b889851276 0x108430181b312f6 0x224a0d9c2ef01b6 0x6ca0dac89b0e36) (w 0x18220d9c0db0866 0x32a20f5cb0d0d2e 0x326446a4281856a 0x22d44eb89d910e2)))))) (q (q (q (q (q (w 0x10f406d42ef9382 0x13a62c48d4e86fb 0x37b45ec8ad712e9 0x38f2304ca0d10b6) (w 0x2c4c2aa86690d8e 0xbba363c8e70c36 0xaec68780f70c12 0x2f9c71e85b3174a)) (q (w 0x92402886e70cc6 0x23e4720888285df 0x376479885dd13d2 0x2c4a2eec41f0836) (w 0x1774177861b07f6 0x140428483350d8e 0x101c394841b083e 0x2cec2748da30c0a))) (q (q (w 0x6cc37380db0be2 0x368a177c37d00a2 0x186c7198b131f6e 0x35ac0d986e701b6) (w 0x13a67278fea86fb 0x425c2c18da3083e 0x1e145f383dd06fa 0x36c17785d11d22)) (q (w 0x344a177c1b30dce 0x26021bec9771bee 0xdf442d8bd90166 0xdf62d98d0f141a) (w 0x275413e8df7162d 0x1776506894512ee 0xdf2304c6690d7d 0x232a1bec64700aa)))) (q (q (q (w 0x201c4ba88ad1eba 0x36ec2ee8adb17b2 0x38f415d80f7141a 0x924304828106fa) (w 0x16cc2e88335052e 0x14042848e4f17ce 0x101c394841b083e 0x35ac7198da30c0a)) (q (w 0x36c2f8843d00a2 0xbbc1ff8d970dce 0xbbe06d84330366 0x62412c81c903dd) (w 0xdb46d7909f030a 0x186c1818b1320e6 0x19843338ef31c0a 0x108458685c90e16))) (q (q (w 0x80c46f41898dce 0x41ec6ee8ded041a 0x4cc5498a0d1b76 0x7740f18daf00aa) (w 0x144202843f034a 0x10f41b283dd174a 0xffc34f86831c9e 0x2f8c34985f10312)) (q (w 0x38343238ef3076e 0x172438586670cc2 0x2c3466c86e70c06 0x180466484330842) (w 0x36c0d982ef0c06 0x36e596843b00ab 0x1814541883d12d1 0x365c11889651c66))))) (q (q (q (q (w 0x1104028895f1ad6 0x258c06d80550be2 0x22ac4aa896d12b2 0x1924527418982ca) (w 0x222481e89690796 0x215484f85b3190e 0x257c5a3814f12ca 0x17c40c4860319b2)) (q (w 0x25544b180db00aa 0x15421d816512da 0x2d8a06dc055086a 0x1a3418e8fc90586) (w 0x62627d88530886 0x25a45e583291855 0x181420387290312 0x365c1188e331b46))) (q (q (w 0x17c4455895f1ad6 0x1440b289550dce 0x36c02a8e9f0882 0x2f8c69b8c5c8313) (w 0x180c3af8cd90b92 0x3a7c0c489630dce 0x10d406d805502ca 0x15b202ac0550876)) (q (w 0x36e02a8b891c66 0xc7404582750635 0x37c22a8209074a 0x350a0b2c7bb14f2) (w 0x2a7c40c418995d6 0x39bc77488c68367 0x80e1d48aa683bb 0x1e92106ce751271)))) (q (q (q (w 0x2aec0c442ef84fa 0x3bb436141898dce 0x2f2436e43038d36 0xcd637485830e1e) (w 0x16821becaef0b41 0x371c46743a98906 0x252a2b6c99b127e 0x17764db88db1b8e)) (q (w 0x39aa304c85308f5 0x26da34dc205145a 0x1b1e46889411ce6 0x82239ace9d10d9) (w 0xbc4685476d811e 0x8223ccc6b50d66 0x41f46c047a5811a 0xb361668304901b))) (q (q (w 0x20c240ac07b03e1 0x2b1430948238de2 0x20f62208050904b 0x1492420ca1b040d) (w 0x10ec4a84853814e 0x216e04f883c90ab 0x20b430884f50d65 0x29ea441c5390ffa)) (q (w 0x27c289489b82ce 0x33e29e80ce91bb 0x37222a7c4f90a9d 0x36bc33849279646) (w 0x275e6fa8454929b 0x7e24f2ceeb0411 0x11ec0c5850b0a0e 0x14cc609418b8bb2))))))))) (q (q (q (q (q (q (q (q (w 0x3ec5ac450b9e46 0x8ac0be457d8afa 0xa7c6c4422b950a 0xc3407f805f0052) (w 0x1d341048207061e 0x1d0a4f4c37b14f2 0xc3407f802900be 0x29347918207061e)) (q (w 0x30324fdc09f0ede 0x342a504c8e705fe 0x27a42294a2d8552 0x8124f4c7bb08aa) (w 0x3ee09a817d01f6 0x238409ac43f1fad 0x3e52534c227149f 0x31440774a7b8c8e))) (q (q (w 0x2a7e09681df1507 0x2a0e0c1812d1505 0x180466c8c5120b1 0x2aee2198fd6954f) (w 0x2b460f88ccf0345 0x29a65348abb1305 0x2b5e0cd8ccf01ed 0x942073c0e703f1)) (q (w 0x29a44ed4adb837e 0x2bbe0538f8c95d3 0x3da57ec3c112a1 0x64e04281f10326) (w 0x26ac26b8b491c91 0x14a4299853b0a72 0x1ff45ed861310f6 0x265c3b9876f1476)))) (q (q (q (w 0x3f5a587ca0515d2 0x238259dc58b1956 0x14cc4124b47887e 0x1bdc1c68404904b) (w 0xe3665e872f0d0a 0x1fd42ad85f30bdd 0x81c3eb8771161e 0x332c1c681a5038e)) (q (w 0x149444f8a010116 0x3cb427287791b16 0x13442d98ae9139a 0x23847eb842114de) (w 0x2cec23d84bd026a 0x10847968ccd13da 0xe364ed89bd1fae 0x13922adca790411))) (q (q (w 0x2ba4104808b0a4a 0x13f423d84bd14de 0x1ec45c247f593da 0x29be3b9876f1476) (w 0x24d2587c7b11961 0xc742208b3d1e56 0x25aa5accae908aa 0x15ec39785ff0842)) (q (w 0x184c30786e109de 0x1ee451d8ac30e02 0x4dc4a88b590f6a 0x27ac1e58a6f0fea) (w 0x16cc0ea8ae9132e 0x28144ed813511c2 0x227c59d847b094e 0x27b465e84fd1496))))) (q (q (q (q (w 0x1642be45ff871a 0x8140be817f003a 0x13bc53c8767154a 0x1c045298ddb109a) (w 0x254437083c5026e 0x260c21584350e5e 0x292c253889f0bfe 0x281465e84fd08f6)) (q (w 0x244c4cb89eb13da 0x238459d85b315d2 0x17fe1c689db026a 0x13f439884211fad) (w 0xe344f685ff0b92 0x184c29989aa871b 0x1ee44fb8ac315aa 0x28041e58a85206e))) (q (q (w 0x292c6c584c3113e 0x17fe2d989ed08f6 0x28142ff84331305 0x24d44f685c913b6) (w 0x27922ffcccd087a 0x27c5998ab71ea2 0x147c4a889ab028e 0x10cc4c183290876)) (q (w 0x12f450085ff137a 0x333423d8d8b0986 0x27ac4f6843d126a 0x17fe1f68ae91226) (w 0xc3c22a8f4f08a5 0x1dd43b787930f62 0xca404f82071546 0x10842ff8f2c8feb)))) (q (q (q (w 0xe340ea813511c2 0x1cba1c6cfd71676 0xb6c202843b1a92 0x4c7eb81c90842) (w 0xe361c68f2d0bff 0x15ec1c2853918ad 0x1c04309860f0ca2 0x1ee451d8ac30e06)) (q (w 0xf2c542822b0f6a 0x2a8c2f689cc8457 0x19ec4fe868d0586 0xe1634984d115d2) (w 0x19fc2f683f90e41 0x29e44fd830d040e 0x1acc41b882d0e9a 0x2ba44898997070a))) (q (q (w 0x1e841af43858a22 0xe347b746518dca 0x101c33dc5b317b2 0x16244ed83290e5e) (w 0x276c53489cd0b16 0x28045c38f2c8e43 0x1c862c585890e42 0x38622dac5b51379)) (q (w 0x3b0c30e47a189f2 0x106c20f87e71b9e 0x1f742a58d5b0a92 0x21ec50086971dce) (w 0x27b418e83270652 0x22f24b5cfd71e5a 0x356c2fb8a698842 0x27b4294854d0c22)))))) (q (q (q (q (q (w 0x16e45a08a049677 0x16cc79089bd11ae 0x190c21f8c1c96b3 0x181424786610106) (w 0x1cb469686f108f6 0x26f25c2c69f083e 0x2f262d985b91e42 0x13944f68b851a31)) (q (w 0x1a427f868b0c3a 0x1a7c7eb82d30d1a 0x1a7c182843d1e5a 0x3cb47eb82d3083e) (w 0x1dcc5678e7e860b 0x260c3908934970b 0x3f5c2c58b9d05ae 0x27b466784c308f6))) (q (q (w 0x2f762d9860e8e43 0x27da50bc32b142d 0xc2c13a827d1966 0x10cc4a889830652) (w 0x201c3a68be38876 0x2fce16b89350586 0x14f429280ad10f5 0x276c5f986110a52)) (q (w 0x30e2605c49115d2 0x4cc6b78951033e 0x133404589e50876 0x2aac2928eef0732) (w 0x33bc396831d1736 0x33c40d88d8b16de 0x304e57489ed0d2e 0x1e544de8b071af1)))) (q (q (q (w 0x28045748be31ade 0x2f8e49a84211826 0x1cdc24685b51615 0x22c04980990a4a) (w 0x14e407c895117c6 0x184412b843b0a52 0x2fcc6058bdd0c1e 0x265c4f58c131402)) (q (w 0x180c16185f11226 0x336425389db0c02 0x24d416d842113da 0x285a253cae905ae) (w 0x184443d88070e9a 0x147c50085290a8e 0x1874343848f1a8e 0xb0c2f88ae9094e))) (q (q (w 0x24d44ed89ed19b2 0x2bcc2ce44a785ae 0x57c47945b58ab2 0xdf41054be382c6) (w 0x7040d68fb486fb 0x302e66188e297e7 0x16b2609c4fb09c9 0xbdc7314c1d821e)) (q (w 0x30ae387838f17ce 0x30e61f183dd1cc5 0x2dbc23d88e71b0d 0x199c65241b18362) (w 0x1b0c60686c50d42 0x4ec49d4c0d9dce 0xbb45d44c5f9116 0x2ea621e805085db))))) (q (q (q (q (w 0x1c2a634c6f10e25 0x31343954c878c8e 0x32663788c4c992b 0x185a652c6a31a71) (w 0x19a45908c671a7e 0x2b0c6e986108c2f 0xcdc49183eb0f72 0x14a4435899f2102)) (q (w 0x28243528f131c46 0x208c4b888f90d46 0xedc41886f30c2e 0x2d340e746a59ece) (w 0x5c00a80110d42 0x2dbc50488e71c9e 0x185c31786f30d4a 0x373a352c8311046))) (q (q (w 0x1bcc44b87158e2a 0x1c4438586a319ba 0x208e5908aab0d7e 0x225c38acb130e29) (w 0x1a8c34b8e4f0aaa 0x20c641186690c56 0x398c5bf87151015 0x5c00a80110aaa)) (q (w 0x19a431587159c9e 0x2dfc796486b9046 0x1b0c17a8dff0c3a 0x20c6418886b1c4a) (w 0x21ae30e8b7f1789 0x10fc7448e4b0c89 0x160c21e8c0d1cb2 0x1a8434b86b91b46)))) (q (q (q (w 0x18ac6978e2919b2 0xe1c13688230cce 0x20c4379870f071e 0x191434b8bc48c8b) (w 0x20c4379870f1dde 0xcd466c8da28c8b 0xe3c1e786451da6 0x20c43798f250e1e)) (q (w 0x18ac41186670cd2 0x107c82543358d4a 0x1c7c4af46459bb2 0x184479888239382) (w 0x191422887b91586 0x152429484071526 0x1bc43874645866a 0xc7471d883196de))) (q (q (w 0x15245498dd908a6 0x9bc4184897880e 0x184440387bb112e 0x225e2a48a930a52) (w 0xedc44b89d31061 0x2dba322c3350c8a 0x2c34418cd5b1932 0x1adc6ff48978a8a)) (q (w 0x2e7c5b746b79642 0x191444b48e78a8a 0x1bc45f34645866a 0xcd4322826b16de) (w 0x1a6e34d895c8c8b 0x1bcc44bc38f0e1d 0x1a6e809869a9247 0x1bcc34d8c4d1c51))))))) (q (q (q (q (q (q (w 0x14a4308880714f2 0x4cc5db81dc8d37 0x276c38b89c09413 0xf741e78a090d36) (w 0x239c397870f0b06 0x330c5b789230d6e 0x191413682710de6 0x9c619a85491526)) (q (w 0x191664a862f1db1 0xcd4138869b8be2 0x8e418e8ac884e3 0x21cc71d85f1080e) (w 0x25ec57589d3161a 0x19a42a987128d6f 0x1adc44b87148aa7 0x1c9c2a985290a92))) (q (q (w 0x114482545538e52 0x84c30888070f76 0xeb434685190422 0x1b7430d836f022e) (w 0xedc5b785831222 0x208c13687290f0a 0x1c9c2a9841f05ee 0x110c29486b7080e)) (q (w 0x107c17b886b0a92 0x151441843ad8aa6 0xeb429485490d6e 0x154e34b8d5a875b) (w 0x9c434d83ad0c89 0x1f9a19ac6a5066a 0x19e21d6c68909f2 0x1ee4561860f01b6)))) (q (q (q (w 0x101c2f8899f08a2 0x22bc1148ce70e56 0xedc1eb83b3111e 0x1a8c385870f0cce) (w 0x36e69e888511f2 0x26ac38c843b12b1 0x1cc206dc0db0dce 0x1a8c5bf909505ee)) (q (w 0xcd406d897087af 0x107c1b740db8d4a 0x3c9474a811b19ce 0x1b9c83986d90db6) (w 0x191619a80db0f0a 0x401234dc3ff208d 0x37fc7778e4f083e 0x1a6c30e8d3f0f0a))) (q (q (w 0x1a9419a80db0d2e 0x186c3228f3a81b7 0x1916352833501b6 0x1a6e09b821f15c9) (w 0x812352c6cf0b41 0x1ade10c80931d82 0x25c238ac21f2115 0x4e42ce48319f42)) (q (w 0x27c105486b8b7e 0x34445808ca690e7 0x101c4b982191c7a 0x225e2a486c2910b) (w 0x81c28885ed135d 0x201c3fe8a791632 0x234404f82270c22 0x14a421e8925087e))))) (q (q (q (q (w 0x234439a8206915f 0x3b1c21f88d091cf 0x10cc76349239d7a 0x248e49189731413) (w 0x3b1a564cba50345 0x5645604b4d887e 0x332c7574ac18092 0x285407a8085063a)) (q (w 0x183c29485f103f2 0x68c2d989b11866 0x1241338421136a 0x1ff43d88ea7006a) (w 0x234409982050ede 0x25cc49181a5169a 0x384250acec70866 0x26ec4df89b70666))) (q (q (w 0x2e7e335866d0cca 0x133c35d843d06a9 0x25cc4368b9f0582 0x1acc4dd46bb8d26) (w 0x3bc54f831d0a52 0x26d434986bb01da 0x77c2198ea70092 0xd401d84210e62)) (q (w 0x1dd459f8ea7007a 0x6944688133040a 0x1aee0c381e11246 0x1a744dc84d5202d) (w 0x1484436899b011e 0x1cc428184fd01de 0x7844d886bb08f6 0x26d450a812d03be)))) (q (q (q (w 0xd40248421135e 0x1dd45658ea7007a 0x23447638133040a 0x135649181a5169a) (w 0xe8c35dc2eb1e15 0xf7c4b9845108aa 0x2b3c3d884d5076e 0x4cc10287730ede)) (q (w 0x75449188fb1366 0x6941f68b4d11a2 0x135614d8ec71282 0x12f466c8dd50bad) (w 0x248c4738ba8942b 0x28540ef819a953f 0x22c0208a9f01da 0x234449189b5040e))) (q (q (w 0x1245a68421034a 0xabc15a8ec71d4e 0xfac5d44a1587c6 0x248c076886d173f) (w 0xad41db89730092 0x2e7a5e2c76f0f62 0x26ea5cfc9731246 0x2ac6288925150a)) (q (w 0x2f145cf886d01ee 0x16cc0cd812d03be 0xbac20983830e02 0x28ec3d8845108aa) (w 0x26fc50a87730ede 0x26cc1db82b507c6 0x75449189b511f6 0x3a9c024829b07da)))))) (q (q (q (q (q (w 0x3b1c219897309aa 0x26ec6a580f6942b 0x295462d8529173f 0x2b44d889251336) (w 0x2f165a688d10156 0x26c43508bdb1375 0x16cc49189b51996 0x26fc5808700981b)) (q (w 0x2f144368c0d981a 0x1dbc51d8b3f0ffa 0x22c10387730eea 0x9a40d288d11246) (w 0x6842d981df12e6 0x1cc4349872f0dc2 0x135450a819903c2 0x10842198ea70092))) (q (q (w 0x30325e2cec7169a 0x30362d987fd1086 0x21b4606876f153d 0x1b8439881a1034a) (w 0x28540cc81e10e5e 0x1084753804909aa 0x2a7e7638433169a 0x2a7c07784c316ad)) (q (w 0x77c0f08731178a 0x28540cc81a1025a 0x3a9c4da804909aa 0x23f2024cec70842) (w 0x135609581df1f5e 0x1c1e383839307cd 0xbfc3538a1101ed 0x26d409581df11fa)))) (q (q (q (w 0x26fc5808a5e85ff 0x62c10285d50ee6 0x1c1c17f81990266 0x248c4da86e10b16) (w 0x28d20c5c5b3034a 0x332c403831d1602 0x78c301860f01ee 0x62c39785f1199e)) (q (w 0x3a9c0238923136a 0x23442d989731362 0x3b1c0248b4d0842 0x4cc26a819a8317) (w 0x248c10382050116 0xd40cd42ff834a 0x3dc07a81df0d4f 0x3a8c4dd4a11808e))) (q (q (w 0x135462880ab142b 0x297e02389b5025a 0x68c0fc83931d75 0x18442f8872f14be) (w 0x248c18e8a110a52 0x135252fc973008e 0xedc0d081a3006a 0x1ec43fe8a5f08aa)) (q (w 0x248c0c582ff0ede 0x1245a6842111a2 0x26c47638ea7008e 0x784398418b92e6) (w 0x4cc50e845483c3 0x7840d1819b076e 0x3a9c02381a51246 0x1356383872c85ff))))) (q (q (q (q (w 0x3bc0f1c1e30e61 0x4cc01a8c330a52 0x10840d288d11246 0x3b1c7538047169a) (w 0x1c1e2d9818b1362 0x135438381e10331 0x2d3421088d105fe 0x3b1c75380470092)) (q (w 0x28520f0c18b12e6 0x23f407b82cd18a2 0x26d4096812b03be 0xb3618e8ea7008e) (w 0x11c38384d50331 0x62c0f082cd1d4e 0x3b1c210804912e6 0xd40f180ec85ff))) (q (q (w 0xc7416682ff0336 0x10844b9818b03c2 0x3b1c75380470092 0x2a12024cec70866) (w 0x10747cf418b8f62 0x78e120804883c3 0x114206ac0d51f39 0x2ccc3b787b10d76)) (q (w 0xedc0998209180a 0x23ec4d981a30336 0x7541f689411246 0x3b1c21989730536) (w 0x26ba166c08b11a2 0x2a543b782070bce 0x31444dd83291e9a 0x266c49289bf0a52)))) (q (q (q (w 0xedc1f182b501ee 0x68403d80a7014a 0x248c4da817104c2 0x2344763843312e6) (w 0xb34093812d0116 0xbfe12089b10096 0x3dc26ac4cf1e3d 0x4f42f38f728d77)) (q (w 0xc343b78f23040e 0xca454a8a4d1e9a 0x1aec2948c511376 0xf8c15a82bd137e) (w 0x24944cd81a1076e 0x2ac05680350072 0xb3409682ff0036 0x248c4da898911f6))) (q (q (w 0x9040ea83ed1282 0x10cc4b9804b1362 0xb3604588d11d8e 0x1ec42bd89fb0f8d) (w 0x26fc58084550e02 0x26ec6a581931996 0x14bc299852b0be2 0x2134309860f0a52)) (q (w 0x23ec4d989e9100e 0x90449189b51312 0x10cc4b982691362 0x64e2d981e31d8e) (w 0x13240cc812d0bad 0x35436242ff857a 0x90417f82c1032a 0xf8c7f9452b8096)))))))) (q (q (q (q (q (w 0xc7419489bb0a56 0xdc492899b0326 0x26d405580ad006a 0x3b1c21989730096) (w 0x3da295c08b03c6 0x3142297c0850a96 0x1aee12080d5025a 0x1c0c099855b1099)) (q (w 0x1aec362864705fe 0x14bc66589bf1602 0x12c1208923136a 0x22c0f18ec70866) (w 0xbfe46882cd0b66 0x1c0c22a86ad0c25 0x1dbc51d87b10ffa 0x17c4625455b8ee6))) (q (q (w 0xca44f488070c1e 0x23ec4d9843d124a 0x98409389231312 0x25cc4d8824100c6) (w 0x16cc0458ec70866 0x26ec46882cd0a56 0x3a0449246ad85fe 0x101c13087bb014a)) (q (w 0x29540fa8127100e 0x3dc2948ccf01aa 0x26d417f89bb0d5a 0x12c4d882411246) (w 0x78c763843312e6 0x2344166852b0b66 0x98409381f0814b 0x266c3078aef0be2)))) (q (q (q (w 0x24944f48193100e 0xc7419d80d301c2 0xb342d9852b014a 0x262447d89b30116) (w 0x12c4d882411246 0x78c763843312e6 0x3dd413040a591a2 0x2c0464889b71692)) (q (w 0x1ec0428ccb137e 0x14cc2f880ef1336 0x26d4309860f0a52 0x12c4d882411246) (w 0x294763843312e6 0x266a06ac33b124a 0x2a1404f8b011ed6 0x35440387bb13d2))) (q (q (w 0x26d44c488fb1366 0x25cc02582411246 0x2944688ec70866 0x35619d8925063a) (w 0x248c54287111601 0x135407740e192e6 0x1ee456186130a52 0x49c0b8803d01c2)) (q (w 0x3540d181a1025a 0xcec15a82b9124a 0x26c41208923136a 0x29476384330096) (w 0xedc32380e081ab 0x248c1948a850d6a 0x614160419392e6 0x131425d82850082))))) (q (q (q (q (w 0x4b4093847b04c2 0xe0c3658250850b 0xe8c1d28059004a 0x26fc619820914a6) (w 0xedc1f1813308a2 0x14414281a30336 0x248c4da89890326 0x29e43dd83ed1282)) (q (w 0x200459f880701be 0x10cc4b9852914aa 0x3fec22841939d8e 0x332c23d8b01025a) (w 0x1eec0c98ccf0986 0x1ec0428a55100e 0x35407a80ed0a52 0x26c41208923136a))) (q (q (w 0x3b1c21989730096 0x35605288d103c6 0x332c0f98b0116d1 0x25cc49189b5199e) (w 0xa167918ba88327 0x29e40c9819b0266 0x4b44cd88070f76 0x14a4628854914aa)) (q (w 0x26ec6a5852f01ea 0x90449189b501aa 0x25cc02582691362 0x23440f18ec70866) (w 0xddc65640d5814a 0xe8c1d2802500b2 0x201c53c80df0412 0x7cc2f886111052)))) (q (q (q (w 0x1154228840705d6 0x70c3a1905c8327 0x18440128059020a 0x82410283a3074a) (w 0x1ee43b789071586 0x170429481930f62 0x4cc4df80f50b86 0x66c1db83e3056a)) (q (w 0x262447d89b30346 0x7541f689411246 0x12c14d89b10482 0x78c763843312e6) (w 0x3542d980a511a2 0x11ec25d8040859b 0x3b403d808504c2 0x9040c282b5055e))) (q (q (w 0xbfe093812d0096 0x3b4160808517a1 0x1ec43b78f2289ab 0x249453a80e11336) (w 0xec26a833b0572 0xbfc0d0813302e2 0x248c4da8c511376 0x12c76384330482)) (w 0x3542d980a511a2 0x3861668127025a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14647012050793696149510),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(16,1188999232510689289),(17,8296332496021207130562548075782162),(21,886463599420017561080559157320),(36,529893348842600477235247980630),(39,954875282531164297),(40,1425454),(42,133605495595214),(72,29319845682389375690997777),(82,4340886316438703106139413774721110),(89,34155991763780352463994912),(94,9150666050926625734753),(96,927837191354318991),(97,963870386419859607),(103,673473537104535523494402834440),(106,4340886316438703106139413774270550),(109,9187564045424666345550),(111,3547447),(112,4340953169130239263297223942873174),(115,544756790596415182150296567953),(125,708186330525489717430808944659),(129,562165413741641321675455296180960576946210),(144,1917157),(145,195611453197918226425913270294),(154,1982623),(165,118477903405421912725274630),(167,9150620989088540336225),(170,7416487435122425118868),(174,8486466157489234174016),(178,8782716688776668839248514517295126),(181,1094492921246490777),(183,1121529362552316105),(186,614091710584585833374241325254),(196,9187573055922724602068),(197,15200626059232449781792),(201,131648400238440227988659029111016712026833105227537438604968321046),(213,85765866643483),(215,708176662587380121594640662619),(216,616566986052672832369568940239),(217,1616822506151526422),(218,15704719384),(219,711654509138894875),(225,1825580289944514897476308764278790),(230,102265185861787),(231,7822338331537795268742),(232,102265051635847),(237,212523165492200682788326650029407069528578917757329434),(238,963870386419859479),(240,7896057746692873887830),(241,64684246671375855040733270),(245,9150670557278186832060),(257,102266997989522),(262,38219077857660543034895253730585075744),(266,702614320642777113),(267,10551947454772330766350),(270,86871620321313),(277,1349350272047792569611518550783156927389179926),(282,105563317993505),(287,7896075758342134489233),(290,869295894763380881),(296,282270278373146871828672757766),(298,74962256293718157952106630),(299,94018043199622),(300,98416089710726),(301,124804368777350),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(312,75264524574545525981036622),(313,194621209395299),(316,11437526317883373985814),(320,9187573055373639557289),(321,10847144907794660253702),(322,10552379826725038841878),(323,1058472916629209118),(327,1040455773166362759),(329,819750800968704134),(330,1035929631336022183),(331,105563720744993),(332,1035927981531652230),(336,932325396946477086),(354,16107626608),(356,2920931929297993432087000225538080),(357,10994736881380184383498),(358,4340886316438703106139413976064086),(359,5030631863957386563715866889134251),(362,927847086824210465),(366,837765199746654346),(367,1053937981860438154),(368,130305752514731),(374,1116998272919207993),(375,31131869222130632009891854),(377,18112759891526742782501742838389424141),(385,1085496716772851885),(386,1089985470845526130),(394,71335294263840300300902575),(395,72846304000435343800713398),(402,13577348635934796931113),(407,11806208971389213605905),(410,9187564034978701901902),(426,1080969475564880016),(427,299615645646426766220475121711),(431,11289920815357093109778),(439,837769598330101906),(440,1089971177462849682),(446,26297162157915291007500302),(447,8966090515553747280019),(450,55500177449428805461282218508225339406),(454,1089992070666625138),(458,121508719665298),(459,1121523863249158325),(468,12618036865013211848726),(470,1062978719844016334),(473,1099008064873668765),(488,16712081601),(489,65288746528713412862705809),(491,1085496717980836013),(493,1116979577060073505),(500,1116998273120780440),(501,11806208971939372072977),(511,1121529913650462902),(521,247606446115881701997610811420),(529,8412584596254762442891),(531,8929151952371149709393),(555,1026942225236975816),(558,68916926151810173283926151),(559,584374196584054767858239045771),(566,14794739153262386675778),(571,1917024),(572,1121528264047395029),(578,255035295351214087569393582094),(579,12027664488512367419398),(580,12027736546106405347334),(581,12027736550504451858438),(587,9150548930945954291766),(592,136349643120727),(595,4908925022702957699346364155969567),(598,891425031574052344718489354278),(603,131955422773392),(619,7626485626920758319577906935300162),(620,12175328519691929477130),(623,500915750973232424705161973518060919259202),(628,9187573048773214306472),(630,13245271208861257801798),(633,1094503917571096746),(635,124523344331401877609070604),(645,279803768576604364068803043350),(664,136353804386393),(667,927820695659610193),(671,2028478670243140771177216585777168),(679,1080978823360110792),(680,941365585442832528),(681,8892389114798788903100),(682,1026919683100868776),(685,710614156725252678529719926816),(688,12470512453668838203410),(690,118211795427475),(694,4340945741489597362302450498011150),(702,16617236399593237087901235419493253126),(730,1860102650487037974),(740,1121521666105204940),(749,136354006220952),(750,4665484102188652763256395961466894),(751,9150553451042148909206),(765,68915413320603656676008073),(767,1090000317205160075),(772,8892357585753307938992),(779,1121528813870317737),(781,15705358563),(782,16242229475),(783,4316799350066922192914),(784,29922832695026112912244742),(789,16175112400),(799,9150666051479267909830),(802,1121528812863488078),(807,1080949679992610849),(808,35365286459710967164330002),(809,118211527385238),(810,15704965174),(811,13282196222757367775272),(812,1085489020795486384),(823,1117024664621465768),(824,1080992019110232232),(825,1117020816129196200),(826,1117024664621220008),(828,7896134288640320413774),(829,40213609539906943537625701810360942624),(839,129207784546474),(842,8929309628392195866825),(845,2398324453952576544793),(850,12618090908207934758934),(851,65287897906425678936473735),(852,1080994218401956011),(853,8633941003393546592289),(859,529526884168629542562048714466003387629583),(867,38219645765129442846264554911344803854),(881,13872496542212319518776),(882,1675403390463148084),(891,1117027414004367540),(894,4888595568657767060404891605606545),(900,131957033476281),(906,2398346975798534291481),(912,73148683033795740355092594),(921,118211593429015),(922,7895918111459421577231),(923,14351864145614343323654),(924,8671005660219421343883),(925,14499438098204019736582),(926,14315123789751604543522),(927,2312442300355490579888528234397714),(928,14942159955973048975366),(929,15089733908562725388294),(930,15089887040847405711394),(931,4340945734233459909459250740641806),(932,3023169),(933,1932097572630560800),(934,3547439),(937,3350793),(939,3481873),(940,3514641),(942,3318037),(943,1121529913650028701),(945,3449113),(946,3514649),(947,3547417),(948,1292558934397468686),(949,3416349),(950,10551893412126692392977),(951,3383583),(955,8486322008206566809616),(956,3579078225696647274521),(957,14499591230488700059682),(958,14647165183078376472610),(959,14794739135668052885538),(960,3187043),(961,3187015),(962,136905506881720),(964,3186987),(967,19647258394225192691089440),(969,3481903),(971,34155991687194967395319822),(972,500915584819723041118006952914951292125218),(973,3186995),(976,114912589373578),(977,2892087),(978,10551749296938616537105),(981,118761685926023),(982,1085496716705530001),(983,711649014735487006),(989,3547457),(990,3252579),(991,534854176828936409132123234440),(992,14647165200672710262850),(993,3252585),(994,14942313105852063088706),(995,15052993570294320398402),(996,3318087),(998,1035908187906162790),(1000,3187019),(1003,1089951383434608754),(1004,8892357580805170086086),(1006,132506923376816),(1007,3514703),(1009,465523393786755840861655188370248951742470),(1011,1062978719843991756),(1012,121508115734677),(1014,3514711),(1017,3383643),(1018,153824246800682805358604214570015801966618),(1020,827043686533867342118183862342),(1021,1080944184179867760),(1025,34155991763778153507848224),(1026,702641815480746012),(1028,74960116241692341310070841),(1029,1053922586415644778),(1030,8523368657784717566090),(1032,1099011914909532372),(1033,2941263),(1034,66496823744058005491163275),(1037,2271889873848535090615370251567138),(1038,1090000867430719627),(1040,1042418959786412277015595376687),(1041,1523808),(1042,11843318655411645177888),(1043,8634116676221453066444),(1044,29319845686869884500394006),(1045,3579064710499651502097),(1048,9150512907648506642489),(1049,122408203798455938494070850),(1054,1499182),(1056,1445673074652561422),(1058,36574286156395326617550880),(1059,972895731106570441),(1063,222109201236019),(1064,11806208973589243494429),(1065,936862535235281035),(1066,133053457252406),(1067,1612416766616289350),(1069,100610615795727),(1071,113808983597127),(1072,132505715466441),(1077,12618117929806504124441),(1081,10551893420373029634070),(1087,1094503917571096749),(1089,15200626076826045120544),(1090,2709856359218716920478036655261443869976535054),(1099,1085497266461343889),(1101,972895730905047175),(1105,927847086958428193),(1106,26296202859679909463449626),(1107,5050921703014810272329389951074478),(1111,529901510087736805345737695297),(1121,4464634531228745654297),(1122,1914087023150120998),(1131,1089954680358510679),(1134,12322785372643577421855),(1138,1044962121035997319),(1139,708166385832406592823859871770),(1141,819735405792378934),(1143,837749804301860922),(1145,864771402066083904),(1148,927840490828922958),(1150,963869287847886934),(1152,80273610948698),(1154,80273610948704),(1155,3383607),(1156,86441553801710807428620317),(1158,74962293182703809685225672),(1160,133605831188693),(1162,133605831123122),(1164,24181431311140196295327758),(1165,63173938059685388611739663),(1166,136904768422069),(1167,1089989317391147143),(1169,14362001441),(1171,10588940058398791647246),(1172,16926990841650492131713038),(1173,133606502006965),(1174,72846340947973834312122568),(1175,34156139337730741036646417),(1176,1040450275608486035),(1177,6288141257870824840332470433357874),(1179,931005870027791519697861410912),(1190,8855486620552029077654),(1197,963872582959571002),(1205,1089933786348920879),(1233,8486430115490425069607),(1235,15705161806),(1259,465499610504735770643985203232),(1264,614091710584567810178229362838),(1266,14508844018487257410486286),(1268,71946493676246668789299004826024402958),(1277,8377647825138995449960361045000223),(1279,16644915320),(1283,783705507583754289),(1284,14362878038),(1285,864786793550454801),(1286,1080969473349263407),(1287,12322934001327489499206),(1288,4381515510643743258064598974210183),(1289,113813011112078),(1291,11142342353119804121105),(1292,3383655),(1293,2629919),(1294,1445673074652561430),(1295,62871780463815627174445190),(1296,1364647868610920486),(1297,1117019159009239136),(1298,1117019161626460249),(1299,69518842983037269615321177),(1300,3088695),(1301,1117024659184681049),(1302,297137347494716231541116469282),(1303,6420237140058287759494),(1304,1058459725644046478),(1305,1058459725644292241),(1306,1950094376537817120),(1307,2941215),(1308,1292568830941724704),(1309,3449209),(1310,1445722007819452472),(1311,1445722008624889912),(1312,36574286156377732283760672),(1313,3088753),(1314,837722313356206107),(1315,1117012018828288152),(1316,1094503917638443206),(1317,1026940026482163865),(1318,3383599),(1319,16241279006),(1320,299615645461932312132019552281),(1321,36574286124865180886564896),(1322,12986944725439260139551),(1323,13872496542763753201752),(1324,136905506963666),(1325,279803768724178316658479456278),(1326,136905507045596),(1328,34156139369264188121284678),(1329,36573843430029008950460454),(1330,36574286196931022469922886),(1331,16309330098),(1332,1089975026222776348),(1333,3481959),(1334,972895730972352647),(1335,86748544669726013273866272),(1336,8412692695292820635790),(1337,36574286156377732552261664),(1338,1026937277300465809),(1339,8412670174545636294795),(1340,3547423),(1341,113647623771502378138214455),(1342,269902968788123804504984715298),(1343,11142297321521979711530),(1344,8966203116540420317386),(1345,40047618158598491807209221849269518476),(1346,11806425149669892284448),(1347,1080949679992873053),(1348,14206428078128464511811598),(1349,2150183023526277184971203076702218),(1350,8412683683694915035271),(1351,1523819),(1352,7084401006900166336668),(1353,105563720646689),(1354,1020099166546597742856454406176),(1355,1094477525801844870),(1356,932354531118497878),(1357,11437526296992653131814),(1358,3023207),(1360,72846267160992591470190726),(1361,14508844018487257410519054),(1362,10551974489564368805902),(1363,4888625281937021904537754388250764),(1364,16375980203),(1365,132506923630800),(1366,132506923385002),(1367,8523422700980246069390),(1368,7626978365443625745080110658355225),(1369,1121523864993988761),(1370,136905506832562),(1371,19647258394216945615552526),(1372,103914385440826),(1373,1982657),(1374,1058460275534192779),(1375,963850593868234838),(1376,6752269527285920596103),(1377,3514721),(1378,2892097),(1379,1445708812874547232),(1380,39881221349444341421271402074963345544),(1381,3481935),(1382,1053956125748215946),(1383,3449143),(1384,37887237359087562859652910133361606792),(1385,707150362641645626),(1386,1040449725382910154),(1387,37887480728195765903539943364824760456),(1388,1445681871819423758),(1389,2312420019852856447709170228224006),(1390,1396217593001721878),(1391,36574286156372784414244886),(1392,1445722008624758840),(1393,11843201539279130247199),(1394,19647073926779507122053142),(1395,2810167),(1396,16241279009),(1397,1876188),(1398,3449175),(1400,26599578080260235488083990),(1401,3383639),(1402,3088727),(1403,2547999),(1404,151046518514938761147261861910),(1405,1292563332980850710),(1406,8929043853335708835897),(1407,14508844000472858901004302),(1408,9150548936445525671993),(1409,1117010367546597430),(1410,2892119),(1411,3514655),(1412,1116998272918749241),(1413,14315123807345938333762),(1414,1876156),(1415,124527476532683174983434272),(1416,7084265876919165763648),(1417,136905506963634),(1418,1094504467595583658),(1419,19647258394225192422604814),(1420,3383631),(1421,279803768576604378913216659487),(1422,968388282987126926),(1423,1508763056686546982),(1424,136905507012824),(1425,2744607),(1426,132504909906065),(1427,1085494517078286505),(1428,2941271),(1429,255042247670909137507758366745),(1430,1917114),(1431,289712427268365146958739079202),(1432,13208413754460270542886),(1433,19647110820264355939139598),(1434,72846340956976084891861126),(1435,132505111175335),(1436,9150670557827942449320),(1437,479157786660198935613455869321109461229600),(1438,132505715417264),(1439,3481969),(1440,1121523315305160857),(1441,8412692694743064821902),(1442,129206173802669),(1443,133053457252382),(1444,1040445877024596103),(1445,6494024117452704669832),(1446,14362599510),(1447,1116998273120780461),(1448,1035877396009836583),(1449,1035927975893524519),(1450,65289669010057027776749704),(1451,1067478470241165512),(1452,4908925025725309231941974661800025),(1453,2028404384168011861222355525255174),(1454,1693488165703065656),(1455,6862832853051513225232),(1456,13872496542762679066649),(1457,19647258394225192691040270),(1458,936862532081139847),(1459,36573843362457421347078166),(1461,1116976274834137143),(1462,8412683685340961161351),(1463,1085492868750647503),(1464,13872496542762075086873),(1465,13208332681418425950255),(1466,6715299469140554866704),(1467,129207784038539),(1468,96718529974000387191210001),(1469,111225640025575111036100625),(1470,13872496541113814548536),(1471,132506923581610),(1472,3579082724901046706193),(1473,299615645646426766220542205984),(1474,10588822942266880737311),(1475,134156593750236),(1476,8486475169637500305608),(1477,7084261359569871495198),(1478,279794095952431733781381193750),(1479,19647258430258388293386262),(1480,14765433011),(1481,454634856505781752285016908601761049657410),(1482,15839494325),(1483,1085481323139809415),(1484,1085497268072218825),(1485,1117025764334076084),(1486,134155184119995),(1487,4340950692645365682779890639568982),(1488,7416487435123968778406),(1489,1080959577744744497),(1490,8855301948225745174700),(1491,3023191),(1492,1531950),(1493,1040445877025054862),(1494,972895730905194646),(1495,3449191),(1496,1040449725315760270),(1497,118211594215559),(1498,1026942225639637192),(1499,8412710711340798976150),(1500,1085485721589465289),(1501,74962293209726508034818248),(1502,125358889902268),(1503,7084401006900703273116),(1504,968389382498336903),(1505,1026940026280837319),(1507,31435871654542306642878486),(1508,4908925025725309231915586382733401),(1509,9187577558973267247304),(1510,8560329705972183711912),(1511,58337054090517623562469515),(1513,1042418959786412277015595376678),(1514,15839469781),(1515,1121529913650503865),(1516,29319845722916825407553568),(1517,12987016787981636993041),(1518,1585386372356341792),(1519,136354006221005),(1520,12986944727638752886809),(1521,7932964730244871307328),(1522,9187564043225576104141),(1523,136905573990569),(1524,118211594494102),(1525,6715263390866586460175),(1526,6715398548333900587023),(1527,1053956675907190982),(1528,65289927304997659861041304),(1529,7084400954666115129371),(1530,114363102478351),(1531,1292581477406097430),(1532,1302574),(1533,29319808829440772280672285),(1534,29319845722898681519357974),(1535,11437373169657520209951),(1536,127007620407462),(1537,1099011915513651410),(1538,16926990841650492131688462),(1539,1445681871819456526),(1540,57126209611323005865492512),(1541,1085462078800461854),(1543,1544788004408262688),(1544,29319698144468883111936022),(1545,121509860958346),(1546,29319698112917294823981070),(1547,1099010266179010764),(1548,10551803340134145040406),(1549,1040449725517127830),(1550,972895727079563411),(1551,114363102093451),(1552,129207784562893),(1553,1099011914909311159),(1554,29319698112943136233275424),(1555,114363102478471),(1556,134156593627341),(1557,9187577552375257735339),(1558,10551929453568162258970),(1559,123615100291544634567647238),(1560,10551785325185745502233),(1561,29319698112917294823981078),(1562,13577312604388730871887),(1563,26599578080272879938953242),(1564,9187505471138766872729),(1565,1040450275608019079),(1566,12987052816778052313120),(1567,16241918016),(1568,9187573055373639614631),(1569,1085496717980852429),(1570,122407096840658888262115334),(1571,1982647),(1572,1089975025887764626),(1573,8117409653533988520083),(1575,55616491349509745386070151),(1576,1085492868750647441),(1577,133605831155925),(1578,1053960524197863574),(1579,289712427268365160154757873716),(1580,8855486620551492485288),(1581,111225344855148633803726895),(1582,837768498281513018),(1583,7084369463005371957271),(1584,1589867979603378208),(1585,13208413754460270772294),(1586,96723215973969593341706272),(1588,1121523865061335224),(1589,1040455771153162409),(1590,133605830647955),(1591,8412683688093364199559),(1592,1094503917571219669),(1593,40546382714877364928629657437309501462),(1594,74961333870937287085834423),(1595,133605428207773),(1596,932356186829086859),(1597,132506990280809),(1598,279805884750272098667825020966),(1599,10551893412126692425745),(1600,1040450275608510671),(1601,119311374639250),(1602,96718234826095207838384153),(1603,136905573990505),(1604,8966158070098450620623),(1605,1914091971287842864),(1606,13097638680886774136866),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1611,12654903332112488210463),(1613,12483739702),(1614,1044962122311000233),(1615,1589872377649922080),(1616,53199119357155448965939336),(1617,8117414157133615882380),(1618,132505916514461),(1620,9187573055373639614641),(1621,134155184070813),(1623,1085496717980844236),(1625,127008761258150),(1626,851282596369686674),(1627,75264487762133718606119112),(1628,34155991687204313848217632),(1629,132506923532469),(1631,118211594018951),(1632,1062978719844114637),(1634,29319845722916825407553565),(1635,14765400237),(1637,1121521666105114777),(1638,129207381893308),(1639,125359158403281),(1640,827042477460455760500823244872),(1641,1085496717242679497),(1642,1121529913046163637),(1643,972895731106177177),(1644,125359158263965),(1645,8412710711340396249238),(1646,1121528812326559913),(1647,8412692696942356586638),(1648,14955153735231813122057846981862285322),(1649,9187505488733570433170),(1650,1085494518957662409),(1651,134156593365165),(1652,1040450275608436886),(1653,8855364996965891448886),(1656,132506990485680),(1657,1085497266528559277),(1658,1441249191900151840),(1659,1085495067505336465),(1660,1085497817626738888),(1661,1094504467595583690),(1662,1917111),(1663,133605831139541),(1664,869295894964732061),(1665,133605830860978),(1666,133605830877365),(1667,62871706699349633019265160),(1668,118207567044679),(1670,134156593750204),(1671,4868288394207741119363356211920943),(1672,10551947455322220896270),(1674,851282595832750218),(1675,132506923507913),(1676,1117025764266959021),(1677,86871888756769),(1678,1067481768171782315),(1679,1022419930287661190),(1680,8486479672687237652682),(1681,7933036814230610911367),(1682,8670996656319037505724),(1683,1058460275534569670),(1684,133605830910133),(1685,129757137608861),(1686,129207381745837),(1687,136903963140277),(1688,14462706746241732370438),(1689,1026942225639629000),(1690,1612416766616059942),(1693,968388282986668167),(1696,65288746528717261354746001),(1698,1932159145617358880),(1700,1103514961828012178),(1701,8892294512816187121750),(1702,972895730300936330),(1704,8670996651920655474888),(1705,16376365229),(1706,34155991763780352531103776),(1707,571996609764109550677930729494),(1708,120960306487484),(1709,1062974870412394684),(1710,1121529911972421813),(1711,8670987639222433071242),(1712,62871226962395530910769183),(1713,75264487744119319828201672),(1714,7932816107058786025568),(1715,134156190752941),(1716,98416425255046),(1717,14832705692),(1718,1085496717578248403),(1720,114363102224523),(1721,1058470171206344843),(1722,11806425149670160793647),(1723,2373324208112046637570627813646370),(1724,10551929453568162258958),(1725,8966135548799832473746),(1726,8486470663288824971407),(1727,819750800968704143),(1728,8523368657784717525126),(1729,8486470663288824971398),(1730,133605092925618),(1731,8671005660219488985293),(1733,1085496718115152076),(1734,1589806406348177440),(1735,8523413684433464967302),(1736,1044962120432033961),(1737,968391031765778567),(1738,1040445877024710791),(1740,1040450824827379878),(1741,968361341193633816),(1742,1040455773166624934),(1743,8523422700980582056135),(1744,69823804979453883109982342),(1745,134154647208092),(1746,8855274904080005603375),(1747,98967590600800),(1748,11031603344631304355874),(1749,279794095952418218034696757270),(1750,70126220865746935122444374),(1751,128107534688406),(1752,1445686270402904102),(1753,127008760782983),(1754,963870386017198219),(1755,1035927976296177703),(1756,1035947225669755014),(1757,927828394320977935),(1758,12617969311018801094687),(1759,62871706577752443885592712),(1760,75263159357832243644145800),(1761,160949132097932079029763121166),(1762,8744747597768737390773),(1763,26296202859679909463449614),(1764,12322934001327489499150),(1766,7600923336362504347663),(1767,1089970077414260850),(1768,108202698242195238399959087),(1771,114912791191690),(1772,864790096045736000),(1773,36574286124867380446691360),(1775,73450914551752541345202310),(1776,1094503917571063974),(1777,8486466149785069477952),(1778,1094503917638443174),(1779,121510397894802),(1780,129207784399021),(1781,129207784300717),(1782,1080977169931051089),(1783,1116976276981891161),(1784,36574175471427282584936465),(1785,8892389113697934983342),(1786,97023233508805795637493792),(1787,83572547919905),(1788,132506923630768),(1789,73450730012249808406995078),(1790,65288783476248604570755208),(1791,136905507045564),(1792,7600878270131204579382),(1793,435806883542358030672054009992),(1794,1099010266178748588),(1795,36574175493945280184918033),(1796,65289927304997658451706002),(1797,6457072074813548388382),(1798,130307765969102),(1799,12987016787981905813536),(1800,13577348635934797389872),(1801,111225640025577860217970735),(1802,1085494518957547689),(1803,8892141388778314014750),(1805,65289410570967669760229521),(1806,16241639454),(1807,869298093518282912),(1808,8966144564796388343986),(1811,12483543070),(1812,136905036882101),(1813,15704768542),(1814,105563720204321),(1815,1094503917571219657),(1816,7600878300365559554063),(1818,29319845686888028388589597),(1819,8855473083357954695207),(1820,119311374590104),(1821,16175112368),(1822,136905507012792),(1823,7084252339176946802713),(1825,9150666051479267508390),(1826,8707921672960638042284),(1827,9150422813660022513722),(1828,9150675058121249792105),(1830,1117025764669620397),(1831,124806650757288),(1832,1026919682631073959),(1833,1080992019110305960),(1834,13872496542763753201720),(1835,123615100178952994481725446),(1837,136904030462136),(1838,8486430102296889712670),(1839,4464580488031405129753),(1840,1121521114201645228),(1841,1026919682631098536),(1842,75264635327079107953885337),(1843,102264380407942),(1844,544755279439118145865691332752),(1846,1616818657659502606),(1848,134156257861819),(1851,9150620988537844391975),(1852,1085495067438088337),(1853,12322780866295170981919),(1854,100949106358957323512569887),(1855,11437373169657520111647),(1856,11806425149670160719904),(1857,11806208974138932191257),(1858,11437247068317056942099),(1859,968367938397724810),(1861,927794302950825999),(1862,23878056036510077672480790),(1863,2398328957001978265617),(1864,16711983320),(1865,4868293345967603203088656224075916),(1868,12322888959833724805134),(1869,10551749296938616569873),(1872,747805852612901954708832616486),(1874,123617129618052973334986786),(1875,7896048723000072126550),(1876,9039999101135031689382),(1877,864793393640513569),(1878,12987485162342346924063),(1880,8523413693231168536719),(1881,864776896872398881),(1882,8744815151213861757070),(1883,129206509478058),(1884,1085496716705767594),(1887,8966144558197707735208),(1888,117570471175457090184601610),(1889,1085496718316142761),(1890,132502963724445),(1891,14362820694),(1892,8892375604000108175536),(1893,15237276345301798739990),(1894,9187523509178923942041),(1895,19647258425752038678929430),(1896,132506923532405),(1897,136905506914492),(1898,1085495067438227601),(1901,1121529913650503862),(1902,75264155630643103404998742),(1904,1360184397399375886),(1905,122406174417886809864421391),(1906,133605428469948),(1907,132506923434160),(1910,129206173704365),(1911,15839207605),(1912,6752197464743073595478),(1913,9187573048773751275677),(1914,1094503917570941109),(1915,113652751966364216383176756),(1916,128657223270486),(1917,1085494517279621265),(1918,70126220910809327057813656),(1919,9187559541273404022956),(1920,65288746582760457151651976),(1921,1085494517682217105),(1922,75264229273503114548084790),(1923,188030850195478),(1924,14955153735230604675867090717352615951),(1926,2398346971400487747601),(1927,108202661326189092844003375),(1928,1058460275534078091),(1930,1049431081818857606),(1931,3579078226246335963158),(1932,1002758937318736161087940681743),(1933,26296534923593984359268377),(1934,9187577548526832779416),(1936,8671010164919097753807),(1937,10551893420373096783894),(1938,136903694655641),(1939,1121523313022820406),(1940,1121529913046384852),(1942,1982698),(1943,8670996659617572446408),(1945,16617053857906804222961999335368351754),(1946,136126905203972540194504757103782497804303),(1950,23878683284360327426474001),(1951,132506923171921),(1952,9150404794861318774800),(1953,792356585258722879859044245536),(1954,1292595222710714416),(1955,1085481872895901865),(1956,279807093454708262015361998880),(1957,1080949679992332315),(1958,279803768724178326555694850080),(1960,2028401911008532970001525452849180),(1961,1292663392767180848),(1962,123314123386407213708361757),(1963,1916995),(1964,34348054096390127696811677979410665516806558728220),(1965,16617317571321613030285861654378921990),(1967,31435871654537908059422734),(1968,4316911943906366947368),(1970,1085497268139008167),(1972,963870381855465495),(1974,240186664156269352916145717279),(1976,8117346603139205382289),(1979,6863008500583537827867),(1980,66498483964537087903039633),(1981,55617266144289887205113992),(1982,8117382631936224346265),(1983,12027736550505055838214),(1984,1085494517749383337),(1985,1026940026213728456),(1987,842259452384034912),(1988,129206375235754),(1989,65288783413198209518993543),(1991,864776900026572833),(1992,1612413468081176614),(1993,16376242364),(1994,113643491624268673533354039),(1995,8154420235271450837128),(1996,16108044400),(1997,1085496718114914480),(2001,1031429878388105249),(2002,1121530463137374361),(2004,8855473044873370263623),(2008,8523413675636834746439),(2009,65288783422209257534333078),(2012,56825306493165181198278796),(2013,1026919682966642856),(2014,1049464069583937707),(2015,6862891410292029530143),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,3579078221848289452046),(2020,7600896314764337471503),(2021,15705358438),(2023,111230326070529735120338992),(2024,9187577544676797251736),(2026,864774697848676383),(2027,1982650),(2028,711652310518341665),(2029,12483493912),(2030,16241590296),(2031,98967590600794),(2032,711654513232846881),(2033,9150512885652569923662),(2034,1053947876525031457),(2036,8855139800492855271457),(2038,75264598406561664846864536),(2039,8892389113697733558444),(2040,66800715464475091397607563),(2042,72846414748457629229113520),(2043,86445058939785592957034518),(2044,1117012018358452376),(2046,1040450275608486038),(2047,1058470170803527819),(2048,936862535571259531),(2049,1094498968694874259),(2050,13825949774),(2051,16107651184),(2052,69823878775441777262977166),(2053,574473094970082798742581854344),(2054,8855504605810728960144),(2055,564558995374124356240726499467),(2056,837701418608730139),(2057,10552240204141474078742),(2058,8855401009271242760281),(2060,15436562534),(2061,1067478468093370536),(2062,648580475258617937),(2064,128655343943704),(2065,12483428368),(2066,15680196381248863199246),(2067,1094498966211584147),(2068,8486466127797655748697),(2069,73753441172564230421250216),(2070,1117024663345430617),(2071,1117010367815032890),(2072,15704997984),(2073,12987016787981636984849),(2074,13208765039629923311714),(2075,299615645461891771488432029721),(2076,864778000075071521),(2077,4219216619733198953004432920502408),(2078,7084387477404552478753),(2079,65289853522512868277403784),(2080,8671005660219421368459),(2081,12885778496),(2082,1499200),(2083,16242032718),(2085,12886425664),(2086,128655745876027),(2087,596758434229898198144056254608),(2088,8486367051903113371681),(2089,55616380669045303061651592),(2090,58034269170230913495998497),(2091,34154552733070276633559054),(2092,62871558931738411075223692),(2093,16644522104),(2095,62870636635067122243977356),(2096,5030634339535196795100059580096662),(2097,74962330125735402235445422),(2098,1085496712611577990),(2099,74962293200719307437891782),(2100,586820152796741659992583954464),(2101,8634116679520457720015),(2102,7674777882052298899627),(2103,8855121781696299016225),(2104,515044717463179285298995609736),(2106,8744815161659289624774),(2107,1058448728246075526),(2108,534854175943384603354314457224),(2110,118761685377159),(2111,864777996384026657),(2112,927847086018904097),(2114,711654509071835169),(2115,968372336846889098),(2116,571996609764109550677863374870),(2119,1085466478122246234),(2120,1581102),(2122,1085496717645291693),(2124,71335294236807155785498762),(2126,1080977166776877137),(2127,8412683683695116361863),(2128,73450582442805770187129014),(2129,1916987),(2130,16926990787607296603275286),(2131,65289927079803932852248712),(2133,786491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec17fc03d099d 0x1ec04281a104c2 0x3d407782b50572 0xb34096812701c2) (w 0x26d405280d50b66 0x2965a6804b0482 0x3d3206ac43d1d8d 0x266c0d080e1876e)) (q (w 0x314453a8ccf1376 0x13ec23d804d01de 0xb44219807712e6 0x49c2f88abf02e2) (w 0x20c0f781f5025a 0x2d344d88923136a 0x249476380a503c2 0xb3612080d50092))) (q (q (w 0x333c3078c6101e9 0x70a19dc5f10b66 0x2643b782050e2e 0x115459987b10126) (w 0x1524457899a89ab 0xc7419480f51376 0xe4c36e89bd09aa 0x66c6fe8133022a)) (q (w 0x23ec6e08b010676 0xfb449189b51312 0x2d3446889b103aa 0x7cc28485f1124a) (w 0xd8c219897301f2 0x4ac0f7807b157e 0x784120804911fa 0x3541668ec7014a)))) (q (q (q (w 0xe6c0c6811c81f3 0x13423d858f0b06 0x1ec55f836301f2 0x4ac0f981ef0a12) (w 0x7844da82cd11fa 0x9040248ec7014a 0x1154191819281f3 0x64e30888070f76)) (q (w 0xc744cd809f1665 0x64c29480f50a4a 0x26cc1db83d912e6 0x2504491898911f6) (w 0x4cc4928b4d11a2 0x20c47e85f1007a 0x7bc0f980f9008e 0x78412080d50092))) (q (q (w 0x64e4d88ec7014a 0x10cc4b98b010675 0x23f46e081931bfa 0x7cc0f785090106) (w 0x7844d88923136a 0x9040248ec7014a 0x266a0c9c0f9008e 0x17c453a89bb14b6)) (q (w 0x20c0fa80ef1506 0x64c096812b11fa 0x26c449189b50266 0x2940f08b4d11a2) (w 0x35402489251d8e 0x64e07c80470482 0x26ec4cd80e112e5 0x314453a83410342))))) (q (q (q (q (w 0x3bc07685f1199e 0x4ac47e808303ea 0x90449189b5025a 0xf6419d897281c3) (w 0x66c04183b711fa 0x3840f981ef0332 0x26d407c80470326 0x2940f089b11246)) (q (w 0x35402489251d8e 0xa7420940498482 0x11441d280d585d6 0x37044b98b0108aa) (w 0x34447e843306e6 0x7cc0f785090106 0x1dbc0938acf0f62 0x82475381710ee6))) (q (q (w 0x23ec4d98133006a 0x7541f689411246 0x7845a688d10482 0x1240458ec7014a) (w 0xbac153841281c3 0x28ec22a84510e06 0x183c40387ff0f76 0x16cc1db89bf12e6)) (q (w 0x6641b98dc107b2 0x20c06888fd0336 0x7cc0f785f10a12 0xfb449188fb1366) (w 0x7844d8824103aa 0x3840248ec7014a 0x14a42998b9e81a3 0x81c2f6851081c3)))) (q (q (q (w 0x1ff407cca791632 0x64e4918611100e 0xca407b8c511375 0x184440389e9063a) (w 0x2b4492899b01c2 0x23ec4d980470156 0x22c49189b51312 0x8246708206859b)) (q (w 0x18440c9880714f2 0x2504491898911f6 0x18220c9cec707da 0x3844dd80d9009a) (w 0x29c4cd81930a66 0x25cc1668abf00ae 0x20c0fa85f10866 0x4b4093812b11fa))) (q (q (w 0x12404581e301a2 0x2940f08b4d11a2 0x26d40ea82411362 0x164409840499d8e) (w 0x3461c78396814b 0x1c2a06ccd7105bd 0x9b41a840e18c7a 0x332c78e413184d2)) (q (w 0x19f450b41938f0a 0x2a1404f8c0683c3 0x3dfc28841e38652 0x19fc3e781430a2a) (w 0x27c0f189fb1e46 0xb3658c876f0652 0xd7a19dc3290d35 0x241c75083a104ba)))))) (q (q (q (q (q (w 0xca454287b1149a 0xdce665878486c7 0x429465c84f11e65 0x19245c185c30b82) (w 0xdcc4df8b011922 0x1c6c4de89b91462 0x12445881ad0e2e 0x25cc194833b1122)) (q (w 0x262447d89b31412 0x250413e89b51246 0x266c04987350116 0x24945a688d1013e) (w 0x1e7c1b14397935e 0xe5c4d844d58f1a 0x81c0d48ec0872f 0x262447d88d10d8e))) (q (q (w 0x1cf421f89411246 0x2c1c02488b10822 0xef41dc87951122 0x415c1878b17077e) (w 0x26cc76389730652 0x9f4318892311f6 0x10cc295c9251282 0x112297c3971d8e)) (q (w 0x33c3cb82ab0972 0xc3c3ca87590a7a 0x1d4c3e340458656 0x12e40bc8575008a) (w 0x2f6c3cb8611003e 0x26c429e8883019e 0x1d6449189891366 0xc3c52687951586)))) (q (q (q (w 0x249413e886d0656 0x12e42ba82f2803f 0x1acc30880cd0556 0x220c0678bdb0f2e) (w 0x1e5456187590a7a 0xcac1878a4d105a 0xe941d383751362 0xc3c3c88acf003e)) (q (w 0xe5c297886d0656 0x262447d89b304fa 0x7e49289411246 0x2c041df83731121) (w 0x1164b989b51282 0x1dbc0248d111161 0x2a1459987b103ba 0x1c6c4dc8edb1602))) (q (q (w 0x7c4db8923135e 0x25cc1948b4d11a2 0x2c2a066c9251412 0x1ac42b784af09e2) (w 0x191c23d8cb90e06 0xd8c13a86411966 0x4f4771878d0f3e 0x1dbc0d682050d6e)) (q (w 0x2cfc3da8a3b0f62 0xca438d8a850f6e 0xd646598e2082f3 0x77419d8b8d04ea) (w 0x5e445880491122 0x186476d8a31137e 0x23ec4d9871b1372 0xfb44da89411312))))) (q (q (q (q (w 0x1b24763801f136e 0x33404f899b0116 0x25cc4928b4d11a2 0x2042155c9231412) (w 0x38f423a8a710c7a 0x2c0402287850dce 0x27c4cd89af0556 0x24944da80cd0116)) (q (w 0x2d34468801f136e 0x1c5c4d7401f9412 0x7e00f8045937a 0x22440ee83bf1665) (w 0x33646889411246 0x26c4155c53d0c21 0x27a4403886d0be2 0x23444d9801f0e6a))) (q (q (w 0xca447d8989169a 0x2824492892312e6 0x50c72b88e685e7 0x2a5478688b10ede) (w 0x1cc42e384070842 0x12d423687c70fe2 0x1ad42ba84f50d26 0x40cc29e82ab0d66)) (q (w 0x20dc0b982f31362 0x1cd44f480cd100e 0x25cc194801f10da 0x3b1c5a688d11412) (w 0x248c4c488fb1366 0x33a00fc9251282 0x1d3c4d890330042 0x415c02f81371d82)))) (q (q (q (w 0x1cd44738e8f142e 0x25044c488fb11a2 0x1ec4526876f0652 0x1ee456187b70eae) (w 0x249400f83b7150a 0x3b1c21f886d1246 0x3362a38baa8043 0x3b8c38b871b09a9)) (q (w 0x14ac1d2813d135e 0x25044c488fb04fa 0x241c2248ec707da 0x7c1db8a850f62) (w 0x26fa067c923124a 0x186476d8a3102f2 0x383c4dc808b1336 0x17dc38d8d11137a))) (q (q (w 0x262447d89b30e2e 0x1dbc1f689b51282 0x2a143dc8ac30f62 0x248c492801f076e) (w 0x23444d880cf136e 0x1244588ec7169a 0x3b72024c9af0042 0xfa44d787170e36)) (q (w 0x234406789b70092 0x7c2248021169a 0x7c2198972803f 0xddc39f401f9d8e) (w 0x12629986128043 0x3bfa067c71b135d 0x10f400f417984da 0xa9c40d401f9d8e))))))) (q (q (q (q (q (q (w 0xd8e2c485d885e7 0x1afc18e86471481 0x2bc29243738d86 0x8240a18e56872f) (w 0x2b1c5bc446d840e 0x14a4628886d1362 0x248c39883730be2 0x19a471e44d5936a)) (q (w 0x7c4dd83b71602 0x1352295ca09008a 0x1b8437689bf1602 0x107c3518ce71bfe) (w 0x11400f89bb1282 0x10f44928a0912e6 0x33c4dc452f9d8e 0x13542e3c697019f))) (q (q (w 0x1b9c37689bf1602 0x7c4dd89410dc2 0x24945048973008a 0x15aa26acec7087a) (w 0x1cb2304c5830232 0x7c4dd84d50b8e 0x1b0459e8cf889ab 0x2c8436e82b50b02)) (q (w 0x171e37386691c7a 0xad4067cdf9019d 0x1cd444289ae8cd3 0x26ec33480cf1a96) (w 0x10fc4688045003e 0x1084458843d124a 0x14bc763841b11fa 0x26da067ca0909aa)))) (q (q (q (w 0x33c323865f1042 0x11443da85c7137e 0x106c1fd88fd0a56 0x249429784d5080e) (w 0x248c5048973087a 0x7c4dd89b51282 0x147a00fcec7008a 0x14a4308404589f6)) (q (w 0xef41278da8819f 0x9f422a8a7f1d42 0x254c5be894a89ab 0x1ec44218ab08a57) (w 0x1fe401187d48a5f 0x40c2cd846b0aba 0x1c7c38e8b1915e6 0x8e24186130ffa))) (q (q (w 0x74175838116b5 0x115407d817d054a 0x34ca081c20902fe 0xa962918525097a) (w 0x1fea1c0c21910a1 0x1142235c1c70392 0x287422841038206 0x19a611389d88abb)) (q (w 0x255233fd08512e9 0x24ea356c96d0782 0x7044b446bb828e 0xf0454246c79396) (w 0x1b2e4a88983140a 0x2ce2383cfd512ed 0xc2a385c2670d46 0x362c06d47358652))))) (q (q (q (q (w 0x1d3e261855681b7 0x2f244fb8e490055 0x1e042dc89fd04e6 0x265c2e08b0b0f06) (w 0x26ac29c84af13d6 0xae2948a050a66 0x167c2d085710ac1 0x6c634c81b08ac3)) (q (w 0x23840a38c4712a1 0x293a2b8c9bd026a 0x11f4538808b0412 0x1dbc57985710b3e) (w 0x26f42d98ae913da 0x183c2948bc88ae3 0x316a3a9cae90c22 0xa4c32147498e92))) (q (q (w 0x1cc417b868a8eaf 0x51c55789bc8eb3 0x1a423c0c9ed0266 0x34aa16cc4e105b2) (w 0xfcc5b1479f8d2e 0x210422947f19546 0x1fc41f883f91037 0x18c0444821813e)) (q (w 0x14f47a2820690a3 0x2c8c1c2486d811a 0x2ba404f8533040e 0x220e1898fee870b) (w 0x341a410c3291041 0x1d24740488589f2 0x22466a484048e93 0x29c600848f143d)))) (q (q (q (w 0x13847ff8a130c3a 0x1a5c5008f491356 0x9a439682930d26 0x10144ed83711a92) (w 0x17fc16d85f119b2 0x4d421d89831e5a 0x72421e89350866 0x3457489ed0842)) (q (w 0x386a2ffcfd70026 0xae455548af8482 0x11bc84f48b19dce 0x373c38b8fde91a3) (w 0x239e2f1851091c3 0x411c21388fb8c22 0x27a440344278e2e 0x23f604f83291c1e))) (q (q (w 0x1b8421d8afd06e5 0x106c714872d140a 0x22c477383451b9e 0x1f8440384271676) (w 0x244c7eb896b13d2 0x27c38b89eb132e 0x109e7968697208e 0x109c492c433187d)) (q (w 0x17b46e444279fae 0x1ff453c8b19040e 0x109c5008e0f100e 0x109e823809f0e2e) (w 0x2a8a4a0c3bf1b85 0x2a8a4c1c8bd035a 0x321442a499b811a 0xefc42a49ab95d2)))))) (q (q (q (q (q (w 0x26c621e8fd690ab 0x22f429485f71c69 0x373c20384211162 0x3f5c34b8d2d0e62) (w 0x25ac4ed89cd1e5a 0x28024d9c9b100a2 0x26d634986970d66 0x2cfc22984070e62)) (q (w 0x184440388010f76 0x1442fb896b1e5a 0x293c11389cd1362 0x3b3444f49b793b6) (w 0x115464286cb076e 0x26e64a8844913da 0x1e0439e864d13ed 0x3444102808b0d6e))) (q (q (w 0x191c4dc87b10ede 0x6b44f589971226 0x1936208840f12a2 0x814045878113ed) (w 0x1d3453c89e909aa 0x193435888370f76 0x19dc1f6840f0822 0x25ac4f589971226)) (q (w 0x89c2fb8427035a 0x10ec4a889db139a 0x1a5c50086931fae 0x15e458544d59e5a) (w 0x1dac68881d90d6e 0x2f643d887b30ede 0x14e429d84d51d02 0x244c79686971402)))) (q (q (q (w 0x89c4b589eb132e 0x27340d689db0bee 0x7667eb843b12a2 0x373c30e8b5917b1) (w 0x1cc45ca868b080e 0x25ac7eb8d2d03b2 0x89c2fb84271d6e 0x1444ed8a4f139a)) (q (w 0x26dc2948f2d1362 0x149424d89bc83b3 0x8142f7808b0b32 0x13443b787f3040e) (w 0x9040d044d5984e 0xf401989bd11ae 0x234292887b0936 0xa7c18745798116))) (q (q (w 0xb9c3ba84130f26 0xdec2bc8aa3040e 0x13543d88455076e 0x27ac4898fd707da) (w 0x89c21388bd12d6 0x11f457889db139a 0x26f429281a5028e 0x352453680ad080a)) (q (w 0x89c21384210fae 0x22f42ff89db139a 0xa7e7eb843b12a2 0x26f412087791fb9) (w 0x46c08685ad1896 0x3c0e384051ad2 0x280429e887b053e 0x14a4398872f0d2e))))) (q (q (q (q (w 0x17fc7eb84211e5a 0x27344d88051071a 0x22f44ed8a4f044e 0x26d4796429f83b2) (w 0x200459f873109ab 0x1444b5829f0c22 0x276c52782271362 0x3f5c0ec88bd0842)) (q (w 0x12c09588e0853f 0x227c12081a1033a 0x814309813302f6 0x2b0c1c683b710f6) (w 0x20d44eb886d14f2 0x1a5c26a8a01106e 0x3cb469687310d26 0x89c4d8805112d6))) (q (q (w 0x22f421089db149e 0x133a0bdcfd703b2 0x1f5c336804d0922 0x49c37b847b1b9e) (w 0x15e64f6812d0256 0x1f5c50880e31591 0x15e462581f303f2 0x1cda2bcc4210482)) (q (w 0x81c07d80930132 0x1ec43da876f0ec6 0x15e47ee88551356 0xe34823887b1616) (w 0xe1429e853b0bfe 0x1cbc34e86971402 0x244c7968d2d0e62 0x25ac22489eb132e)))) (q (q (q (w 0x293c11389b100a2 0x14a47eb842113b6 0x17cc0bd8607070b 0x276c4e685e70bea) (w 0x26f20bdc1d9117a 0x15e423d88d702de 0x14f4015887b0de2 0x1cc439786971402)) (q (w 0x2b0c30885291a5a 0x17fc3d887b91432 0x3adc229867b17b2 0x10840bd8427053e) (w 0x19dc7eb81d9117a 0x11244e689ed1e5a 0x89c4d8805112d6 0x2e820b7c9db149e))) (q (q (w 0x11ec3df829901ba 0x1bc461385230a3e 0x1cbc34e86850af2 0x101c61c804b0e62) (w 0x9f419d878f113e 0x373c4a88b5913ee 0x11244f68d2f0876 0xb6c161805112d6)) (q (w 0x28047eb816f05a6 0x293c11389b11e5a 0x1b2a0bdc5b313b6 0x26f43dd8d3b017a) (w 0xac2dc8bc91032 0x112433b817b140a 0x14f443d852900a2 0x280429990471e5a)))))))) (q (q (q (q (q (q (q (w 0x276c52782271362 0x1cc40458eb4817b 0x2f64403840713d2 0x22f20bdc2270c1e) (w 0x179c2f985f7070a 0x14cc82380bd02f6 0x244c7968a010a72 0x25ac4e689eb132e)) (q (w 0x276c52789b100a2 0x26ca05ec52902de 0x2f40bdcf2d1976 0x17dc5348730817b) (w 0x201c41b861109aa 0x1444b589cd1fae 0x276c52782271362 0x56477841d9817a))) (q (q (w 0x281436583d30b72 0x1bc42c986131b9e 0x1c8453a8ac30dea 0x26ac2918835113e) (w 0x1cbc34e868509aa 0x101c43d90470e62 0x114c50b808b013e 0x7643dd874d13d2)) (q (w 0xb4c0bd8a01017a 0x89c0b782c305b6 0x26c4028896b149e 0x244c7968fd70892) (w 0x276c4f689eb132e 0x24d205ecfd7124a 0x2aec61f896b087a 0x2cfc26a416f9fae)))) (q (q (q (w 0x17c44ed86111002 0x260a0bdc16f017a 0x22c0578e1d094e 0x14a429e887b0a46) (w 0x28047a4904702f6 0x3f5c34986970d0a 0x17c44ed89cd1e5a 0xb0c028816f017a)) (q (w 0x13ec5fa8aa283b3 0x35ac30281ad1ab6 0x3f5c21384a7117a 0x276c4e689ed1e5a) (w 0xb0c028816f0be2 0x2d1c05e872d0b1e 0x7660ec829f9fae 0x3f5c21e8abb187e))) (q (q (w 0xe3621d86ca870b 0xe167eb83fd0709 0x3b9c5008be70055 0x286456186110a52) (w 0x373c3d887b90b66 0x107c393845317b2 0x3cb433b8fd7080e 0x5bc05e85f113b6)) (q (w 0x2f742b887fc87a7 0x17c44f685890b92 0x123c33284ce894f 0x1a2c23d804f0c3a) (w 0x129c5f387230b1e 0x3adc05e89db13da 0xac307404f9e5a 0x1ec43dc8a191586))))) (q (q (q (q (w 0x411c027838d0057 0x373c29e853310f6 0x14a477383051402 0x1442f889db0cee) (w 0x3f5c79680bd087a 0x104a182c449070a 0x1acc35a82f10552 0xdec0ea87dd1402)) (q (w 0x114c22a860508f6 0x1eec59f84fb0b1e 0x201c400868d0e5a 0xf4c182861102f6) (w 0x244c7eb83ed1e5a 0x17c44ed89ed13d6 0xc161c2816f017a 0x37d41e9ce290719))) (q (q (w 0x1440b789db02f6 0x5ee7eb841b087a 0x227c3918ccb0e1d 0x26ac1e986cb076e) (w 0x1440b789ed08aa 0x3f5c05e843d0876 0x5ec29990471d6e 0x3cb44ed8449060a)) (q (w 0x321c3584385870a 0x1bcc7148bdd0d26 0x1ee40158b3f1586 0x19dc0bd83850f6e) (w 0x2f42f889db1e5a 0x3f5c182844902de 0x5ec7cd8a0082f7 0x3cb47eb83050836)))) (q (q (q (w 0x5ee7eb892513da 0x22c2182c9251fad 0x114c73187b91a8a 0x3f5c14f84070836) (w 0x2f42f889db13da 0x3cb434b830502de 0x1d4c1e08d8c853f 0xcd421d8a0512a2)) (q (w 0x27347eb84270a1a 0x11240b785f113b6 0x2dfc30e8051060a 0x1a5c34684fb1b16) (w 0x2d1c79689ed017a 0x24214fcfd7053e 0x3bb443d80db09a2 0x107c1a28e4d212a))) (q (q (w 0x27b47968fd7053e 0x5ec05e85f113b6 0xa7e02883050892 0x19842478b490ead) (w 0x29d421d868b0c3a 0x11ec21f8e1d084e 0x1cb4346858f09f6 0x107c1698d190d3e)) (q (w 0x27b47968fd704ce 0x2f42f889db139a 0x112414f835500a2 0x1c421c2c17b060a) (w 0x27b4213804f199e 0x2f42f889db139a 0xae45d2835500a2 0xa7c1c2835103b2)))))) (q (q (q (q (q (w 0x2d1c182817b0892 0x16cc389404f9fae 0x13c203872717b2 0x5bc05e85f113b6) (w 0xe141a882b9174a 0x5ec1828449053e 0x1ee4015874a809f 0xa7c500804f071a)) (q (w 0x3cb433b8fd700a2 0x112405e85f113b6 0x2ba47eb843d060a 0x106c20f88e08057) (w 0xeac149404f9fae 0x187205ec037055e 0x304c28e868b0c86 0x1cc4396868d0e0a))) (q (q (w 0x23841f382d30d3e 0x2aec7968fd7009e 0x5ee10f892882df 0xd5c6e38dad138d) (w 0x2e6c4e0869320fe 0x5ec7ee83e3139e 0x10fc1fd8e1d018a 0x30fc04580511fae)) (q (w 0x250c1db83591576 0xaf46fc89cb001e 0xdc4009816f056a 0x3cb41c389b1017a) (w 0x271a05ec02b0e2e 0x301413e8f691836 0x314716894320ae 0x22c4d880511c3a)))) (q (q (q (w 0xac38b8abb187e 0x7666fc89ca82df 0x2f67eb843b0179 0xa7e55b839f162d) (w 0x90443790331381 0x2e442c48da2860b 0x6640cf85b3060a 0x25044f48fdd100e)) (q (w 0x22c47f898b1386 0xac38b8943017a 0xe2c6a48c491c3a 0xb401a8c4706e2) (w 0x14455d8c3f0652 0xefc0bd402d9362 0x6742658bb482f7 0x336c4d743058332))) (q (q (w 0xf043218dc702aa 0x1c345bb89cf0c3a 0xa4c41b86b10c8e 0x84c01689e91202) (w 0x262c4e189c5060a 0x5ec7ee80bd11fe 0x22c1ac89431c3a 0x272c194838b04d2)) (q (w 0x30fc01587171a1a 0x2e444d880511576 0x1cb434e869306e2 0x3cb46238c491a92) (w 0x84c0f7867e805b 0x1c3c4e783c1180a 0x2404525806b00c6 0xb4099803502e2))))) (q (q (q (q (w 0x2714796872d0d3a 0x38740bd8fdd017a 0xd6401587171286 0x31240458abb187e) (w 0x311c1b8838b1a92 0x67c06b819c805b 0x273c1e0816e81af 0x35c6c58ccb1396)) (q (w 0x43405f80c51d6e 0x3c009811b0226 0x38740bd8fdd005a 0x22c4d889c51e5a) (w 0x2f41ac8abb187e 0xac38b8c471286 0x2f609d8b8c805b 0x100c7eb843f0059))) (q (q (w 0x1c5c716402d9fae 0x41da0aacabb0056 0x4cc7b48405123e 0x3cb455189e5034a) (w 0xb421d802b0e2e 0x3f5c4d880510116 0x2ccc7a88ab682df 0x2b4c01a891f1ed2)) (q (w 0x22c47f89c303aa 0x101403581cb1286 0x5be21d816f0586 0xac38b8fd707da) (w 0x30fc1948e1d005a 0x5544d880511576 0x145429684d886af 0x12c456a848b208e)))) (q (q (q (w 0x1acc358806f0a52 0x247c17489c71202 0x3da4165814704fa 0x1f5421d878d1286) (w 0x17c72b87410f9e 0xa43b7820701fe 0x2d8c45987b10266 0x10847408ab7162e)) (q (w 0x1f8441b8357080e 0xfb4194815513d2 0x270c79686771fae 0xac38b88ff1316) (w 0x30fc04589b100a2 0x1e82014ce1d1576 0xc7476140ff80de 0x1a24161861d16c6))) (q (q (w 0x13c45880ff0d1a 0x22c4d88051080e 0x3cb434b8abb187e 0x31445b780c086af) (w 0x3b9c18e816e86e3 0x1cc4686858f06e2 0x27147eb83ed06ae 0xb455d8c3f1362)) (q (w 0xa44e586971c3a 0x554796802b0e2e 0x5560e381ee8053 0xdcc21d83c11285) (w 0x1b841cc8155210a 0x13c7148d0d139e 0xd2c069908f01ba 0x3f5c34b88970a92))))))) (q (q (q (q (q (q (w 0x2aec61f802b0e2e 0x3c00980c5017e 0x55679689b10052 0xc3452582c31d6d) (w 0x1ec44e38a4d1262 0x415c5428f6904fa 0x3144e28f2d1666 0x3f74014800f0026)) (q (w 0xca470e89431282 0xac38b81551396 0x30fc04589b100a2 0x174406b416f9576) (w 0x30721abc1331ed2 0x4cc7b483570ba2 0x44466580d686af 0xb0c2028eb70216))) (q (q (w 0xa7c203835713ca 0xedc1e08fdd139e 0x10ec4a1816f1282 0x22c4e28f2d1fae) (w 0x31405f8e1d005a 0xca4014800f0026 0xac38b81551396 0x26c40288abb187e)) (q (w 0x2aec01587171c5a 0x272a014cfd7087e 0x1a3434986970d66 0x1c5c796851109a2) (w 0x14cc4e0402d8056 0x14cc19489d681af 0x5562998a508217 0x5be1108def17f9)))) (q (q (q (w 0x273c1abc3c106e5 0x3ac07343719c52 0x123c6ad852281cf 0x190432186830d0e) (w 0x29fc04f89c7208e 0x1c5c4e28f2d061a 0xa44d880510056 0xe1616181351c3a)) (q (w 0x332c30785f11999 0x273c38889c10b66 0x115464283c11fba 0xac38b89c51e5a) (w 0x2aec61f89b100a2 0x29343d887951586 0x3a4c2848ccc871b 0x273c3888bbd1996))) (q (q (w 0x115464283c11fba 0x26c402889c51e5a 0x2aec7168c3f0052 0xac38b89cb026a) (w 0x1bc45e187108733 0x19044e3439f8e1a 0xf0434986811706 0x14941cf89cf1736)) (q (w 0xeae4e28eb70a46 0x27a43f088370059 0x262c4e1809f0a66 0x144015871711fe) (w 0x30fc09a8e1d1362 0x37d41cc402d9576 0x411c1d5852901d6 0xa40288f2d005a))))) (q (q (q (q (w 0xe341c28131187e 0xd545d281351c5a 0xab401587171396 0x2aec4d883510572) (w 0xac38b89c1063a 0x3ae53a8baa805b 0x304c009881d1121 0x13ec30e847b01d6)) (q (w 0x3bb4396868b0b1e 0xb4169869f198e 0x27147968fd706aa 0x250c55d80291362) (w 0xdc2016c02b0e2e 0x3ae4e2908f18a2 0x1a541a7909508f5 0x18444e042d39162))) (q (q (w 0x27a440382d30a52 0x27147969047013e 0x1c5c47f898b1386 0x38744d880510056) (w 0xc7455d8c3f026a 0x18f430e42d38be2 0x2dbc555904f0a4a 0x163c37080eb05a6)) (q (w 0xb434b87311a1a 0x27147968fd71c5a 0x2aec61f81350052 0xb601587171286) (w 0x190c2888517208d 0x14a430e84d1011a 0x22c45bf868d10de 0x1c5c7968697211e)))) (q (q (q (w 0x38744d880510056 0x3ae15682b9026a 0x273c36783c10745 0x2a641cf81470b42) (w 0x11f473d90471462 0x134430e86310c86 0x2714796868d0d16 0x26c4028802b0e2e)) (q (w 0x30fc09a8e1d0052 0x18426c42d39576 0x39ec29681e30faa 0x148c823837193f6) (w 0x1904321868108fa 0x273c7e783c1138e 0x1c94359870d0a52 0x272c1aa82d30d26))) (q (q (w 0x3cb433b83fd01d6 0x26c402888ff1316 0xad420d8e1d0052 0x241c02782ad0572) (w 0x2cfc3d88af31632 0x108484284530f6e 0x4d401587171fae 0x2aec61f8407063a)) (q (w 0xac38b8943005a 0x3ae0468afe805b 0x2acc0258f6910de 0x3f7a169c3e30582) (w 0x3b8c12f82e3123a 0xe9c1dc83bd06ba 0x26bc7b48e7f15fe 0x23fc4c589c31566)))))) (q (q (q (q (q (w 0xf7471687171286 0x21ba1c2c7171fbe 0xb4c16082230096 0x37a41c2438d87c6) (w 0x1bcc34e8e64870b 0xe121ccc3dd1c52 0x3f7419486310c3a 0xb46fc89cb0676)) (q (w 0x14413e81351c3a 0x250c55d8c3f1362 0x3f5c796802b0e2e 0x27c7368f0e870b) (w 0x332c634439f84fa 0xeae2928a3114ea 0x38b457f808d10de 0xe9c366839f208e))) (q (q (w 0xf8c55989af1ed2 0xca419d8fdd070a 0x27147968df91396 0x30fc09a8e1d0052) (w 0x14413e802d1576 0xac38b89431362 0x36c6658d62870b 0x149c29284db098a)) (q (w 0xe7e2868631138a 0x4dc1e9c3bf0749 0xc3c2268208884f 0x18dc40c874d14f2) (w 0x9f41d383a50d9a 0x129e2e885ae889b 0x27c22681331ed2 0x109c7ee839f208e)))) (q (q (q (w 0xa479683850c8e 0x2aec61f81351c3a 0x250c4d8805104fa 0x3f721c2c02b0e2e) (w 0x4cc7b48137094e 0x1c5c4a181351c3a 0xf8c7ef44278056 0x21bc6f483990756)) (q (w 0x824823808d073e 0x3f5c4e0907f1e46 0xac38b89c51e5a 0x387401489b100a2) (w 0x18c430e8abb026a 0x109c1c287a9160e 0x113611187a4873f 0x129e4e587ad208d))) (q (q (w 0x3f7410f833b1e46 0x109c226886f073e 0x3cb41c287a9160e 0x2aec61f81351c3a) (w 0x26c4028827d005a 0xe1601587171286 0x3cb47918a85094d 0x26c40288e8f10de)) (q (w 0x2aec61f81351c3a 0x1ec4716802b0e2e 0xe943d48907160e 0x14413e802d026a) (w 0x2aec61f83c11362 0xe7e01587171286 0xc9c0468ad907d5 0x191c32481d8884f))))) (q (q (q (q (w 0x152c44b87e683b3 0x3cd2226c6971dce 0x32e42e185c109e2 0xca46488b8320ae) (w 0x270c4e0844d1396 0x109c43788ff1316 0x38b40ec827d0782 0x18741c289cf073e)) (q (w 0x26c40288f2d0c62 0x2aec61f81351c3a 0xb401587171286 0x2c2c72b86b6870b) (w 0x3d5423685fd0132 0x108425a876f1166 0x2a144eb8cb90f62 0xca447f898b1386))) (q (q (w 0x34bc470439f8aea 0xf047ee89cf1682 0x17c4696839f077e 0x26c40288f2d1fae) (w 0x4d483f8c3f1c3a 0x16cc01587171576 0xef425a8798873f 0x3a0435a83b90782)) (q (w 0x20043dd8b3f08aa 0x23fc1cf8611100e 0x14461f8329138e 0x2aec09a907f1362) (w 0x411a1cfc02b0e2e 0xa429485330a4a 0x411c1d589ce889b 0xedc1e08fdd10de)))) (q (q (q (w 0x1154642808d013e 0x201c32387bb13d2 0x11341cf86131006 0x270c4e28f2d20fe) (w 0x387401488ff1316 0x2aec61f8329026a 0x250c1c289b100a2 0x1c5c4e0802b0e2e)) (q (w 0x13c6ad439f8056 0x1a5c77387dd1d86 0xe144e3839f1396 0xac38b89c51e5a) (w 0x145c3444385805a 0x13c761861d075a 0x1a5c77387dd1ab6 0xac38b89c51e5a))) (q (q (w 0x1c4a1cfc385005a 0x332c23d86f107c6 0x2cc475b8647139e 0xb0c50c90470c72) (w 0x2c5c3c787b1013e 0x108402790851d02 0x27147968fd7080e 0x3f74194838508fa)) (q (w 0x26c4028827d0676 0xe7c4e581351c3a 0x1c5c4a18abb187e 0xf04834404f8056) (w 0x11e21d5c9cf1736 0x38b41d58f2f0ba6 0x271c30e89cb138a 0x206469a444d84d2))))))))) (q (q (q (q (q (q (q (w 0xfc4f483ab071a 0x411c251809f1c5a 0x270c7968269089a 0x11f401688ff1316) (w 0xcec7ee8329070a 0x38744d8805104fa 0x30fc1cf89cb026a 0x271c02789431576)) (q (w 0x3f7a027c02b0e2e 0x38b451a438d9bd2 0x11f41e08b311032 0x14413e8329070a) (w 0xe7c4e581351362 0x1c5c4a18abb187e 0x19b455943ab8056 0x3c941c6804f07c6))) (q (q (w 0x18747968fd70ba2 0x14413e833b1fba 0x272c09a8e1d1362 0x250c55d8c3f073e) (w 0x1c5c4e383ab139e 0xb4c1c6444d8056 0x12fc24883990532 0xb44e28f2d1fae)) (q (w 0xcec7ee861d070a 0x3a3482383ab139e 0x271c13e844d1ed2 0xe7c4e583291286) (w 0x2aec61f802b0e2e 0x4d470e89b100a2 0x19c41cc838c85a7 0x27147968fd7009e)))) (q (q (q (w 0x9f419d8fdd0c3a 0x4d470e89b100a2 0x2aec61f839f1396 0x271c1d589cf1286) (w 0x21ba027c02b0e2e 0xb4c109822301ea 0x1c5c02784bb0982 0x4d470e80290056)) (q (w 0xe140168abb187e 0x2c641b888dc805b 0x13e19484550f62 0x2a647b486a517fd) (w 0x2bcc02790470932 0x19dc22a87b1120e 0x387447f898b1e5a 0xe1423e8943026a))) (q (q (w 0x1c5c1cf89cb0652 0x14455d8c3f0056 0x13e01686311362 0x1c5c55d81351c59) (w 0x35c46e42d38056 0x270c04f89e90fc2 0x4d470e88ff1316 0x272c194838508fa)) (q (w 0xb4c4d88051073e 0xac38b8abb187e 0x1c4431e838c81af 0x407219dcf251682) (w 0x16cc6658c111462 0x2a647b489c10676 0x273c06b90470932 0xedc1df83c11fba))))) (q (q (q (q (w 0xb431882d3009e 0xe1423e839f1396 0x27147968fd71286 0x3874014802b0e2e) (w 0x10ec55d8c3f026a 0x91c07b40299fae 0xb666786588057 0x225446a821f0e0d)) (q (w 0x40544ec404fa072 0x2a4c0e4881481af 0x236a09ac213052e 0x3e8c4e942d3813e) (w 0x37b429b89d88677 0xe16262854e86e3 0x167a1c6c4b11459 0x14921ccc5bb0276))) (q (q (w 0x16c21cfc52709f2 0xeae24c856902c2 0x295a226ca3f1509 0x36c454244a78b72) (w 0x107c16884048977 0x384c33e8a7e8983 0x16e430744d58652 0x184a29bc5f10a5b)) (q (w 0x27c4f4454b8b72 0xc9c04684848a9f 0x14342e48334890b 0x3c40238248866b) (w 0x2b45cb40f181e6 0x101421e8d1c81e7 0x25d433f855c8ae3 0x18b480d457991a6)))) (q (q (q (w 0x174e82689548b33 0x11822ffc853143d 0x1aaa1a3c34707be 0x3f92303ceb30e36) (w 0x10fc83f862d8e36 0x10cc23b8639965a 0xf44322464d965a 0x91e12383468c8b)) (q (w 0x109a1a3c21f1281 0x38ec01644278446 0x18ae3158bba805b 0xbca32ccb0d1ab5) (w 0xf4406d42f38c46 0x1216111848481b7 0x1de22ffc00d0bfd 0x11c437e466d8442))) (q (q (w 0x19f635087308cf7 0x5ba33fc241154d 0x89c47e416f82e6 0x1a56195886c8d0b) (w 0x8aa352c8210fe9 0x1be40a7422b8b8a 0x1aae23988d0829f 0x19ea365ce911855)) (q (w 0x9ac2e3454d8a9a 0x234193881a8b8f 0x1b3635b82068cf7 0x1b3e2ce8f610e01) (w 0x1bce1ef83d90021 0x11ea084c10902e1 0x410c4bf46f58922 0x15fc07e86508def)))))) (q (q (q (q (q (w 0x2dc40be83a306f2 0x1d9c2df813b078a 0x2bcc42187ef01be 0x1bf6331861a8ca3) (w 0x2cb2382c71b13e5 0x10cc5964707887e 0x1c5e2dc8dda8e27 0x393a390cddb08ed)) (q (w 0x10123a0c41f0836 0x37fc30485070d52 0x186c32d87410e5e 0x2c4c3738b2117ce) (w 0x1d2e59685971e5a 0x1d4e39785071bfd 0x198c330874108f6 0x3414947578dce))) (q (q (w 0x12f416f85c70c86 0x11ec21e8aa90d52 0x37fc3048507080a 0x1b9c2cb8cfd0e5e) (w 0x186c3a585810eae 0x3cb45968b1314ce 0xabc1f18efc8d53 0x1d5c71e86a90e82)) (q (w 0x1d2c533861b0b02 0x165c79689ff1626 0x249c10446a9965a 0x1aa455a89fe8e97) (w 0x2e2c46346a99e5a 0x12d41bb82f28ef3 0x1ec437f870108a2 0x93418f83291476)))) (q (q (q (w 0x2ccc6e387730ede 0x51c04f8f230246 0xea60a383a88f03 0x1cba3ccc09f1751) (w 0x18cc24447a18e82 0x122408385a08913 0x16401282508913 0x30b473f8bff081e)) (q (w 0x29e406f84511af2 0xc24446338f76 0x20fc3cd8ef706be 0x97c3a2873d0f92) (w 0x115414e83770822 0x1ec473f8bff08a2 0x51c3b9876f159e 0xa7436744898782))) (q (q (w 0x11542de84110f4b 0x21343d8848908a2 0x2294852876f0fde 0xf040d689090c66) (w 0xddc06a47b3828e 0x1ec422880d588aa 0x22948528c2d0ede 0x152406c4377828e)) (q (w 0x2a1418e8f991d8a 0x11da06cc05108aa 0x3643dc8ac30a5a 0x14474788770c9a) (w 0xf043838e2b028e 0x1c4c37b8cfd0caa 0x179c202843d0d52 0x22e42108377034a))))) (q (q (q (q (w 0x3cb436489a70f66 0xf0459683ed0c9a 0x1c4c37b8cfd0caa 0x242c3838e2b0d52) (w 0x1ece38d899313c6 0x9dc18f861f0f01 0x48c5998dc704fa 0x6ec21e8051013e)) (q (w 0x2cb41f6864d06ee 0x1aa438986f70782 0x19543838e2b028e 0x1c6c4f1890b19fa) (w 0x157c2f747bf8f66 0x20cc1af85f909a6 0x1dfc12f86cf0f3a 0x11542078411053a))) (q (q (w 0x1fdc42687b108a2 0x2294852876f0fde 0x1efc0d689090c66 0x242c4f189930f66) (w 0x193479686c90e36 0x1bdc1e08b2d07da 0x38ac0a386a90e26 0x134e67e86550e0e)) (q (w 0x168424187810505 0x1b941af8003020e 0x20fc3ce87870b6e 0x1d143bf877b0d9e) (w 0x1dbc3d88455053a 0x4294616840f0822 0x23fc0a38579114a 0x21343f781d51386)))) (q (q (q (w 0x41e1e0898b0c66 0x51c36785b908ed 0x262c319884d0fde 0x3cb436483ed0782) (w 0x26c2078b5a8bdf 0xf042f78c05171e 0x270c4c588ff028e 0x2cb41918ba88bdf)) (q (w 0x1ece38986f70bf3 0x9443b7809b1af1 0x10442288b8f0f62 0x9760d4814704ba) (w 0xf040a387991665 0x1efc3d985ee8f7f 0x41c0d381a904ba 0xfb43268f2d0d92))) (q (q (w 0x33f432a83c1165a 0x38ac35487130dee 0x41e269898b0e0e 0x1e0418f81050c3d) (w 0x9f413b8b331b8e 0x10f4028809f0246 0xfb4326810706ee 0x1c4c37b83c1165a)) (q (w 0x1c1c71581470d52 0x270c47f8cfd0caa 0x3c245ff410789a6 0x1ec43b789071af2) (w 0x144747886f01b2 0x10840d28405087a 0xfb432688b306ee 0x1c4c37b83c1165a))))))) (q (q (q (q (q (q (w 0x1c1c71581470d52 0x262c47f8cfd0caa 0x41c4d384d31386 0x14a42a5847681b3) (w 0x1f942b0847d0a4a 0x23fc0a380991cae 0x201c3f78107134e 0xf04269898b0c66)) (q (w 0x1bdc67e86550d52 0x193459683ed0e26 0x3640d38f2d0d92 0x2ea404587071c56) (w 0x104436741a9965a 0x1ecc3d885bd08a2 0x2ccc6e3876f0912 0x23fc0a381a91af2))) (q (q (w 0x21343f781071386 0x134c4c580d90c66 0x33f432a86a90782 0x1c1c71587130dee) (w 0x1b243268b2d07da 0x1e9422a41a99e5a 0x1dbc24487b10b7a 0x22948528c2d0822)) (q (w 0x1fbc42681a90af2 0x41c06c81d50c66 0x134c47f898b1386 0x1bdc1e08e2b028e) (w 0x2cb41f686a90caa 0x1b2467e87070e26 0x11da06cc64d1e5a 0x20fc372857b0c1e)))) (q (q (q (w 0x1c0c38082a70e8a 0x3cb436487fd1086 0x2cb2083c64d08aa 0x97602881a9887a) (w 0x1b2439f83a10612 0x4f42fc83779e5a 0x1dbc4838205040e 0x11542078411020e)) (q (w 0x3d6a083c64d08a2 0x183c61e85f71316 0x2abc4d3809508ee 0x22c37086db0c36) (w 0x1c04099813d0286 0x28ec5618205040e 0x1ec43da87b90ede 0x7c533864d020e))) (q (q (w 0x41e7968cfd01b2 0x41c4f1871b1385 0x41e67e90a30caa 0x1e1c54280030505) (w 0x10443bd82f30e7e 0x188c25a82a7081e 0x1bfc1d1845108aa 0x1dbc51d8acf0f62)) (q (w 0xe10290a50ee6 0x2abc141c799134d 0x81410381330116 0x3cb45968a670c9a) (w 0x122667e80d9003e 0x1dec5428d310741 0x12d415382f30e7e 0x1bfc09e81430c46))))) (q (q (q (q (w 0x104420784550006 0x4f41af400388a2 0x1dfc14e90a51536 0x1b9441c883b0f36) (w 0x104400186270aee 0x1ec42288455081e 0x1dcc3b78a3b159e 0x3cb436486310912)) (q (w 0xfb467e86550c9a 0x2ea2001c107165a 0x39e4434410784fa 0x27c35b83eb134e) (w 0x1ea4583820704ba 0x1cfc7cc81071536 0x191c15386490e7a 0x103c208831d0c46))) (q (q (w 0x210c22884550dfe 0x195432686c90f62 0x1b847e58b2d07da 0x33f4001861b0db6) (w 0x188c31b425d9e5a 0xc8c04983770c42 0x103c2088ba90612 0x2cb41f68cfd0caa)) (q (w 0x27c76489a6853b 0x19247cc843d00a2 0x1ed451d86ff0c8e 0x193418e829d08a2) (w 0x3f2c5968a671b0a 0x7c30d86db0dc2 0xa767968cfd01b2 0x19247cc90610505)))) (q (q (q (w 0x11543da8a3b0dfe 0x241c50c8207053a 0x4f40a1825d0ede 0x299c6c2864d0266) (w 0x3f2c32a8b2d0df2 0xc30d86db0dc2 0x3cb467e80d9003e 0x97408390a484bb)) (q (w 0x2cb432a80031f96 0x23fa001ccfd0c9a 0xe001890b0e36 0x41e67e83c10ca9) (w 0xc596843f1c55 0x1c6c4594003820e 0x63c2d6425d9172 0x7d40fb812f0302))) (q (q (w 0x19c0368bb100aa 0x32020c0c25b00ea 0x1cc402a8cd91b32 0xb7c13382f90526) (w 0x347c20281810026 0x1b7436f86ef0c36 0x36400f8a671b0a 0x3cb4210843d19fa)) (q (w 0x1543974181965a 0x63e30d86d11762 0xa0e02a8a1319b1 0x21dc14ec3271335) (w 0x7d40fb812f0482 0x19c0c78d030506 0x101464782c300ea 0x15a440581c90982)))))) (q (q (q (q (q (w 0x193421e80510302 0x36400f8a671b0a 0x2cb42108f2d19fa 0x12542a68876825f) (w 0x16cc008847b07d6 0x29bc65286a10f62 0x1a941038f990ede 0x1cc44f1890b013e)) (q (w 0x974210872f0dde 0x34ea0c7cf2d165a 0x23442041f794ea 0x269c0fb887716f2) (w 0x193421e8051031e 0x36400f8a671b0a 0x33f432a81071e5a 0x97438d812f165a))) (q (q (w 0x63e00187071c56 0x17147cc855b0409 0x139c0da87d9026e 0x180c24d86ab08ee) (w 0x340c7805519b2 0x3614326871b025e 0x3cb406c801f14ce 0x38ac67e8655020e)) (q (w 0x4be001825d0e0e 0x11dc0da813702dd 0x5be2f88cd90d56 0x2b3c3d880d50745) (w 0x81485287730ede 0x2db206ac1370e2a 0x16cc53782070116 0x299c24d816f0b5e)))) (q (q (q (w 0x56c12e86f91e5a 0x23fc4e180d5036a 0x38ac59683ed025e 0x41c00186550e0e) (w 0x33f406c801f0c9a 0x63e3cc820682df 0x3e644378b2518dd 0x6a402886a507d6)) (q (w 0x1dbc3d88455063a 0x36140b789a7031e 0x3cb406c801f14ce 0x23fc4e180d5036a) (w 0x38ac59683ed025e 0xc67e86550e0e 0x21ba0b7c64d020e 0xa0c0fa8241053a))) (q (q (w 0x240403a806700da 0x14420285690586 0x5bc21e8ad30302 0x23fc4e180d5036a) (w 0xfb412e8421025e 0x1c1c59686551c56 0x299c32681070006 0x3cb467e80d9003e)) (q (w 0x19e21986f68007 0xe00180d5965a 0x186c5968d910e81 0x3b4c3018da2825f) (w 0x38f42d185c9025e 0x2ad430d87571642 0x2cb44ff8b130dce 0x7c5338d850006))))) (q (q (q (w 0xe7968cfd01b2 0x15428383351c09 0x1b9c7698dff1552 0x33f406c801f14ce) (w 0x69421984051e5a 0x2ec2097cb2d0006 0x186c02a8571191e 0x1b6c397872d1552)) (q (w 0x3cb467e80d9003e 0xc0d2843d080a 0x16cc390416f965a 0x186c3688c810303) (w 0x3cb402a85f10dc2 0x348048d4c831f 0x36846ce8db30932 0x6062f88180853b))) (q (q (w 0x323c036907d04c5 0x35c4509865885e7 0x1964536430980ea 0xbcc1848257159a) (w 0x63c36f85690302 0x7c32680550e46 0x10147968cfd01b2 0x4bc4ff8107087a)) (q (w 0xc0d284330dee 0x6060b786e1165a 0x63e5098b570a45 0x16bc3d88cf51669) (w 0x48c1888133149a 0x36143268fcb04fa 0x3cb467e80d9003e 0x2f3813e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932378),(5,14647012050793696149510),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,657604719695413264),(15,14362787926),(16,2312442301262406305528384630046738),(17,1271282688770091462077457424766480533688680471),(20,242),(21,62871263855890825760309384),(22,132505983983792),(34,995409880751382726),(36,12987016787981637378080),(39,105563720712225),(40,1425454),(42,133605495595214),(51,15705006144),(72,29319845682389375690997777),(82,995394484165582994),(89,34155991763780352463994912),(94,279800745413397015364444094489),(96,927837191354318991),(97,963870386419859607),(102,1040445326866129038),(103,1585381974309830688),(104,136904768463029),(106,1916992),(107,1080981568514555993),(108,15704932439),(109,9187564045425471750222),(111,3547447),(112,9187577554025263595719),(115,66498631664601462463430801),(117,14508844000472858901004305),(120,4219216619733198971018831429992583),(121,1085481323139833991),(124,1072180898969682281343115059214),(125,708186330525489717430808944659),(127,14027415695),(129,239478555724302879372056982676053456799775627191435274),(131,128650981154873),(132,7896026205551422775430),(133,465499610504731267044357824544),(144,1917157),(145,195611453197918226425913270294),(151,136904902672562),(152,1080969475833340078),(154,66498004470788910746787873),(165,118477903405421912725274630),(167,1035928528602734689),(170,299615645461932311582263738393),(174,8486466157489234174016),(178,8782716688776668839248514517295126),(181,1094492921246490777),(183,134156123603122),(186,614091710584585833374241325254),(188,1121528264315601077),(189,2398324455051618361358),(192,128657693049010),(196,9187573055922724602068),(197,15200626059232449781792),(199,8744783628215493673102),(201,616567893005260431327701336248),(212,1917103),(213,85765866643483),(215,708176662587380121594640662619),(216,616566986015747811328042590413),(217,1616822506151526422),(218,15704719384),(219,711654509138894875),(225,1825580289944514897476308764278790),(230,102265185861787),(231,7822338331537795268742),(232,102265051635847),(236,8670762414705407221850),(237,212523165492200682788326650029407069528578917757329434),(238,963870386419859479),(240,91278068836016347458822161),(241,279798327561762288056119066655),(245,9150670557278186832060),(251,8412683688093565460615),(257,102266997989522),(262,38219077857660543034895253730585075744),(266,702614320642777113),(267,10551947454772330766350),(270,86871620321313),(277,164715609380834053906844411840907626881046),(282,105563317993505),(287,7896075758342134489233),(290,869295894763380881),(291,869298093518168209),(296,282270278373146871828672757766),(298,74962256293718157952106630),(299,94018043199622),(300,98416089710726),(301,124804368777350),(302,15704752156),(303,14905419600110310195234),(304,92918531571846),(305,95117554827398),(306,99515601338502),(312,75264524574545525981036622),(313,194621209395299),(316,11437526317883373985814),(320,9187573055373639557289),(321,73450656252300062625079438),(322,10552379826725038841878),(323,1058472916629209118),(327,1040455773166362759),(329,819750800968704134),(330,1035929631336022183),(331,105563720744993),(332,1035927981531652230),(334,571997215260460432665081200814),(335,1318505194271295110744755803512846),(336,932325396946477086),(338,8412710712440176369806),(341,12987016787981905428497),(354,16107626608),(356,2920931929297993432087000225538080),(357,10994736881380184383498),(358,309053613271985774591433702950505797581122511250391071),(359,5030631863957386563715866889134251),(361,8486213898727913283599),(362,927847086824210465),(364,1058470171138973835),(366,837765199746654346),(367,1053937981860438154),(368,130305752514731),(374,1116998272919207993),(375,31131869222130632009891854),(377,180358987082180276038053842467723471753111696367239199),(383,70125667467947568205463687),(385,1085496716772851885),(386,564567458592767445992035500180),(394,71335294263840300300902575),(395,72846304000435343800713398),(402,13577348635934796931113),(407,11806208971389213605905),(410,75264524628593120563003584),(413,125906967576609),(419,2398324453952106733582),(426,1080969475564880016),(427,596758433233301089616807780384),(431,11289920815357093109778),(433,995414829023428760),(439,837769598330101906),(440,131955220938833),(441,596758433233301089616807788576),(446,26297162157915291007500302),(447,8966090515553747280019),(448,11806208973589243486237),(450,1080992017700995275),(454,297137347494756763937762803746),(458,121508719665298),(459,936862535235395729),(460,12618009843414642122777),(463,113813212414094),(468,103366957998188231465033759),(469,8966158069548157690003),(470,1062978719844016334),(473,1099008064873668765),(488,16712081601),(489,11437274089914821189654),(491,1085496717980836013),(493,1116979577060073505),(500,1116998273120780440),(501,11806208971939372072977),(511,1121529913650462902),(521,247606446115881701997610811420),(529,8412584596254762442891),(531,2398328957002448101393),(550,299616552525263421529146122272),(555,1026942225236975816),(558,68916926151810173283926151),(559,584374196584054767858239045771),(565,8855279414832968810608),(566,8296213649545309759541139105619982),(571,1917024),(572,1121528264047395029),(578,31132238202052500856758289),(579,12027664488512367419398),(581,12027736550504451858438),(587,9150548930945954291766),(592,136349643120727),(595,113643491678320666228826199),(598,891425031574052344718489354278),(603,131955422773392),(605,279794095989347741577211330592),(618,7464674486501718575143607777812527),(619,7626485626920758319577906935300162),(620,12175328519691929477130),(623,500915750973232424705161973518060919259202),(628,9187573048773214306472),(630,13245271208861257801798),(633,1094503917571096746),(635,124523344331401877609070604),(645,279803768576604364068803043350),(661,931005871429744064899861381174),(662,12987052816778924843040),(663,1020135437826175646525613670425),(664,136353804386393),(667,12987503189936136970272),(671,2028478670243140771177216585777168),(677,12987052816778589241376),(679,71946493708433412669367604883407241247),(680,941365585442832528),(681,8892389114798788903100),(682,1026919683100868776),(685,710614156725252678529719926816),(686,19647258430245742634549270),(690,118211795427475),(694,4340945741489597362302450498011150),(696,71637488802727365671534746),(702,16617236399593237087901235419493253126),(716,130304208887976),(730,1860102650487037974),(739,1121529914052722857),(740,1121521666105204940),(745,128655746875456),(749,136354006220952),(750,4665484102188652763256395961466894),(751,9150553451042148909206),(765,68915413320603656676008073),(767,7674777888649368551563),(771,1053947876390740001),(772,121510397894811),(779,1121528813870317737),(781,15705358563),(782,16242229475),(789,9150670557827942711496),(790,1053947876524908577),(796,128655746146337),(799,9150666051479267909830),(802,136905372663886),(806,1916961),(807,1080949679992610849),(808,849263441162063704976221536281),(809,118211527385238),(810,15704965174),(811,13282196222757367775272),(812,129756399468732),(820,1080925487582421023),(822,436899197472727065),(823,1117024664621465768),(824,1080992019110232232),(825,1117020816129196200),(826,1117024664621220008),(828,7896134288640320413774),(829,19647258389713345988214801),(830,132505916776636),(831,596756015861439356207826583692),(834,18777373921610477701906416211834716191),(839,129207784546474),(842,279807093454505574191325200401),(845,2398324453952576544793),(851,65287897906425678936473735),(853,118210990121095),(854,9150449853946866901047),(861,7084369427269700280343),(867,1080966172666748955),(869,1121530462130905259),(870,529526884168629542562048714466553277685786),(881,13872496542212319518776),(889,8412584594056007590023),(890,8412670174545703395463),(891,15705047104),(894,1121524965713928361),(898,128658296324187),(899,1917087),(900,131957033476281),(901,1117025214175510701),(905,1917121),(906,2398346975798534291481),(907,36574286124867380379582496),(921,118211593429015),(922,11142342363015744405542),(923,14351864145614343323654),(924,8671005660219421343883),(925,14499438098204019736582),(926,14315123789751604543522),(927,2312442300355490579888528234397714),(928,124807254859944),(929,15089733908562725388294),(930,15089887040847405711394),(931,4340945734233459909459250740641806),(932,279807093454649707523289243680),(933,279803768244540444497489870862),(934,3547439),(935,1080983221607956624),(937,1121530463942975676),(939,616567590404884160844261916859),(940,1062978719844106413),(942,3318037),(943,1121529913650028701),(945,3449113),(946,3514649),(947,3547417),(948,1292558934397468686),(949,3416349),(950,10551893412126692392977),(951,3383583),(955,8486322008206566809616),(956,7084369466306188484638),(957,14499591230488700059682),(958,14647165183078376472610),(959,14794739135668052885538),(961,3187015),(962,136905506881720),(964,3186987),(967,19647258394225192691089440),(969,3481903),(971,34155991687194967395319822),(973,3186995),(975,1085496717578084509),(976,1099003118413635752),(977,2892087),(981,118761685926023),(982,1085496716705530001),(983,711649014735487006),(989,3547457),(990,3252579),(992,14647165200672710262850),(993,3252585),(994,14942313105852063088706),(995,15052993570294320398402),(998,1035908187906162790),(1000,3187019),(1004,8892357580805170086086),(1006,132506923376816),(1007,3514703),(1009,465523393786755840861655188370248951742470),(1012,121508115734677),(1014,3514711),(1016,160950038534037874867708354574),(1020,827043686533867342118183862342),(1021,1080944184179867760),(1025,34155991763778153507848224),(1026,702641815480746012),(1028,74960116241692341310070841),(1030,8523368657784717566090),(1032,1099011914909532372),(1033,2941263),(1040,34155069282443334821085215),(1041,1523808),(1042,11843318655411645177888),(1043,8634116676221453066444),(1044,29319845686869884500394006),(1045,3579064710499651502097),(1048,9150512907648506642489),(1054,1499182),(1058,36574286156395326617550880),(1059,972895731106570441),(1063,222109201236019),(1064,918828892453724301),(1065,936862535235281035),(1067,1612416766616289350),(1069,100610615795727),(1071,113808983597127),(1072,132505715466441),(1077,12618117929806504124441),(1081,10551893420373029634070),(1087,1094503917571096749),(1089,72846451619411833512100011),(1090,7564079388915934544008),(1099,1085497266461343889),(1101,972895730905047175),(1105,927847086958428193),(1106,26296202859679909463449626),(1107,5050921703014810272329389951074478),(1111,65289410557456870878118033),(1112,132506923434153),(1121,4464634531228745654297),(1122,1914087023150120998),(1134,12322785372643577421855),(1138,1044962121035997319),(1139,12322843926036474355726),(1141,819735405792378934),(1143,837749804301860922),(1145,864771402066083904),(1148,927840490828922958),(1149,871610736541923756916582121486),(1152,80273610948698),(1154,80273610948704),(1155,3383607),(1158,74962293182703809685225672),(1160,133605831188693),(1162,133605831123122),(1164,24181431311140196295327758),(1165,63173938059685388611739663),(1169,14362001441),(1172,16926990841650492131713038),(1173,133606502006965),(1174,72846340947973834312122568),(1175,34156139337730741036646417),(1177,6288141257870824840332470433357874),(1179,931005870027791519697861410912),(1190,8855486620552029077654),(1197,963872582959571002),(1233,8486430115490425069607),(1235,15705161806),(1264,614091710584567810178229362838),(1266,14508844018487257410486286),(1268,71946493676246668789299004826024402958),(1279,16644915320),(1283,783705507583754289),(1285,864786793550454801),(1286,1080969473349263407),(1287,12322934001327489499206),(1291,11142342353119804121105),(1292,3383655),(1293,2629919),(1295,62871780463815627174445190),(1296,1364647868610920486),(1297,1117019159009239136),(1298,1117019161626460249),(1299,69518842983037269615321177),(1300,3088695),(1301,1117024659184681049),(1303,6420237140058287759494),(1304,1058459725644046478),(1305,1058459725644292241),(1307,2941215),(1308,1292568830941724704),(1309,3449209),(1310,1445722007819452472),(1313,3088753),(1314,837722313356206107),(1315,1117012018828288152),(1316,1094503917638443206),(1317,1026940026482163865),(1318,3383599),(1321,36574286124865180886564896),(1322,12986944725439260139551),(1324,136905506963666),(1325,279803768724178316658479456278),(1326,136905507045596),(1328,34156139369264188121284678),(1329,36573843430029008950460454),(1330,36574286196931022469922886),(1331,16309330098),(1333,3481959),(1334,972895730972352647),(1336,8412692695292820635790),(1337,36574286156377732552261664),(1338,1026937277300465809),(1339,8412670174545636294795),(1340,3547423),(1341,113647623771502378138214455),(1342,269902968788123804504984715298),(1343,11142297321521979711530),(1344,8966203116540420317386),(1346,11806425149669892284448),(1347,1080949679992873053),(1348,14206428078128464511811598),(1349,2150183023526277184971203076702218),(1350,8412683683694915035271),(1351,1523819),(1352,7084401006900166336668),(1353,105563720646689),(1355,1094477525801844870),(1356,932354531118497878),(1357,11437526296992653131814),(1358,3023207),(1360,72846267160992591470190726),(1361,14508844018487257410519054),(1362,10551974489564368805902),(1364,16375980203),(1365,132506923630800),(1366,132506923385002),(1370,136905506832562),(1371,19647258394216945615552526),(1372,103914385440826),(1374,1058460275534192779),(1376,6752269527285920596103),(1377,3514721),(1378,2892097),(1379,1445708812874547232),(1381,3481935),(1382,1053956125748215946),(1383,3449143),(1384,37887237359087562859652910133361606792),(1386,1040449725382910154),(1387,37887480728195765903539943364824760456),(1389,2312420019852856447709170228224006),(1390,1396217593001721878),(1391,36574286156372784414244886),(1392,1445722008624758840),(1393,11843201539279130247199),(1394,19647073926779507122053142),(1395,2810167),(1397,1876188),(1398,3449175),(1400,26599578080260235488083990),(1401,3383639),(1402,3088727),(1403,2547999),(1404,151046518514938761147261861910),(1405,1292563332980850710),(1407,14508844000472858901004302),(1409,1117010367546597430),(1410,2892119),(1411,3514655),(1412,1116998272918749241),(1413,14315123807345938333762),(1414,1876156),(1415,124527476532683174983434272),(1416,7084265876919165763648),(1417,136905506963634),(1418,1094504467595583658),(1419,19647258394225192422604814),(1420,3383631),(1421,279803768576604378913216659487),(1422,968388282987126926),(1423,1508763056686546982),(1424,136905507012824),(1426,132504909906065),(1427,1085494517078286505),(1428,2941271),(1429,255042247670909137507758366745),(1430,1917114),(1431,289712427268365146958739079202),(1432,13208413754460270542886),(1433,19647110820264355939139598),(1435,132505111175335),(1436,9150670557827942449320),(1438,132505715417264),(1439,3481969),(1441,8412692694743064821902),(1442,129206173802669),(1444,1040445877024596103),(1445,6494024117452704669832),(1447,1116998273120780461),(1448,1035877396009836583),(1449,1035927975893524519),(1450,65289669010057027776749704),(1451,1067478470241165512),(1454,1693488165703065656),(1455,6862832853051513225232),(1456,13872496542762679066649),(1458,936862532081139847),(1459,36573843362457421347078166),(1461,1116976274834137143),(1462,8412683685340961161351),(1463,1085492868750647503),(1465,13208332681418425950255),(1466,6715299469140554866704),(1467,129207784038539),(1469,111225640025575111036100625),(1470,13872496541113814548536),(1471,132506923581610),(1472,3579082724901046706193),(1473,299615645646426766220542205984),(1474,10588822942266880737311),(1475,134156593750236),(1476,8486475169637500305608),(1479,19647258430258388293386262),(1480,14765433011),(1481,454634856505781752285016908601761049657410),(1483,1085481323139809415),(1484,1085497268072218825),(1485,1117025764334076084),(1486,134155184119995),(1489,1080959577744744497),(1490,8855301948225745174700),(1491,3023191),(1492,1531950),(1494,972895730905194646),(1495,3449191),(1497,118211594215559),(1499,8412710711340798976150),(1500,1085485721589465289),(1502,125358889902268),(1503,7084401006900703273116),(1504,968389382498336903),(1507,31435871654542306642878486),(1509,9187577558973267247304),(1510,8560329705972183711912),(1511,58337054090517623562469515),(1513,1042418959786412277015595376678),(1514,15839469781),(1515,1121529913650503865),(1516,29319845722916825407553568),(1519,136354006221005),(1520,12986944727638752886809),(1521,7932964730244871307328),(1522,9187564043225576104141),(1523,136905573990569),(1524,118211594494102),(1525,6715263390866586460175),(1526,6715398548333900587023),(1527,1053956675907190982),(1528,65289927304997659861041304),(1529,7084400954666115129371),(1531,1292581477406097430),(1532,1302574),(1533,29319808829440772280672285),(1535,11437373169657520209951),(1537,1099011915513651410),(1538,16926990841650492131688462),(1540,57126209611323005865492512),(1541,1085462078800461854),(1543,1544788004408262688),(1544,29319698144468883111936022),(1545,121509860958346),(1546,29319698112917294823981070),(1547,1099010266179010764),(1548,10551803340134145040406),(1551,114363102093451),(1552,129207784562893),(1553,1099011914909311159),(1554,29319698112943136233275424),(1555,114363102478471),(1556,134156593627341),(1558,10551929453568162258970),(1559,123615100291544634567647238),(1560,10551785325185745502233),(1561,29319698112917294823981078),(1562,13577312604388730871887),(1563,26599578080272879938953242),(1565,1040450275608019079),(1566,12987052816778052313120),(1568,9187573055373639614631),(1569,1085496717980852429),(1570,122407096840658888262115334),(1575,55616491349509745386070151),(1576,1085492868750647441),(1577,133605831155925),(1578,1053960524197863574),(1579,289712427268365160154757873716),(1580,8855486620551492485288),(1581,111225344855148633803726895),(1582,837768498281513018),(1583,7084369463005371957271),(1585,13208413754460270772294),(1586,96723215973969593341706272),(1589,1040455771153162409),(1590,133605830647955),(1592,1094503917571219669),(1593,40546382714877364928629657437309501462),(1594,74961333870937287085834423),(1595,133605428207773),(1596,932356186829086859),(1597,132506990280809),(1598,279805884750272098667825020966),(1599,10551893412126692425745),(1600,1040450275608510671),(1601,119311374639250),(1604,8966158070098450620623),(1605,1914091971287842864),(1606,13097638680886774136866),(1607,1053937981860438159),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1611,12654903332112488210463),(1613,12483739702),(1614,1044962122311000233),(1615,1589872377649922080),(1616,53199119357155448965939336),(1617,8117414157133615882380),(1618,132505916514461),(1620,9187573055373639614641),(1621,134155184070813),(1623,1085496717980844236),(1625,127008761258150),(1626,851282596369686674),(1627,75264487762133718606119112),(1628,34155991687204313848217632),(1629,132506923532469),(1631,118211594018951),(1632,1062978719844114637),(1634,29319845722916825407553565),(1635,14765400237),(1637,1121521666105114777),(1638,129207381893308),(1639,125359158403281),(1640,827042477460455760500823244872),(1641,1085496717242679497),(1642,1121529913046163637),(1643,972895731106177177),(1644,125359158263965),(1646,1121528812326559913),(1647,8412692696942356586638),(1649,9187505488733570433170),(1650,1085494518957662409),(1651,134156593365165),(1652,1040450275608436886),(1653,8855364996965891448886),(1656,132506990485680),(1657,1085497266528559277),(1659,1085495067505336465),(1661,1094504467595583690),(1662,1917111),(1663,133605831139541),(1664,869295894964732061),(1665,133605830860978),(1666,133605830877365),(1668,118207567044679),(1670,134156593750204),(1671,4868288394207741119363356211920943),(1672,10551947455322220896270),(1674,851282595832750218),(1675,132506923507913),(1677,86871888756769),(1679,1022419930287661190),(1680,8486479672687237652682),(1681,7933036814230610911367),(1682,8670996656319037505724),(1683,1058460275534569670),(1684,133605830910133),(1689,1026942225639629000),(1693,968388282986668167),(1696,65288746528717261354746001),(1702,972895730300936330),(1704,8670996651920655474888),(1705,16376365229),(1706,34155991763780352531103776),(1707,571996609764109550677930729494),(1708,120960306487484),(1710,1121529911972421813),(1711,8670987639222433071242),(1712,62871226962395530910769183),(1714,7932816107058786025568),(1715,134156190752941),(1716,98416425255046),(1717,14832705692),(1718,1085496717578248403),(1720,114363102224523),(1721,1058470171206344843),(1722,11806425149670160793647),(1723,2373324208112046637570627813646370),(1724,10551929453568162258958),(1725,8966135548799832473746),(1726,8486470663288824971407),(1727,819750800968704143),(1728,8523368657784717525126),(1729,8486470663288824971398),(1730,133605092925618),(1731,8671005660219488985293),(1733,1085496718115152076),(1734,1589806406348177440),(1735,8523413684433464967302),(1736,1044962120432033961),(1737,968391031765778567),(1738,1040445877024710791),(1740,1040450824827379878),(1741,968361341193633816),(1742,1040455773166624934),(1743,8523422700980582056135),(1744,69823804979453883109982342),(1745,134154647208092),(1746,8855274904080005603375),(1747,98967590600800),(1748,11031603344631304355874),(1749,279794095952418218034696757270),(1751,128107534688406),(1753,127008760782983),(1754,963870386017198219),(1755,1035927976296177703),(1756,1035947225669755014),(1757,927828394320977935),(1758,12617969311018801094687),(1759,62871706577752443885592712),(1762,8744747597768737390773),(1763,26296202859679909463449614),(1766,7600923336362504347663),(1768,108202698242195238399959087),(1771,114912791191690),(1772,864790096045736000),(1773,36574286124867380446691360),(1775,73450914551752541345202310),(1776,1094503917571063974),(1777,8486466149785069477952),(1778,1094503917638443174),(1779,121510397894802),(1780,129207784399021),(1781,129207784300717),(1783,1116976276981891161),(1784,36574175471427282584936465),(1785,8892389113697934983342),(1787,83572547919905),(1788,132506923630768),(1789,73450730012249808406995078),(1790,65288783476248604570755208),(1791,136905507045564),(1792,7600878270131204579382),(1793,435806883542358030672054009992),(1795,36574175493945280184918033),(1796,65289927304997658451706002),(1797,6457072074813548388382),(1798,130307765969102),(1799,12987016787981905813536),(1800,13577348635934797389872),(1801,111225640025577860217970735),(1802,1085494518957547689),(1803,8892141388778314014750),(1807,869298093518282912),(1811,12483543070),(1813,15704768542),(1814,105563720204321),(1815,1094503917571219657),(1816,7600878300365559554063),(1819,8855473083357954695207),(1820,119311374590104),(1821,16175112368),(1822,136905507012792),(1823,7084252339176946802713),(1825,9150666051479267508390),(1826,8707921672960638042284),(1827,9150422813660022513722),(1831,124806650757288),(1832,1026919682631073959),(1833,1080992019110305960),(1834,13872496542763753201720),(1837,136904030462136),(1838,8486430102296889712670),(1839,4464580488031405129753),(1840,1121521114201645228),(1841,1026919682631098536),(1843,102264380407942),(1844,544755279439118145865691332752),(1848,134156257861819),(1851,9150620988537844391975),(1853,12322780866295170981919),(1854,100949106358957323512569887),(1855,11437373169657520111647),(1856,11806425149670160719904),(1857,11806208974138932191257),(1858,11437247068317056942099),(1859,968367938397724810),(1861,927794302950825999),(1862,23878056036510077672480790),(1863,2398328957001978265617),(1864,16711983320),(1868,12322888959833724805134),(1869,10551749296938616569873),(1872,747805852612901954708832616486),(1874,123617129618052973334986786),(1876,9039999101135031689382),(1877,864793393640513569),(1878,12987485162342346924063),(1880,8523413693231168536719),(1883,129206509478058),(1884,1085496716705767594),(1887,8966144558197707735208),(1888,117570471175457090184601610),(1891,14362820694),(1893,15237276345301798739990),(1895,19647258425752038678929430),(1896,132506923532405),(1897,136905506914492),(1898,1085495067438227601),(1901,1121529913650503862),(1904,1360184397399375886),(1905,122406174417886809864421391),(1906,133605428469948),(1907,132506923434160),(1910,129206173704365),(1911,15839207605),(1913,9187573048773751275677),(1914,1094503917570941109),(1916,128657223270486),(1917,1085494517279621265),(1920,65288746582760457151651976),(1921,1085494517682217105),(1922,75264229273503114548084790),(1923,188030850195478),(1926,2398346971400487747601),(1927,108202661326189092844003375),(1928,1058460275534078091),(1930,1049431081818857606),(1931,3579078226246335963158),(1932,1002758937318736161087940681743),(1933,26296534923593984359268377),(1934,9187577548526832779416),(1936,8671010164919097753807),(1937,10551893420373096783894),(1938,136903694655641),(1939,1121523313022820406),(1940,1121529913046384852),(1942,1982698),(1943,8670996659617572446408),(1950,23878683284360327426474001),(1951,132506923171921),(1952,9150404794861318774800),(1953,792356585258722879859044245536),(1955,1085481872895901865),(1956,279807093454708262015361998880),(1957,1080949679992332315),(1961,1292663392767180848),(1963,1916995),(1964,34348054096390127696811677979410665516806558728220),(1967,31435871654537908059422734),(1970,1085497268139008167),(1972,963870381855465495),(1974,240186664156269352916145717279),(1976,8117346603139205382289),(1979,6863008500583537827867),(1980,66498483964537087903039633),(1981,55617266144289887205113992),(1982,8117382631936224346265),(1984,1085494517749383337),(1985,1026940026213728456),(1987,842259452384034912),(1988,129206375235754),(1989,65288783413198209518993543),(1991,864776900026572833),(1992,1612413468081176614),(1993,16376242364),(1994,113643491624268673533354039),(1995,8154420235271450837128),(1996,16108044400),(1997,1085496718114914480),(2001,1031429878388105249),(2002,1121530463137374361),(2004,8855473044873370263623),(2008,8523413675636834746439),(2009,65288783422209257534333078),(2012,56825306493165181198278796),(2013,1026919682966642856),(2014,1049464069583937707),(2015,6862891410292029530143),(2017,931005871798895159290219675704),(2018,124807523311784),(2019,3579078221848289452046),(2020,7600896314764337471503),(2021,15705358438),(2024,9187577544676797251736),(2028,711652310518341665),(2029,12483493912),(2031,98967590600794),(2032,711654513232846881),(2033,9150512885652569923662),(2034,1053947876525031457),(2036,8855139800492855271457),(2038,75264598406561664846864536),(2039,8892389113697733558444),(2040,66800715464475091397607563),(2042,72846414748457629229113520),(2043,86445058939785592957034518),(2044,1117012018358452376),(2046,1040450275608486038),(2047,1058470170803527819),(2048,936862535571259531),(2049,1094498968694874259),(2050,13825949774),(2051,16107651184),(2052,69823878775441777262977166),(2053,574473094970082798742581854344),(2054,8855504605810728960144),(2055,564558995374124356240726499467),(2056,837701418608730139),(2057,10552240204141474078742),(2060,15436562534),(2064,128655343943704),(2065,12483428368),(2066,15680196381248863199246),(2067,1094498966211584147),(2068,8486466127797655748697),(2069,73753441172564230421250216),(2070,1117024663345430617),(2071,1117010367815032890),(2072,15704997984),(2074,13208765039629923311714),(2075,299615645461891771488432029721),(2077,4219216619733198953004432920502408),(2078,7084387477404552478753),(2079,65289853522512868277403784),(2080,8671005660219421368459),(2082,1499200),(2085,12886425664),(2088,8486367051903113371681),(2089,55616380669045303061651592),(2090,58034269170230913495998497),(2091,34154552733070276633559054),(2092,62871558931738411075223692),(2093,16644522104),(2095,62870636635067122243977356),(2097,74962330125735402235445422),(2098,1085496712611577990),(2099,74962293200719307437891782),(2101,8634116679520457720015),(2102,7674777882052298899627),(2103,8855121781696299016225),(2104,515044717463179285298995609736),(2106,8744815161659289624774),(2108,534854175943384603354314457224),(2110,118761685377159),(2112,927847086018904097),(2115,968372336846889098),(2116,571996609764109550677863374870),(2120,1581102),(2122,1085496717645291693),(2124,71335294236807155785498762),(2126,1080977166776877137),(2128,73450582442805770187129014),(2131,65289927079803932852248712),(2133,786491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x385424986d10b55 0x33f406c801f05e6 0x6d2179c66b1e5a 0x2cf4525831d068e) (w 0x3e64350847b05e6 0x63c4d3809f03c6 0x166464782df001a 0x604398857105f2)) (q (w 0x27fc083816f0dde 0x14437b8e2b025e 0x10f4219843f0586 0x299c6c2864d080a) (w 0x69479680d9003e 0x33f432a8b2d0006 0x36843688c80825f 0x13543808fcb0b66))) (q (q (w 0x1b8437389ff020e 0x195406c801f1e5a 0x28ec3d88a4d19fa 0x3a043db8b3f0f6a) (w 0x14459684170dee 0x5be326812f080e 0x29d435981e110dd 0x186c24c85ff0a52)) (q (w 0x293459f816f0db6 0xca474087b10f6e 0x7c5338d850c9a 0x101c7968cfd01b2) (w 0x3402884170dee 0x10fc71581ad1392 0x2cb4097842104ba 0x1234486416f8006)))) (q (q (q (w 0x171c5b785ff0932 0x546c2816f1f32 0x33f406c801f14ce 0x4bc20f841b1e5a) (w 0xdca0b7cb2d087e 0x1b84392886f18a2 0x186c7e586db090a 0x7c5338d850c9a)) (q (w 0x33f432a8f2d01b2 0x108412e81ad080e 0x105c37b81070006 0x122a0c0cb2d025e) (w 0x14a446e8477187a 0x190c3508d9e83c3 0x197c0f08b370d7e 0x50c3e781810c62))) (q (q (w 0x2c645618f2308da 0x11443d887b90ede 0x19342e389ff020e 0x36400f8a671b0a) (w 0x101c67e86551e5a 0x262c47f84170dee 0x4bc210825d035a 0x10fc715809f0006)) (q (w 0x9f41664107965a 0x3a0414f8b170f62 0x27c0838f990652 0x262c4e4816f134e) (w 0x10fc71581ad11fe 0x364533864d002a 0x33f432a80031e5a 0x97420d841f080e))))) (q (q (q (q (w 0x4bc20b86f70842 0xb320b7c051165a 0x1ec4194809f053e 0x1d5c71e41e19d02) (w 0x3cb41db83c113fe 0x364471e41e3965a 0x22c804429f8eae 0xb3613a8d4d20ae)) (q (w 0x11ec2d9880d073d 0x190c32386650e06 0x78c14f89ff059a 0x7844d38a99053a) (w 0x7c5338d851f96 0x33f432a8f2d01b2 0x3f7c4e4898b11fe 0x5bc21f8e2b035a))) (q (q (w 0x107c001842104ba 0x3a043da8a3b0836 0x14459684170dee 0x5be326812f080e) (w 0x135430d8b1313fd 0x293459f816f0c62 0x3cb474087b10f6e 0x101c67e86550c9a)) (q (w 0x272402884170dee 0x97421f8e2b035a 0xc596812f0842 0x197c59b864282df) (w 0x269c0c0849916de 0x3e642e3810713fe 0x38ac0d68fdf02de 0x7c5338d85087e)))) (q (q (q (w 0xc7968cfd01b2 0x108412e841b083e 0x10f40288b2d025e 0xa2c7544003965a) (w 0x4be0d59010820f 0x5be2418b1f1d31 0x25d20c0c4f909c5 0x7864e4899d0592)) (q (w 0x22520f1d03d12bd 0x1afa10acfe1042a 0x1a641d686c31f7a 0x250a14fccaf0d1e) (w 0x7e2164c893026e 0x7360e981cd00ca 0xb3632f8f650c81 0x233c4ce81c112b1))) (q (q (w 0x15a41b686de85bf 0xbe603581d285e7 0x1552184c37504a1 0x2c4c7698a5d0602) (w 0x84c0fa8296868f 0x2774511893686ef 0xf6c4c243ad93b2 0x11b63bc88e287b7)) (q (w 0x280a244c6ad1271 0x13064a789810782 0x134e46d8e5511c5 0x261444581551301) (w 0x5564bb897112fa 0x237c42e83c51be1 0x236c46388e31102 0xc0452e44d591aa)))))) (q (q (q (q (q (w 0x54482944e39da6 0x15860428a4a8a9b 0x23522b8ca4b214d 0x3f8c81b45799d16) (w 0x26944d4888f135a 0x237c04f89a88af7 0x17be0a8811c8b8f 0x166a0e6c1cd03e5)) (q (w 0x36747e541f38906 0x2d4a2fcc27504fa 0xe842ffc27d0e0a 0xf0422887b1120e) (w 0x10f40c4805113fe 0x339437b84070c0e 0x2e743978cab182e 0x158c36a86d708f6))) (q (q (w 0xc1b4865506b2 0x11dc0908b2d0052 0x335c1428e2a8313 0x2c1c4218b61036a) (w 0xda432a87a9120e 0x1b64370848d134e 0x2c844ff84930c36 0x16b409985ab097e)) (q (w 0x11dc0148b2d0006 0x187e1e080668c0f 0xa400183690caa 0x23745d44621965a) (w 0x1c0421f860b1c56 0x241c3038acb1086 0x1b8431083a30f4e 0x269c59086d913fe)))) (q (q (q (w 0x124c24684bf0c36 0x11dc1b4865506b2 0x16ac23e85ad0266 0xa459680030312) (w 0x1bb41fd872e8313 0x2cb4001818908f6 0xa0c4c1210052 0x3f2a303cb2d07f6)) (q (w 0xe9c3d38a6b1662 0x2e2421e80510bf2 0x4cc1b4865506b2 0xc2d5847d0b5a) (w 0x19a310c029165a 0x2cb43d38b3f18b6 0xe8a033c7310d26 0x1444d380670c3e))) (q (q (w 0x4cc310843d15aa 0x140c35085ad1f32 0x27fc36a86d309fa 0x181c769872f0e62) (w 0x19541ac818908de 0x2cb4014800306d2 0x1b5c640406788ee 0x140422e41898c36)) (q (w 0x3483e8a6d159a 0xa403380550242 0xe9c3d1861089fb 0x31545f781330a52) (w 0x19541ac847b091a 0x33fc2f8812106d2 0x18e403380550312 0x2cb400184770866))))) (q (q (q (q (w 0xc9c43746078052 0x1e4c583830f1a22 0x67230fc7a70f52 0xe9c1d08133076e) (w 0x92c0bd81b50c3e 0x22c05a80a71c56 0x180c291825d014a 0x964303850109f6)) (q (w 0x10cc37b863909fa 0x19541b2836d06b2 0x11dc596800306d2 0x6a4028802900aa) (w 0x17e45d440a580ce 0x19c02a8189014a 0xa400183690caa 0x3e4c4134067965a))) (q (q (w 0x1442fc861b0da6 0x19541fd843d177a 0x2cb4014800306d2 0x3e62052c0670242) (w 0x6d40858a4b0d42 0x27c4ff817b0782 0x38ac769873100a2 0xd6421f83fb087a)) (q (w 0xa400183690caa 0x19c23b8121165a 0x294085c9a700aa 0xa421986f70c72) (w 0x1952052c477165a 0xa400183690bfe 0x17440da4189965a 0x12ec1e083bf13fe)))) (q (q (q (w 0x19541ac86f70c72 0x2cb4014800306d2 0x6a6052806708ee 0x2a6c1e08907161d) (w 0x18e408586f68497 0xa459684770866 0x92c76989fe8217 0xc1b4865506b2)) (q (w 0x243212ecb2d0052 0x336456a8da30dce 0x218412e85891a66 0x1440d48f990216) (w 0x4841fd843d177a 0x1bdc05280670b66 0xc23b84330c72 0x1a32052c029165a))) (q (q (w 0x1b450582091ea6 0x232c4338a9318f2 0x2c442948a7511e6 0x149c28f808b20fa) (w 0x15a42b1898112f6 0x25c42d781330b56 0x1a242cc86908217 0x144c4098b308243)) (q (w 0xe9c57385a08353 0xda62218a9284bb 0x236a27ecfa91351 0x1a322ccc94b028e) (w 0xc7401645f99a2a 0x2f8440387bb08aa 0x40c48108ef9046e 0x362c2ea85cd0ba6))))))) (q (q (q (q (q (q (w 0x38f41e88b21076e 0x11cc23785f10052 0x333c49645d38cce 0xc5483645ff8b12) (w 0xcd46998ccf1d72 0xbec34b83d10c52 0x1b9c02a802d1a1a 0x181c4418b7e8c0f)) (q (w 0x1b9c686802d05f6 0x154596850d0c8a 0x2ad2303c0290ba6 0x304c22b80130406) (w 0x1e14365850d0d1a 0x343434b8e910c8a 0x4c64142038dce 0xe2418986dd05ba))) (q (q (w 0x33646998bbf0d1a 0xb479482fb0c52 0x1a5c68682030b12 0x1b9c1e885d3165a) (w 0x258a101c6070052 0x408a2e9c9c50e3e 0x183c109822f01ee 0x142431b88171586)) (q (w 0x8be23d8647057e 0x16cc2c48ccf1c7a 0x185413e828107c2 0x1447278bcb2032) (w 0x109476d83ff1936 0x80c2f88435086e 0x336445989c1165a 0x142601486e70ba6)))) (q (q (q (w 0x3443388ef51db5 0x1424218460784d2 0x2cb430385d319b2 0x2d12284c0290406) (w 0x2aa458a8bcb1a66 0x2cb4101871f0a12 0x1ca401486e70ba6 0x38f464f860e8a13)) (q (w 0x2f2c33882310b66 0x2aa46b38b152096 0x2cb401486e704ce 0x185413e822e8c3f) (w 0x396c2d98ccf2032 0x326c0288e3d1952 0xf845f38edb07fe 0x10c462e8435086e))) (q (q (w 0x1424455895f0c3e 0x17c420387290c0e 0x174c66c8b2d0406 0x11e2117c0290dce) (w 0x368c2c485831806 0x2cb42e98cd9045e 0x8be01486e70406 0x296455a83871c9d)) (q (w 0x18d459485a08a13 0x401476384830276 0x18543408c5900aa 0xf741ff8c9b1fb6) (w 0x40643238203079e 0x14242ac822f0cc2 0x13a40148b2d0d3e 0x35ac117420397ce))))) (q (q (q (q (w 0x3c941f184e8879f 0x2c821f1c4730baa 0x8bc2398ef30406 0xf3c596869f0dce) (w 0x412a101c0291bfe 0x10dc713804f02ca 0x29ac7878051088a 0x120c2cf87ef0fd6)) (q (w 0x147c64d90050276 0x185434086831cc2 0x12f42e68ec71022 0x3f6c10185b30986) (w 0x2f5c34f901907c6 0xf3c7798b2d076e 0x11c401486e71bfe 0x31ca0b2c22f08e6))) (q (q (w 0x412c07b813b1bee 0x79c0f68fdb1936 0xf541f082b50862 0x101c01486e709d2) (w 0x79e3948eef076e 0x3b1c0f3842f0c09 0x175426185cd0996 0x11cc238846f0b66)) (q (w 0x21c20f3c165045e 0x3e3c45a8977045a 0x13a42178d6a83db 0x1b9c77781e717ce) (w 0x1ca411784730052 0x13243c2416582ca 0x8bc0b28e3d03cf 0x14cc4b841658052)))) (q (q (q (w 0x14cc4b442039302 0x8be1108b2a845b 0x8f6023823d0335 0x9f40d9c1b30c6d) (w 0x3f6c80c8c9b0276 0x45c55a43cf86b2 0x42ac0f143e38232 0x78e8258fdb046e)) (q (w 0xd643d885b51569 0x4ec0f18f1b08a2 0xf547ed8c9b2096 0x3b4c20383b707c2) (w 0x17247638ccb0b66 0x2974596869d17ce 0x59457580290dce 0x412c0f18ece87ab))) (q (q (w 0x326c028813b086e 0x3b1c7698407079e 0xd6430a86630c8e 0x11ec2c08fdb156a) (w 0xf547f68e3d0992 0x1a745f38ccb0b92 0xa43738a5d165a 0x2bc21e7c16515d6)) (q (w 0x10423e8a610d8e 0x14a4820825b015a 0x40147868d212046 0x1447138b2b0272) (w 0x110c1d8904b03c6 0xf3c21a844106d6 0x160455a8fdb2032 0xafc30a868108f6)))))) (q (q (q (q (q (w 0x191c26486630566 0x3b1c1ea8e3d1fda 0x2f9c2d98ccb0b92 0x3b4c203869315d6) (w 0x2cb434e86970dce 0x4e60b2802914ba 0xe3c06881e70c0d 0x2cb434b813909d2)) (q (w 0x138c52e8ed315d6 0x1b72068c02902ca 0x4e63778b911f06 0x393c00b8915039d) (w 0x4e400a85550022 0x36f470085988273 0x166c72e859d0b36 0x269470889ac82cb))) (q (q (w 0x7ca0f3c6b30a66 0x416a1d8c049160a 0x5c73343cf81a2 0x318a1eac0150022) (w 0x76a1f0ce11153a 0x40045dc41db895e 0x11ea239c48d16de 0x2f1a257ccd90cfa)) (q (w 0x14aa284c483028e 0xe440cd4497892e 0x6dc45543918342 0x6ae0d5895d035a) (w 0x2f9a0dbc85101e9 0x192443a452b8dce 0x3ddc4a1459990fa 0x173629584e88b6b)))) (q (q (q (w 0x175623e817502b9 0x2bb42d085eb0415 0x181e3f087db14f2 0xd5230fc3290d65) (w 0x360217ec2fd01de 0x29b456a852500de 0x11e42468d508c43 0x191479085250a46)) (q (w 0x76c30744798a1a 0x189e11889dc83b7 0x3a12319c00f1bf5 0xd9400146358282) (w 0x1a7c3ac46399e5a 0x6c623a81b08c87 0x14ac748838f09d1 0x16b2326ced30f0a))) (q (q (w 0x32ca331c5630b96 0x18642498e2f1a9a 0x19c63008ee48ccf 0x1dd2114c2291169) (w 0x1db429a808f204a 0x1a9621e89548cfb 0x15f2354caab1301 0x56c47946ad8966)) (q (w 0x18545b946b782a2 0x10ec3448baf1276 0xbd418682dd0f22 0x14416186c3063a) (w 0x3b9c458834e8d97 0x16e43c28984869f 0xedc5768dbd0b66 0x2a4c6bc8dc70ee6))))) (q (q (q (q (w 0x22c05c80ad1196 0x1b5621d80d08d9f 0x3b9a372c43f2095 0x57207fca8101fe) (w 0x10141ac825d0d9e 0x51c0d285eb17e6 0x9764b9843b1276 0x1cfc3c480050595)) (q (w 0xdd415182e50e7a 0x1e4c1d383a5061e 0x82c3b98775159e 0x1b2404582c304ba) (w 0x1c7c47889790cee 0x25cc37288cb028e 0x25f421d893b04fa 0x97601b80391bc2))) (q (q (w 0xe94105837515b5 0x1e443ca8acf160e 0x1b3e13e831105de 0x51c367825d12ed) (w 0x412c38f843b1276 0x6c4b786c90116 0x25cc4ba86e51196 0xdc01c8de112fa)) (q (w 0x10ec35d425d80a2 0x219c112904b0cfa 0x2ac05d897712e2 0x37844be897304ba) (w 0x1b9446580370072 0x20ac0e086a484bb 0x2ac05d886712e2 0x16cc4ba86e51196)))) (q (q (q (w 0x25dc12e80350b5e 0x108445640bb8072 0xdda33ec975035a 0x15864bd804f0ac2) (w 0x3fc54682ed02a9 0x32fc4bd80d3010a 0x15405d86e50182 0xdc01c8de104ba)) (q (w 0xbb407f815481a7 0x34c0fa824101ba 0x22b433e85611da6 0x25d446581a5035a) (w 0x30401a85af197e 0x97402a80bb0dca 0xdc01c8de10876 0x1e4c77080fe8183))) (q (q (w 0x81c60a87750406 0x32fc37288cb0116 0x25dc01a85af0b66 0x24ec13e825d00aa) (w 0xe46f0897d0876 0x30405d8051006e 0x34e2108ccc8183 0x30414b804f1496)) (q (w 0xe401a85af12f6 0x412c12e80550dca 0x349c6c589808183 0x3764bd85290a7a) (w 0xc4418782e50595 0x3114403878d0e9a 0x37460a8613037e 0x255421d893b04fa)))))))) (q (q (q (q (q (q (q (w 0x2b44338a930e3e 0x25dc05d80510182 0x25d412e85af0b66 0x23c44b786770116) (w 0x232c4be80350036 0xdc01c8de10dca 0x191c32486a88073 0x29d44c282ed15be)) (q (w 0x31437686e704fa 0x412c21e8051017e 0x1b8449d803912f6 0x5842b48d690dba) (w 0xe4479815f0d6e 0x3e2205dc97d0266 0x20643a683110586 0x9f42c9863b08f6))) (q (q (w 0x14408e86dd0c2a 0x10f454b82f31276 0x123428e904b0876 0x2ec2d88d7d08fa) (w 0x25ec04588f30ad2 0x283205dc97d0072 0x1bc03680a7155a 0x2a0410189768183)) (q (w 0x28c10588ca81bb 0x3b9c6be8a0d0266 0x144c2f6852901ba 0x3044b880550a2a) (w 0x29e43ef830f063a 0x18ec40c88170e9a 0x1bc4ba808b0c2a 0x9f45bb897d0176)))) (q (q (q (w 0x2ea44be893b0176 0x37621e904a8183 0x42c21d847d0181 0x24bc0e085b312aa) (w 0x25d44c08a0d0d2a 0x1a5c43380dd00a2 0x1a3434989771526 0x2fc517806f00d6)) (q (w 0x143446580dd0072 0x3ae434c86ca8183 0x162c23d847d12fa 0x25ec08b86dd0b5a) (w 0x46408885b1091a 0xf8c4c240ff91e6 0x147407f898114ca 0x1b842d9847d0a36))) (q (q (w 0x1b742d685b10c2a 0x45c08c811118da 0x30405388f30176 0x25f406e80390116) (w 0x306271864c8177 0x37634b8cc1195d 0x3c5207fc6e70325 0x138463c410b857e)) (q (w 0x11ea08bcd810932 0x27a208ecc711c5e 0x66a0b0c327011a 0x92483841938b02) (w 0x9762dc859a8383 0x158643c808d11bd 0x1045ef858d0de9 0x9ac1568ac11a82))))) (q (q (q (q (w 0x56407a82fd06a2 0x9ae21a80ad008e 0x1d4a17ec66911bd 0x136c6af43518dce) (w 0x10d4221804e8b17 0x164e01a8b648b1b 0x2a3453a88851a45 0xcec02380ad0936)) (q (w 0x364c10984350886 0x10d41b4464d82b2 0xf361e68f7a86d3 0x4b40cd858901cd) (w 0x20c17d80ef14ea 0x12442eb40e79942 0x2b046a08041025a 0xf3407380110512))) (q (q (w 0x193422182970676 0x84c1b480ad008e 0x1060ac86d5086a 0x93c4b0895713d1) (w 0x1d345ec830d07e6 0x183c4038a79040e 0xfe41f8867a81cf 0x419a144c7f102b3)) (q (w 0x161c0c945d796de 0x25b43f888e28327 0xc343ca8ac30a5a 0x25b40ac88e28c9b) (w 0xfc4464415990fa 0x5642dc8bd901ce 0xc9c81140e78c9a 0x21c4144895e82b3)))) (q (q (q (w 0x136c67e428991aa 0x154c34b85f887e3 0x10ec2208c270a8a 0x18040d54553801a) (w 0xda48118b870cf6 0x18ac23d85490dda 0x10d482580290daa 0x110402884431c4e)) (q (w 0x174c2a983f10d2e 0x3cc1a743698876 0x101c1b4434f8a8a 0xb7458a834f03d6) (w 0xa436a800d086a 0xd3e21d86970882 0x2aa42038b1506d1 0xa423d86ed1a1a))) (q (q (w 0x174c2a983f10d2e 0x39a1b4c34f0876 0x331c11182890be2 0x1f7481181590116) (w 0xd3c1b480f3172e 0xfc46c5889b1d8e 0x412c71380510aa6 0x110c21d84410ba6)) (q (w 0x39e67e86d5086a 0x20f4079c3291005 0x16040b38bc082b3 0x88e36a8a470bb6) (w 0x191c32488e52031 0xf3c41181590513 0x88c0209045200e 0x88e29480e70b66)))))) (q (q (q (q (q (w 0xf3c0738289200d 0x106020858c8513 0x208c14485b902b1 0x41140739007079e) (w 0x14a41a7c0411d8e 0x226a111c2231136 0xd3c41181590b66 0x412c07390070082)) (q (w 0x2a120acc289086a 0xd3e1e585bf147a 0xda63978d530861 0xda46998591033d) (w 0x9041db83b506c2 0x10d4028826b1922 0x34ec22086ed0daa 0x3f6c1a7883c84d7))) (q (q (w 0xcc2dc847b04d6 0x40647638491007e 0x2b45a48d3b0a4a 0x104411853d2046) (w 0x164c61383f102b2 0xf3c07390070052 0x88c14484352096 0x308c2e940338876)) (q (w 0xcc314862f0052 0x2bb44358fda8067 0x1cd42668791033e 0x401c5248275075e) (w 0x43c3ee848f1966 0x3b1c23d811d0ab2 0x18641d583f10dbe 0xdac0018a6710fe)))) (q (q (q (w 0x389c21a904b079e 0x208a020c43b0886 0x1bb402080e7829e 0x14416e82f51552) (w 0x10ec01983cf0882 0xcc12b80290586 0xf3c01980e68083 0x43a0acc619021f)) (q (w 0xc30c810f8876 0x10ec0198e6706d6 0x208c083814e8447 0x1a2c682869f002e) (w 0xc1e782230db6 0x104733836b14ce 0x10601480330876 0xafc2df819f1fb5))) (q (q (w 0x31ac5798de50b36 0x20b42ac85870516 0x1acc36c8ec70e72 0x11f43768cff18a6) (w 0x35cc293818f0a52 0x1a4c34b90070652 0x2ddc344812100a2 0x412c1e78d0505b2)) (q (w 0xa421d85d3086a 0x5640208cfd09c2 0x10621d8cfd0052 0x15643588ba70b41) (w 0x3b1c02886d90652 0x110423e8ea90c8e 0xa2c6f08de51b3a 0x4cc30c8ef507aa))))) (q (q (q (q (w 0x174c21a904b0082 0x401c34f86930052 0x39c21d8cfd0d2e 0x39e21d83cf0066) (w 0x41e2708d710d19 0x13847338d69204d 0x39c087861919f6 0x10ec019802919fa)) (q (w 0x35c403b40338082 0x29c60f84dd00fa 0x190415e8e428083 0x133415f867480fb) (w 0x43e38f88b281cf 0x2a120acc5490b25 0x1c9c36e418f904a 0x28c108419f996a))) (q (q (w 0x1c7c4b640a3838a 0x363c2d48d7a838b 0x41ac7178d328447 0x15424c851f0c42) (w 0x2dbc6678c8884d7 0xb72135c05504d6 0x1a6418186c3062a 0xa262a08eb909b6)) (q (w 0x16aa051c23b0145 0x397c4ee40e181c2 0x1eb211dc945112a 0x101c686428b869a) (w 0x4dc79142d98dc2 0x107c35187308607 0x1b340d38736862b 0x167a0d3c3bd0e7a)))) (q (q (q (w 0x29f21a7c4830b72 0xf141d2436189e2 0x334400084d886d3 0x2e4c3c187d10916) (w 0x17042fe84df1616 0x2b0c3098611187a 0x1edc3dc8b19167e 0x184a000c5330f62)) (q (w 0x2bb43fe859f10be 0x18aa1b5c7730ede 0x11ca1d5c46f0d42 0x126431043af88e2) (w 0xfc66f080288797 0x10c62f985f51615 0x3f64239c43f03c5 0xa2245c449112a))) (q (q (w 0x12341cb435186a2 0xa21cbca7508f6 0x192411d43ff87fe 0x27746db89d513b2) (w 0x39fc151830e8477 0x1e4c3b98acf04ee 0x2bb43f142a38eea 0x1b7c01444918f22)) (q (w 0x163637780288aa7 0x19cc23884bf0bad 0x1b0c67886588b37 0x156430a85528bb7) (w 0x85e10b88a88bfb 0x3912106cda50419 0x2ad401446218866 0x190602a8a5c8c53))))))) (q (q (q (q (q (q (w 0x68a319c6330051 0xaf60738675057a 0xa2245c48b1115 0xd94014464d962a) (w 0xd9e1b3802886cb 0xa232cc6eb0051 0x1b7401446698db6 0x186630c80288ce7)) (q (w 0xa233aca970051 0x1b5c014467d8da6 0x1a8636880288d13 0xa2352c6e70051) (w 0x158c01446a98dda 0x159e2b380288ac7 0xa22b4c5690051 0xdb401446b78dd2))) (q (q (w 0x1876364861c86db 0xa235dca5d0051 0x292401446cb99fe 0x5ae0b580288d9b) (w 0xa2367c9110051 0x33ec01446d1922a 0x1b5640880288da7 0xa20bac1750051)) (q (w 0xdfc01446d798a6 0x1b66638802886ff 0xa236dccd50051 0x2c4c01446dd9c5e) (w 0x1b966ff80288dbf 0x2e6a373cd030051 0x38f401446e98d92 0x1bb66ae80288dd7)))) (q (q (q (w 0xa2377cd7b0051 0x3b4c01446f59a52 0x1c163c280288df3 0xa2390cedb0051) (w 0x13cc0144723914e 0x1ce6754802889e7 0xa23a9c9e10051 0x3fb401447579806)) (q (w 0x1db662080288eb3 0xa23bcd0030051 0x1b2483147819b0a 0x1e1681580288f07) (w 0xa202ac0550051 0x1d7c0144787a142 0x1e665e980288ebf 0xa2140c2810051))) (q (q (w 0x296401447a39d7e 0x1eb659080288f4b 0xa23d9cde50051 0x299c01446c98d92) (w 0xa0e14180288f7f 0xa2271c4e30051 0x13a401443e387c6 0x17362e6802889d3)) (q (w 0xa23e4cc770051 0x14ac0144347868e 0xbce17980288a57 0xa209cc1390051) (w 0x9ac01445d58baa 0x19c6338802884d7 0xa2333c6670051 0x47401440ff81fe))))) (q (q (q (q (w 0x67e0cf8028823b 0xa201cc0390051 0x30401442238446 0x198e33180288183) (w 0xa205dc0bb0051 0x24ac01447cf9bbe 0xa632080288fa3 0xf3a320cf4110cd)) (q (w 0x280a3eacc9b0782 0x1f5e18e83290fba 0x187c17881a70825 0x1eec53c8b3f08a6) (w 0xee41de88071002 0xf044f78999122e 0xba453f47e58652 0x1f1440f825f0cae))) (q (q (w 0x187c35a84f5096a 0x266448b8b3f0f26 0x68a25ac32913de 0x90409681f901ca) (w 0x22fc20881a681cb 0x1dd4229840701ca 0x16cc2f884b50f6e 0xca43f28a550c22)) (q (w 0x2c241ed856f0982 0xedc2948a750a92 0x245c5b583b9077a 0xf044f889ef1332) (w 0x3961ce844908da 0x69e4e085b9139d 0x104665181d303e9 0x1ac225acafb0415)))) (q (q (q (w 0x30921c6c6b3071a 0x10cc49d44f58a66 0x187e2378ff88adf 0x326a32bc2270add) (w 0x5842b747c5887e 0x58649e88e9128e 0x33644318bed042d 0x85e4a485450a92)) (q (w 0xca43498e711275 0x252c3248d550d5e 0x29d435485830eae 0x85c4a7816110c6) (w 0x201c4008a79167e 0xc1c29489490c22 0x38c407c41618be2 0x58440387fd127e))) (q (q (w 0x326c32a86570c22 0x231c29489531286 0x38341d940f98be2 0x221c1ee84c51e0a) (w 0x3fc3d686a51152 0x3e47e3866d0d0a 0x14a449e88e9128e 0x252466785f1118e)) (q (w 0x7c718893f0a02 0x250c02a84331276 0x394a07fc9451936 0x3c9c3d680db0a56) (w 0x3fc286894501f2 0x252466789430caa 0x195c64d40f98a02 0x3fe4a287c5118e)))))) (q (q (q (q (q (w 0x58623a85910609 0x3b40778c511749 0xe3e1c783e6842f 0xc5417b8b7f1659) (w 0xd5c4ff42f78e62 0x33640f683578dee 0x3eec5cc8b7f0767 0x176c5b783450686)) (q (w 0x1634354862f0dc2 0x15be3528727059a 0x2f3432e86bd0765 0xd141a1833701ba) (w 0x1c9c37085db0ade 0x1634166855505ee 0xb362a986a50c5e 0x211441885350c81))) (q (q (w 0xdca17bc5b90e2e 0x191c17b89771612 0xbec38542f78d7e 0x18be118895e8767) (w 0x189e4c28627117d 0x412c41182392045 0x195e21f83430c83 0x195c32ec6a30bb5)) (q (w 0x1abe1a185da8caf 0x195c54946bd8d46 0xd1432e46578d7a 0x5840f146578cae) (w 0x160c0cf86730226 0x33cc62886a90e56 0x10bc21483e703da 0x9b41ce8657083e)))) (q (q (q (w 0x84c351826f04ce 0x255431788aa8227 0xf9e20f80d082c3 0x44c35186e50226) (w 0x10bc35186e48c5f 0x7c1e087168caf 0xe7405284770dee 0x1b8439885f10c5e)) (q (w 0x27fc351842f0e5a 0x1014411465d8cae 0x375c561861100e6 0xdcc3dc852916de) (w 0x2e5a1b9c3c108aa 0x24468f89710072 0x412c4bb8867080a 0x104a1b9c4d106e6))) (q (q (w 0xcbc22a871f0772 0x18dc40c87bb1e86 0x26b45b786bf0c8e 0x277443e8e770122) (w 0x245c4c289cf13f2 0x185433e837313de 0x13440288b7f0c9a 0xd1419b8fbb095e)) (q (w 0x19747cd8eed063a 0x9bc133826d073a 0x195c0ea862f05c6 0x1b8439885f10ce2) (w 0x1abc351842f0e5a 0x2322048c6a3085e 0x25744af895b17f6 0xcbe1ce801f1156))))) (q (q (q (q (w 0x1cc21b9c4290d79 0xf0453944299ad6 0x412c6fc86470c23 0xdcc31783cf165a) (w 0xbdc0e2465787da 0x71602883ed03c2 0x7142b7863d0fb1 0xdcc19b83450c5e)) (q (w 0x1afc27d90950be2 0x1404315826b003e 0x18141378d6b0dca 0xbec398872d0b1e) (w 0xe7404886a30cae 0xbec63d8610838b 0x1a8c18a873112da 0x14041ab41e18c5e))) (q (q (w 0x107c396858f0c0a 0x24431786a3165a 0x9be0e281e106e6 0x160c68687570765) (w 0x9bc84a86050d52 0x7860e2809103c2 0x163c30290950ded 0x255420f87310e5a)) (q (w 0xdcc04886a303c2 0xf9c37241c5838a 0x2cb20e2c6a3038a 0x107c554870b0c9a) (w 0x1b8467386a305f6 0x339c20f80d1038a 0xd5a0e2c1c50dc2 0x425437083730c5e)))) (q (q (q (w 0x1cb42c786050a02 0x101c37280910e62 0x1cfa048c6a3038a 0xe841d2810106f2) (w 0x277456384548203 0x14e430641c5930a 0x9be21687d083c3 0x38b413786970c59)) (q (w 0xd1404180f684df 0x5c1a58f4685ef 0x3144026826f05ee 0x2a4c19d804f19b2) (w 0x3d2137c6010426 0x19ac266859b018a 0x12bc6288efb19ee 0xd3421b8e3b1f36))) (q (q (w 0x10ac1e88013001e 0xf641ef8016866f 0x444586833b860a 0x874043812703de) (w 0x10ac07f8113066e 0x180c137843507a2 0x9be00982130c02 0x274c46c821b116d)) (q (w 0x11ec026802a866f 0x22aa015c34d18a2 0xd5e45984330e3e 0xcba1b9c34d1649) (w 0xece0a884330e3e 0x4a44e089dd0676 0x8541ab802b0436 0x346c1b98089066e))))))))) (q (q (q (q (q (q (q (q (w 0xf4408980130426 0x9bc14b843501fe 0xcec1d988d286af 0x23547f0802b0252) (w 0xdcc04483571816 0xf4407f8113066e 0x9bc14b8d1b086a 0x68a094c2130026)) (q (w 0x52137c6f3008e 0x17ea19dc3d907be 0xcec23081a3084a 0x16242c8826f0f5e) (w 0xac02681b686af 0x3f841ab8c5108f6 0xd3419b812911aa 0x44c1098d1b06e6))) (q (q (w 0xa5c21a80ff07a2 0x5415f81a2836f 0xe54212802d0d82 0xb619d84610e52) (w 0xd5e482821b1009 0xac7cb80351c05 0xb40448357008e 0x3fc08981b7042a)) (q (w 0x10d41e8834d06e6 0x84c14b8d1b066e 0x3e6c596402b8252 0x89400c4089869a) (w 0xd2423041b7920a 0x4ac0db86f30022 0x74c044808703de 0x10ac30181290426)))) (q (q (q (w 0xf44089802b0866 0x152043c43501fe 0x4ac1828171075e 0xb423d8349002a) (w 0x84c043800d0676 0xac30186010252 0x10d407f83d10226 0x8742198088805b)) (q (w 0xb6016802b0856 0x21e11387dd0ded 0x2261138d170ded 0xe4c1c38d0d0005) (w 0x4ac04481a30227 0x21c1a58dd9085a 0x13c02682f7044e 0x21e109802b1526))) (q (q (w 0x1ec0cd815b1209 0x3e1c17c408983d2 0x4ac1c881ef02b6 0x19fc1a58da7085a) (w 0x13417b80891ac2 0x31440438213009e 0x180c094847b1526 0x226016802b0c02)) (q (w 0x3bbc0b886b905fd 0x369c78083911bfa 0x13417b81290696 0x241210ac2130056) (w 0x7a403d819b006a 0x22410a8d6101ea 0x21c027804d0426 0x4a423d8a9318a2))))) (q (q (q (q (w 0xb401586010c06 0x22468b84768113 0x2a4c23d8c51010e 0xac3018601005a) (w 0x11ec68b8e2a805b 0xb401586010c06 0x382c35380c4810f 0x3d40f4807b0542)) (q (w 0x44c6fe408981ee 0x21c0448e17085a 0x2a4c0278c51009a 0xb423d81290426) (w 0x21e01586010c06 0x21c044c4331c4d 0x10ac586402d805a 0xac01689d31f46))) (q (q (w 0xb670f82928057 0x21e0068d9f1b1d 0x3592016c4350059 0x8dc114411382be) (w 0x4a471f89768253 0x86c4e041298916 0xe437b42159166 0x8a65fb82088073)) (q (w 0xa863db8b3f0d61 0x104a17fce810652 0x3cc17882a906f6 0x14cc62d8a851d02) (w 0x200459f88070f76 0x19e44cf42a98092 0xcde1e08450860b 0x174c3df83fb1619)))) (q (q (q (w 0xdce2f88e0e86af 0xe1e29e83330d65 0x24121c9c4370c41 0x2a4c0538395a0aa) (w 0x167457a87028767 0xebc53b87d887cf 0x29d429043af86ae 0x1cc0f84425814e)) (q (w 0xd5c21244af80d2 0x13362a48c16884b 0x164a195c32b01d5 0x11c401981710aae) (w 0x148608a856b08ea 0xf400684e70a4d 0x5c42908b87006a 0x161423a8de70066))) (q (q (w 0x1ad2290c1150ad6 0x1444658b3f0652 0x167421e84330fd6 0x238c2dc86491c4e) (w 0x236c46f88d50182 0xf401d83f10266 0x15be64b859c8aaf 0x2bfc7b6809301c9)) (q (w 0x40b4581832904fa 0x14a400f82270ade 0x37c56e81a281cb 0x167445687ef0482) (w 0x261413e85b917f6 0x1c7c00f80e51276 0x163e2dc856e81cb 0x14407289f912fa)))))) (q (q (q (q (q (w 0x7c099843d0866 0x14a4017801b0186 0x90455c81cc81cb 0x326c817832f0ade) (w 0x4cc38f80e5079e 0x15ac2c3801f0ab2 0x14a4061852102b2 0x5c401e803b07e2)) (q (w 0x320c6f380c10066 0x11d42738557022a 0xf4293800d0ad6 0x5642c98529006a) (w 0xcc0b8801f0a42 0x4546418de70ab2 0x8fc6b3826e81cb 0x163c4ba423f86ae))) (q (q (w 0x2e0a137c9cf1382 0x32ac0288693052e 0x2754411843d0e56 0x25dc01e803b07e2) (w 0x39458489dd13b2 0x4cc060823f04de 0x139c2ab85850b0e 0x149c006856b08ea)) (q (w 0x164c2948035007a 0x379c061852102b2 0x4540b8801f1906 0x19ba061c5590066) (w 0x1342678b7f09d2 0x96c131826508f6 0x349c0b4825704c2 0x29d40fb83cb10a6)))) (q (q (q (w 0x16a42d28033022a 0x3961ab80c30ac6 0x1a3c33785192015 0x98412d90650d22) (w 0x1a320acc35704ae 0x894195423f8d3e 0x9be43789cb16a6 0x322c71b432b91a6)) (q (w 0xf2e1048aff0eea 0x139e11284332045 0x146604583cb0766 0x148613e86490f2d) (w 0x231c46d88df11c6 0xb0228cc08b0a32 0x146418e8a0d0676 0x11ec262823f002a))) (q (q (w 0xa6429486930a06 0x1b428f868d00a2 0x56427083af016e 0x363a0acc3570ac6) (w 0x1a3208bc1170c32 0x28bc27084c716ae 0x8fe1ab80bf143e 0x240421e871f11dd)) (q (w 0x1e5a263c115016e 0x27645118db7140e 0x8fc1d7852902b2 0x131c02880bf143e) (w 0x3942b181150266 0x16942d4815b022e 0x56604580330186 0x140c23d84c50f59))))) (q (q (q (q (w 0x287c51784e10d1a 0x2fe1ab8563017e 0x2dc130826309d1 0x169408a8159017e) (w 0x30c0ad80e50b52 0x403c6d1415986ae 0x8fe1ab8fc50676 0x28341e5851911a9)) (q (w 0x14a4349823f1526 0x1a848068051017e 0x2dc036851f0d1a 0x9942708b77075e) (w 0x22c0ac826904da 0x3942b181150266 0x16942d4815b022e 0x1a5205bc0330186))) (q (q (w 0x10f42028051034a 0x1c94349871f11de 0x6dc3fd868b0cd2 0x35a448289010032) (w 0x2dbc3d7825704b6 0x2dc293852509c2 0x158c2d4811502b6 0x661ab80e50186)) (q (w 0x834411871f0655 0x37a400840b7843a 0x1bd41aa83e90582 0xd5c1ff80b70866) (w 0xb043a0872c817f 0x1a04219835507d2 0x1eb405f80b70d42 0xbc072813300a2)))) (q (q (q (w 0x2dbc293803b07e2 0xd41cf847b098a 0x5a453685630b52 0x169408a80330032) (w 0x406205bc3570186 0x3f6c81190071be2 0xc7439585f1038a 0x1a1c35086810636)) (q (w 0xf3c7039006817f 0x1a4c18e8fdb2046 0x1f4208bc68b0636 0xb0473186e70712) (w 0x37ac08b82e10626 0x10dc17683e9017e 0x29b45b785290f5a 0x87441183570ac6))) (q (q (w 0xec1f8802f01ca 0xe7c23d84c50a4e 0x29b42b185a9006a 0x2dc21e80c30b4a) (w 0x454019801902d2 0x90c0f8401986ae 0x23241108888805f 0x234c1108892816f)) (q (w 0x6405280c2817f 0x1a482c847a8033 0x29d4053842509ba 0x2dbc2c940c386ae) (w 0x110c00c40e586ae 0xd7c34986e8822f 0x10340eb80cb09ee 0x1f1c092804300f2))))))) (q (q (q (q (q (q (w 0xe6c3ad879d0ea2 0x3f43bf877b0e8a 0x12e408f857f06b2 0xa9c20382eb0706) (w 0xcdc0bf817d0746 0x1eec3b380df18ca 0xf9c3f78af30dc2 0xfa44ee859d1186)) (q (w 0x240c2ac81330942 0x25dc1df89d1131a 0x5b400d8945112a 0x191200dc1150b2e) (w 0x10e28680e50b02 0x1e66f38c830181 0x13442cb801b022a 0x1384052401b822e))) (q (q (w 0x6c00f81130197 0x303a00dc1170032 0x14c42c9859d0a52 0x1564099801f02da) (w 0x10c072c117022a 0x10e08b811502da 0x6c02185a500cd 0x379c6b6856a8087)) (q (w 0x4192033c043022a 0x10c270806702c6 0x36aa021c019022a 0x23ac3e6805104fa) (w 0x2f8c6c08d9b088a 0x45c08a81330ff6 0x32c2d2801902c6 0xd5c5a140438086)))) (q (q (q (w 0x379c00d80e50182 0x5b401e80190172 0x10e408b8043022a 0x9943d1401b8032) (w 0x454270826304c2 0x6400d815702a6 0x1c1c00c401b86ae 0x7a00dc01b0087)) (q (w 0x4cc23e85a90b42 0x2e441b740678ab2 0x32d46e240cb8006 0x1b446b98fff06de) (w 0x13cc30c86d304ae 0x129402180e588e2 0xf46f3856b08e2 0x6c08b81150b52))) (q (q (w 0xf41078526807b 0x399a00dc0190036 0xf600c8115087e 0x11ca021c7ed00cd) (w 0x640a9801b0872 0x47e21f80ca8227 0x12ba01ec1130079 0x151c1cb84570b0e)) (q (w 0xe7c21c82350252 0x36d42d485270a4a 0x2d400d8213022e 0x44e1ab8019007a) (w 0x12bc21c84cd03d9 0x2d4109852709c2 0x145c072811e816b 0x161c2c280b5094a))))) (q (q (q (q (w 0x15ac6f3847108ea 0x55c01e800d022a 0x45c00d80190226 0x6c55e811e8037) (w 0xf408981571bce 0x6608b8019022a 0xd5c2d385cb14e1 0xf600c88468037)) (q (w 0x349205ac0190b55 0x186c2158cd902d6 0xf464084330f0e 0x340b881690032) (w 0x67a01ec357086a 0x10d40f7802f082a 0x6a017c0810486 0x61c525802f00d6))) (q (q (w 0x5a40b88019007a 0x6e1ab8435001a 0xd5c66c842b0399 0xbe2e782430392) (w 0x204121842b03dd 0x61c01783571496 0x10d4006816902e2 0x90c15b8d00805f)) (q (w 0x10d40068169031a 0x3961ab8422807b 0x1fc03d843706a5 0xf480780e503de) (w 0x340b48243031a 0xcea01ec357086a 0x90c01e81a3179e 0xbc21a800d02d2)))) (q (q (q (w 0x1540fa403d86ae 0x1fe121807f0227 0x4560408ff103e9 0xf3c802827d0351) (w 0x124c64d9019200e 0x10cc23d84cf08fa 0x7d404084b706e2 0xce40288dbb00aa)) (q (w 0x1fc00a82470572 0x6c121817108c2 0x4ac0c18185005e 0x340b4803d025a) (w 0xf62158357086a 0xf3c80c8521200d 0x1fc27980a480ff 0x36ec1b884351936))) (q (q (w 0x1fe230831d00a2 0xf7c12384610672 0x15422f41178486 0xd4c806807f030a) (w 0x72403881170486 0x1540e6407f80e6 0x10dc03f411f830a 0x10ac121811f08c2)) (q (w 0x5a400d803d0392 0x1fe21a800d02e2 0x9140748dfd0029 0x3a61ab824308c2) (w 0x4a60c6845b01d9 0x4ac0268cd90399 0x914074801501de 0x1ac121807f0252)))))) (q (q (q (q (q (w 0x1c4215811700ca 0xbc01e80730392 0x340b881690036 0x3402017c357086a) (w 0xf612183df0692 0x292c040805503f1 0x4ac006810b1bfa 0x2040fc406586ae)) (q (w 0x14c6fe8a4b0bfe 0x14e1ab812b001a 0x14c23780551cd1 0xd0c00a812b00ca) (w 0x394121900f069a 0x10cc08f405386ae 0xbc01e80e500a6 0x5c40b482430036))) (q (q (w 0x11ea00dc435001a 0xd5c550402f86ae 0x14e1ab8a4a807b 0x2a32032c357176d) (w 0xd5c538406b86ae 0x5e1ab801680e3 0x4200ac3570029 0xd5c2e4401186ae)) (q (w 0x2061ab8cb680ff 0x333a072c3571b15 0xd5c66540e986ae 0x45e1ab81748217) (w 0x2db208fc35719b1 0xd5c2aa412986ae 0x5b61ab8cde82b3 0x338a0b8c35716dd)))) (q (q (q (w 0xd5c5de417586ae 0x6361ab845c8307 0x40220cfc3570e45 0xd5c48641b786ae) (w 0x7b61ab8c50838b 0x1e8a0f8c35715ad 0xd5c568420d86ae 0x8761ab82a4841f)) (q (w 0x36a11ac35714e9 0xd5c79740db86ae 0x7de1ab81f6847f 0xa72131c3571ca1) (w 0xd5c19a426d86ae 0xa0e1ab8282853b 0x13a2152c3570de5 0xd5c2e642a786ae))) (q (q (w 0xb061ab8346856f 0xf52170c3570bfd 0xd5c0d842eb86ae 0xc4e1ab84788363) (w 0x175209cc3570271 0xd5c14f431b86ae 0x9ae1ab826a853f 0x175a08ec3570239)) (q (w 0xd5c7cd432b86ae 0xce61ab8396866b 0x15c210bc357042d 0xd5c19d434386ae) (w 0x21e1ab80868677 0x2ffa09dc13b06d1 0x286c60c43479612 0x86610c81470702))))) (q (q (q (q (w 0x13bc0be86ad02fd 0xd4e2d18db8869b 0x3c1a1aac43b1279 0x3ff21abc989028e) (w 0x23321b4cc810032 0xe0673d8371887e 0x262a1c4c2271319 0x9744c443978e36)) (q (w 0x2f9403f836884bb 0x255c38f898a8737 0xcd21e5c43d075f 0xcdc1eac31d080e) (w 0x18421efc3c108aa 0x191c203811f1da2 0x1a5c36083350fba 0x1864621811c87cf))) (q (q (w 0x18640488fee87d3 0xfb41e583971326 0x10561f48368881b 0x105430c86f5053d) (w 0xe5c4c9840d12ae 0x1b44659802e8847 0x2ffc73f835904ea 0x25bc62189990782)) (q (w 0x261c2198619033e 0x1fac06f8acb1cf6 0x26240a38f070fde 0x248420689570846) (w 0xe7423284630796 0xdc40cfc3971326 0x18640488e44881b 0xe5c4c98445081a)))) (q (q (q (w 0x264c34b819f119a 0x4cc414419f872e 0x1c7c4ab406580ca 0x26341138370881b) (w 0x3ae406d899907be 0x10cc4b787bb0a1a 0x11a431d8819075e 0xf2c490827d08c6)) (q (w 0x261a211c19f1322 0x1f7c23284230702 0x9f431d83af102e 0xf2c490846308d2) (w 0x21a21c0c19f1322 0x25bc4c38327112e 0xcd429484170a1e 0xb0c185831d1dce))) (q (q (w 0x1f7c1d786970702 0x18ec40c88170e9a 0x118c1e5892104fa 0x67c4c8846908ca) (w 0xe24466419f9eae 0x261c3a9825c8703 0x119c2328463141e 0x4cc4c68999132a)) (q (w 0x241c58c8af30746 0x2dca12ec359033e 0xdc21c4c46908c6 0xca418783a503fe) (w 0x7fe1e0819f132a 0x261a1c0c38112dd 0x118c73d835706d2 0x26445798b1908ca)))))))) (q (q (q (q (q (w 0xd5e1b88a190712 0xe5c4c9839d0e41 0xef41738a8a86e3 0xe0422a84530772) (w 0x20643dd874d14fe 0x10fc1b889910712 0xfb400388f5131e 0x67c4ca896f0652)) (q (w 0x2a121b8c921072e 0x1eec3a680df03fe 0x118c13e8c631032 0xf040cf899508d2) (w 0x1ac452186fe8703 0x1ecc39e86470706 0x23d44c7827504ee 0x3d213bc19f132a))) (q (q (w 0x1ecc5e682ad0562 0x14a4064864710d2 0x22c59f86b30d62 0xe740ff830f0f4e) (w 0x18640cf89950652 0x264432686930426 0x820ffc9210702 0x2b3c41683a1064a)) (q (w 0x9dc0ff8791149a 0x193416586930f12 0x23d44c782c305ce 0xca41f68009000e) (w 0x26441e0819f132a 0x1e49089930702 0x2f3444682af1f65 0x191c2d981770f66)))) (q (q (q (w 0x19a437086ff0e02 0xe941d0813306b2 0x28ec1098619073a 0x182c4c64009959e) (w 0x1ecc32386b50e06 0x28ec416800904ea 0x67c4ca8791149a 0xe8c0bb888c8043)) (q (w 0x19a403383590342 0x1c0c37085b30eae 0x28ec5678aed0dfe 0x19e1098619073a) (w 0x14a406480f510d1 0xae4033882f0d6a 0x390c03e864701ce 0x9d404583f10f66))) (q (q (w 0x1c010830b061a 0xf040cf89950652 0x26641c089910c32 0x1e10989931242) (w 0x1f432380e700cd 0x2413a83f10f66 0xca4003844f0f6a 0x18641e0819f132a)) (q (w 0x24844cc83811322 0x97433440079326 0x18644cc86ff0dc2 0x1a3c08e83568013) (w 0x1ecc13a87350586 0x293451d80090c8e 0x1c22a87b10f6a 0xf041c089910c32))))) (q (q (q (q (w 0x25bc19483711332 0xe5c4c9819f132a 0xfc2003c6c91242 0x10cc0034009851a) (w 0x1b5c1364007875e 0x1a010c61906d2 0x192003c3550796 0x1fa032c5f10a52)) (q (w 0x19e35280c11852 0x1e4c580070819 0x98a053c0a70e9d 0x136c01740c99976) (w 0x67e0df820682ef 0x15403341ff812a 0x9b60f686c284bb 0x48a13bca39040d))) (q (q (w 0x3a0a156c21f077e 0x87e10f83031436 0x702169c2d31345 0xba0e0c06b148e) (w 0xc0e34e86830d96 0x18cc2d7849504ad 0xe9438081330b66 0x279c4a784c10202)) (q (w 0x1e4451d8acf121e 0x171c01487d70622 0x38dc36484490586 0x147a080c31f0646) (w 0x2834080848d046a 0x40623886d30892 0x16b4185c56904ad 0x11bc0298e870d56)))) (q (q (q (w 0x16c42468632864b 0x40434d43558ad2 0x26041aa815f11be 0x1a0c4a78e370866) (w 0xfb4179843b0d0e 0x227433382d700a2 0x2602080c2db064a 0x26a41aac2ad0866)) (q (w 0x38221abc8df113a 0x38dc1ab801900e2 0x59c0b18035129e 0x11c416b80510266) (w 0x95c24a83250cce 0x4a201ac2db0202 0x8841ab8a890116 0x227416188df026e))) (q (q (w 0x95c01a89d9064a 0x14471b894f0202 0xd616d866705ae 0xd2038c0b90251) (w 0x1cc201ac43b087e 0xd4181805507fa 0x108408f87308173 0x1a8474385ac8203)) (q (w 0x376c11f85b31456 0x280c16d86e10d52 0x17c4327872d13b2 0xcc37284c10e62) (w 0xc0c08084331302 0xd601a80b907fa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3579434319807250371930050466904268140743753757),(1,1917106),(3,67),(4,1058472919314014343),(5,14647012050793696149510),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,14161666199),(13,7121154867514808877195),(15,14362787926),(16,8671010164368804855982),(17,1271282688770091462077457424766480533688680471),(20,136905037111502),(21,132505983500321),(22,7121289984850552684678),(23,14228750536),(25,1695927),(26,8855495619503067586672),(28,105562713940032),(30,8892366588004559020166),(32,936862535705043083),(33,1932160251974828183),(34,995409880751382726),(36,12987016787981637378080),(39,105563720712225),(40,1425454),(41,119311441690777),(42,14832820430),(50,547234484875516184432147161114),(51,136905372696791),(53,968386083359498375),(56,968387730009669767),(60,136903560683666),(62,9150666051479267647654),(63,136903762043084),(64,9187559541275551695048),(67,571996610391708740530277302411),(68,12953305118),(72,16174653495),(81,716158662482206859),(82,1917143),(83,72543556005171875693060235),(89,34155991763780352463994912),(90,972895730905170071),(91,6862900447730471485473),(93,581901339631788872761827516480),(94,279800745413397015364444094489),(95,711652310518546465),(96,16711909592),(97,64080706283422559432220811),(100,8892389110398259101863),(101,1053963271567491218),(102,1040445326866129038),(103,1585381974309830688),(104,2039994),(105,1058466872469971101),(106,1916992),(107,1080981568514555993),(108,15704932439),(109,1121528814138654798),(110,1085496717980967118),(111,3547447),(112,75264635322574959376261330),(114,132506923507916),(115,136355549880457),(116,14832836817),(117,14508844000472858901004305),(120,4219216619733198971018831429992583),(121,279805884528870633537433624608),(124,8154402232967904018479),(125,708186330525489717430808944659),(127,12214255649),(129,239478555724302879372056982676053456799775627191435274),(131,1062978718636040331),(132,7896026205551422775430),(133,136903761952921),(135,10469466140),(137,64987363709609387888951436),(138,507612241893141447603477659787),(139,9150666053678626570438),(142,129208120189132),(143,14832697501),(144,1058470170803470504),(145,195611453197918226425913270294),(148,968387729405624455),(151,837755294678491163),(152,1080969475833340078),(154,66498004470788910746787873),(156,8117544785714951323816),(157,11437526309087280939033),(165,118477903405421912725274630),(167,1035928528602734689),(170,5030631862445306798845111413702688),(172,98968060395688),(174,8486466157489234174016),(176,864793393505976353),(178,846820507706706249576388157522),(181,118211795460249),(182,977399330801049742),(183,31435871731116696058249230),(184,132505379938511),(186,1121515618388508818),(187,1058462474557808840),(188,1121528264315601077),(189,2398324455051618361358),(192,128656887890123),(193,14564335804),(196,128658295873575),(197,15200626059232449781792),(198,8154433776310325674119),(199,279803768576604373966018437152),(201,7859263322892843270280),(207,10551947455322220773387),(211,136345482371159),(212,299615645461855750389538013198),(213,837756402578743323),(215,708176662587380121594640662619),(216,9187564045424532250829),(217,31435871780642546117820438),(218,15704719384),(219,8523373161384681005198),(224,185595455915303731501180451360244324558162800002793607),(225,1825580289944514897476308764278790),(226,9150670554528199868616),(230,544750443661998666759114227858),(231,7822338331537795268742),(232,102265051635847),(236,8670762414705407221850),(237,263423613855556575829800482028499307750227404151562266),(238,963870386419859479),(240,12987016787981905887309),(241,105565599760417),(243,911198830801286066893874798640),(245,9150670557278186832060),(246,132505379938449),(248,4482848325663525781442146834940040),(249,12618036865563303231567),(251,968390482009923719),(255,10551947481160811274251),(257,8855365002463449587776),(262,117659825176744),(263,4239479217460481894408915371786376),(266,85767947034655),(267,35228436569034580907816840072040382600),(268,26296534919090934823247901),(270,995414828620832910),(271,23878683284364725808521241),(273,4685796232327918672648607372558470),(276,26599578134303431016497166),(277,164715609380834053906844411840907626881046),(278,8855274878243026100282),(279,255044967790932804961032200217),(282,116562259992721),(285,614090803521047506708350033967),(286,65287861012938631364616327),(287,1058470171474780360),(290,869295894763380881),(291,869298093518168209),(293,544730190538530384676735205408),(296,282270278373146871828672757766),(298,74962256293718157952106630),(299,94018043199622),(300,98416089710726),(301,124804368777350),(302,136905372655822),(303,14905419600110310195234),(304,92918531571846),(305,98967590600871),(306,99515601338502),(309,132506655105239),(310,1085497266796888209),(311,4868347812305910068331294738341910),(312,75264524574545525981036622),(313,194621209395299),(315,19647110820264355939172366),(316,11437526317883373985814),(320,1121528264047075497),(321,995413728706142350),(322,10552379826725038841878),(323,1058472916629209118),(324,8892389103253648261258),(325,1085496716705669265),(327,1040455773166362759),(329,819750800968704134),(330,1035929631336022183),(331,105563720744993),(332,1035927981531652230),(334,9187564034428946186432),(335,1085496717980844212),(336,1445717610041507888),(337,86743637538542289527496718),(338,869296444452053127),(339,136901278662824),(340,153824247165823129813666153551805991354396),(341,12987016787981905428497),(342,195614173281012359341489201174),(347,136903694647468),(350,614090803631881119930512515220),(352,1121520566794617000),(354,16107626608),(356,819738701105192983),(357,10994736881380184383498),(358,606663465738371774672086155319),(359,5030631863957386563715866889134251),(361,569514684466311547505743290383),(362,927847086824210465),(364,132506922688573),(366,837765199746654346),(367,927843788423544859),(368,1085495068377948360),(373,102266662387880),(374,1116998272919207993),(375,31131869222130632009891854),(377,124259243876499),(379,72845455256526777952116872),(380,837756402512576655),(382,1080950779504238625),(383,34156139369243294849949728),(386,963883580156223566),(388,282270278373169389826809610246),(389,968389929838133382),(393,75264303213621040587071630),(394,132505916629165),(395,72846304000435343800713398),(397,5030631863956759284345368887222336),(405,74962293200719307706327238),(407,64684394249832591952134199),(410,132506923270320),(411,11806461178467179749408),(412,7933054828629254725777),(413,869296444452053131),(417,64987289796530653948436616),(419,6288161053426657768778425201737759),(422,209530010150096005081521412084636491548285924710367238),(423,103367622153040725921095702),(424,16711786684),(425,1035947225468428422),(426,39880632961465806163699598631343693846),(431,11289920815357093109778),(432,269902968788146322503121567778),(433,995414829023428760),(434,12550840499),(435,12148170899),(436,127008090284239),(437,710640149700285549333606301718),(438,12550824083),(439,837769598330101906),(441,12987503185538090393632),(443,66498004475292510776819745),(446,26297162157915291007500302),(447,972895730905194643),(450,1080992017700995275),(451,13577312604388260847633),(454,61146921975065661993044060364001869858),(455,9150449855604658192552),(456,7969808679346279465096),(457,1062978719843885228),(458,7084261373319203307553),(460,12618009843414642122777),(461,1121528813870309583),(463,113813212414094),(468,103366957998188231465033759),(469,1117025214175772877),(470,931005871798895162593184219232),(472,279805582297415733729571758112),(473,62568995426430379329896481),(486,55315034689386229911437448),(487,1523832),(488,16712081601),(489,11437274089914821189654),(490,132506922229809),(491,1085496717980836013),(493,1116998271308333089),(495,96722957958226299228446752),(496,36574175493948582075613232),(497,16711377043),(499,596758129821416697577467207712),(500,1085496718316478671),(501,11806208971939372072977),(504,129208120033446),(511,136904970092726),(520,544750443661998666759114162314),(521,247606446115881701997610811420),(522,1085496718316462287),(531,2398328957002448101393),(532,129755862499484),(536,117269494288334069109948482),(550,299616552525263421529146122272),(565,8855279414832968810608),(566,9150449851754554531870),(569,105563787821089),(571,1917024),(578,31132238202052500856758289),(579,12027664488512367419398),(580,9150449853955188408377),(581,105563317084184),(584,412439344547089440561368749610893110755334),(587,7626800098753644282063944331755574),(595,113643491678320666228826199),(598,891425031574052344718489354278),(602,16624574865262352122691598),(605,279794095989347741577211330592),(608,9150666030035837517881),(617,931005871429635980159749652510),(618,614090803521047510010643480606),(619,7626485626920758319577906935300162),(620,12175328519691929477130),(623,500915750973232424705161973518060919259202),(625,16711909549),(627,869273899429535775),(630,13245271208861257801798),(633,129208120066218),(634,34155733468823776722993184),(638,8855473096552094556231),(644,257522661221303457866307723295),(645,279803768576604364068803043350),(661,16711876777),(662,12987052816778924843040),(663,1020135437826175646525613670425),(664,136353804386393),(667,12987503189936136970272),(671,2028478670243140771177216585777168),(677,12987052816778589241376),(678,64986551913254707258335368),(679,71946493708433412669367604883407241247),(680,941365585442832528),(681,15168323762),(685,710614156725252678529719926816),(686,19647258430245742634549270),(688,8855148803294063091727),(689,14430150867),(690,118211795427475),(691,14295916691),(692,14430134419),(694,4340945741489597362302450498011150),(700,927828391099752463),(701,41210936217151951820151936521968410656),(702,16617236399593237087901235419493253126),(709,71032730763038616022532234),(710,2007221),(713,114363102060679),(716,9150620967646654177296),(730,837769589873172507),(739,8855364983772758269967),(749,132506990379184),(750,4665484102188652763256395961466894),(751,9150553451042148909206),(759,64987511238522682488291475),(764,71335294236808805858263178),(766,11946188883),(771,101250895091998261088796686),(772,121510397894811),(779,1121528813870317737),(780,15772475619),(781,15705358563),(782,15436898419),(783,136354006147224),(787,1116998271174115361),(788,16711827634),(789,9150670557827942711496),(793,1035946125620854931),(794,11437373171306787553299),(796,15705006261),(799,9150666051479267909830),(800,105565599694881),(801,129207784669357),(806,129758144553130),(808,849263441162063704976221536281),(809,118211527385238),(810,15704965174),(812,16712114357),(817,118211795427478),(819,1058472920455127178),(820,16376414386),(822,436899197472727065),(824,14295728285),(825,16376283314),(826,102816350814342),(829,19647258389713345988214801),(830,16443531443),(834,18777373921610477701906416211834716191),(836,15235440819),(839,129207784546474),(845,2398324453952576544793),(848,16443531475),(850,2040053),(852,2007253),(853,118210990121095),(859,16712114389),(861,16712040668),(867,1080966172666748955),(868,115),(869,15168364757),(870,129208187412678),(871,15168413909),(872,15168348338),(873,129758144553162),(874,134155586945236),(875,15168381141),(876,129208120189141),(877,136904365793461),(878,129208120189129),(879,16711958706),(881,13872496542212319518776),(882,16712040636),(883,15168086194),(885,16712007864),(886,136903292051637),(887,1017928976990388370),(890,15168135349),(892,16711909564),(894,1121524965713928361),(898,16711876792),(900,131957033476281),(905,1917121),(906,2398346975798534291481),(912,136904970133686),(921,118211593429015),(922,11142342363015744405542),(923,14351864145614343323654),(924,1103512216606138534),(925,14499438098204019736582),(926,14315123789751604543522),(927,2312442300355490579888528234397714),(928,124807254859944),(929,15089733908562725388294),(931,4340945734233459909459250740641806),(932,279807093454649707523289243680),(933,279803768244540444497489870862),(934,3547439),(939,134156191064274),(940,9187496479883236024472),(942,3318037),(943,136904969658525),(945,3449113),(946,3514649),(947,3547417),(948,1292558934397468686),(949,3416349),(950,1121528264047132839),(951,3383583),(955,8486322008206566809616),(956,124259243843731),(958,14647165183078376472610),(960,14430150834),(961,74962293205220706565341299),(962,9003069559998183276712),(964,3186987),(967,19647258394225192691089440),(969,3481903),(971,34155991687194967395319822),(972,127243907094936548807204902),(973,3186995),(975,1085496717578084509),(976,1099003118413635752),(978,16711958738),(981,118761685926023),(982,16712007896),(985,129208187412646),(989,3547457),(990,3252579),(992,14647165200672710262850),(993,3252585),(996,14765432989),(999,8671010163818981802118),(1002,102266795728953),(1007,3514703),(1009,465523393786755840861655188370248951742470),(1012,121508115734677),(1016,160950038534037874867708354574),(1020,827043686533867342118183862342),(1021,1080944184179867760),(1028,74960116241692341310070841),(1040,34155069282443334821085215),(1041,1523808),(1044,29319845686869884500394006),(1048,9150512907648506642489),(1054,1499182),(1063,222109201236019),(1067,1612416766616289350),(1069,100610615795727),(1072,132505715466441),(1081,10551893420373029634070),(1090,7564079388915934544008),(1099,1085497266461343889),(1105,927847086958428193),(1106,26296202859679909463449626),(1111,65289410557456870878118033),(1112,132506923434153),(1122,1914087023150120998),(1134,12322785372643577421855),(1139,12322843926036474355726),(1143,837749804301860922),(1148,927840490828922958),(1149,871610736541923756916582121486),(1155,3383607),(1164,24181431311140196295327758),(1165,63173938059685388611739663),(1169,14362001441),(1172,16926990841650492131713038),(1177,6288141257870824840332470433357874),(1190,8855486620552029077654),(1197,963872582959571002),(1233,8486430115490425069607),(1266,14508844018487257410486286),(1268,71946493676246668789299004826024402958),(1279,16644915320),(1286,1080969473349263407),(1291,11142342353119804121105),(1292,3383655),(1296,1364647868610920486),(1297,1117019159009239136),(1298,1117019161626460249),(1299,69518842983037269615321177),(1300,3088695),(1304,1058459725644046478),(1305,1058459725644292241),(1307,2941215),(1309,3449209),(1310,1445722007819452472),(1313,3088753),(1314,837722313356206107),(1318,3383599),(1321,36574286124865180886564896),(1322,12986944725439260139551),(1325,279803768724178316658479456278),(1329,36573843430029008950460454),(1333,3481959),(1340,3547423),(1341,113647623771502378138214455),(1343,11142297321521979711530),(1346,11806425149669892284448),(1347,1080949679992873053),(1348,14206428078128464511811598),(1351,1523819),(1352,7084401006900166336668),(1353,105563720646689),(1357,11437526296992653131814),(1361,14508844018487257410519054),(1362,10551974489564368805902),(1365,132506923630800),(1371,19647258394216945615552526),(1372,103914385440826),(1374,1058460275534192779),(1377,3514721),(1378,2892097),(1381,3481935),(1383,3449143),(1391,36574286156372784414244886),(1392,1445722008624758840),(1393,11843201539279130247199),(1394,19647073926779507122053142),(1395,2810167),(1398,3449175),(1401,3383639),(1402,3088727),(1403,2547999),(1404,151046518514938761147261861910),(1407,14508844000472858901004302),(1409,1117010367546597430),(1411,3514655),(1413,14315123807345938333762),(1415,124527476532683174983434272),(1419,19647258394225192422604814),(1421,279803768576604378913216659487),(1422,968388282987126926),(1427,1085494517078286505),(1428,2941271),(1430,1917114),(1431,289712427268365146958739079202),(1432,13208413754460270542886),(1433,19647110820264355939139598),(1436,9150670557827942449320),(1439,3481969),(1445,6494024117452704669832),(1447,1116998273120780461),(1448,1035877396009836583),(1449,1035927975893524519),(1450,65289669010057027776749704),(1454,1693488165703065656),(1455,6862832853051513225232),(1456,13872496542762679066649),(1459,36573843362457421347078166),(1465,13208332681418425950255),(1466,6715299469140554866704),(1467,129207784038539),(1469,111225640025575111036100625),(1470,13872496541113814548536),(1471,132506923581610),(1472,3579082724901046706193),(1474,10588822942266880737311),(1475,134156593750236),(1479,19647258430258388293386262),(1489,1080959577744744497),(1492,1531950),(1494,972895730905194646),(1495,3449191),(1497,118211594215559),(1507,31435871654542306642878486),(1510,8560329705972183711912),(1514,15839469781),(1516,29319845722916825407553568),(1519,136354006221005),(1524,118211594494102),(1525,6715263390866586460175),(1527,1053956675907190982),(1528,65289927304997659861041304),(1532,1302574),(1535,11437373169657520209951),(1538,16926990841650492131688462),(1540,57126209611323005865492512),(1544,29319698144468883111936022),(1546,29319698112917294823981070),(1552,129207784562893),(1556,134156593627341),(1558,10551929453568162258970),(1559,123615100291544634567647238),(1560,10551785325185745502233),(1561,29319698112917294823981078),(1562,13577312604388730871887),(1563,26599578080272879938953242),(1565,1040450275608019079),(1575,55616491349509745386070151),(1579,289712427268365160154757873716),(1582,837768498281513018),(1583,7084369463005371957271),(1586,96723215973969593341706272),(1594,74961333870937287085834423),(1598,279805884750272098667825020966),(1599,10551893412126692425745),(1601,119311374639250),(1606,13097638680886774136866),(1608,299615645461891771489036132384),(1609,596758433233301074223644999712),(1613,12483739702),(1614,1044962122311000233),(1616,53199119357155448965939336),(1617,8117414157133615882380),(1618,132505916514461),(1621,134155184070813),(1625,127008761258150),(1628,34155991687204313848217632),(1629,132506923532469),(1631,118211594018951),(1634,29319845722916825407553565),(1635,14765400237),(1638,129207381893308),(1641,1085496717242679497),(1643,972895731106177177),(1646,1121528812326559913),(1652,1040450275608436886),(1653,8855364996965891448886),(1668,118207567044679),(1670,134156593750204),(1671,4868288394207741119363356211920943),(1672,10551947455322220896270),(1679,1022419930287661190),(1680,8486479672687237652682),(1683,1058460275534569670),(1693,968388282986668167),(1707,571996609764109550677930729494),(1708,120960306487484),(1711,8670987639222433071242),(1717,14832705692),(1722,11806425149670160793647),(1723,2373324208112046637570627813646370),(1724,10551929453568162258958),(1727,819750800968704143),(1729,8486470663288824971398),(1731,8671005660219488985293),(1734,1589806406348177440),(1735,8523413684433464967302),(1737,968391031765778567),(1738,1040445877024710791),(1740,1040450824827379878),(1745,134154647208092),(1746,8855274904080005603375),(1747,98967590600800),(1748,11031603344631304355874),(1751,128107534688406),(1753,127008760782983),(1755,1035927976296177703),(1757,927828394320977935),(1758,12617969311018801094687),(1759,62871706577752443885592712),(1766,7600923336362504347663),(1768,108202698242195238399959087),(1771,114912791191690),(1772,864790096045736000),(1777,8486466149785069477952),(1779,121510397894802),(1780,129207784399021),(1783,1116976276981891161),(1785,8892389113697934983342),(1788,132506923630768),(1793,435806883542358030672054009992),(1796,65289927304997658451706002),(1799,12987016787981905813536),(1800,13577348635934797389872),(1801,111225640025577860217970735),(1811,12483543070),(1813,15704768542),(1814,105563720204321),(1816,7600878300365559554063),(1819,8855473083357954695207),(1820,119311374590104),(1825,9150666051479267508390),(1826,8707921672960638042284),(1827,9150422813660022513722),(1831,124806650757288),(1834,13872496542763753201720),(1838,8486430102296889712670),(1839,4464580488031405129753),(1843,102264380407942),(1851,9150620988537844391975),(1853,12322780866295170981919),(1854,100949106358957323512569887),(1855,11437373169657520111647),(1856,11806425149670160719904),(1862,23878056036510077672480790),(1863,2398328957001978265617),(1868,12322888959833724805134),(1869,10551749296938616569873),(1872,747805852612901954708832616486),(1874,123617129618052973334986786),(1877,864793393640513569),(1878,12987485162342346924063),(1880,8523413693231168536719),(1883,129206509478058),(1884,1085496716705767594),(1888,117570471175457090184601610),(1891,14362820694),(1893,15237276345301798739990),(1898,1085495067438227601),(1905,122406174417886809864421391),(1907,132506923434160),(1910,129206173704365),(1921,1085494517682217105),(1927,108202661326189092844003375),(1928,1058460275534078091),(1931,3579078226246335963158),(1932,1002758937318736161087940681743),(1934,9187577548526832779416),(1937,10551893420373096783894),(1938,136903694655641),(1950,23878683284360327426474001),(1951,132506923171921),(1956,279807093454708262015361998880),(1957,1080949679992332315),(1964,34348054096390127696811677979410665516806558728220),(1967,31435871654537908059422734),(1972,963870381855465495),(1974,240186664156269352916145717279),(1976,8117346603139205382289),(1980,66498483964537087903039633),(1982,8117382631936224346265),(1984,1085494517749383337),(1989,65288783413198209518993543),(1992,1612413468081176614),(1994,113643491624268673533354039),(1996,16108044400),(2002,1121530463137374361),(2008,8523413675636834746439),(2012,56825306493165181198278796),(2015,6862891410292029530143),(2017,931005871798895159290219675704),(2019,3579078221848289452046),(2020,7600896314764337471503),(2021,15705358438),(2024,9187577544676797251736),(2029,12483493912),(2031,98967590600794),(2034,1053947876525031457),(2036,8855139800492855271457),(2039,8892389113697733558444),(2042,72846414748457629229113520),(2043,86445058939785592957034518),(2047,1058470170803527819),(2050,13825949774),(2051,16107651184),(2057,10552240204141474078742),(2060,15436562534),(2065,12483428368),(2068,8486466127797655748697),(2070,1117024663345430617),(2071,1117010367815032890),(2072,15704997984),(2074,13208765039629923311714),(2077,4219216619733198953004432920502408),(2079,65289853522512868277403784),(2085,12886425664),(2088,8486367051903113371681),(2091,34154552733070276633559054),(2095,62870636635067122243977356),(2103,8855121781696299016225),(2106,8744815161659289624774),(2108,534854175943384603354314457224),(2110,118761685377159),(2112,927847086018904097),(2115,968372336846889098),(2116,571996609764109550677863374870),(2120,1581102),(2124,71335294236807155785498762),(2126,1080977166776877137),(2133,786491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e62d685890bbd 0xe9c73f80590611 0x29e406f8c2d1af2 0x1bf43754101800e) (w 0x363415541678eb2 0x17cc62b42ab8472 0xdf216bc0070bea 0x181c28a85e90bda)) (q (w 0x8cc1f54303813e 0x1ecc5ae86688467 0xd6413a80030c32 0x2b3c51d83a3074a) (w 0xbc08e8ce88613 0x16b461d830a864b 0xafc38481988617 0x39140ac8213193a))) (q (q (w 0xb3480382cf09ea 0x326c1b3810d08fa 0x16c43ab8823200a 0x15a417987790aa6) (w 0x187c2d984d108de 0xa434780750616 0xc9434e86d309b6 0x43605286190d96)) (q (w 0xfc432f83d70191 0x95c24f86cd022e 0x136c27d8029021a 0x1a7434786d300ea) (w 0x1864365832508de 0xff46f94029814a 0xffc08b86970e62 0xfc4347829100aa)))) (q (q (q (w 0x199c36c811d036e 0x30ec24f8db3051e 0x16b203ac619001a 0x3c6410240c98ac6) (w 0x183a086c0070412 0x37465d41998bce 0x2bdc10240dd853e 0x1a8465541b78746)) (q (w 0x10fc27281c10d22 0x1542c0800d0866 0x1a3c350872a8383 0x109c43c81c10d3a) (w 0xd402a876d0982 0x16bc0948075052a 0xc45d9803f006e 0x237c13a82c50076))) (q (q (w 0x260421e8051087e 0x16a42a940318866 0xacc01486190d9a 0x10f401882990526) (w 0x8d47884031858a 0x114c0ed8450807f 0x1dbc3b587b10ffa 0x171c6888fc70ee2)) (q (w 0x21e44ec8a87007e 0xa5c45d8f4b0cf6 0x101402884070842 0x272c4f3890f087a) (w 0x10cc4c0843f11be 0x103c19b4129800e 0x1f0c3be8273095a 0xc7c165878b0f7a))))) (q (q (q (q (w 0x1ec418783110646 0x1dd43b78baf0f26 0x15820e0cd110ee6 0x38dc0e085c7007e) (w 0x10f4279805113ea 0x11ac03988bb052e 0x10cc46f89810252 0x272c01a8057087e)) (q (w 0x243c2b485630ff6 0x19dc162894f13ce 0xfc2e3407387da 0x38dc21381c110f2) (w 0x22ec14b843d00a2 0x4a4260898108d6 0x272c3c086290866 0x15c21f82db11be))) (q (q (w 0xb144a789e7121e 0x27d403983ed0cee 0x10140278c0880af 0xdfc08881510b66) (w 0x10fc75b802f17d2 0x10cc50184c11302 0xb1401a87810c52 0x15c3fd86730dc2)) (q (w 0x1b2403985530c32 0x14471b83548223 0x54446f843d113a 0x26a4319813302be) (w 0x186402b87fb0222 0x253c36480730aa6 0xc740784057858a 0x1a346eb84ff162e)))) (q (q (q (w 0x27d471b848510f2 0x253c4c085c7001a 0x32fc014869d11be 0x108439582970d42) (w 0xbc02a869d0d1e 0x22740ad86ab0cc6 0x101c46f8981043e 0xd4202843f0866)) (q (w 0xb144a7843d00a2 0xfc2039c9a900ae 0x4dc15640f1893e 0x1440358e37113a) (w 0x72c210843d199a 0x34162894f11be 0x10cc4c08057001e 0xc402b80f1087e))) (q (q (w 0x44602a80731352 0xbc21f80d30395 0x1543c08111092a 0x1cc02b800f001a) (w 0x237c099807080e7 0x2274837869b15ca 0x1445d1806b1c6e 0x10f424d81f71d6e)) (q (w 0xc402b878101e2 0x10cc4c082c5129e 0x276475688de8063 0x158c29490870f56) (w 0x21e40fb8d3b1b26 0x241c56187b10466 0x22741df83a10f52 0x8471b8eb700d6)))))) (q (q (q (q (q (w 0x3421e849b00a2 0xd642198981129e 0x147c05385aa80af 0x1fc38240718a4e) (w 0x37c1d083b70982 0x1c423e863b1032 0x185434480511c6e 0x3ffc4fa8eb7087a)) (q (w 0x15c12c84e109e6 0x10cc018835906da 0x3e6401a82c5129e 0x10fc73d88de8063) (w 0x18ec30a8fff09a2 0x29ac21e80511c6e 0x4cc1d187a71596 0x26a4162894f1b06))) (q (q (w 0x1cc1b6825906b2 0x15e4fa8f990062 0x2b2c28a843f0b8d 0x134402889330f4e) (w 0x15c3448fff087a 0xb1421989810982 0xdb412c83591352 0x280c23e8f9900e6)) (q (w 0x15425184bd0182 0x1b2c04340578062 0x10f432686190d3a 0x2274294905e80e3) (w 0x5ec2888879063a 0x237c2e38427061e 0x1e4c565843f1352 0x134403489330f4e)))) (q (q (q (w 0x3ffc00a8a030982 0x253c6f483ff16ee 0x1c40288e371302 0x61c09a4069858a) (w 0x237c2e38169180a 0x21e4a78133087e 0x21c1db86eb0981 0x1e9c53586370c8e)) (q (w 0x360c2d58133074e 0x38dc03486150d12 0xd941ac894f00a2 0xdb412c807113ea) (w 0x10f421982c500e6 0x964038805700aa 0xd4018807306da 0xba01ac2c51f32))) (q (q (w 0x56c3558663199a 0x1442e3817b113a 0x1cc1ac82c5129e 0x154219898111be) (w 0x3e640188035087a 0xc403983fb087e 0xec07840319f32 0x126431f403580ea)) (q (w 0x15e17e89808077 0x1c02034c6f1005d 0x57c01440719452 0x2a1c7f4860e80e7) (w 0x91a03ac9d901ae 0xde416b40878856 0x28ec3fe87010c1e 0x22943b9876f0952))))) (q (q (q (q (w 0x51c6168c371866 0x26042608227014f 0x34e501894f13ce 0x183c1bc84b105ad) (w 0x28ec3fe87010e06 0x30cc0db87730ede 0xc480340d7840a 0x3c62b485ee8063)) (q (w 0x1d0a005c0070015 0x1c26f4111800e 0x4d600387c08253 0x1cda0afc0071615) (w 0x1c39d417b800e 0x7060038c2e830f 0x3b8a0e5c00709ad 0x1c76041db800e))) (q (q (w 0x70e00381c2843f 0x27a2119c00704a1 0x1c2be4251800e 0x8ae003822a84af) (w 0x1a12081c0070205 0x1c29f428f800e 0x8e00380228523 0x2149c0070a9d)) (q (w 0x1c2184001800e 0x1e003834c852b 0x1ff40be81d70c1d 0x30c43b9876f0ec6) (w 0x89c1df81370e2a 0xa6623e8f9083af 0x6aa097c1d5025d 0x4c00d41ab83f6)))) (q (q (q (w 0xa7e02a8de68037 0x8ba14ec3d10539 0x5ec0af422f8b76 0xe8c371835d02bf) (w 0x1a640838288855b 0x17d412b41078a82 0x183c30984b3003a 0x1d94561817f02fa)) (q (w 0xe8c0db80590f52 0x95e09b82211252 0x184c00e81bf000d 0x5fc1028aa50c1e) (w 0x8843b28b071586 0x1d744274007826e 0x5f407e857f024a 0x8ca00ec3790442))) (q (q (w 0x942fa84b1055a 0x2a943078613037e 0x1d9c3b78807040a 0xe941bc801d0ec2) (w 0x212c3d48b610e06 0x88409b8257000e 0x14ac4a640078b8a 0x123c18b401d8f5a)) (q (w 0x3f630c86ee804b 0x4964aa82271191 0x5f6041842f03f1 0x1ad20bfcf17000d) (w 0x5ec14a4257906e 0x143c28880270956 0x9e0ff81bb0bca 0x47a0a5c1870295))))))) (q (q (q (q (q (q (w 0x11c1c8417b8b9e 0x22bc08f41ff82b6 0xa56096802e8513 0x222156cfbf1191) (w 0x3f6a110c4390442 0x257a110c2210866 0x884159d0ab0866 0xafe30c8bcc8443)) (q (w 0x882166c1870f95 0x194c0e74087810e 0x3d419d82a5010a 0x6440c28ca101da) (w 0x73e23081cd025a 0x5f6093817d002d 0x1ec017848d0189 0xbe42d781f5010a))) (q (q (w 0x4b40ca818520fa 0xf640be81cd039e 0x5f6215843708c2 0x7c408c81970b59) (w 0x5c04184111f72 0x5e0098151024e 0x36fa08cc2890399 0x464029819701d2)) (q (w 0x8d407b4119839a 0x16b40be81e9053e 0x46409681950322 0x46623083d9002e) (w 0x4640ad801b1ccd 0x88423083d9002e 0x10cc21580870426 0x4660ad8c4e802f)))) (q (q (q (w 0x38c02986031945 0x4ac0a8854d033a 0x6740bd81f881c7 0x38c132801b00f6) (w 0xbac1ec812b0232 0x21c10982210866 0x5e21580170682 0x6e83c903f0b59)) (q (w 0x21e219821b1045 0x10cc455871f0429 0x5e0448087002e 0x21e34e86190725) (w 0x222071c493005d 0x10e400b82b309ce 0x22621f8641002f 0x331c07640a98152))) (q (q (w 0x64c3f481df042e 0x7fc11e81a10036 0x844007801719ae 0x2a42228089008e) (w 0x3b200dc21302c6 0x42620bdc0f50a0a 0x140c28080cb1dda 0x742065c00f001a)) (q (w 0x5ec06580ef010a 0x111400d8053110a 0x11c108843f0886 0x84c0b180a90112) (w 0x2261a8807e8037 0x6e00d801708e5 0x7d415a82fb0021 0x12545aa40a981ee))))) (q (q (q (q (w 0x214041802f0022 0x11c83e80ee8107 0x6c00b8a930426 0x32e00d8017009e) (w 0x58e00d8017009d 0x6840cd812d0105 0x56c549804703fe 0x5c10980cb02c6)) (q (w 0x6c00b82970036 0x32e82889d48107 0xf3408c838f03f1 0xbdc1a580110256) (w 0x11c07b85d102b6 0xa5c02980850426 0x5c00d80831526 0x40c438e81248233))) (q (q (w 0xb74344868f1fca 0x104405482fb076a 0x3c006843b03a6 0x2ac07b8131006e) (w 0xa5c042821301de 0x1e643c840379526 0x192413e8039061e 0x4944af40398116)) (q (w 0xe401480ca8153 0x46402b803701fe 0xf6c0ad8cbf00aa 0x14407b831d0ba2) (w 0x11c07780ad0156 0xa5c02980850426 0x6c04180171526 0xde00d8017009e)))) (q (q (q (w 0xe600d80171525 0x5c01c8047009d 0xbec6ac40398036 0x7fc0d082b50022) (w 0x41f4355802f02f6 0xe40ad819b025a 0x2a4c01b8297009e 0x15400d8213002e)) (q (w 0x56c0cd812d046a 0xa5c02780390426 0xdc00b801b1526 0x11e75588228073) (w 0xa5c21080170036 0x3a46ac80170036 0x13c01c803700a6 0x148a00dc0170036))) (q (q (w 0x17440604037846a 0x20e2b185aa8073 0x18ca042c6b70ce5 0x5c0f140ab82a2) (w 0x2bc51883388233 0x28c0878160824b 0x190409280ab1cce 0x29482588230462)) (q (w 0x6c00b86630052 0x5c023811902ae 0xfc03d81128147 0x2ae05182130392) (w 0x19d40e3812701e1 0x13c051801b072a 0x2aa078c017052e 0xa5c0788a930842)))))) (q (q (q (q (q (w 0x13c0b580a3002e 0xdda055c017052e 0xecc087c0550842 0x724009801b00ee) (w 0x28c54980f100f6 0x7ba00dc017052e 0x43a089c12b0832 0xad4107812d046a)) (q (w 0x540258b4b01de 0x1ec08982d100da 0xa5c07881c91526 0x84c0518017009e) (w 0x8d4096820e80db 0x3bc0768181056a 0x123401740ed8096 0x15409680c301df))) (q (q (w 0x10740fa81ef022a 0x6c03780ed002a 0x1ec055811300da 0x28c10980f10392) (w 0x5c5498297009e 0x5ea00ac0a3087e 0x1a7435d40178572 0x1b611a80548037)) (q (w 0x1be2d7816d0b61 0x259a03dc1291c1d 0x28e4e484330e3e 0x1eec3978407066d) (w 0x184c52988070dc2 0x185442b40ab8a52 0xe9c1ac85fc8187 0x324a076c27d1e1e)))) (q (q (q (w 0x8c60840f18a52 0x37c76583a2821f 0x372089c84d1086 0x14a429741158c32) (w 0x49628580508233 0x1d9458387b10205 0x4a652289c08207 0x22cc4e783c10431)) (q (w 0xcbc4b641319286 0x14a441441519272 0x16342168d0c82b7 0x58e19f826c82c3) (w 0x203a0b6cb851af1 0x2cb2088c2730222 0x5f6286817b822a 0x4cc0a380291d8d))) (q (q (w 0x32943e48e4e8303 0x32943e48c5c830b 0xda41f48b2c8323 0x2184012419382f6) (w 0x96300811f02e2 0x1b144af902f0155 0x940c8865f067a 0x1224197893912da)) (q (w 0x64c01984471272 0x5ec0fd895512da 0x4e41808bd48157 0x4e62a081710306) (w 0x2aa022c04517dd 0xc647fa40ab8e3e 0xfa459381390a4a 0xda424c826b10c2))))) (q (q (q (q (w 0x2ac019899c8273 0x69c608417b82fa 0x3e0423e85291382 0x1f247ef8b27067a) (w 0x3b1c7b48131004a 0x7ec04884470272 0x25d44ae817d133a 0x96055817b1286)) (q (w 0x369a055c1fb1145 0x3c0c01587c9194a 0x1f246528dd88263 0xa5a09ccf030056) (w 0x5f405582270262 0x4e401281fb1526 0x9454980ab052e 0x1cf2012c1fb02fa))) (q (q (w 0xda481740ab843e 0x9480341318b66 0x179c2f189188273 0x11040288fc9051e) (w 0x2584476895f0a66 0x5ee802871f03f6 0x25740bec8211079 0x1220bdc17b133a)) (q (w 0x1f6c1028e0f004e 0x60418487730ffe 0x24e4244895f0a66 0x1c7c4b088ed12da) (w 0x9e802813902f6 0x1dcc19b83f30409 0xf040c083090f6a 0x9c4ae89cf1286)))) (q (q (q (w 0xda2013c13902f6 0xcc013403b8076 0x35c3ff81988093 0x257c09881810612) (w 0x25844b689390912 0x1c7c3648049004e 0x1ed41f9833681af 0x69c2ad8309040a)) (q (w 0x6044e0803b1d8e 0xf044e5895d0c32 0x35c4a18b2d139e 0x412c01280270092) (w 0x940fd80a8804b 0x940fd8e2d0e3e 0x9e0fd8046804b 0x1ecc65982950579))) (q (q (w 0x162a01dc11d0c32 0x20f2020c5430082 0x2b0c2a54047851e 0x629987b90002) (w 0x257a024c3090f69 0x30d2054c96d0a5a 0x82206bc6230c4a 0x1cd448741318286)) (q (w 0xe2c1b74139849a 0xccc155417b8b2a 0x1ad417883608303 0xf1c1e4844b1c22) (w 0x1aa40f641918c92 0x64e5c390231162 0x37402a8b81030a 0xbaa0cacb2d12b2)))))))) (q (q (q (q (q (q (q (w 0x111c04883e7067a 0x6540198939032f 0x2cb40b083cf03f6 0x24e40198958832b) (w 0x1eec57983df03e6 0x40bc29688070ffa 0xf3c59681951d8e 0x6564af80252032)) (q (w 0x2584019804712b1 0xdfc733404791da 0x1b469d803f0b9e 0x5ac5968055023e) (w 0x28ec7ac833680db 0x201c3ff832d0f76 0x23b44b08e0f0166 0x49c7bc83428167))) (q (q (w 0x25640fb803f11de 0xbac14d804b0166 0x9040368f7d1ee2 0x604444902302d6) (w 0x11c49c8489000e 0x25840978b2d034a 0x654363864911da 0x25742f385eb0bda)) (q (w 0x9480c83cf0356 0xcc6de8938808f 0xec43fe895915e6 0x11c763902f0a5a) (w 0x1b1c0129019079e 0x179c2f585ed032a 0x11e4af81ab12ba 0x1440c28f3d0325)))) (q (q (q (w 0x110406e82df00aa 0x16d2025cb2d0066 0x7ec0b0804b032e 0x12e1e781ab165a) (w 0x7ec019817d05bd 0xfcc1fc804b1396 0x40d42d740b38e3e 0x1c0c40785b304e6)) (q (w 0x50c50c8a3b0382 0x2e3c3d887b50266 0x2cc2da87d5066e 0x1b2402589cb0c92) (w 0x9480c83cf151e 0x23fc1fc83f307ee 0x8c3a3404b8e3e 0x3b9c09481a70a52))) (q (q (w 0x120c04f87f1063a 0xcc22082df00a2 0x1c7c47f83f903f6 0x2e3a011cb2d1d8e) (w 0x2ce2da8f690faa 0x4a40d3909d021d 0xcc01182df0906 0x23fc0258ec70166)) (q (w 0x11c38f83f707e6 0x1b2401281fb2032 0x11e3fe852c8047 0x2e1c39886a11be5) (w 0x28f4228404b8d2e 0x13941a290988167 0x14d41d586c32046 0x53c47d800d0a52))))) (q (q (q (q (w 0x257c59686970066 0x1dd43b78acb0ffa 0x11040288fc9040e 0x25644ae896d03f6) (w 0x644229410f8066 0x9dc3b788370f62 0x3f24194820704a2 0x43c4b4844100a2)) (q (w 0x23b44b081fb0066 0x43e547896512da 0x256408380ef00dd 0x111c0b1886518fe) (w 0x22c76388890cc6 0x81c6168133026e 0xf7c3d8876f040a 0x3be49c81fb0d2e))) (q (q (w 0x1a4c7e18a431869 0x192439787310dc2 0x49e4b2896d12d2 0x170c59f8ac300f5) (w 0x2cc3db87b90b82 0x1ee2998649066e 0x2ce4ac8055024d 0x29e763902f014d)) (q (w 0x258403d84070166 0x43c49c8a8f12ba 0x25644b2896d12d2 0x75c00340b392be) (w 0x23b44b088891c8e 0xccc65c400792da 0x3c4412d41278a7a 0x158c2b2818d00ca)))) (q (q (q (w 0x1b43028d6b0d96 0xba032c053165a 0x5ea036c235163a 0x158c35487810aca) (w 0x2c4029806500da 0x1ed2032cb2d1466 0x4a654280b18f32 0x408c032805104fa)) (q (w 0x29c032c649024e 0x25744b68961000e 0x25a4059895f1272 0x12244b68b2d01de) (w 0x1b240118965021e 0x12340e24007804a 0x186c36581710656 0x17e4006803c814f))) (q (q (w 0x18ac01784f918ea 0x2e1c3988cd30d52 0x15422086970096 0xf625f862a801b) (w 0x123407280c9005d 0x29e053806f020e 0xf634b803d1555 0x2cb4006817d0589)) (q (w 0x2aaa006c033200a 0x401a059c0dd0186 0x3a6429480b302fa 0x1dcc3ba8baf1596) (w 0x40142418b2d040e 0x3b1c42d90190066 0x360199005001a 0x15dc2048d77200d)))))) (q (q (q (q (q (w 0x1c0c19b83df0dfe 0xc7451d87b103b2 0x81c13b87730ede 0x270c47f83cf165a) (w 0xf9c54840338e3e 0x1a5c19f83351672 0x2ac0db40b38122 0xfbc204840b0662)) (q (w 0x23fc84e807b1972 0x208c324871f1386 0x14481180b3200e 0x401404f808f012a) (w 0xcc1e78a8f165a 0x40640068c9b0faa 0x1b240118007004a 0x4cc0538f6880f7))) (q (q (w 0xf7c3d8876f040a 0x37bc0898702811f 0x326c38f80650592 0x1961e786490faa) (w 0x208a04acaf90ab9 0x3da4006901900ca 0x1ec0479007012a 0x326c3ea80330116)) (q (w 0xf3c80c871f001a 0x1b240128007165a 0x334c31540078046 0x12340bb400d8d2e) (w 0x14c5d6802e8047 0x412a032c6630067 0x1c32003c027000e 0x1152013c65907ba)))) (q (q (q (w 0x8b44ac407b8662 0xe602a8038811f 0x4c203dc3bd00f5 0x1fc06040958136) (w 0x11fc09a407f8036 0x136456587d30a26 0x26e104874b0eea 0xcd2055c0d1000d)) (q (w 0x37cc5bf8fef05ea 0x190c04380e28167 0x186421b86cb1b1e 0x15421a8713006a) (w 0x10dc09289ca810f 0x69c4ce8713022a 0x25a2061c71f1382 0x1c4c08a8437024a))) (q (q (w 0x30c817895f12b2 0x3440438ec7028e 0x98a043c4351936 0x10d464d40c3851a) (w 0x28e38e80a28193 0x10ac0668671005d 0x35e48098ff70116 0x186461080c9028e)) (q (w 0x1c4c21b8051010e 0x36cc7d8859e81c7 0x38c3b9836b15da 0x16e43898619086e) (w 0x3240a38087086a 0x3b1c38f89cf1382 0x38e2b580fc8193 0x19c401d802d001e))))) (q (q (q (q (w 0x186461084370166 0x3f6c55c87130486 0x7ec224866d02a2 0x25747638435010e) (w 0xb6064895f0192 0x1c4c20a86dd022d 0x21c016849906d2 0x2f7c08e402d81a2)) (q (w 0x32630c80b2810f 0x334056851d1b1d 0x10401f802f1abe 0x1864215803f8ce2) (w 0x10d438f8713042a 0x8948114041805a 0x10dc01680411046 0x82c1fa87688083))) (q (q (w 0x35fc07a40ad896a 0x390c1c2834101ce 0x91c090820d057e 0x2fc36a90230b1a) (w 0x8542158671044a 0x1864068871f1046 0x84c0fd84350146 0x10dc020802d002a)) (q (w 0x10406480a28083 0x2ae401f4041886e 0x89443284350892 0xb40fd895f055a) (w 0xfe0208b2d0c32 0x363c07383b71f15 0x11f41f886cd1aae 0xf3c181902f010e)))) (q (q (q (w 0x257401f895901a2 0x10d407f81470426 0x7ec05b80151246 0x144016804112be) (w 0x18640598b2d0c32 0x442016c437165a 0x28c4036403f84a6 0x192451083108083)) (q (w 0x406480383cf16a6 0x1b60a18201007e 0x2643d3803f1189 0x2d4c1778649074e) (w 0x2fe80c9007079e 0x6e41fb83f900da 0x1c7c38c8677037a 0x6a46848c1480db))) (q (q (w 0x3264ce909d013e 0x18dc18882c7007d 0x1dcc3ba8baf0f26 0x10481140cd840e) (w 0x324066808b011a 0xb245a986490cc6 0x40648038823079e 0x51c09e81431d8e)) (q (w 0x1c7c38c86770266 0x28c21b805100da 0xfa020c435005a 0x18dc04c809306b6) (w 0x2d4c32480ad074e 0x2ebc80c9007079e 0x1041028773159e 0x28c33b843500da))))))) (q (q (q (q (q (q (w 0x1c64016843700a2 0x10621a8c9b0e3e 0xb421b80bf00a1 0x248c0a380a30cee) (w 0x1c6421a80ff002a 0x6e40de80410e3e 0x9ba036c3f907ee 0x544918147005a)) (q (w 0x10dc028843501fe 0x271a05fc0410e3e 0x2ca459840c9805a 0x8d4292847d0b3e) (w 0x8540d3842b0ce2 0x27c8029007079e 0x32413e80ad0116 0x544918147017e))) (q (q (w 0x1b4068843501fe 0x10438f843700a2 0x146c01e40419046 0x1e7a036c0a70b5e) (w 0x1b2053c1ab00aa 0x3da405fc0d101ca 0xd2417540ef820e 0x1a5c21581610bb6)) (q (w 0x10d464d81ab0122 0x33422c81d881eb 0x4f434b809f0e62 0x401402a8b530286) (w 0x10d480c8c9b079e 0x1c6438e871f005a 0x33638f84351ed2 0x33205fc107017d)))) (q (q (q (w 0xb421a813301de 0x27c05640cd8e3e 0x1c7c64d900516a6 0x334016843501df) (w 0x28c21b80f500a2 0xa642d5410f8082 0x2d4c00c80b301ca 0x41c02880bf2032)) (q (w 0x2b4045836a8223 0x3b1c64d8b53034e 0x1dcc5d7810f0222 0x14407a80cd040a) (w 0x3440168435086e 0x2b602080a30e3e 0xfdc1fc82ef0191 0x248c0a3871f03fa))) (q (q (w 0x208c05680ff002a 0x32621b8051086a 0x248c0a3802d01dd 0x208c05680ff002a) (w 0x32421b8051086a 0x32414590228193 0x28c41180ad044a 0xb3424340418082)) (q (w 0x28e0a38143027a 0xe9c1d283750465 0x16602c827d0132 0x29fc04580371b49) (w 0x18dc40c874d0622 0x3adc61082c30c2a 0x25a4324803309b6 0x14413e80d112da))))) (q (q (q (q (w 0x198c0168965086e 0x51c76381371112 0x4cc21a80411272 0x30542f6895c815b) (w 0x11f42d785b31636 0x25640478fc90352 0x4cc0a38ec7015a 0x3444b6895f03f6)) (q (w 0x10dc028827d12d2 0x1044b284351272 0x2d401940ad805a 0xce017848d00a6) (w 0x222472383c502fd 0x2d64b688ed12c2 0x32661086cb0065 0x37c10280590411))) (q (q (w 0x178405440cd94f2 0x324763902f0b3a 0x201c40c86370c2a 0x257405a80cd0fde) (w 0x9f4068895f0d92 0x26a054c96500a2 0x15d427580610bc6 0x296c2858a890e96)) (q (w 0x2a44ac808f1f92 0x25840fd8677015a 0x25b44b4864912be 0x10dc028827d01a2) (w 0x1044b284351272 0x912030c713005a 0x163456f82eb076e 0x34840d1409b8dc2)))) (q (q (q (w 0x1e14340812b07b2 0x13404d86d50e5a 0x91c11a8d87005e 0x14413e842b0ce2) (w 0x25944b48649086e 0x2dc109896d005a 0x54491814701a2 0x89443284351272)) (q (w 0x7ec4af8061055a 0x2374848404d8082 0xd3c24187eb1596 0x25940268959011e) (w 0x51c068896d005a 0x10d449c80151246 0x1c4c020895f00c2 0x51c05f8ec6809b))) (q (q (w 0x10421a89390266 0x184a030c02d009a 0x2b3c29483a50df6 0x82418e87730d8a) (w 0x3b54432808d01d6 0x2a40668647100e 0x144364827d00c2 0x24e40168965086e)) (q (w 0x3444b6895f086a 0x1e0a030c04d0082 0x236068861d086e 0xc744ae8f3f11f5) (w 0x1e4c56587fd061e 0x3f2410387750ede 0x29c21b805104fa 0x25940fd81471d8e)))))) (q (q (q (q (q (w 0x257c21a8939005a 0x1040308959009a 0xb2c002835e811f 0x2b3c3c4879b074e) (w 0xeec1e187730e7a 0x48c7918a8905ca 0x14413e8fc91d1a 0x2564047808d086e)) (q (w 0x23b44b081fb00c2 0x10d449c802d12ca 0x13402080d112da 0xdd439f40058cee) (w 0xe9c1d282e5020a 0xc44187887304f2 0x1fbc3a68a7901be 0xa2c4ac8fc9069e))) (q (q (w 0x2194364805104fa 0x248c1128437028e 0x25840fd8005002a 0x24e4016896511da) (w 0x3444b6895f086a 0x16389804d0082 0xb605081870ea9 0x1062d983691449)) (q (w 0x397a026c36f0cd1 0x96c12a40518c92 0x23618380c480c3 0x363a047c3071799) (w 0xc1c48d409b860e 0x29e1838e448143 0x88a054c3070165 0xc1c01040ad860e)))) (q (q (q (w 0x12e183804a8043 0x389a059c0151245 0x1c3a002c439000a 0x389a034c66100d2) (w 0x2fe405ac005000e 0x12240948954816f 0x25b43248005073a 0x14a435a40bf84fa)) (q (w 0x212423e8b3f0a4a 0x3e545af80c594c6 0x54059823912b6 0x2dc13e8329017e) (w 0x25b44aa84890c92 0xe744af896512d2 0x1e2868005000e 0x1e62077c0052095))) (q (q (w 0xe745a990190c92 0x401c1e08a850f6a 0x2dc07780070e3e 0x2bc062870281eb) (w 0x2d4c80c86410c92 0xf041ce80050652 0x2cc2dc871f200e 0x2d405b80f51046)) (q (w 0x1e1e780ef000e 0x2fc53f83f50975 0x1ec4526832904fa 0x401c05b9019150a) (w 0x1f4a05fc0ef0782 0x1f7c3fc86350016 0x206440b84ed01be 0x2cc438f805d013a))))) (q (q (q (q (w 0x192413e8c7d02de 0x2604101897102ba 0x2554478897d12ee 0xfbc54d400b800a) (w 0x1eec06f89591aea 0x3e54531884d0906 0x16e41e0864904fa 0x2cc0059019200e)) (q (w 0x1c05b80bf002a 0x16f40af405d8cee 0x52404b84ed0b6e 0x3d7c6e88a630282) (w 0x288c1948483178e 0x27544ec8db7133e 0xf0402e890313a2 0x2fc00a80b30016))) (q (q (w 0x2dc0038677073a 0x3c42a54007879e 0x1e040b8400b8b72 0x641d1800d06b2) (w 0x41c072806d0266 0x7c005882280bb 0xf0434b839d00ba 0x1ee456187b1120e)) (q (w 0x17600380ef07be 0x2dcc02587330749 0x185480c805504fa 0x12e05b80070152) (w 0x2c4ea8f0f133d 0x2b0c02e804b003e 0x1ec43dc89071432 0x1a5c1ce83df0782)))) (q (q (q (w 0x1c05b80a90c2a 0x1492025c3cf01de 0x1524057803d807a 0x12c05a80050c82) (w 0xd2c47c405d800e 0x1b616a908102c2 0x210c22782d90e01 0x3c3c40c8a190f76)) (q (w 0x2cc048831d00da 0x120c531406d8782 0x1b46fc8647200a 0x142dc901904fa) (w 0x2a430a80b30782 0x1c05b805d1046 0x1e1e780ef0096 0x12e3af8f25056d))) (q (q (w 0x6a02ec05500fd 0x6a036cd870a02 0x12e025810b0c06 0x1aa003c0d1000d) (w 0x2b14005406b8936 0x2b0c005409787be 0x22242d49088813b 0x4cc0ab80fd1c8e)) (q (w 0xa1c1ce802900e6 0x1b2430c8005004a 0xa1a057c96d000e 0x1c002802517f2) (w 0x46c13040b58d92 0x1d5c3348d95157a 0x191c3708529011e 0x3e54380861312b2))))))))) (q (q (q (q (q (q (q (q (w 0x40bc51d8ac3031e 0x2bc3da87b9003e 0x12244b4895f150a 0x14012828712aa) (w 0x186405a80a9073a 0x2b2057c0070d92 0x186401a802900e6 0x167c23e809a80e7)) (q (w 0x1e3a056c13302a6 0xca425d83ef07ea 0x28ec53d87b2816f 0x2a1405b87b504ea) (w 0x3bc1e090071046 0x1cc00f86190152 0x140128287016a 0x2bc1ce80070d92))) (q (q (w 0xac40474073879e 0x23e30c80e70f66 0xe445a782af04c5 0x2b9c1d240af8342) (w 0x9d40578133015a 0x2bd405640b7873a 0x1f432381a11f2a 0x16e424580b70f66)) (q (w 0x2cc1098619046e 0x2b61e0839d011e 0x3f404d80430f51 0x4cc0a68153074a) (w 0x941438275015e 0x23c0398213000a 0x1b2405a86190152 0x132021c39d000e)))) (q (q (q (w 0x684053814d0e72 0x390c03e826904ce 0x1401282870086 0x2a404780730426) (w 0x1c36480b50c32 0x2b44114043873a 0x2a40028025050e 0x5404380b50c32)) (q (w 0x3bc364800700e6 0x53409680e2809b 0x10c1db81a10346 0x277431382370916) (w 0xa1c04380ef009a 0x541098005004a 0x1864054808f00e6 0xe7400386c9016a))) (q (q (w 0x42c0348710800f 0x10e19486b0804b 0xe32003c0d1000d 0xdcc35d404d8d26) (w 0x1d243dc86931586 0x1a4c7a440699d02 0x101c37c86e50be2 0x1c596406980d2)) (q (w 0x237c03488ce800f 0x972039c8cb11aa 0xb84614407d8736 0x87418940a788de) (w 0x2b600c801c8153 0x21205ac1b101b5 0x1c64d40858ace 0x2de3408d20800f))))) (q (q (q (q (w 0x2fe12d82590cd1 0x389a05ac50d0169 0x1a002c0050156 0x1e92002c0050886) (w 0xfb4002400780f2 0x31621980048157 0x12068c3650009 0xb6c00240db8836)) (q (w 0x39e33a800481c7 0x12077c4010009 0x108400240f1880a 0x3f605582ca81eb) (w 0x12082c43b0009 0x10fc00241079752 0x4462018004821f 0x12089c3fb0009))) (q (q (w 0xdb4002411787fa 0x47620f80048237 0x3a82090c6db0009 0x1bb400241258156) (w 0x4a637a8004824f 0x70a095c0ab0825 0x347c002412d8156 0x4c67ff8004825f)) (q (w 0x1209ac7410009 0x2ac39f41439bd2 0x53e0558650829b 0x120a8c6390009) (w 0xbcc00241538f42 0x57e655800482af 0xaa20b1c3150009 0x2ac080416f8156)))) (q (q (q (w 0x1614280048203 0x33202cc0ab00b1 0xea44d640ab8156 0x2c0c2dc88e313f2) (w 0x2682066c01f02ca 0x25441840d781ae 0x51c06f8e7f0202 0x37e24b894e812b)) (q (w 0x1142080c3471289 0x6bc4e7416595c6 0xc3453f82d282ef 0x6420bdc3290e6a) (w 0x44ea417d906e 0x4f402f812d13be 0x9dc4d1827d04f6 0xf0454290571666))) (q (q (w 0x60838329049e 0x17e1738da90249 0x3a02076c0ed0b41 0xca403d873500be) (w 0x93c09c88f080bf 0x2ccc1ea845080f7 0x3f63c680fc824b 0x1c2096c68301e1)) (q (w 0x1c609d85bf078a 0x115209cc0db02f1 0x1384098413b95c2 0x80c2dd8c108263) (w 0x25dc0ae888b18be 0xf4c44741798b2e 0x120c076417f9346 0x17642658e028303)))))) (q (q (q (q (q (w 0x47409a82b70502 0x36e3528da301b6 0x36c07a812d0e59 0x2fc073808d010a) (w 0xffc390805d020e 0x18c07b40858d4a 0x14ac15d81832076 0x44c7e883e50502)) (q (w 0x4c03c81270c52 0x1a94390805d010a 0x2514034894e8027 0x1dc0458c050ada) (w 0x1a0c078835901ce 0x1cb40f283b70d02 0x92407a815f1fa2 0xffc08380730d4a))) (q (q (w 0x13c00f817903ba 0x4e009872100ba 0x2adc1db84071fa1 0x1a946dd8a0d1666) (w 0x18e083804f00e6 0x2a1407783b71fa1 0x1ff403c80750c52 0x4bc102876f0f62)) (q (w 0x1a9400981a507c6 0x18c1ff810700e6 0x774027801f02f2 0x221a009c72100ba) (w 0x30142ee8945045e 0x16cc687809f00c7 0xedc1f285f10a56 0x1cc3528fd10e5e)))) (q (q (q (w 0x13c00f81dd020e 0x44c3148359024e 0x1e4390805d0c52 0x4e02e8013001e) (w 0x49c341860901e1 0x4d41f2872d01a2 0x1a94382852b0182 0x38e4072406987fe)) (q (w 0x41402e80690026 0x1864249809a8027 0x79c1d6405d820e 0x1edc51d8b3f00eb) (w 0x5541948a850f6a 0x1a4c34e802f00ba 0x1cbc39886e10d52 0x1de01882ed020e))) (q (q (w 0x1864014815702d1 0xbfc0f38a22810b 0x289c09d408d8652 0x1cac37083ad089a) (w 0x3d40bb808d0d26 0x15403b808d880e 0x28ec3d8876f0652 0x2a143db8b3f0f6a)) (q (w 0xbb4018808502aa 0x1de083804f0026 0x1cc4370869300e9 0x1dbc194808d0e5e) (w 0x2cfc3da8a3b0f62 0xbb40aa8a850f6e 0xd402a8107009e 0x1d6018801300ee))))) (q (q (q (q (w 0x29e404a8e310411 0x9d423e859f0fde 0x186414387cf0136 0x1de00f86c9020e) (w 0x171c4a78e3702d9 0x8ec2bd818f11be 0x21602782ed02aa 0x210c79187031359)) (q (w 0x167c3f78af314f2 0x1ecc1f8864708fa 0x4a40a18011051a 0x21430c828700ee) (w 0x1d400f81dd0a62 0x4c17686c9020e 0x7b42a84011809e 0x45c4588cd30d1a))) (q (q (w 0x1cc472786a90d42 0x15465d8163170e 0x25f202ac69701ba 0x25dc4b8888b045e) (w 0x1ec409240759196 0x1de791809f0ede 0x223c4ce866d133d 0xe62046c077010b)) (q (w 0x231c72e88e3029e 0x1d4046888111aa 0x15400f81dd022a 0x1b24083804f0022) (w 0x46082801305da 0xdec59f804d0c99 0x1dd412682c305ce 0x3c8c74689e5156e)))) (q (q (q (w 0x41c1948631013e 0x223c1df893e8027 0x141848772809b 0xa1c49d8971130a) (w 0xc244a740058d92 0x2ccc3b983291406 0x1d6083809f1e46 0x24fc4d680491509)) (q (w 0x41c00280751352 0x2262002c6c9050e 0x2b3c08383bf0302 0x252a024cbaf15da) (w 0x1244a28887045e 0x1260838f230ee6 0x25d2046c0110149 0x23400f80958cda))) (q (q (w 0x30644588cb12ee 0x3465ff8a85129d 0x59c78e81530581 0x101c0c140db8d4a) (w 0x34430b82b51f02 0x36c1db83e508a2 0x254a068c01f020e 0x2ffc52a88870232)) (q (w 0xbb4298810100ea 0x2b3c3d887fd01a2 0x5443b9876f06b2 0x7c0838f2301b2) (w 0x29400f81dd010a 0x1d6060804f0022 0x12406c835900c5 0x77400f8107013e))))))) (q (q (q (q (q (q (w 0x241c04981028093 0xc140bf816d0f52 0x223c49f89a3009a 0x77402489a111ee) (w 0x41c03a808d003e 0x38ac060804f0022 0x4608781050022 0x27544ee8a230f31)) (q (w 0x12608389451b6e 0x3e640da83590179 0x33c054404d81b2 0x2df2031c07f0be2) (w 0x18c17689850b8a 0x4dc0558807109a 0x2ec49d897d12ee 0x41401088cb1116))) (q (q (w 0x18e00881070d92 0x3a42d18d2702e9 0x8400c8569003a 0x7603f8107020a) (w 0x18a4089808917e1 0x10200ec105003a 0x41d2020c7011caa 0xbc3958653091a)) (q (w 0x6408b8eb70c0a 0x10437086731b46 0x1d63c0810502ee 0xc34398808b0505) (w 0x3c416186830d0e 0x1fe083807501ea 0x22c4508aa512a5 0x6403784d30082)))) (q (q (q (w 0x19a42a9848d0dc2 0x4140838021047e 0x2dd410240418f02 0x4bc0fb84d51d36) (w 0x10403a807f034a 0x41401080310f02 0x164a020c01d020e 0x2e4704816901d2)) (q (w 0x41433e86890e5e 0x1664021406f8236 0x39c34981f7070e 0x1bc36581310d16) (w 0x1dbc02081130222 0x12451d87b1149a 0x1edc59f80210f6a 0xca4082801d18ca))) (q (q (w 0xc403181070062 0x44082801d05da 0x148c0118524803b 0x222c04a89768043) (w 0x41400f80239196 0x8a454288de8083 0x1494375808b076e 0xd4c26184c90f76)) (q (w 0x167400785d90fde 0x41c2ac80790b02 0x16cc08281dd003e 0x1b940c180b6801f) (w 0x1a400786290226 0x44082872107fe 0x26a007c01d0082 0x8fc2478cb30186))))) (q (q (q (q (w 0x186437386d10286 0x2d42021c105020e 0x37c30783a50bc2 0x2bcc51d8ac30b3a) (w 0x1ec43da87b9120e 0x76472f4063803e 0x280c4fa8e370cda 0xc7446f894f113a)) (q (w 0x8ec0318c65150a 0x18e29881dd003e 0x39c0ac849d0011 0x10c09481310286) (w 0xbb403140098c32 0x4140838041001e 0x3e00e80110012 0x25f44c2827d00a1))) (q (q (w 0x76445893b1302 0x2ccc07d81db109d 0x236c44c859d0ae6 0x39dc13e90290276) (w 0x1ec06f83a3074a 0x241c5798a3b0ec6 0x1ec43da876f149a 0x740ee8329150a)) (q (w 0x3ae2021c01f05da 0x1a5c14e86e5022e 0x3400c8dae80a3 0x3634b862b1556) (w 0x5c40f581130f01 0x24028800d0a8a 0x254c73b869a801b 0x1a5c7738c93063a)))) (q (q (q (w 0x235404b88e28033 0x21ba028c697118e 0x642a488710cda 0x21642a48c928033) (w 0x14474780191142 0x7c34b85310046 0x3405a82ed03ba 0x4140838009001e)) (q (w 0x66052800f8022 0x19c3d285a30089 0x1b2c0b8850d04e2 0x38e41b18080808b) (w 0xf94157852b1b32 0x4e4008810501b6 0x254a031c00f0032 0x221c4a789450456))) (q (q (w 0x1343648107128e 0x41c0ee801f0046 0x41400c8063001e 0x1e9408d8078809b) (w 0x134007861b0dbe 0xe0c59740638032 0xc7c1918dbd0ae6 0x5942df814f00e2)) (q (w 0x243c5018e370d36 0x237c4a7889d13ce 0x18c176801d0086 0x6400f8107009a) (w 0x18a200ec6c9020a 0xb842c086f90226 0x9c432d88610bb2 0x4400e850d0032)))))) (q (q (q (q (q (w 0x10600c80408087 0x5643368f0310dd 0x3640a881b508ee 0x1360838e8f0122) (w 0x221c4a1866d1289 0x38ac082804d00c7 0x77400f800f0082 0x6402182ed003a)) (q (w 0x3372020c011020a 0x1b5c06d83e502e2 0x143408282710242 0x186c00e80190022) (w 0x14da008c00f0082 0xd64055824b100e 0x3f2c0c489ff08ee 0x18c08386c901b2))) (q (q (w 0x7c29880231c56 0x64020800f03ba 0x43c02781050022 0x2c6c2f68c14801f) (w 0x3e062800e8023 0xadc09a869f0dc9 0x660078f250a56 0x15e44ec832915fd)) (q (w 0x7646a89771b6e 0x27d46bc8a3716e5 0x8e46f85c709fa 0x9cc17283b91919) (w 0xa8c5448e8d0246 0x279c01181471af2 0x171c48789a91c6e 0x41c36488df1302)))) (q (q (q (w 0x206456780ec8047 0x35e405587730fde 0x37344b8897d02ba 0x1060a386c9020e) (w 0x10e3d883b900bd 0xc74193826d10c5 0x164616404d820e 0x41c3b78907009f)) (q (w 0x7202cc1470d92 0x1040a3832917b2 0x7600f81070046 0x251449f828f129d) (w 0x7447489471276 0x1cc2f886e5080e 0x42c036801b0d3a 0xffc00c85b30ba2))) (q (q (w 0x1c8433b800f020e 0x2b3c583804e8037 0x1b2408387910f2a 0x178c3a5401d828e) (w 0xa4099802394b6 0x16e42854029820e 0x25c4014801f028e 0x1b2414381071b9a)) (q (w 0x26144ba80091276 0xa600d89771302 0x18401780e30d1d 0xd40ab86cb00ba) (w 0xf0400940358c32 0xa1c0a380051062 0xd400f80090d92 0x33ac7e3816e8027))))) (q (q (q (q (w 0x24fc4a18e311606 0x4c4748947128a 0xa43648287020e 0x4e00d80350012) (w 0x253c26081470009 0x2401a801f0026 0x1636482870036 0x4cc2d785b30021)) (q (w 0x80c0d4847d0046 0x219a008cdcd12e2 0x4cc5bd80651462 0x206450c80ab105a) (w 0x32405d86150c6e 0x9f4324800f0022 0x4608386c912fa 0x201c6de85e10a59))) (q (q (w 0x51c2dc80ab0fde 0x25d40088013803e 0x24ec4bb898512fa 0x6c00281070d92) (w 0x39dc74689ac8023 0x241c4d183a48047 0x2a1459987b1013e 0x8e19480230782)) (q (w 0x11f402980830065 0x21f4045863b1462 0x2ac0758aff1032 0x3c08389f91cee) (w 0x1e0401940298d92 0xe8c3bb83591462 0x1ec40458907074a 0xf045428e8f1666)))) (q (q (q (w 0x8c06486150052 0x8e0838329001e 0xa4c14787e111cd 0x273c4d6809f0a66) (w 0xca44f7891713ba 0x267404f80008053 0x179c1474001820e 0xca482b82771346)) (q (w 0x2a143db8b3f01ae 0x24c0ed80fc806b 0x79c1748001006a 0x12459f807b02f6) (w 0x1ec43da87b7149a 0xca401483c1150a 0x22c0cf4001820e 0x11f4325839f0146))) (q (q (w 0x2ebc583863b0c6e 0x273c53f87910f2a 0x14344fc89171cee 0x22c01b87768053) (w 0x293439a830d142e 0xa41e08a850f62 0x185475b84db0586 0x198c00080c900ca)) (q (w 0x3c0118133027a 0xca4002801b0cee 0x10a000c1070022 0x2bfc7b68059003a) (w 0x27e448b8e7713ba 0x51c083832913de 0x271c2f3852c803b 0x1645618c2d13aa)))))))) (q (q (q (q (w 0x2ccc3d887b90ede 0x51c00e83c1150a 0x1433b8001003e 0x41c00883290036) (w 0x33ac14982568003 0x251c4748329127e 0x2ccc0be8ab6803b 0x56a011c32904a2)) (q (w 0x22a478881ad0bee 0x1aa40b58565017e 0xa6007806b0066 0xfc019c2f107c1) (w 0x6ec12f847d17b2 0x81408685250bce 0xdac1e483c70a52 0x7c5818c9101e6))) (q (q (w 0x2fac0498a310052 0x1b24011808b0132 0x23a408383290cee 0x254c3248945128e) (w 0x18dc13f814a8047 0x2a8c40c81bf0376 0x3c0b9810704a2 0x22c05080208053)) (q (w 0x185475b82c30052 0x165c064866300ca 0x251c474800f020e 0x72a010c1331296) (w 0x201c426852d0be6 0x97c23e80328053 0x24c0ed8525007e 0x1eec1288e810116)))) (q (q (q (w 0x14a429d85390052 0x324407983c9078e 0x7c581813f028a 0x192400e80230042) (w 0x25144a1894b12a6 0xca400088e9128e 0x41c33b86c90022 0x2c2000c01b000a)) (q (w 0x238c542827d0c92 0x232c463846d11b6 0x41c002801b0002 0x179c02c80468003) (w 0x38dc00f80d302da 0x272c4ec84c113ea 0xc44a78a03205a 0x408386c911be))) (q (q (w 0x6082801b000a 0x6409a80e91161 0x1a5c1ff86e50d76 0x460048114800b) (w 0x7c6f181470605 0x25d449d897100aa 0x6608380010022 0x25d400c800d0025)) (q (w 0x24ec4bb898512fa 0x1400886c9020e 0x120c18140138002 0x27e44e789ad028e) (w 0x15400f810712a6 0x267a00cc011000a 0xf7c03b87b9013a 0x6e34b81470782)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1080993116071378976),(1,1917106),(2,136905372819638),(3,136904366014610),(4,15772475599),(5,7140004938915411448747889822990368),(6,132506923491535),(7,152),(8,16175161575),(9,71031476271825766377062431),(10,1761313),(11,70427492918818678030581896),(12,8892389102702348402719),(13,40047760249345318215423064126936842271),(15,14362787926),(18,1121523314499977369),(19,136904768397465),(21,132505983500321),(22,193128923104871765245213884422),(23,14228750536),(28,136903627751577),(29,5030631863957386464617981912785049),(30,74962293205222907065262222),(34,616566985978845316530788892830),(37,136904969527449),(38,72846488449847379607601201),(40,41210956511933702531074361183973933086),(42,132506923491534),(43,1080969474289303585),(62,136905372786903),(67,1117021915708072150),(71,74962256311735307656568879),(72,16174653495),(82,1917143),(83,1099010815800582349),(86,75264487744112722691383503),(87,5030572429837740257951814373261448),(89,704545),(98,193),(101,1035933478015516705),(102,6937198172229487595752624539574354),(106,1916992),(112,75264635322574959376261330),(117,14508844000472858901004305),(122,1548445),(124,8154402232967904018479),(127,12214255649),(130,183),(131,46),(132,7896026205551422775430),(133,136903761952921),(135,159),(138,132506923622606),(141,1466515),(142,1548461),(143,14832697501),(144,16711958709),(148,1851573),(149,30225396227354094496661532),(156,136905305702581),(161,15772434605),(166,282280554021248159845097685010),(176,132506923212957),(184,132505379938511),(197,15200626059232449781792),(217,31435871780642546117820438),(229,930967483754975380807849967688),(237,14942074387581001416719),(240,12987016787981905887309),(245,9150670557278186832060),(262,117659825176744),(296,8782530966035846037480816169443342),(303,14905419600110310195234),(313,194621209395299),(323,1058472916629209118),(328,247617025176164644919093821456),(331,105563720744993),(336,1445717610041507888),(339,136901278662824),(347,136903694647468),(385,27506272485524495810158614),(397,5030631863956759284345368887222336),(424,16711786684),(493,1116998271308333089),(495,96722957958226299228446752),(532,129755862499484),(566,9150449851754554531870),(571,1917024),(584,412439344547089440561368749610893110755334),(595,113643491678320666228826199),(625,16711909549),(644,257522661221303457866307723295),(667,12987503189936136970272),(780,15772475619),(781,15705358563),(788,16711827634),(810,15704965174),(824,14295728285),(850,2040053),(852,2007253),(868,115),(870,129208187412678),(871,15168413909),(879,16711958706),(882,16712040636),(934,3547439),(971,34155991687194967395319822),(978,16711958738),(982,16712007896),(985,129208187412646),(1009,465523393786755840861655188370248951742470),(1028,74960116241692341310070841),(1099,1085497266461343889),(1105,927847086958428193),(1106,26296202859679909463449626),(1112,132506923434153),(1155,3383607),(1279,16644915320),(1297,1117019159009239136),(1309,3449209),(1329,36573843430029008950460454),(1340,3547423),(1343,11142297321521979711530),(1346,11806425149669892284448),(1353,105563720646689),(1377,3514721),(1398,3449175),(1401,3383639),(1407,14508844000472858901004302),(1409,1117010367546597430),(1415,124527476532683174983434272),(1428,2941271),(1439,3481969),(1459,36573843362457421347078166),(1475,134156593750236),(1507,31435871654542306642878486),(1516,29319845722916825407553568),(1535,11437373169657520209951),(1601,119311374639250),(1609,596758433233301074223644999712),(1634,29319845722916825407553565),(1747,98967590600800),(1755,1035927976296177703),(1758,12617969311018801094687),(1772,864790096045736000),(1800,13577348635934797389872),(1801,111225640025577860217970735),(1813,15704768542),(1814,105563720204321),(1816,7600878300365559554063),(1851,9150620988537844391975),(1854,100949106358957323512569887),(1855,11437373169657520111647),(1874,123617129618052973334986786),(1880,8523413693231168536719),(1907,132506923434160),(1957,1080949679992332315),(1994,113643491624268673533354039),(2002,1121530463137374361),(2034,1053947876525031457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568399 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x3b9c35480f9170d 0x1a5c083831d009a 0x39f42f480cc803b 0x7412887e10fde) (w 0x23a40028055003e 0x24fc4a58945128e 0x6c4a181071c62 0x41c02a801f0032)) (q (w 0x225c43e40198022 0xf200dc31d064e 0x2bfc43e808b0a92 0x39dc0a3801b01d6) (w 0x36da00dc69712a6 0x241c5618e7f0016 0xf041ef87b10f72 0xb8c095400b8d2e))) (q (q (w 0x2f641e483c71012 0x5c42f88c931162 0x58407a86710e62 0x23a400286971152) (w 0x10a40f5401d928e 0x7542fb8cc5080e 0x25140088697003a 0x140068b031286)) (q (w 0xc9c44b8862803b 0x6c005801d063a 0x4c00c800d003e 0x140088697020e) (w 0x3402a400b8002 0x232c2368051003e 0x41400080050016 0x16025800e8003)))) (q (q (q (w 0x11f418d86650d99 0x228c6ec8e2d0606 0x2408a81430252 0x1400a81070c32) (w 0x40598147052e 0x29e40dd820a8017 0x18dc0d98819029a 0xf0c752880f04e6)) (q (w 0x15cc6de400d8776 0x28ec57684a70396 0xc3c29d85390f22 0x1b2400683210f2e) (w 0x41c13e864916ce 0x36f2006c1470b72 0x9cc2af86371652 0x3a9412f880f03b6))) (q (q (w 0x2d9c1dd83c30d92 0x460a3810704fa 0x36f43f185e103c1 0x20b441a8af31586) (w 0x124453f4013828e 0x384435a82e909e2 0x24c00883210026 0x51c324800d0132)) (q (w 0x1cc2006c1070b72 0x38b2008c6970056 0x25dc00580cb001a 0x2cc33b88f112f2) (w 0x4402b800507b6 0x2e000829701ea 0x1ecc75880170075 0x68a006c619001e))))) (q (q (q (q (w 0xa3415780af0212 0x50c0948da7001a 0x18640048087011e 0x54109800f020e) (w 0x3d400880051526 0xa42004c001052e 0x2cfc70986b509e2 0x142424087a70b6e)) (q (w 0x288c5e383a516ce 0x274400480cb1b6e 0x2c11383c10652 0x3fc54980c7028e) (w 0x15c00283db0166 0x414b80f50022 0x16c0164009820e 0x120c3a6830f14fe))) (q (q (w 0x298c42681490282 0x9f43248f9516ce 0x236c23683290b72 0x2304465828711aa) (w 0xf6c00880570012 0xa5c08380f5000a 0x3fc54980c70d92 0x608280010166)) (q (w 0x352002c0a70215 0x22944838f4b0316 0x18a400f835917fe 0xbc367858301c2) (w 0x1eb41db8661023e 0x1b94283810b004a 0x3e9415384e3023a 0x41c00781390d4a)))) (q (q (q (w 0x3e9410640098002 0x9c352807d0122 0x26004800f0cb6 0x1c2e880ad0071) (w 0x3c36f87a50236 0x4004861b0017 0x46c2e88c82801b 0x24436f87a5056e)) (q (w 0x186c0068121001e 0x2a12004c0010012 0x1eb41db86470542 0xd44349810b004a) (w 0x3e94153811d0dca 0xca400781390d4a 0x449d8107129e 0x1a9400287ac801b))) (q (q (w 0x16006865b001e 0x46c00380450071 0x2c000800f0dbe 0x400480050c36) (w 0x140008e2a800b 0x1e00080d4800b 0x241c5618537161d 0xd645ff85b90f52)) (q (w 0xc23b83c1003e 0x400389ff014a 0x38ac0008655000a 0x38b2001c1050002) (w 0xc0008fe50e36 0xc5021e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h95 h97 h109 h112 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z735,Z4162,Z735,Z735⟩,Z1479,(R u126 Z2374 126)⟩,⟨⟨Z282,Z3919,Z282,Z282⟩,Z937,Z1754,Z2732⟩,⟨⟨(R u1 Z420 1),(R Z3998 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z592,Z4075,Z592,Z592⟩,(R u18 Z1305 18),(R u98 Z2145 98),Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,Z784,(R u126 Z1536 126),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z322,Z3938,Z322,Z322⟩,(R u18 Z973 18),(R Z1794 u97 97),(R u126 Z2793 126)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1186,(R Z2006 u111 111),(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z616,Z4106,Z616,Z616⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2196 u47 47) u59 59),Z3561⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,Z814,(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z350,Z3961,Z350,Z350⟩,Z1021,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,Z1222,Z2040,Z3325⟩,⟨⟨Z634,(R (R Z4124 u109 109) u112 112),Z634,Z634⟩,Z1401,Z2235,Z3635⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3900,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z901 82),(R Z1658 u128 128),Z2681⟩,⟨⟨Z389,Z3978,Z389,Z389⟩,Z1074,Z1894,Z2965⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1265,Z2089,Z3432⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,Z1438,(R u61 Z2282 61),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3765,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z749 u31 31) u47 47),Z1501,Z2448⟩,⟨⟨(R Z298 u66 66),Z3924,(R Z298 u66 66),(R Z298 u66 66)⟩,Z951,Z1769,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1135,(R u98 Z1949 98),Z3117⟩,⟨⟨Z597,Z4081,Z597,Z597⟩,(R u82 Z1319 82),(R u98 Z2154 98),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z789,(R u126 Z1541 126),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R u18 Z985 18),(R u34 Z1800 34),Z2802⟩,⟨⟨Z489,(R Z4025 u112 112),Z489,Z489⟩,Z1191,Z2011,(R u126 Z3223 126)⟩,⟨⟨Z620,Z4110,Z620,Z620⟩,(R u95 Z1368 95),Z2211,Z3578⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,(R Z826 u112 112),Z1606,Z2652⟩,⟨⟨Z362,Z3965,Z362,Z362⟩,Z1038,(R u98 Z1839 98),Z2912⟩,⟨⟨Z532,Z4043,Z532,Z532⟩,Z1226,Z2047,Z3335⟩,⟨⟨Z652,(R Z4128 u109 109),Z652,Z652⟩,Z1412,Z2252,Z3642⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3904,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),Z2691⟩,⟨⟨Z398,Z3983,Z398,Z398⟩,(R u18 Z1083 18),Z1905,Z2994⟩,⟨⟨Z559,Z4061,Z559,Z559⟩,Z1274,Z2106,Z3445⟩,⟨⟨Z715,Z4146,Z715,Z715⟩,Z1443,(R u61 Z2293 61),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z772 u111 111),Z1514,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z310,Z3929,Z310,Z310⟩,Z963,Z1779,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4010,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,(R u82 Z1328 82),(R u98 Z2161 98),Z3539⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,Z793,Z1547,Z2594⟩,⟨⟨Z336,Z3950,Z336,Z336⟩,(R u82 Z999 82),(R u34 Z1811 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4029,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1200,Z2017,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z625,(R Z4115 u112 112),Z625,Z625⟩,(R u95 Z1379 95),(R (R Z2222 u111 111) u123 123),Z3614⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3868,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1629 u31 31) u64 64),Z2664⟩,⟨⟨Z380,Z3970,Z380,Z380⟩,Z1057,Z1852,Z2946⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,Z1230,(R Z2059 u112 112),Z3352⟩,⟨⟨(R Z669 u109 109),(R Z4133 u112 112),(R Z669 u109 109),(R Z669 u109 109)⟩,Z1427,Z2259,Z3661⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3909 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z914 82),(R u98 Z1736 98),Z2696⟩,⟨⟨Z402,Z3987,Z402,Z402⟩,(R u18 Z1094 18),(R u34 Z1917 34),(R u126 Z3003 126)⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,Z1285,(R u34 Z2119 34),Z3462⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,(R u61 Z1456 61),Z2329,Z3729⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3792,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z780,Z1532,Z2525⟩,⟨⟨Z317,Z3934,Z317,Z317⟩,Z969,Z1789,Z2782⟩,⟨⟨(R u65 Z450 65),Z4014,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1163 95),Z1988,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,(R u82 Z1334 82),Z2174,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,Z797,(R u127 (R u95 Z1589 95) 127),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z344,Z3956,Z344,Z344⟩,(R u82 Z1009 82),(R u34 Z1815 34),Z2898⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,Z1213,Z2025,Z3318⟩,⟨⟨Z630,Z4119,Z630,Z630⟩,Z1395,Z2229,Z3618⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3895,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z864 65) 82),(R u95 Z1634 95),Z2673⟩,⟨⟨Z385,Z3974,Z385,Z385⟩,Z1065,Z1877,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,Z1235,Z2064,Z3397⟩,⟨⟨Z694,(R Z4137 u112 112),Z694,Z694⟩,Z1432,(R Z2271 u112 112),Z3680⟩⟩,⟨⟨⟨Z262,Z3914,Z262,Z262⟩,Z926,(R u98 Z1742 98),(R u61 Z2705 61)⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,(R u82 Z1109 82),(R u98 Z1932 98),Z3071⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3467⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R u61 Z1467 61),Z2338,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z746 u47 47),Z4163,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u95 Z1484 95),(R u126 Z2375 126)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,Z940,Z1763,Z2733⟩,⟨⟨(R u1 Z421 1),(R Z3999 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1121 82),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,Z785,Z1538,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z328,Z3940,Z328,Z328⟩,(R u18 Z981 18),(R Z1795 u97 97),(R u126 Z2794 126)⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,Z1187,(R (R Z2008 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨⟨Z617,Z4107,Z617,Z617⟩,(R (R Z1364 u31 31) u59 59),Z2198,Z3572⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3858,(R Z164 u2 2),(R Z164 u2 2)⟩,Z815,(R u127 (R u95 Z1598 95) 127),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z351,Z3962,Z351,Z351⟩,Z1023,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z529,(R Z4040 u109 109),Z529,Z529⟩,Z1223,Z2041,Z3327⟩,⟨⟨Z643,(R Z4125 u109 109),Z643,Z643⟩,Z1403,Z2240,Z3637⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3901,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z902 82),(R u34 (R u1 Z1663 1) 34),Z2682⟩,⟨⟨Z391,Z3979,Z391,Z391⟩,Z1076,(R (R Z1899 u97 97) u109 109),Z2968⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,Z1267,Z2093,Z3434⟩,⟨⟨Z706,Z4143,Z706,Z706⟩,Z1440,(R u61 Z2284 61),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3769,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z750 u31 31) u47 47),Z1502,Z2453⟩,⟨⟨Z300,Z3925,Z300,Z300⟩,Z952,Z1770,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4007,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z598,(R Z4083 u109 109),Z598,Z598⟩,(R u82 Z1322 82),(R u98 Z2157 98),Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,Z790,(R u126 Z1542 126),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z332,Z3945,Z332,Z332⟩,(R u18 Z986 18),(R u34 Z1801 34),Z2859⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,Z1192,Z2013,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,Z1369,(R (R Z2217 u111 111) u123 123),Z3579⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,(R Z827 u112 112),Z1617,Z2653⟩,⟨⟨Z372,Z3966,Z372,Z372⟩,Z1048,(R u98 Z1840 98),(R u61 Z2919 61)⟩,⟨⟨Z536,Z4044,Z536,Z536⟩,Z1227,Z2053,Z3337⟩,⟨⟨(R Z666 u109 109),(R Z4129 u109 109),(R Z666 u109 109),(R Z666 u109 109)⟩,Z1413,Z2253,Z3644⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3906,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z909 82),(R u34 Z1723 34),Z2692⟩,⟨⟨Z399,Z3984,Z399,Z399⟩,(R u18 Z1087 18),(R u34 Z1910 34),Z2995⟩,⟨⟨Z561,Z4062,Z561,Z561⟩,Z1277,(R (R Z2112 u97 97) u109 109),Z3452⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,Z1445,(R u61 Z2295 61),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,Z777,(R Z1525 u62 62),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z314,(R Z3930 u109 109),Z314,Z314⟩,Z964,Z1780,Z2753⟩,⟨⟨(R u65 Z446 65),Z4011,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1157 95),(R (R Z1983 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z606,Z4093,Z606,Z606⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,Z794,(R u127 (R u95 Z1583 95) 127),Z2604⟩,⟨⟨Z340,(R Z3951 u109 109),Z340,Z340⟩,(R u82 Z1000 82),(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,Z1202,Z2019,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z626,Z4116,Z626,Z626⟩,(R u95 Z1384 95),Z2223,Z3615⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3872,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1630 u31 31) u64 64),Z2665⟩,⟨⟨Z382,(R Z3971 u109 109),Z382,Z382⟩,Z1058,Z1854,Z2947⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,Z1231,(R Z2061 u112 112),Z3359⟩,⟨⟨(R Z670 u109 109),(R Z4134 u112 112),(R Z670 u109 109),(R Z670 u109 109)⟩,Z1428,Z2265,Z3665⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3911,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),Z2697⟩,⟨⟨Z403,Z3988,Z403,Z403⟩,(R u18 Z1095 18),(R u34 Z1918 34),(R u126 Z3004 126)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1288,(R u34 Z2125 34),Z3463⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,(R u61 Z1457 61),Z2330,Z3733⟩⟩⟩,⟨⟨⟨⟨Z88,Z3794,Z88,Z88⟩,Z781,(R u126 Z1533 126),(R Z2537 u97 97)⟩,⟨⟨Z318,Z3935,Z318,Z318⟩,Z970,Z1790,Z2783⟩,⟨⟨(R u65 Z452 65),Z4017,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1178 u119 119),Z1991,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z613,Z4103,Z613,Z613⟩,Z1337,(R (R Z2191 u47 47) u59 59),Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,Z805,(R u127 (R u95 Z1592 95) 127),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z345,Z3957,Z345,Z345⟩,(R u82 Z1010 82),(R u98 Z1826 98),Z2901⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,Z1214,Z2028,Z3319⟩,⟨⟨Z631,Z4120,Z631,Z631⟩,Z1398,Z2230,Z3619⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3896,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z866 65) 82),(R u95 Z1637 95),Z2678⟩,⟨⟨Z386,Z3975,Z386,Z386⟩,Z1069,Z1881,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,Z1247,Z2065,Z3417⟩,⟨⟨Z695,(R Z4138 u112 112),Z695,Z695⟩,Z1433,(R Z2272 u112 112),Z3683⟩⟩,⟨⟨⟨Z275,Z3915,Z275,Z275⟩,Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2708 61)⟩,⟨⟨(R u1 Z411 1),Z3995,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z3091⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3488⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,(R u95 Z1474 95),Z2342,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z747 u31 31) u47 47),Z4165,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1498 u125 125),(R (R Z2377 u109 109) u112 112)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,Z949,Z1765,Z2736⟩,⟨⟨(R u1 Z423 1),(R Z4000 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,(R u98 Z1944 98),Z3112⟩,⟨⟨Z594,Z4077,Z594,Z594⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,Z786,(R u126 Z1539 126),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z329,Z3942,Z329,Z329⟩,(R u18 Z982 18),(R Z1796 u97 97),Z2795⟩,⟨⟨(R Z484 u2 2),Z4023,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1189,(R (R Z2009 u111 111) u119 119),(R u126 Z3221 126)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,(R (R Z1366 u31 31) u59 59),Z2200,Z3575⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3860,(R Z165 u2 2),(R Z165 u2 2)⟩,Z817,(R u127 (R u95 Z1599 95) 127),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z352,Z3963,Z352,Z352⟩,Z1025,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z530,(R Z4041 u112 112),Z530,Z530⟩,Z1224,Z2043,Z3328⟩,⟨⟨Z646,(R Z4126 u109 109),Z646,Z646⟩,Z1404,Z2242,Z3639⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3902,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z903 82),(R u34 (R u1 Z1666 1) 34),Z2683⟩,⟨⟨Z392,Z3981,Z392,Z392⟩,(R u18 Z1077 18),(R (R Z1900 u97 97) u109 109),(R Z2990 u62 62)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,Z1268,Z2094,Z3437⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,Z1441,Z2285,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z756 95),Z1503,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z308,Z3926,Z308,Z308⟩,Z953,Z1777,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1153 u31 31) u55 55),Z1958,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z599,(R Z4085 u112 112),Z599,Z599⟩,(R u82 Z1323 82),(R u98 Z2158 98),Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,Z791,(R u126 Z1545 126),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z333,Z3946,Z333,Z333⟩,(R u82 Z997 82),(R u34 Z1802 34),Z2878⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,Z1197,Z2014,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,Z1370,(R (R Z2219 u111 111) u123 123),Z3602⟩⟩,⟨⟨⟨Z185,Z3864,Z185,Z185⟩,(R u18 (R u1 Z833 1) 18),Z1623,Z2654⟩,⟨⟨Z377,Z3967,Z377,Z377⟩,Z1051,(R u98 Z1841 98),(R u61 Z2930 61)⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,Z1228,Z2056,Z3339⟩,⟨⟨(R Z667 u109 109),(R Z4130 u109 109),(R Z667 u109 109),(R Z667 u109 109)⟩,Z1423,Z2257,Z3649⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3907,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),Z2693⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u18 Z1088 18),(R u34 Z1911 34),(R u126 Z2997 126)⟩,⟨⟨Z562,Z4063,Z562,Z562⟩,Z1280,(R (R Z2115 u97 97) u109 109),Z3458⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,Z1447,(R u61 Z2296 61),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,Z778,Z1529,Z2488⟩,⟨⟨Z315,(R Z3931 u112 112),Z315,Z315⟩,Z965,Z1781,(R Z2778 u62 62)⟩,⟨⟨(R u65 Z447 65),Z4012,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1158,(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z607,Z4095,Z607,Z607⟩,(R u82 Z1331 82),Z2166,Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,Z795,(R u127 (R u95 Z1586 95) 127),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z341,(R Z3952 u112 112),Z341,Z341⟩,(R u82 Z1007 82),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,Z1205,Z2020,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z627,Z4117,Z627,Z627⟩,(R Z1391 u123 123),Z2224,Z3616⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1631 u31 31) u64 64),Z2670⟩,⟨⟨Z383,(R Z3972 u112 112),Z383,Z383⟩,Z1059,Z1866,Z2948⟩,⟨⟨Z544,Z4050,Z544,Z544⟩,Z1232,(R Z2062 u112 112),Z3384⟩,⟨⟨Z671,(R Z4135 u112 112),Z671,Z671⟩,Z1429,Z2269,Z3670⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3912,(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,(R u98 Z1739 98),Z2699⟩,⟨⟨Z404,Z3989,Z404,Z404⟩,(R u82 Z1103 82),(R u34 Z1922 34),(R u126 Z3010 126)⟩,⟨⟨Z571,(R Z4069 u109 109),Z571,Z571⟩,(R u18 Z1290 18),(R u34 Z2128 34),Z3464⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,(R u61 Z1465 61),Z2331,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,Z782,Z1534,(R Z2538 u97 97)⟩,⟨⟨Z319,Z3936,Z319,Z319⟩,(R u18 Z971 18),Z1791,(R u126 Z2787 126)⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,Z1182,Z1997,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z614,(R Z4104 u109 109),Z614,Z614⟩,Z1341,(R (R Z2193 u47 47) u59 59),Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,Z808,(R u127 (R u95 Z1594 95) 127),Z2623⟩,⟨⟨Z346,Z3958,Z346,Z346⟩,(R u82 Z1011 82),(R u98 Z1827 98),Z2904⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,Z1215,Z2031,Z3321⟩,⟨⟨Z632,Z4121,Z632,Z632⟩,Z1399,Z2231,Z3620⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3897,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z894 18),Z1643,Z2679⟩,⟨⟨Z387,Z3976,Z387,Z387⟩,Z1070,Z1882,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z548,(R Z4055 u109 109),Z548,Z548⟩,Z1251,Z2068,Z3418⟩,⟨⟨Z701,(R Z4139 u112 112),Z701,Z701⟩,Z1436,(R Z2274 u112 112),Z3684⟩⟩,⟨⟨⟨Z277,Z3916,Z277,Z277⟩,Z935,Z1746,(R u61 Z2709 61)⟩,⟨⟨(R u1 Z414 1),Z3996,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1114 82),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,(R u18 Z1302 18),(R u34 Z2135 34),Z3489⟩,⟨⟨Z726,Z4159,Z726,Z726⟩,(R u95 Z1475 95),Z2344,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z748 u31 31) u47 47),Z1500,Z2446⟩,⟨⟨(R Z296 u66 66),Z3923,(R Z296 u66 66),(R Z296 u66 66)⟩,Z950,Z1768,Z2745⟩,⟨⟨(R u1 Z426 1),Z4004,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1129,(R u98 Z1948 98),Z3113⟩,⟨⟨Z595,Z4079,Z595,Z595⟩,(R u82 Z1316 82),(R u98 Z2152 98),Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,Z787,Z1540,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z330,Z3943,Z330,Z330⟩,(R u18 Z983 18),Z1799,(R u126 Z2799 126)⟩,⟨⟨Z486,(R Z4024 u109 109),Z486,Z486⟩,Z1190,(R (R Z2010 u111 111) u119 119),(R u126 Z3222 126)⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,(R (R Z1367 u31 31) u59 59),Z2205,Z3577⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z820,(R u95 Z1600 95),Z2647⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,Z1037,(R u98 Z1838 98),(R Z2911 u128 128)⟩,⟨⟨Z531,Z4042,Z531,Z531⟩,Z1225,Z2044,Z3333⟩,⟨⟨Z650,(R Z4127 u109 109),Z650,Z650⟩,Z1407,Z2247,Z3641⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3903,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),Z2690⟩,⟨⟨Z395,Z3982,Z395,Z395⟩,(R u18 Z1081 18),(R (R Z1903 u97 97) u109 109),(R u126 Z2992 126)⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,Z1271,Z2100,Z3439⟩,⟨⟨Z713,Z4145,Z713,Z713⟩,Z1442,(R u61 Z2286 61),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z767 95),Z1512,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z309,Z3928,Z309,Z309⟩,Z962,Z1778,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z441 65),Z4009,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1979 u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z604,Z4087,Z604,Z604⟩,(R u82 Z1325 82),(R u98 Z2160 98),Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,Z792,(R u126 Z1546 126),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z335,Z3949,Z335,Z335⟩,(R u82 Z998 82),(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4028,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1199,Z2016,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z624,(R Z4114 u109 109),Z624,Z624⟩,(R u95 Z1372 95),(R (R Z2221 u111 111) u123 123),Z3613⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1628 u31 31) u64 64),Z2655⟩,⟨⟨Z378,Z3969,Z378,Z378⟩,Z1053,Z1850,(R u61 Z2931 61)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,Z1229,(R Z2058 u112 112),Z3351⟩,⟨⟨(R Z668 u109 109),(R Z4131 u109 109),(R Z668 u109 109),(R Z668 u109 109)⟩,Z1424,Z2258,Z3651⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3908 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z912 82),(R u98 Z1735 98),Z2695⟩,⟨⟨Z401,Z3986,Z401,Z401⟩,(R u18 Z1089 18),(R u34 Z1916 34),(R u126 Z2998 126)⟩,⟨⟨Z563,Z4065,Z563,Z563⟩,Z1282,Z2117,Z3460⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,(R u61 Z1454 61),(R Z2298 u47 47),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z779,(R u126 Z1530 126),Z2513⟩,⟨⟨Z316,Z3933,Z316,Z316⟩,Z966,Z1782,(R u126 Z2781 126)⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1160 95),Z1985,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z611,Z4097,Z611,Z611⟩,(R u82 Z1332 82),Z2170,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,Z796,(R u127 (R u95 Z1588 95) 127),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z342,Z3954,Z342,Z342⟩,(R u82 Z1008 82),(R u34 Z1814 34),Z2897⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,Z1212,Z2021,Z3317⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,Z1394,Z2226,Z3617⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1633 95),Z2671⟩,⟨⟨Z384,Z3973,Z384,Z384⟩,Z1064,Z1867,Z2958⟩,⟨⟨Z545,Z4051,Z545,Z545⟩,Z1233,(R Z2063 u112 112),Z3395⟩,⟨⟨Z690,(R Z4136 u112 112),Z690,Z690⟩,Z1430,(R Z2270 u112 112),Z3671⟩⟩,⟨⟨⟨Z244,Z3913,Z244,Z244⟩,Z922,(R u98 Z1740 98),Z2700⟩,⟨⟨Z405,Z3993,Z405,Z405⟩,(R u82 Z1107 82),Z1929,Z3015⟩,⟨⟨Z572,(R Z4070 u112 112),Z572,Z572⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3465⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,(R u61 Z1466 61),Z2333,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,Z783,(R u126 Z1535 126),(R Z2539 u97 97)⟩,⟨⟨Z320,Z3937,Z320,Z320⟩,(R u18 Z972 18),Z1792,(R u126 Z2788 126)⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,Z1184,(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z615,(R Z4105 u112 112),Z615,Z615⟩,Z1349,(R (R Z2195 u47 47) u59 59),Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,Z811,(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z347,Z3959,Z347,Z347⟩,(R u82 Z1012 82),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,Z1218,Z2033,Z3324⟩,⟨⟨Z633,Z4122,Z633,Z633⟩,Z1400,Z2233,Z3632⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3899,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R Z900 u2 2) 18),Z1649,Z2680⟩,⟨⟨Z388,Z3977,Z388,Z388⟩,Z1072,Z1888,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z551,(R Z4056 u112 112),Z551,Z551⟩,Z1260,Z2077,Z3424⟩,⟨⟨Z702,Z4141,Z702,Z702⟩,Z1437,(R Z2275 u112 112),Z3686⟩⟩,⟨⟨⟨Z281,Z3918,Z281,Z281⟩,Z936,Z1752,(R u61 Z2720 61)⟩,⟨⟨(R u1 Z417 1),(R Z3997 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z590,Z4074,Z590,Z590⟩,(R u18 Z1303 18),(R u34 Z2137 34),Z3491⟩,⟨⟨Z729,Z4160,Z729,Z729⟩,Z1478,(R Z2354 u62 62),Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
