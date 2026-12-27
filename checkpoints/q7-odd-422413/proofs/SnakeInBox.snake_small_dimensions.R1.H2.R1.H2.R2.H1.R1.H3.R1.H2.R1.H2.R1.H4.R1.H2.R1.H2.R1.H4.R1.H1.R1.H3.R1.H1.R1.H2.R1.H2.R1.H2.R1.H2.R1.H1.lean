import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (lf 155659) (lf 66524816023593) (lf 136905372803241) (lf 13825761358)) (node (lf 47832447049751) (lf 106115557171361) (lf 1693419988130267224) (lf 13087801408)) (node (lf 811043) (lf 13893189774) (lf 3457327) (lf 126458870415456)) (node (lf 166029410254886) (lf 136903761928345) (lf 3506553) (lf 166029410254886))) (node (node (lf 11208351879) (lf 3959840811) (lf 1062978719843958954) (lf 100067235512366)) (node (lf 1253401) (lf 1745091) (lf 942171) (lf 14362894422)) (node (lf 1368103) (lf 963886882651390098) (lf 3473729) (lf 136354877866086)) (node (lf 1466419) (lf 139103322218701) (lf 123155503644696) (lf 1466419))) (node (node (lf 113810124955787) (lf 139100906021045) (lf 202317723697256) (lf 102266795671606)) (node (lf 32437673615371) (lf 118210990497927) (lf 1139544861982818492) (lf 16912449603)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3424599) (lf 12416524455)) (node (lf 12416622771) (lf 1859683) (lf 128653330300956) (lf 12416622771))) (node (node (lf 14161240211) (lf 1532063) (lf 134156727763122) (lf 105565599039546)) (node (lf 19193389078) (lf 50033081278475) (lf 3522841) (lf 126458199326806)) (node (lf 6862972516324592599178) (lf 66526963769369) (lf 3506535) (lf 6862972516324592599178)) (node (lf 101717107957911) (lf 1612345848116068390) (lf 15369224222) (lf 101717107957911)))) (node (node (node (lf 1204359) (lf 101717107875993) (lf 8855486620552901755048) (lf 1335386)) (node (lf 87421443301511) (lf 1597507) (lf 13872496542763149099064) (lf 123158187999296)) (node (lf 1859747) (lf 7584096335) (lf 3326259) (lf 136354475212896)) (node (lf 11879702671) (lf 6241869851) (lf 3416479) (lf 11879702671))) (node (node (lf 13356032135) (lf 12685107371) (lf 139104396091627) (lf 13087653934)) (node (lf 828750302635278484) (lf 1745101) (lf 745531) (lf 827459)) (node (lf 127005875314855) (lf 5704933397) (lf 3178821) (lf 136355146301546)) (node (lf 133603213615283) (lf 139103053652125) (lf 131951596797976) (lf 133603213615283))) (node (node (lf 113811198828687) (lf 139101174472877) (lf 16175169712) (lf 113261912113206)) (node (lf 102814874558603) (lf 127007486173319) (lf 3326211) (lf 123159127523406)) (node (lf 15637881001) (lf 119311441748167) (lf 3539291) (lf 15637881001)) (node (lf 12685090997) (lf 8929260084949279064226) (lf 10940039198) (lf 12685090997))) (node (node (lf 10182981059645553156114) (lf 864793395251757214) (lf 139104933028083) (lf 117660227125306)) (node (lf 10671546511) (lf 129206509461643) (lf 3440927) (lf 136353804124246)) (node (lf 4094009387) (lf 123709622509769) (lf 3285391) (lf 4094009387)) (node (lf 12282290327) (lf 127558852821158) (lf 133051511095326) (lf 12282290327)))) (node (node (node (lf 1335435) (lf 136901614280857) (lf 7315742763) (lf 15704809578)) (node (lf 118208171532435) (lf 811075) (lf 136905574121656) (lf 128655746220096)) (node (lf 1482915) (lf 925793) (lf 3506487) (lf 16108003440)) (node (lf 11745419407) (lf 12765561280206010400794) (lf 95667712540696) (lf 11745419407))) (node (node (lf 5033517067) (lf 1548349) (lf 139104127639725) (lf 123156980039726)) (node (lf 1269787) (lf 1630279) (lf 8389566525) (lf 15704342595)) (node (lf 127005875298439) (lf 14832804051) (lf 3342667) (lf 138554572243056)) (node (lf 133603213598867) (lf 1135030266232406172) (lf 86871887822876) (lf 133603213598867))) (node (node (lf 3422724115) (lf 7084401006900703232156) (lf 7852679219) (lf 12214640694)) (node (lf 1286173) (lf 8486466154191170060422) (lf 3514795) (lf 131955220676686)) (node (lf 58827831894059) (lf 118761685926086) (lf 3490145) (lf 58827831894059)) (node (lf 1499191) (lf 958565) (lf 105563719991326) (lf 1499191))) (node (node (lf 1237015) (lf 175926223011896) (lf 139104664576181) (lf 15369453626)) (node (lf 123705863938201) (lf 14832738507) (lf 3178789) (lf 1876058)) (node (lf 15906218155) (lf 119311441666201) (lf 3482023) (lf 15906218155)) (node (lf 35737953558569) (lf 66528037642343) (lf 12214255651) (lf 35737953558569)))) (node (node (node (lf 873787397950750854) (lf 1531963) (lf 130307900137643) (lf 16241680498)) (node (lf 118209782145159) (lf 1859779) (lf 1024107) (lf 138551351017536)) (node (lf 1482925) (lf 102158438020455122562727954) (lf 3350935) (lf 16644874360)) (node (lf 132504104607913) (lf 68725987057755) (lf 13087473688) (lf 132504104607913))) (node (node (lf 11476787339) (lf 95509714830349899919687724) (lf 8855504637150434525356) (lf 131953073193006)) (node (lf 50029859676187) (lf 118211393167559) (lf 139104597410012) (lf 16241279043)) (node (lf 8486322024707295297670) (lf 16443449557) (lf 3490127) (lf 8486322024707295297670)) (node (lf 7852171315) (lf 123709890961569) (lf 105563585773596) (lf 7852171315))) (node (node (lf 14161191059) (lf 1581231) (lf 134706483585203) (lf 131953610063926)) (node (lf 1302559) (lf 127557845983430) (lf 3293461) (lf 14362034262)) (node (lf 129204227498123) (lf 1777753) (lf 3342691) (lf 129204227498123)) (node (lf 1396146674501730326) (lf 2007269) (lf 117658348077086) (lf 1396146674501730326))) (node (node (lf 30238650327059) (lf 12953559201) (lf 9298276040563618513076) (lf 133053390143546)) (node (lf 1008911880453079196) (lf 1695823) (lf 3326245) (lf 16241279066)) (node (lf 1433647) (lf 136903762026649) (lf 3252619) (lf 1433647)) (node (lf 66524279136281) (lf 132506789404841) (lf 12885426211) (lf 66524279136281))))) (node (node (node (node (lf 548875) (lf 66524816023577) (lf 132506789159081) (lf 14362001443)) (node (lf 84023517546404981246148614) (lf 106115557105825) (lf 1693419988130267192) (lf 113262583201856)) (node (lf 1368227) (lf 13893157006) (lf 3506479) (lf 128657893703776)) (node (lf 97318524510375) (lf 8265118743802991411352) (lf 3539321) (lf 97318524510375))) (node (node (lf 13355835527) (lf 3959840795) (lf 129207784521898) (lf 102266258800686)) (node (lf 10330573028832560988180) (lf 1679561) (lf 942139) (lf 737347)) (node (lf 56628540203047) (lf 1089987672217763986) (lf 3506497) (lf 138553901154406)) (node (lf 63225878470707) (lf 123709890863261) (lf 15369175064) (lf 63225878470707))) (node (node (lf 113811198697611) (lf 139100906021037) (lf 132507057856689) (lf 105565330604086)) (node (lf 50029859659787) (lf 127007083520135) (lf 3162371) (lf 16913031292)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3473751) (lf 15637749927)) (node (lf 12685058227) (lf 106994141370980030466244642) (lf 131951865233436) (lf 12685058227))) (node (node (lf 14161436819) (lf 1499311) (lf 133605831098546) (lf 12482797626)) (node (lf 88521357582479) (lf 99740291233316286277107722) (lf 3391773) (lf 128657222615126)) (node (lf 8633859947400709554314) (lf 123709622509781) (lf 3539303) (lf 8633859947400709554314)) (node (lf 12416639143) (lf 1612345298024710182) (lf 126454441230366) (lf 12416639143)))) (node (node (node (lf 1335431) (lf 136901614297257) (lf 9150634525732254580904) (lf 15033720928)) (node (lf 118208171548823) (lf 581699) (lf 136905641238745) (lf 12885729344)) (node (lf 10773348927599370633250) (lf 794703) (lf 3359031) (lf 138553498501216)) (node (lf 11745452199) (lf 6107586635) (lf 3383707) (lf 11745452199))) (node (node (lf 145138219417606) (lf 103916399648939) (lf 132507057873101) (lf 113261375242286)) (node (lf 7969822190145161576596) (lf 1876173) (lf 2072701) (lf 1876163)) (node (lf 127004935774343) (lf 7852499029) (lf 3293509) (lf 138554169589866)) (node (lf 133602810945683) (lf 1135030266232471756) (lf 133051108442136) (lf 133602810945683))) (node (node (lf 783713206178758790) (lf 139101174472861) (lf 16175136944) (lf 117659958689846)) (node (lf 711654513434574986) (lf 127008023044231) (lf 3350935) (lf 15369617486)) (node (lf 1044936280432255142) (lf 119311441748119) (lf 3318163) (lf 1044936280432255142)) (node (lf 16443187381) (lf 8929278099347788546210) (lf 95668115193886) (lf 16443187381))) (node (node (lf 117108525703317) (lf 1581121) (lf 136905641320661) (lf 12482986042)) (node (lf 123705863954589) (lf 927853687049044106) (lf 3473695) (lf 138552827412566)) (node (lf 7315365933) (lf 136904298930391) (lf 3375473) (lf 7315365933)) (node (lf 828762948696850582) (lf 127558852591782) (lf 136350046027806) (lf 828762948696850582)))) (node (node (node (lf 1597579) (lf 136902151184553) (lf 7181262891) (lf 16107044899)) (node (lf 118209782145171) (lf 1630403) (lf 136905573990584) (lf 131954281152576)) (node (lf 1417385) (lf 1728595) (lf 3522871) (lf 16241279077)) (node (lf 132503030849709) (lf 1810525) (lf 100065759117336) (lf 132503030849709))) (node (node (lf 9597722763) (lf 35738222026781) (lf 130307900154029) (lf 15369355310)) (node (lf 17044376608787) (lf 56630687948871) (lf 139104664527069) (lf 15705071722)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 3359055) (lf 136355683172466)) (node (lf 6863008549520194945170) (lf 1135028616360984732) (lf 95667980976156) (lf 6863008549520194945170))) (node (node (lf 5570207763) (lf 9298023808193998979228) (lf 7718199347) (lf 15369420854)) (node (lf 1279072873654468628) (lf 14564270279) (lf 3547567) (lf 133054732320846)) (node (lf 90068884532266470469812234) (lf 118761685926038) (lf 3514795) (lf 90068884532266470469812234)) (node (lf 31339772698647) (lf 1876195) (lf 10603749406) (lf 31339772698647))) (node (node (lf 30238650343447) (lf 21475369020) (lf 134706483601589) (lf 126456320278586)) (node (lf 123708011454621) (lf 15906480331) (lf 3227941) (lf 15435874394)) (node (lf 12685025453) (lf 136903762043033) (lf 3539313) (lf 12685025453)) (node (lf 35737953558553) (lf 13282196222757368004648) (lf 12215148598) (lf 35737953558553)))) (node (node (node (lf 1105927) (lf 4094124083) (lf 129758144512202) (lf 16643981347)) (node (lf 6715326495144419672198) (lf 1459221260487196738) (lf 1024091) (lf 13825065027)) (node (lf 1876141) (lf 133605092925651) (lf 3375425) (lf 16913309820)) (node (lf 864788446912544936) (lf 53332555816989) (lf 113259898847256) (lf 864788446912544936))) (node (node (lf 13624270987) (lf 95509714816837451367415836) (lf 9298226494919463764140) (lf 133052584837166)) (node (lf 50031738724379) (lf 127007486189767) (lf 139104597409980) (lf 16241942642)) (node (lf 3825541159) (lf 16443482325) (lf 3539279) (lf 3825541159)) (node (lf 4094107701) (lf 15101296856) (lf 117658213859356) (lf 4094107701))) (node (node (lf 10403111059) (lf 1581215) (lf 133605898215603) (lf 133053121708086)) (node (lf 157232243359766) (lf 1663051) (lf 3211543) (lf 123159664394326)) (node (lf 129205167055019) (lf 66526963769431) (lf 3359079) (lf 129205167055019)) (node (lf 1396146124410372118) (lf 1892455) (lf 10603937822) (lf 1396146124410372118))) (node (node (lf 47830836371475) (lf 12953526449) (lf 9150688575524852891828) (lf 136351925076026)) (node (lf 319523) (lf 183623744045126) (lf 3162411) (lf 16643981402)) (node (lf 166029410254886) (lf 136904298930377) (lf 3375481) (lf 166029410254886)) (node (lf 35737953542169) (lf 136904835915977) (lf 12886237248) (lf 35737953542169))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614297269) (lf 136904835670185) (lf 14362632278)) (node (lf 100615582834835) (lf 106115288670369) (lf 1693419988130136120) (lf 117660629778496)) (node (lf 1400995) (lf 113813011087502) (lf 3522863) (lf 131956428636256)) (node (lf 11879702699) (lf 9150562459341049888920) (lf 3187075) (lf 11879702699))) (node (node (lf 11208417415) (lf 3959775259) (lf 1941613) (lf 105564793733166)) (node (lf 101715631349911) (lf 1745097) (lf 876635) (lf 1597530)) (node (lf 56628003266567) (lf 1744981) (lf 3522881) (lf 131957099724906)) (node (lf 92487031319405306755432466) (lf 139103322218653) (lf 126454038577176) (lf 92487031319405306755432466))) (node (node (lf 113810124955783) (lf 139100906021021) (lf 16175169768) (lf 12214362166)) (node (lf 50031738740763) (lf 127008023109831) (lf 3195139) (lf 117661569302606)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3490135) (lf 12416589993)) (node (lf 12148170901) (lf 133606435250403) (lf 133051376877596) (lf 12148170901))) (node (node (lf 7748434236364146507923) (lf 1499295) (lf 2007157) (lf 13087752250)) (node (lf 10805829783) (lf 129206509478091) (lf 3359007) (lf 131955757547606)) (node (lf 8633913991695749628042) (lf 136903762043093) (lf 3342697) (lf 8633913991695749628042)) (node (lf 12282388647) (lf 128108608643271) (lf 128653464518686) (lf 12282388647)))) (node (node (node (lf 1597575) (lf 136901614297241) (lf 9150666052578913616040) (lf 1876131)) (node (lf 118207768879239) (lf 614467) (lf 136905641238713) (lf 15369502784)) (node (lf 1384611) (lf 925775) (lf 3424567) (lf 15436914790)) (node (lf 96218744414351) (lf 6107586587) (lf 86871619387416) (lf 96218744414351))) (node (node (lf 1138699) (lf 12550824107) (lf 132507057873069) (lf 117659421818926)) (node (lf 972878684850667668) (lf 1876181) (lf 8389566573) (lf 15435874371)) (node (lf 127005875364007) (lf 7852433429) (lf 3211591) (lf 133057014022256)) (node (lf 133603213631667) (lf 1008927826794610844) (lf 136349643374616) (lf 133603213631667))) (node (node (lf 927837191354310794) (lf 139100905971869) (lf 132506990739632) (lf 12214550582)) (node (lf 837756402579759250) (lf 7896134315035445444742) (lf 3449251) (lf 126457662455886)) (node (lf 1400875) (lf 119311441649815) (lf 3375457) (lf 1400875)) (node (lf 16443220149) (lf 827491) (lf 100066161770526) (lf 16443220149))) (node (node (lf 954862087519248530) (lf 175926223011896) (lf 136905641320629) (lf 123157785346106)) (node (lf 123705863954585) (lf 1053954476615417994) (lf 3490079) (lf 15033172058)) (node (lf 11879686315) (lf 123709622509721) (lf 3441009) (lf 11879686315)) (node (lf 1515577) (lf 127008761233574) (lf 138549069316126) (lf 1515577)))) (node (node (node (lf 1335443) (lf 136901614182553) (lf 130307900334283) (lf 16107462768)) (node (lf 118208171532423) (lf 1663171) (lf 136904768684216) (lf 133053792796736)) (node (lf 1482921) (lf 50033618231379) (lf 3244349) (lf 16242221170)) (node (lf 132503030849705) (lf 53332555817045) (lf 102264782405656) (lf 132503030849705))) (node (node (lf 11476770955) (lf 35738221977629) (lf 139104396091597) (lf 126455514972206)) (node (lf 17044376608779) (lf 12027664488512300269574) (lf 139104664527037) (lf 16107044931)) (node (lf 8486322024707362447522) (lf 14295916693) (lf 3440975) (lf 138554706460786)) (node (lf 8929043885775664726162) (lf 1843297) (lf 100066027552796) (lf 8929043885775664726162))) (node (node (lf 1812127763) (lf 1581243) (lf 134706483716307) (lf 126456051843126)) (node (lf 1279072875734867994) (lf 15638012103) (lf 3383707) (lf 136353267253326)) (node (lf 129204361732267) (lf 118761685827734) (lf 3539297) (lf 129204361732267)) (node (lf 1396146674501828646) (lf 1908965) (lf 13087522846) (lf 1396146674501828646))) (node (node (lf 47830836387863) (lf 21475369016) (lf 139104933028053) (lf 128655343566906)) (node (lf 123708011454617) (lf 15906611405) (lf 3260709) (lf 15704342618)) (node (lf 15906250925) (lf 136904298930389) (lf 3309941) (lf 15906250925)) (node (lf 66524816023607) (lf 136905372803303) (lf 12482723875) (lf 66524816023607)))) (node (node (node (lf 2617434119) (lf 4094124075) (lf 129758144512170) (lf 16644333688)) (node (lf 7896026202252887867526) (lf 1646787) (lf 1024059) (lf 13826023502)) (node (lf 1876149) (lf 133604958691475) (lf 3408193) (lf 128658296356966)) (node (lf 1080969475564880044) (lf 139103322218709) (lf 117657945423896) (lf 1080969475564880044))) (node (node (lf 13624369291) (lf 106115557187741) (lf 9298240007367613317292) (lf 136351119769646)) (node (lf 32437673615379) (lf 113812943986823) (lf 139104597278908) (lf 16643981379)) (node (lf 7046897705) (lf 14832803989) (lf 3293523) (lf 7046897705)) (node (lf 7852204085) (lf 15101296800) (lf 10469720092) (lf 7852204085))) (node (node (lf 12013723795) (lf 1532087) (lf 134156727894226) (lf 136351656640566)) (node (lf 157232243359766) (lf 50033081294923) (lf 3375385) (lf 14362124374)) (node (lf 129204361715851) (lf 53332287348761) (lf 3424615) (lf 129204361715851)) (node (lf 12416639155) (lf 1612345848116297798) (lf 123155906297886) (lf 12416639155))) (node (node (lf 30238650327047) (lf 12953460897) (lf 9298276040562678857908) (lf 138550948364346)) (node (lf 352291) (lf 13893189830) (lf 3359023) (lf 16912449626)) (node (lf 20267261994) (lf 123709622395033) (lf 3424633) (lf 20267261994)) (node (lf 66524816023605) (lf 136904835915945) (lf 548899) (lf 66524816023605))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 9150666052579048063144) (lf 737315)) (node (lf 118207768879251) (lf 869298094524989600) (lf 1693419987324829752) (lf 12885639232)) (node (lf 1466531) (lf 7583948877) (lf 3309875) (lf 133055940280416)) (node (lf 97318524510351) (lf 6241869907) (lf 3219847) (lf 97318524510351))) (node (node (lf 13355901063) (lf 12685107379) (lf 110016824868412175078228012) (lf 11677491246)) (node (lf 101715631349909) (lf 1876169) (lf 876603) (lf 15033983072)) (node (lf 127005338443943) (lf 5973385299) (lf 3547567) (lf 133056611369066)) (node (lf 133602945179827) (lf 139103053717661) (lf 128653061865496) (lf 133602945179827))) (node (node (lf 113811198697607) (lf 139101174472885) (lf 132506990739632) (lf 13087719478)) (node (lf 102814874558611) (lf 118211393151111) (lf 3293443) (lf 13825163342)) (node (lf 15637815465) (lf 1540278906820018198) (lf 3539287) (lf 15637815465)) (node (lf 16443154611) (lf 8634112179769926238370) (lf 136349911810076) (lf 16443154611))) (node (node (lf 10182981059645284720658) (lf 1433759) (lf 112434676543674628493180980) (lf 113262180548666)) (node (lf 10805829775) (lf 129206375243915) (lf 3408159) (lf 133055269191766)) (node (lf 1417261) (lf 119311441764505) (lf 3244397) (lf 1417261)) (node (lf 12282388631) (lf 127558852821190) (lf 131951999451166) (lf 12282388631)))) (node (node (node (lf 1204363) (lf 136902151184565) (lf 1925227) (lf 15436374118)) (node (lf 118209782161559) (lf 680003) (lf 136905574121688) (lf 126456722931776)) (node (lf 1417379) (lf 7584096333) (lf 3473719) (lf 15705350250)) (node (lf 11745452175) (lf 6107521051) (lf 10939990040) (lf 11745452175))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 139104127639757) (lf 11677679662)) (node (lf 972878685320454292) (lf 1026937276964864194) (lf 8389566557) (lf 15436636262)) (node (lf 127005338427527) (lf 14564368595) (lf 3342663) (lf 136355548954736)) (node (lf 133602945163411) (lf 1135030266232471708) (lf 138548666662936) (lf 133602945163411))) (node (node (lf 927837191354310790) (lf 139100905906333) (lf 1990771) (lf 123157516910646)) (node (lf 837756402579759242) (lf 8486430125394151096454) (lf 3482023) (lf 128656685744206)) (node (lf 32438747488267) (lf 118211661586583) (lf 3440993) (lf 32438747488267)) (node (lf 16443154581) (lf 860261) (lf 102265185058846) (lf 16443154581))) (node (node (lf 954862087519273109) (lf 175926223011896) (lf 139104664576213) (lf 12483076154)) (node (lf 106113677893785) (lf 893005) (lf 3522847) (lf 827482)) (node (lf 12684992683) (lf 136903762043081) (lf 3457393) (lf 12684992683)) (node (lf 35737953558581) (lf 1908841) (lf 11678277678) (lf 35737953558581)))) (node (node (node (lf 1597587) (lf 7084382990303170461848) (lf 130307900334251) (lf 16241279011)) (node (lf 118209782210711) (lf 1728707) (lf 1024115) (lf 136352327729216)) (node (lf 1876137) (lf 50033618214931) (lf 3277117) (lf 16643981413)) (node (lf 132504104607917) (lf 53332555817037) (lf 105563317338136) (lf 132504104607917))) (node (node (lf 10403045515) (lf 35738221912093) (lf 139104396091565) (lf 128654538260526)) (node (lf 32437673631771) (lf 12027736550504384708614) (lf 139104127525053) (lf 16107724912)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 3457359) (lf 138555109113976)) (node (lf 3557187605) (lf 193520556802136) (lf 102265050841116) (lf 3557187605))) (node (node (lf 3422773267) (lf 1581239) (lf 134706483716275) (lf 128655075131446)) (node (lf 103914654638221) (lf 15638143177) (lf 3293449) (lf 138552290541646)) (node (lf 129205167038635) (lf 118211594469526) (lf 3309923) (lf 129205167038635)) (node (lf 1396146674501828630) (lf 1941733) (lf 113260301500446) (lf 1396146674501828630))) (node (node (lf 47832447000599) (lf 12953559217) (lf 139104933028021) (lf 131953878499386)) (node (lf 864779649745649816) (lf 1062970472097464460) (lf 3309861) (lf 16107044954)) (node (lf 15906349229) (lf 123709622493337) (lf 3342709) (lf 15906349229)) (node (lf 66524279136297) (lf 132506789404873) (lf 12483584058) (lf 66524279136297)))) (node (node (node (lf 10134610055) (lf 4094124059) (lf 129758144315562) (lf 16912769148)) (node (lf 7896026205551422750854) (lf 1679555) (lf 942187) (lf 14362001475)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 3440961) (lf 131956831289446)) (node (lf 1080969475564880040) (lf 123709890928797) (lf 10201284632) (lf 1080969475564880040))) (node (node (lf 13624500363) (lf 139101174472891) (lf 1974385) (lf 138550143057966)) (node (lf 50029859659795) (lf 127008023060679) (lf 139104060407996) (lf 16644595832)) (node (lf 11879653543) (lf 1761367) (lf 3359063) (lf 11879653543)) (node (lf 7852171285) (lf 15101264032) (lf 126454307012636) (lf 7852171285))) (node (node (lf 14161207443) (lf 1532079) (lf 134156727894194) (lf 138550679928886)) (node (lf 19193389082) (lf 58829979639883) (lf 3424537) (lf 15369683030)) (node (lf 129205167022219) (lf 66526426882073) (lf 3457383) (lf 129205167022219)) (node (lf 101717107957927) (lf 1612345848116297766) (lf 10604027934) (lf 101717107957927))) (node (node (lf 47830836371463) (lf 106115557171377) (lf 2039929) (lf 12885450816)) (node (lf 417827) (lf 113813011087502) (lf 3440943) (lf 15369764960)) (node (lf 20267261990) (lf 136904298930329) (lf 3449251) (lf 20267261990)) (node (lf 35737953443865) (lf 136905372803273) (lf 1597603) (lf 35737953443865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce638483090da9 0x156a39dc2b106a1 0x162c272473d8b16 0x37439fc51b09cb) (w 0x1d0e2bf84fe8e83 0x1d1e0bd87458aba 0x1c223a4c0390601 0x16923a5c70107e2)) (q (w 0x146a2d2c3f106c2 0x1cfc139474d8b16 0x1c141b085a88e9f 0x31406e47518e5e) (w 0x1d5601c804a8ea7 0x9d4292c4d30a49 0x148a3acc5630eaf 0x1d6e276827509a2))) (q (q (w 0x147c3aec57f0af9 0x1d8613a84830ebf 0x15b62be857f0ad9 0xf9a3b1c01f0605) (w 0xdc41574765878a 0x1da62c584fc8ecf 0x1dae2be857f0a9d 0x15323b6c3f10901)) (q (w 0x162c2bd476f89ca 0x1dce2c5854c8ee3 0xf743bac73d0af5 0x9d23bbc3f10eda) (w 0x15f426687798a3e 0x15fc28f477b890a 0x1dfe267855e8efb 0x142a3a6c74d09f9)))) (q (q (q (w 0xa6420d47718ee2 0xac417e4781852a 0x1e1616282fc8f07 0x13ba3c3c1430819) (w 0x15e42b344ef89a6 0x5ea213c42709e6 0x115420d45678246 0x1e2e01083028f13)) (q (w 0x13f626a84fd02f9 0x1e36280857109d5 0x173a3c7c2b10605 0x5fa3c8c5cb02b6) (w 0xc4434947938246 0x1e5e04683548f2b 0x1e6625284a70cd5 0x623cdc0c501bd))) (q (q (w 0x1bca3cec1070362 0x7523cfc6d9058a 0x72c23e47a183ea 0x1e963c680de8f47) (w 0x6ca3d3c07301c1 0x5c425d47a98382 0x10a422247ab82de 0x1ebe1b984948f5b)) (q (w 0x106a3d8c46908c1 0x1cfc07047b38852 0x19f23dbc2730f6b 0xefa11ec699047a) (w 0x91433047b986fa 0x123a11ec23d0496 0x9642e547bb87fe 0x181400c47bd84b6))))) (q (q (q (q (w 0x154c2a847bf8d42 0x14da3e0c5230aa3 0x154c29c45378ae2 0x133428645398a06) (w 0x19ac24d867c899b 0x1a9430480188ae3 0x19ac06380c90c13 0x187c36180188f87)) (q (w 0x1a042fd80188f8b 0x182c35380188bf7 0x19942fb80188c17 0xabc1d083bc8bef) (w 0x1a9e1df837d06ee 0x1f1e1d0839d055d 0x14023b3c3670ecd 0x14840bf8501899e))) (q (q (w 0xf6412884ba8f93 0x1f2e08d811d07ae 0x336067800f0199 0x33e157860d0031) (w 0x1212306c58b0a15 0x183428d47cd8ebe 0x14423e8c1d90f9f 0x1f4e27681d909a2)) (q (w 0x1f561eb83d90971 0x13a42a0c57f0a81 0x14fa3ecc3450faf 0x1f6e2bd853f8b16) (w 0x623eec4cd09d1 0x14122f9c6470be6 0x14160bf84d389a6 0x1a1432581f50dd1)))) (q (q (q (w 0x192c1ad865c8fbf 0x134427647e18c9e 0x1a240fa87088fc7 0x134428147e58c9e) (w 0x47a268c4ed02fe 0x12ea302c6df0c0a 0x47a3f3c3d707b2 0x13e230fc71b0c3e)) (q (w 0x124a265c10b0996 0xf6422f44f988d2 0x1f0413947e987a6 0xa4c14b83568fd7) (w 0x1fbe0ad841e8fdb 0x117a213c4270215 0xf1420e47f188d2 0x1fd63e482728fe7))) (q (q (w 0x36a299c58b0a65 0xb1418140db8fba 0x1fe6234848e8fef 0x11223fdc53709d5) (w 0x1dfc2a147fd886a 0x10e02183028fff 0x5fc286c7430a19 0xbf401d804a8e87)) (q (w 0xa4c16848018606 0x1f663ec80e09007 0x1e6433a84a90de9 0xa4c14c83ec900b) (w 0x20261f883e0900f 0x62405c75b01c1 0x62406c5ef0c52 0x1172300c69d0c02)))))) (q (q (q (q (q (w 0x382407c3d307b2 0x4da408c17f0f1a 0x50c22541378206 0xf642484813827e) (w 0xb5c225481587aa 0x2066267856e902f 0x206e316835b0c79 0x107a40ec3f705b1)) (q (w 0xc0a40fc16f02ee 0x1f2413a48218592 0x209628d82749047 0xb1c18144d589aa) (w 0xb1c0238302904f 0x4d60a081349053 0x20ae149829505f9 0x1934416c1230de5))) (q (q (w 0x10ee1eb843a905f 0x602418c0270605 0x1614261450d8a1a 0x42c00284f10987) (w 0x20d61f784829067 0x60241bc3610909 0x1d34139483982a2 0x1dc4243483b82fa)) (q (w 0x1354285477183b2 0x7cc0fa85ac89ab 0x18840fa8624907b 0x21060fc8484907f) (w 0xf8a41bc1f9106d 0xf4c1e448438246 0x133c28743c98212 0x211e1868704908b)))) (q (q (q (w 0x212601c803b0845 0x1b42425c1f504e9 0xfc4243484d8622 0x2146214841c909f) (w 0x133e2b784cf0a41 0x8c425e456f84ea 0x10a425c485388ca 0x215e0fa85d090ab)) (q (w 0x75a42cc84d0d91 0x216e13887cf8f9e 0x12e242ec0db03ad 0x157a42fc4bf039a) (w 0x119425d455f908a 0x218621284be908b 0x9c2431c3f70889 0xc44396477d8efa))) (q (q (w 0x219e19d84be90cb 0x12602280491019 0x1a0a434c23f0979 0x14fc2b5486b85fa) (w 0x21be0fc869690db 0xd4c15c8363055d 0xae41aa487186ae 0xeea43ac36910e7)) (q (w 0xabc43bc32f0662 0x21ee43a887110f3 0x157243ec30d0d25 0xcdc157455d8afe) (w 0x11240a3840a90ff 0xce4157440b888a 0xd8c1b482ae9103 0x22160b982509107))))) (q (q (q (q (w 0xef2443c2c706ad 0xdec157488981d6 0x223616982ae9117 0xf7a447c41f0d21) (w 0xcc415748918eea 0x22561a483ba9127 0x6760cf81130339 0x67e1f0855f03b1)) (q (w 0x102244bc1c1042d 0x226624784930292 0x5f217fc01f05fd 0xa4c17e489b8a02) (w 0x16642c78018913b 0x1426185288b1f 0x43400c44c38536 0x14a61e0845e821b))) (q (q (w 0x12e244fc30d0ded 0x14340ed48a18672 0xf1e1e983c68a1b 0xec23f5c7eb076d) (w 0x18e21d7c3af0552 0x228e31583b1861a 0x11723cbc7670f2d 0xd741db48a58676)) (q (w 0x10141b7848e914f 0x123c0a484929153 0x3743eb83429157 0x1dbe3b783b6915b) (w 0x1d406e48af81ba 0x22ce0d684629163 0x38245ac3c508b9 0x9c23eec1d70fba)))) (q (q (q (w 0x119424047cd8f9a 0xfd422548b787de 0xc5c18a84c29173 0xdf41bb82ae862b) (w 0x22ee1018274862f 0x1102445c3751115 0x3722b5c58b0ad6 0x8440048bd816e)) (q (w 0x10bc20d48bf8606 0x6b422f48c185ca 0x231624d862e9187 0x18fa463c30b0c61) (w 0x10b408f48c98852 0x232646486389197 0x23361a187d701c1 0xf7424d83f11191))) (q (q (w 0x126c31f48c98ac2 0x23461fc83e8919f 0x4fc09b48d38252 0x235e254862291ab) (w 0x18fc46cc2450b65 0x233a46dc3990736 0x4ac46848dd88de 0xfa2468c11f087a)) (q (w 0x97446b48df8052 0x238e020830091c3 0x232e45588cb1131 0x232a472c7a90925) (w 0xd4c02e88e50352 0x232e235836508c2 0xfc41ee8775090d 0x142a3bac6350c72))))))) (q (q (q (q (q (q (w 0x142e0eb83b70ee6 0x1dd43b9c429119d 0x23960fc83570562 0x6404d80410609) (w 0x1644472805d069a 0x18a42f7835906ce 0x11741e084610c42 0x95441f430591ba)) (q (w 0x20fc285434d8eea 0x18fc1cc82550c42 0x68446b834d0852 0xd4c03883510562) (w 0x154c27680e0869b 0x1f72276c6351192 0x13b42e5450b907e 0xd341b085910116))) (q (q (w 0xd441a982b100e2 0x118422e83c1060a 0x18cc465863d11ba 0xc1631788e10bde) (w 0x142a1a6c0f50d4d 0x172c04d83bf01ea 0x6447180710c42 0x18c4441887100ba)) (q (w 0x237423081a1060a 0x17bc47088cb0c7a 0x18bc15486290c66 0xc1416882fc860b) (w 0x1dcc31c43058c52 0x142e188863889db 0x1e722a2c5530a89 0x2374317455382be)))) (q (q (q (w 0xf742b5855a8eeb 0xc34276456b87e2 0xc1631783050c56 0x13b60d9800f02c1) (w 0x21c620a88dd08b9 0x18aa182c3050c5e 0x149c28948c98612 0xd4401383528a27)) (q (w 0xc0401182fc9197 0x221c16382fe91c3 0x18e447088c885ff 0xc1618286310852) (w 0x12f4443c22711ad 0xc1431486330f8e 0x231431f846f08c2 0xc1631788710c5e))) (q (q (w 0xeea3bec77d0af9 0x144c0ed487186b2 0x2396462863e91c7 0x1dd61e2877508b9) (w 0xb3c1a84305860a 0x238416848e79196 0x10ac28542d185fa 0x18cc3148305055e)) (q (w 0xe42a9816091d3 0x23b61b5889891d7 0x115c476856b0c79 0x17bc47584230782) (w 0x18d431c86290c66 0x23c61b583ba91df 0x1dda479c83f0905 0xf04478863d10e2))))) (q (q (q (q (w 0x23bc230846308ca 0xc0447082d10562 0x18d431c862905fa 0x10cc47486311146) (w 0xabc179842b05ea 0x109418286330c52 0x23be186862a91d3 0xa4094855309d9)) (q (w 0x11f41fe83e707d2 0x118c21181c7023e 0x10cc47483c508ba 0xc1415782f3085e) (w 0xc1631486330bde 0x10ce31c83110c61 0x20406e44ed8ee6 0x13b6276862e8ee7))) (q (q (w 0xbf2474c2f50775 0x225631c88ef112a 0xbd444a82d111dd 0x13b4182862905e6) (w 0x18a443c48958c72 0x2254276830511df 0x10ac43c48958c66 0x18a431984ed112a)) (q (w 0x152c2ba44ed860a 0x21e614d84670a56 0x125244ac3f107b9 0x23d61fe83e90282) (w 0x117a47bc1610845 0x4a41f448f983ba 0x69c22f48fb87fa 0x11a447248fd88da)))) (q (q (q (w 0xfa401482cc91ff 0x23ac180490187ce 0xf9c3c383ec91d7 0xabc21788ce8f0f) (w 0xc1443b86290c66 0x21de317850b0c62 0x108a481c3f5091d 0xf1400c82e911d6)) (q (w 0xb243c583ec91d7 0x23ae1e288eb0f17 0xfb247bc2eb11ed 0x23dc00382cd0266) (w 0xfe408f81a70352 0x23aa47bc3c51202 0x23dc21686290bde 0xc7418d833308be))) (q (q (w 0x21dc216842b055e 0xc1431486330bde 0x1642182c4ed078a 0x188441f81f901ea) (w 0x21de23484b889db 0x23b2475c749083d 0x18cc285863111fe 0x23b617282d08a17)) (q (w 0xaba47bc8c90c52 0x18a445188ff91da 0x1022285c50b0c66 0x23dc31c48a38286) (w 0x11b40d3846091ef 0x241e3c183dc920b 0x11f214dc52b0535 0x14ae22e8463038e)))))) (q (q (q (q (q (w 0x974232825511e5 0x235c314855308c2 0x241c2ad858b0af6 0xbfc20f841b0782) (w 0x18a4157830505ca 0x18c4464863d0c66 0x18e4285863d07e2 0xcc0b042ff8c6a)) (q (w 0x207c17b83010452 0x9c2019c2e5083e 0x188c11f86250406 0x15f42bf851f0952) (w 0xd641b684810b22 0x1194118803311ce 0xbfc3e384b9097e 0x18a415783050bde))) (q (q (w 0x142c31e83f10c66 0x231431f86350c72 0x147c41f82708067 0x15f41e0857f1166) (w 0x8c41f884810eee 0x188c11f88710c4a 0x12fc15984650952 0x23fc3e3862b0972)) (q (w 0xcc31688f70c62 0xc14462863f0c5e 0x18cc31482af0c6a 0xce31c850b0c7a) (w 0x47a17fc36b11cd 0x70c40f84450802 0x21dc23084bb05e2 0x126c31f840b08d2)))) (q (q (q (w 0x18a415783050bde 0x188a019c0330c66 0x142e06280b911b2 0x18ba2adc16d0891) (w 0x97431040338066 0xde4249457d8c46 0x1dde44384ba8b17 0x75a2adc55b083d)) (q (w 0x237401948878102 0x1ddc31f40338c5e 0xcc23083050936 0xd8c47340338c5e) (w 0x106c01f82ea8eef 0xba447548c5883a 0x235e1ce84b89193 0x20431048d988de))) (q (q (w 0x23ae1f7844691bb 0x582479c7c70971 0xd4247bc22b02de 0x1dd401948ff858a) (w 0x18bc25f88ce8eeb 0x18cc3ba82af05e2 0x106c01f88f70c52 0xcc3f983c508c6)) (q (w 0x1112019c5ef060a 0x7cc13a45ef87ea 0x241e10384928eeb 0x23be019863311dd) (w 0xf1a1e4c2990791 0x40c09943c78212 0x4e608181388267 0x11ea190c2970641))))) (q (q (q (q (w 0x4241e5447b87b2 0xb3614982cc8797 0xc8a0dac1070369 0x4140b04323852e) (w 0x58e082816282c3 0xb3a175c29505d5 0xf6423c42cf8526 0x6ce08381b288f3)) (q (w 0x11f23d1c3d90f45 0x4140b2447d87b2 0xbb614a82ec82cb 0x101a21cc3d70871) (w 0xf54204440787aa 0x10361ea840c8813 0x1ea221ec3d70879 0x10402447a9820e))) (q (q (w 0x4d608181348093 0x119a47bc10711ed 0xa2c15b446787a2 0xb8e14682e2856f) (w 0xfca0a9c0fd02a5 0x3fc0d243f3879e 0x696147831881ff 0xf0a15ac28b0569)) (q (w 0xaec40e43198202 0xc5614783148787 0x234240ec7ed10f5 0x131c002487b8016) (w 0x13262648004898f 0x42a002c4c50009 0x13cc08544c589e2 0x13ce27a810a89e3)))) (q (q (q (w 0x138a085c4f70215 0x15fc26f44e38b12 0x138629384e089bf 0x1227ac58509f5) (w 0x15e427840058b0e 0x13ce2b484f289e3 0x136226bc54b09ad 0x152c29e44d98a96)) (q (w 0x131e2a584c689ef 0x142214dc54b0535 0x146426444fb8a32 0x40e08180188993) (w 0x62088c1110031 0x41400c41098212 0x41e0838018820b 0x62087c10f0031))) (q (q (w 0x183c00c45098b92 0x149e30c80188a33 0x6229ec6150031 0x184400c454b8c3a) (w 0x2e005811e8033 0x47a008c011023d 0x17fc08f4015802a 0xf341488318823f)) (q (w 0xf3614c83c68633 0x4221e5c3d30795 0x1aac08f41098532 0x14262ea8508823f) (w 0x149a28cc6af0a31 0x1adc29e45278d76 0x152e35f854a8a7b 0x21ea00cc6b30031)))))))) (q (q (q (q (q (q (q (w 0x23cc467456987ae 0x15e618286330c52 0x188c31f8229097d 0x107417884a90936) (w 0xc142bc84550836 0xeea2bcc03311de 0x15e4317457f85e2 0xc0401c880c8af3)) (q (w 0x161e29282728b0b 0xc822c4c5570631 0x172603181070596 0x17fe008800b020d) (w 0x183e31b84a50c5d 0x129431b45798af2 0x185602483028c23 0x1866190806308bd))) (q (q (w 0x23ca30ec2f50891 0x1cc3ee46ab886a 0x1afe21a840a8d5f 0xd0a43dc2650b95) (w 0x188a3edc4850fb6 0x3842e548cf894e 0x1dce05c877291a3 0x118a452c3311149)) (q (w 0x1f72199c45f0666 0x1fec06f48ef8102 0x37c2e5490985f6 0x243601d82ec9217) (w 0x10ea487c30305fa 0x10ee222844b02ea 0x244625e81770871 0x17c19048d791ae)))) (q (q (q (w 0x9d43af84869227 0x245622283ef0ebf 0x4400a800b1019 0x22de45b8444922f) (w 0x12fa294c1a10a51 0x95c46e4919847e 0x95c31048dd8f7a 0x247629282709237)) (q (w 0x247e31d84a10c5d 0x1dc3ed49218af2 0x1c40183028fb7 0xb4417688038076) (w 0x1cfe39f82709247 0x172a492c42d0891 0x91425e492781ba 0x108c0b8843c9253))) (q (q (w 0x1f6e0fc87da9257 0x214e13888530909 0x14fc292892d8af6 0x146c45d492f8a8e) (w 0x244648884b89177 0x73425f493188ea 0x24d60e6847a9267 0x249a49bc02306ad)) (q (w 0x24d425f492784c2 0xbc420d49358972 0x245e31989169273 0x91c49dc7eb0c49) (w 0x11241fc8173122e 0x10d425d8231088a 0xe4c46d84be927b 0x24fe045835291b7))))) (q (q (q (q (w 0x25061d383a9055d 0x2e428585b3097e 0x2282285c6330c52 0x15441db48a1866e) (w 0xd4402f83229287 0xfdc1f3494586aa 0xafc1f34947857e 0x252e1e289469293)) (q (w 0x14aa4a6c2d50889 0xf1420d494f878a 0x121c0de846692a3 0x11bc18d845c837b) (w 0x6f60de848092a7 0x18924aac47108bd 0x132c2b2491b9236 0x159643d883e8997))) (q (q (w 0xeda43dc2bf06a1 0x24742aa47c18f82 0xfb416a83e8923b 0x256604080e092af) (w 0x23124adc2330fd5 0x25761e2895105e2 0x6d24afc2cb06a9 0x25341a849618386)) (q (w 0x259616b87ac92c7 0x12ea4b1c42912c6 0x21c406496788aa 0x259c4624969811a) (w 0xbac007832092cf 0x7e4101891a92d7 0x25b612a86249237 0x25be1fb82bf05b1)))) (q (q (q (w 0xefa4b8c3690775 0xfdc1e4497392ca 0x25d621487ad118a 0x15e431789730c21) (w 0x23941858631123e 0xfc4101875e92ef 0x25b431c863512f3 0xb4c16b85910eca)) (q (w 0x18dc1df835906fa 0x18f425484a50c46 0x18c448f85790c5e 0xc824b6c9770616) (w 0x12cc22e845f0362 0x245a4bbc95d078a 0x2594307497b8486 0x247c2bc88e50776))) (q (q (w 0x25f61d8830b0c62 0x25fe25482610c45 0x18ba4c0c4291229 0x13b413a497f92fe) (w 0x37c272825d0a36 0x25b431e80f50c4a 0x172c05c84a90c46 0x18bc1d285b312fe)) (q (w 0x2394185863112fa 0xacc4bb863492db 0x22c42748541068a 0x25b42c8835f00ea) (w 0x18f417c8629067e 0x18dc48f8579054a 0x2e42548623094a 0xe942d9897f0b96)))))) (q (q (q (q (q (w 0xc2c318897d0c5e 0x9044bd496d91ca 0x1eb44b1840312ce 0xec415186290852) (w 0x18dc311896d0c5a 0x15e431784a50952 0xc2c31888e5123e 0x10a42f743b185f2)) (q (w 0x25de160835492db 0x12e24bec0290265 0x25f41f3497f886a 0x12540f1897d87d2) (w 0xbea4c1c3e911ea 0x10ac20d49858566 0xdbc1b282ae930f 0x26261fd83e686cb))) (q (q (w 0x24024a4c3fb1291 0xaba4c5c3e705a6 0x239a4c6c38106f2 0x10ac222498f9126) (w 0x10c440f84be9323 0x264e21782ae903f 0x12fa4cac24b097d 0x12f24cbc4310486)) (q (w 0x112a4ccc4770482 0x10b448b899b828a 0xfbc1f0499d888a 0x26861028492933f) (w 0x10c44d1c24f097d 0x269e1058494934b 0x100422381450929 0xfbc3d649a98852)))) (q (q (q (w 0x26b60b6819a9357 0x245a4d7c2a51241 0x24862188921080a 0x26c6126824f122d) (w 0x16ca285c50b0b95 0x26961c9839b134a 0x25f24d0c46d1341 0x1d5c2aa49b391ea)) (q (w 0x26de03980dc936b 0x26e623681a908c1 0x123c24a846d1339 0x26f621b84ba9377) (w 0x11724bdc1c912f5 0xf144a446198c32 0x260e1e28982937f 0x1254236899d0875))) (q (q (w 0xc3431c83ff091e 0x247c2bc837b0546 0x26a21dc3b1118e 0xc840658355000e) (w 0x105c117826100c2 0x70422f821108c2 0x25ec25d89211342 0x124c4d784a90c46)) (q (w 0x18bc1d282d51156 0xdec234848f0776 0x231c1d8891f0af2 0xec631786110876) (w 0xb4221dc2e505f9 0x582463c2fd05a6 0x12448549218452 0x267617282ae9217))))) (q (q (q (q (w 0x12a4e0c17102c1 0x13943d349c384c2 0xb1c3b18354938b 0xa9423a88988ec7) (w 0x272621884ba938f 0x2342498c931055d 0x24d2468c07101d2 0x251249ac2af085e)) (q (w 0x108a4e5c2a50572 0x16424e6c2e90e92 0xd641b0835512d2 0x261e172898692d3) (w 0xeb23b5c76b076d 0xae401949cf854a 0x274e1c680dc93a3 0xbc443f49d58686))) (q (q (w 0x276641f827493af 0xc024edc2d505f9 0x11ac22e49dd85d2 0x27441a849df8636) (w 0x1e14179844493a3 0x1d8c2c249e187ea 0x274418f8305083e 0x260e1fa89828b0b)) (q (w 0x1612476c2a311d9 0x26ec40683ff05d2 0x16164e8831f0ec6 0x12ec11882771275) (w 0x18a41b284350892 0x1862406c3590c66 0xaa449e88ed078e 0x2284157493b8c52)))) (q (q (q (w 0x189249ec42912ca 0x7b413d88a7136a 0x205c1c084910b22 0x266c248427b87fe) (w 0xf1c48b83f51377 0x118422e84370386 0xcdc19788a1097a 0x18a449d893d055e)) (q (w 0x11a440683590c66 0x11a4406862d04f6 0x183a13dc3b10c56 0xec431585858b0a) (w 0x215419880328c1f 0xb44157880305da 0x11a431986291276 0x123c1ff89030c1e))) (q (q (w 0xec4315827b08d2 0x11240b984ba85a3 0x84448b82ed886e 0x1614316835d0b22) (w 0x9ec24988ab05a2 0x18c431e88e508d2 0xec43158433123e 0x1e14486830284f7)) (q (w 0x9744ec42d1858a 0xae448745858c4a 0x382401c2a30c1f 0x15f23dec7bd11ba) (w 0x38431780c50102 0x10d4285457d81be 0xabc31780491216 0x23441ab831b063e))))))) (q (q (q (q (q (q (w 0x25a41db855509de 0x18a418182fd0076 0x1261d8862b0c66 0x10d41e38953055d) (w 0x124162840b060a 0xec431586330c52 0x22dc49d404988fe 0x206c1d8862b086a)) (q (w 0xe9c25e430588fe 0x9cc4ad82310b66 0xabc23785850c46 0x18a43de8625060a) (w 0x13bc292862d0c66 0xedc2a7875d0aaa 0x12623f80491036 0x23441aa893d121d))) (q (q (w 0x25a41db855509de 0xae418182fd0076 0x12415186330c52 0x1592182c3b10c56) (w 0x142e31289810afa 0x243a2b2c25d119d 0x13bc3de82a30a16 0x206c02483b70aaa)) (q (w 0x18ac182862d08fe 0x159441f450b8762 0xb543d6863704ea 0x13bc3de86250a16) (w 0x206c1db85550a4a 0x12423f83050c5a 0x18c4219827b11ca 0xbc44494049923e)))) (q (q (q (w 0xa6e14d857484f7 0xc1609882c907d5 0x18c431f83990c5d 0xcbc191450b8092) (w 0xd5402f88fe8acb 0x4fc1f5457d858a 0x107417481608b0b 0x10a44d288db0836)) (q (w 0xff410a84948c6f 0x1ef615d89888c7f 0x26c401984030f59 0x10a442a84bf08aa) (w 0xe6c2d983930c6e 0x142c48f862f0866 0xec431586310092 0xc0a019c62f0c22))) (q (q (w 0xc7c1a84049857a 0x1d8c40042bd8572 0xae415e86150572 0x10ce15c8350857b) (w 0x243a285c7c71269 0x2594487461585a6 0x18f2318c2a305a6 0xdf42c8837b1236)) (q (w 0xe3449346378af2 0x97431080770686 0x13bc29f84a90c46 0x18dc24385830af6) (w 0x243c3b2863507e2 0xa8c31783b10c56 0xb4c16b83590c72 0xdec1b4862d0c7a))))) (q (q (q (q (w 0x247c2bc837d0b22 0x105425d45918066 0x186416a897b05fa 0x11a4249848f1156) (w 0x1d6c3b94635857a 0x95413086250b96 0x18d431e84ed0c46 0x12a4311825d0c42)) (q (w 0x15e431782bd0c5a 0xe942d983bf123e 0x18ac4d785910776 0x184447280330762) (w 0x24f430a42bd8c5e 0x115c11744ed8546 0x188c25d841d0196 0x12a40b9816d0012))) (q (q (w 0x9f4073819b1002 0x112417e830305d2 0x1eb4214840305aa 0xeec1d283bf0c5e) (w 0x247c2bc82bd09da 0xec431586290c66 0x18622c8c8e50066 0xaec4a683c70966)) (q (w 0xeec2c8890f0572 0x15e415182bd09da 0xec431589af123e 0xcc47286290c66) (w 0xaf623b84928067 0xefc1de837b0f8d 0xf1e23884ba8763 0x1e1a276c76b090d)))) (q (q (q (w 0x1f942414579878a 0x9402f81028b23 0x184616383548b67 0x193230ac3110c9d) (w 0x13d40a946238936 0x129432b4625898a 0x18ae1cd895a8c53 0x1922319c36d06a9)) (q (w 0x185432c4635861a 0x18de18486588c2b 0x108a31cc2030cb9 0x1274320463d878a) (w 0x20363a6817c8f0f 0x13223a7c74f01bd 0xaba40dc0bd0182 0xeec41fc3a3073e))) (q (q (w 0x5400885f29127 0x117245bc00b0ca6 0xf14467c339065e 0x236e197832091a3) (w 0x1f6246ec24d0979 0x49c1f448e580ea 0x243619789129217 0x22da0dec29b0379)) (q (w 0xfc43af429b8ca6 0x5cc0ba84be916f 0x25441e2892a9227 0x247e16b82ae9237) (w 0x249e0d4846d08bd 0x119a495c0b901bd 0x141c2ba80ff093a 0xdcc2d045078372)))))) (q (q (q (q (q (w 0xc022bac1f30fca 0x15741ef49358096 0x25a60e381b49277 0x25ee1a885b306a9) (w 0xfb41f781210ee1 0x157c1f1498187ce 0x26260c984488abf 0xf8c282c5050ac5)) (q (w 0x216a4d7c123134b 0x1f4413a49b183e6 0x15962b283548fa3 0x6ca4e8c05d020d) (w 0x2766231845d038e 0xb3a3e8c1f30fa1 0x278e1ab835305a6 0x4ca419c1691065))) (q (q (w 0x27961f383ed0286 0x20822bac5750c9d 0x270420d49e7808a 0xb5c1f549c18846) (w 0x1674048858e93d3 0x27ae16283ec8b1f 0x27924f6c2bf055d 0xbd41d649ef858a)) (q (w 0x1c624f8c4bd0976 0xc4437649f3902a 0x1d363a6817a93eb 0x27de16b82d506a9) (w 0x27e628d860d03a9 0x22ac0e48281042d 0x8c1f642818926 0xafc1aa49fb8042)))) (q (q (q (w 0x27fe091870093fb 0x26cc0a083390921 0x27a2500c3e912fa 0xaec3e349e98576) (w 0x28161ff84449407 0x8b420e84310bfd 0x123c3d481c107aa 0x1862503c4931156)) (q (w 0x8b420e83d706ca 0x11a422e829708be 0x47448f84909413 0x282448fc1b30f52) (w 0x11740318297140e 0x6ca503c46908be 0xbc40e184210456 0x108621784b90976))) (q (q (w 0x17fc21882430975 0x123c3d481c107aa 0x281a504c4931156 0x18c2108a09119e) (w 0x11a422f845d052e 0x514225843c8843 0xb5c24882170226 0x10741eb898d055e)) (q (w 0x247c116892704aa 0x117403182970842 0x108a48fc8cf08be 0x1cc2503c41d05e6) (w 0x1b5a504c677093a 0x199a505c30d093a 0x28245058a0d861a 0x8b414b810511c2))))) (q (q (q (q (w 0xd241664a0980c6 0x1c0ae89cd13ca 0xbcc21584091412 0x8b40d981150546) (w 0x1022504c063140e 0x6140c5844907da 0xb9c30c81610692 0x4642488a090836)) (q (w 0x8b40d987a9022a 0x108448f82a3140e 0x233c22f845d00c6 0x28261848682923f) (w 0xc243494a0b8d12 0x27fe4ff864e941f 0xd0a508c0731015 0xc243274a138102))) (q (q (w 0x285e3248a158cb2 0x279250cc42d0839 0x286e1758007059a 0x286c174878b020d) (w 0x226415789df04be 0x55c2118a071432 0x124c0e085ff0f52 0x247c24783d51156)) (q (w 0x117c22e829700c6 0x277e18485dc8f17 0x1a4a50dc5e70bae 0xc443444a0b9416) (w 0x287e4058693143b 0x28862f6849b0bb5 0x1c405283bf143e 0x98412a89f7042e)))) (q (q (q (w 0x1e2c152861903da 0x1ea40ab8a190842 0x22ac24981c10bfe 0x18c48f848f07aa) (w 0x1e2e22f845d052e 0x1c54008800b0a4d 0x4400585f68a4f 0xc3433b491f8ce2)) (q (w 0x288e184853c943f 0x199a31bc6370c91 0x5448f4a258616 0x2c0088508923f) (w 0x289e2f080150bc2 0x28a622f83330f45 0xfb23b5c76b0909 0xacc3424a2b878a))) (q (q (w 0xf141f44a2d8d1e 0x28c639e83de945f 0x11ea519c3310641 0xc2c369447b90ce) (w 0x262621b898890cf 0x19b251ac4310839 0x11ec23c4a378616 0x11ee185884c88f3)) (q (w 0x167a426c3090ded 0x19da51cc6fb06c2 0xe6c2db4a3b941a 0x10a42234a3d8cda) (w 0x290618f89e2947f 0x1bb2521c30b0e05 0x84c0054a458616 0x11ec4234a47841e))))))))) (q (q (q (q (q (q (q (q (w 0x113242cc859108f 0xc2c363448d891a 0x292e23484ba9493 0xc52526c2b30c91) (w 0x10e216ec2e105ba 0x56c21142e185ea 0x293e1868724862b 0x294637b830d0d8d)) (q (w 0x294e15182a50765 0xb8625d82e10979 0x232e1a988cb0135 0x124424982d71145) (w 0x295624e85ce9147 0xeea52bc145088d 0x110252cc8cf114a 0x115c1e44a5b87e2))) (q (q (w 0x17a425085da94bb 0x50409f828694bf 0x10a44998854850f 0x11dc12084ba9267) (w 0x176c25285e494c3 0x2996530842914c7 0x26ea533c4011335 0x127c2f249bb8802)) (q (w 0x11a422285e90852 0x299451384011376 0x11a425185e89377 0x299645589bb0b9e) (w 0x352534c477091d 0x9c428e80d589c6 0x176c2d882330176 0x174425e83931282)))) (q (q (q (w 0x17540f681c9041e 0x14761ff84770bc2 0x124a535c4290975 0x289c23b8a690a3a) (w 0x14764dd85cf14ca 0x17842ea86ab1115 0x299625385e48d57 0x1742534c48b10aa)) (q (w 0x10d425d82470c56 0xcdc2ed85b1055e 0x1aac2ee8a691282 0x10041ff848b144e) (w 0x26ec2e785e10baa 0x299228ec51d06b2 0x14744dd85cf0f5a 0x18ae4da88a68a3b))) (q (q (w 0xc8c4a28009059d 0x1aae1b288da8647 0x117c03181dd0926 0x229e20a82f30f16) (w 0x23e61e288f90f15 0xbda0a8c15109f9 0x10240898161006a 0x98c12e8951083e)) (q (w 0x175c1dd89de806b 0xd62f3803505ca 0x13f616b82d30ec9 0x49c0d9800f1381) (w 0x154c51389458252 0x175422e846308da 0x10bc51049b5878a 0x289a4ddc2e512a2))))) (q (q (q (q (w 0x12a42e74a6591ea 0x142417484230aa6 0xccc2ea831d0bb6 0x25141f4431d878a) (w 0x5c42a98a2707f2 0x17544a884231236 0x126c2f64945878a 0x11742378a2094d3)) (q (w 0xaec4dd82af063a 0xf142f085d50592 0x173c25485da863b 0x172425f852a9377) (w 0x8ac4ae82eb0552 0xf142f085d51376 0x172601f8419063a 0x29b616680090641))) (q (q (w 0x29be165831f0a11 0x29bc53682a31189 0xfc2e484630666 0xc741e285d50832) (w 0xbec29c817e8b93 0x289c09385cb05b6 0x118c29581c70862 0x255c090896b08ba)) (q (w 0xac42f082a5057e 0x281c20e831d0bae 0x29a229cc3c50b92 0xbac00382cd12a6) (w 0x281c29c82af0bb6 0xf142f085d50b92 0x11cc4a24539863a 0xccc18d895308ba)))) (q (q (q (w 0x277a2e4c3c50552 0x14ac1a485e711d2 0x1724157842b085e 0x17842ea8007059a) (w 0x14e44a8831d0bae 0x264c29548c5878a 0x17541658a6f0b92 0x14e44a883c50bc2)) (q (w 0x29b4217852a8b93 0x2952474c3c5055e 0x5c42f685690352 0xccc154842312a2) (w 0xc1c0de4569878a 0xd7c1a0853f0af6 0xc4c19a80ad0b1a 0x179c206845d0292))) (q (q (w 0x15a4255842908de 0x9c474832511a2 0x176448082cd07de 0x17842ea88c50b92) (w 0xf1422785df0ba6 0x17ac18e85d70562 0x179a013c53912a2 0x17b219ac30d0896)) (q (w 0x69c22f8471093a 0xcd409f8a2712fa 0x175c0ae815f0b9e 0x14e4211895102e2) (w 0x9c4ab831d05aa 0xd7c3ed4569878a 0x16cc02c80ad0b1a 0x27040d884630626)))))) (q (q (q (q (q (w 0x50409481270b9a 0x5c42ea8471144e 0x11941e2842312a2 0x4b412e89c08b93) (w 0x16341af87db0b9a 0xc4c2d98059015a 0x11942e4852b0f46 0x17642b485090c32)) (q (w 0xb4c15f82c312ae 0x17ac29c8027054a 0x9e1e285e10baa 0x2544211817114c9) (w 0xf1415182d312d6 0x9c236846b063a 0x11ac18e8a6f14da 0xa44da4539804e))) (q (q (w 0x5c451383fd07d2 0x15a601383c512a2 0xa4093855302c1 0x175451383fd07d2) (w 0x1422093c027078a 0xfa44be8029035e 0xb3447889de8b67 0xd40d945c98bae)) (q (w 0x16cc24585c90012 0x49c089815702aa 0xbc417985ef0bce 0x17541578a070ad2) (w 0x11b4235831d0bc2 0xd61e28463004e 0xd4161879d14a9 0xf142ea853908c6)))) (q (q (q (w 0x69c3c540358bda 0x5561e2812788be 0x77424988d114d9 0x117422f80630366) (w 0x6b43c54539878a 0x142416181550a72 0x117422f8a6f00c6 0x9c18e83c5006a)) (q (w 0x10c43d587f2806b 0x117c0d388fb144e 0x5561e284690842 0x17842ea88a708b9) (w 0xd40ac841d0846 0xb0e1e2802702aa 0xfec4ab81df0929 0xb0c23582af05a6))) (q (q (w 0x23ec5138159140e 0xd42f085d5034e 0xb0e1e2802702aa 0xfec29cc25f1365) (w 0x154c50382af05a6 0x1754235846d0366 0x3c00383c50bc2 0xb0c0138155006a)) (q (w 0x9c1e282c30f16 0x289c09f83348587 0x25aa19ac5d702e2 0x108c50382af057e) (w 0x118c18e85e10baa 0x154e1e282c30666 0xfc4a8831d0669 0x56451383fd07d2))))) (q (q (q (q (w 0x11b40aa80350aa6 0xf1401382c308be 0x10ac1fb82ae804f 0x1034151891a806b) (w 0xccc2368471006a 0x279451381a708be 0xfc0ae815912a2 0x50c2f085d5000e)) (q (w 0x9c3b283c507da 0x18c097850882ab 0x249c22e845f02c2 0x4bc0b0415988da) (w 0x117c03181a90a12 0x9740b0415d88ba 0x134c0bd42c3825a 0x17440fa84830b06))) (q (q (w 0xfbc2e5816104aa 0x11940a681210eca 0x57416185cd0bd6 0xfb40aa811902b2) (w 0x1e420acc3c5004e 0x17b40ac8179093a 0xfb408c815d08e2 0x5560aa8027078a)) (q (w 0x55451381571375 0x1d941e283ed0286 0x6a44dd4155804e 0x10c4513847108be) (w 0x9c3b283ed0286 0x28841e28155083a 0x5561fd82ae804f 0x164a0acc1e906a9)))) (q (q (q (w 0x16820aec65d06be 0x1c2218ec35b06be 0xc7618e85ad06ba 0x1ba436d83610b39) (w 0xd74362431d863a 0xb5447343358b36 0x9c2f443f786a2 0x154e200844a804f)) (q (w 0x291c00880150031 0x15a6109820f0e1e 0x16ce12e82650b9d 0x197a2e4c42f097d) (w 0x175632685cb8936 0x19022efc883077d 0x1b1612a85e18952 0x1e4615182a90705))) (q (q (w 0x24321e5c2990795 0xa544eb47a38696 0x9ee14b827a8fb7 0x141a2ffc0150bfd) (w 0x9ac2ba445188a2 0x15d614b86aa8a0f 0x1e5a01ac3d70069 0x203c29546ab801a)) (q (w 0x1e5e15689c68a57 0x25d2451c8151145 0xb0c0f548a7853a 0x134003804e8587) (w 0x107401f82ea809b 0x47c2ff404f8836 0x229e15188a68bff 0x10e2462c29712cd))))))) (q (q (q (q (q (q (w 0x19c448f443982e2 0xccc23e845e91d3 0x240600f893691f7 0x1d941e288df0599) (w 0x237e15983e0859b 0xaac486c3d7009d 0xf5c223491f87a6 0x255c206493787aa)) (q (w 0xfc0b0494587d2 0x12ea4b3c41d0836 0x132c1f9496b84fe 0x7360e6849087e7) (w 0x132e20e8a070879 0x2c00880150a95 0xb7c447454b8e32 0x10dc224488f85b6))) (q (q (w 0x16e02d80ca92eb 0x220a4c9c4290891 0xc3436949b58746 0xc3436b49c78e5a) (w 0x4400a810893af 0x40a4efc3d30016 0x13cc28b4a27802a 0x5760ae864a89e7)) (q (w 0x231a28bc9db0811 0x61c180489d913a 0x231e1f88482830f 0x2ce05a80b30991) (w 0x21fa23cc4790975 0xd4c1ab87ed05a6 0x11d419b849290ff 0x175e15985d693b7)))) (q (q (q (w 0x7e41af80770ee1 0x291e10789de8ee3 0x2956102820b13bd 0xfd44d98a011119) (w 0x26ce10b8492911b 0x163a500c0eb077d 0x622c7c33f012a 0x1c3c00a80110016)) (q (w 0x54005810494cb 0x44005860094d3 0x1922300c6cb002a 0x154a537c6cd0246) (w 0x25d408f45538332 0x29c43fe82ae94e3 0x17da3fec47708ea 0x4c00b86b3094e))) (q (q (w 0x10d44ed82af001a 0x1ff425d84bd0852 0x9544f9844b07fe 0x12423fec55308fe) (w 0xf7a4edc4bb0886 0x2dc2de47458e8a 0x1e6e06f879b14e3 0x25f24edc9db0ff9)) (q (w 0x127c5324a7387ea 0x2c293810510a2 0x277c08f80150022 0x276c1ec846908ee) (w 0x154e3fe81970aa6 0x23a23fec259122d 0x1fc4293823f0946 0x27cc00a89df0bfe))))) (q (q (q (q (w 0x154c123824908fe 0xf541eb8444922f 0x124425a844c93b7 0x245c0cc85530802) (w 0x12d62348490889b 0xeea2a9c0c514e1 0x12a430449178966 0x129c12a88e893e7)) (q (w 0x83c214843714ca 0x20e2538c44d0426 0x68c0ea850f0a02 0x21442b441a38246) (w 0x95447488398346 0x41428c87f10a4e 0x81c14d81ed020e 0x83c109811f13be))) (q (q (w 0x20e42934a75889a 0x8643d481610fe2 0x277c103829b03da 0x5e4226820f0426) (w 0x29de11f84ba9073 0xf6438688390ce2 0x84c1078a750016 0x28fa41cca71089a)) (q (w 0x149c0d1856912d6 0x29dc47487a90fe2 0x441ec83d50e1a 0xa6c53881ed1072) (w 0x83c10989df040e 0x9fc22341a3889a 0x29c40d1801507aa 0x12ec226820f0426)))) (q (q (q (w 0x29c40d1801507b2 0x29cc2268213041e 0x84c4ef820702f2 0x83c3fe844d041e) (w 0x11220d1c44d0426 0x127c33a4207832e 0x1cc2ce427f8946 0x123425d45698102)) (q (w 0x68c1248197089a 0x48c0cf41a394e2 0x54005860a833f 0x3142d8444d8022) (w 0x2e42db40bb8176 0x164c03a864a891b 0x1bfc226459d8ad2 0x149e00a8526889b))) (q (q (w 0x1cc2d8c1231021 0x1346268892a8ffb 0x20e632e81230e41 0xd4a4b5c08103b1) (w 0x15bc52d4a7193a2 0xf7c23285288adf 0x13342ae84830f42 0x6a44aa45298eba)) (q (w 0x28d60ab8a3494e7 0x5ea53ac2b31211 0x7cc1384a77829a 0x21c046810494f3) (w 0x844102809a94f7 0x1fca53ec00f000e 0x226c2754a7f884a 0x13ee27d85769137)))))) (q (q (q (q (q (w 0x15de1ec83d5091d 0x14aa540c00f0365 0x2a0e14c82970542 0x2a1610882150c01) (w 0x1f3e0f987cf0ee9 0xe12543c05d06a5 0x3b43dc4a898672 0x2a364ab82ae9517)) (q (w 0x20ea104c20913bd 0xfd42484a8f829a 0x2a4e07883bc9523 0x10ac54ac2e5083d) (w 0x2a664a6840a952f 0x2a6e23183330641 0x1d3a41ac4651069 0x12dc2244a9d8466))) (q (q (w 0x9b63a0826c953f 0x1d06272822301b9 0x1b62549c3a51525 0x75a550c6690952) (w 0x21c43e647418e82 0x2dc119826c9547 0x35606a84e6954b 0x2a9e0e181c70979)) (q (w 0x12f2554c3ff0895 0x261c4464aab88d2 0xaba446c3c50eca 0x112440b8aad85ea) (w 0x5460a8851a955f 0xef41d1888b077d 0x2ace21a82ae9563 0x12f255ac3c50841)))) (q (q (q (w 0x11bc5464ab788de 0x16742ec4a8d878a 0x2abe19b8aae9573 0x2aee0b68175083d) (w 0x1eda0a8c15104e5 0x72425d4abd80e2 0xb5c4a041cb8396 0x2afe27c84b51556)) (q (w 0x2552560c1470f59 0x2b161e28ac3834e 0x2a32563c3f90f59 0x129c3344a8d885e) (w 0x7b448e4ac98dc6 0x2b2e20182ae923b 0x2b3624c849b0de9 0x2b3e34c849b0d0d))) (q (q (w 0x1be2568c1f50b69 0xe6437d4ad3892e 0x1e340c04ad58e6e 0xd1a56cc0e115af) (w 0x9d2147c28b051e 0x13cc11d4adb83e2 0x13ce1c388ac8477 0x210a569c49b15a5)) (q (w 0x116c3c54add8566 0x13bc4954adf88b2 0x1bf4250873495c3 0x2e4457473595a6) (w 0x2b8e24c865e915f 0x2b962aa85251095 0x2b9e0f9807710b5 0x124419b82d70705))))) (q (q (q (q (w 0x18e42c94ae98926 0x21bc2cb4639907a 0x1dc2c6483d907a 0x2862437c33f0b3a) (w 0xfd44464a1982ae 0x47c0088a68911b 0x11dc108849294d3 0x2bb6234861895d7)) (q (w 0x1dba54ac42f1529 0x1c9a3b7c7730736 0x26723b9c4a1094a 0x2b2577c41b052a) (w 0x9042264af180da 0xe6c457444d8486 0x2bce2528702915f 0x1b4a57ac7d712b1))) (q (q (w 0x149a57bc6cf093e 0x129436745278e2a 0x100422246cf8d8e 0x2bee184872e95f3) (w 0x2bf62e180b90ded 0x8ea57fc4970dcd 0x14141f04b0182d2 0x141624e86fc87c3)) (q (w 0xf461e883cf0901 0x1932581c13f088d 0xf9a582c6d90102 0x13ca1f3c2990526) (w 0x7c458044f38712 0x14fc4ea4b0183de 0x27562aa854d09de 0x13ce4ea84f3076d)))) (q (q (q (w 0x1dcc37a849f0df1 0x1c00480ca8ee7 0x2c1e4a1850293ab 0x1902584c1c70bfd) (w 0xa544e04b0b818a 0x14162548504961b 0x20a587c3f90895 0x93c525408389b6)) (q (w 0x226c06f44db8862 0x2c4e10f821d1623 0x12f258ac3090ced 0x124a58bc4bb05ea) (w 0x2c6e1088b1988da 0x1caa46fc12311bd 0x1cae56686fd094a 0x2b360fa835b090d))) (q (q (w 0x1c9639284a50ded 0x1cc6398849b0ded 0x1b52568cad10b8d 0x152a58ec64903ea) (w 0x1faa14dc29b03ea 0x2c5433344af895e 0x119442a88048a97 0xff42484b1f8f9a)) (q (w 0x5429e4b21842a 0x25d2591c0110016 0x4c5864b2582e6 0xac44f24b0d8532) (w 0xabc2178aee964f 0x2cae12185fe9653 0x51c596c16d14d1 0x19e42538726965f)))))))) (q (q (q (q (q (q (q (w 0x127c371427f84fe 0x5454d47278dce 0x91c4ef4b318bfe 0x129437d4b338492) (w 0x12943794b358e52 0x17fc54d4b378e3a 0x15c628285709673 0x12f259dc49b0de5)) (q (w 0x12a433c4b3d95d2 0x128c37c46798942 0x165259fc6790cd6 0x16aa5a0c59f0952) (w 0x19325a1c59f0942 0xd7427945e18bc2 0x277c59c44f380ea 0x2c3044b39802a))) (q (q (w 0x2c8a5a2c0150022 0xd8436a4b238e22 0x1bc45a24b478b36 0x2d261b0867a968b) (w 0x254215ec2050579 0x16525a5c63d02e2 0xc243004b499692 0x17fc3f84b239646)) (q (w 0x233c2028382969b 0x23925a7c4b509f2 0x10a44b348e58566 0x2d460af842292cf) (w 0x4408f800b144d 0x272612489c8823f 0x289e33384a90d8d 0x19aa451c4691145)))) (q (q (q (w 0xbcc4874a3d947a 0x2d4e16287850892 0x22f645e87530b79 0x21ba2c7c08b0b1d) (w 0xa7c476486f83a2 0x235e1ce88d691db 0x2a321e7c3cf07e5 0xf440de43f387b2)) (q (w 0x235e23788d6837b 0x159249bc937155d 0x29a22b2c9010046 0x175c2f1490182e2) (w 0x169c25385948baf 0x29462548a50951b 0x118a557c29708b9 0xa3c34f4b5580be))) (q (q (w 0x296c2b6876c851f 0x19a41ad866c8adb 0x19ec276866c8cd3 0x61e0c3841e89db) (w 0x16da3b6c87b055d 0x1bca43dc66b1256 0xef25abc6730952 0x19a433d4b59874a)) (q (w 0x19b4253870296b7 0x2d7615888948e07 0x12ba265c1050995 0x128436344af8962) (w 0x8c43fa44b18da6 0x1d363a6827296bf 0x1bda4f9c9f30bed 0x9745b0c6770952))))) (q (q (q (q (w 0x11825b2c31116c7 0x12a43434b678636 0xe4c3f54b698cc2 0x1fc03d84c296d7) (w 0x1fe01f874880f7 0x16ca261c20104e9 0xf4433185f500f6 0xf4635f82ae80f7)) (q (w 0x444083885111f5 0x102a35fc109020a 0xbf415182ab05e6 0x97433c4749921e) (w 0x1d744d584808cf3 0x11941c983b70a9e 0x201421484bb097e 0x161c2c149ab8ae2))) (q (q (w 0xe241cb88ad00f6 0x8c43f58387072a 0x12a42d9802d1356 0x7ac46a8a3e80f7) (w 0x121424081ed07de 0xe4c1db854f0eba 0x10a425d84bf08ca 0x259c0e582088b0f)) (q (w 0x264c46a817303d6 0x27cc0d780850b0e 0x2a842798b4100f6 0x98c214825716d2) (w 0x2d942b888050b66 0x1fac5b4407b8952 0x23544c942098462 0x2974047858783d6)))) (q (q (q (w 0x7b410189671682 0x28f442a8b1f049e 0x26ac11882090726 0x95c5b483b500f6) (w 0x15c440282630952 0x2a641aa407b96ca 0x2d6c5a4808f811e 0x19c4214807b06b2)) (q (w 0x19e412e8571100a 0x1ee5b283b50952 0x26ea104c25d167d 0x5bc4b34679957a) (w 0x19e42c348ad90a2 0x2c7c0f688ad14ba 0x1fac1c98855097e 0x19ac12b86871626))) (q (q (w 0x26ec13180330852 0x2d942b8880504ca 0x28e40478aa08b0f 0x10a42c3835906b6) (w 0x1bc412e8571100a 0x4da03dcb6500f6 0xb4c056408f9026 0x19e651686828b0f)) (q (w 0x7aa456caff0dd5 0x974402408f811e 0xf444fb87ac91ab 0x28e645283aa9357) (w 0x1592430c86114b5 0x10bc47945658012 0x11bc5b348f38546 0x6bc18f8462947b)))))) (q (q (q (q (q (w 0x24d6131893494bb 0x2a6614b829306a1 0x277257fc15b0335 0x4244f54b138082) (w 0x15f6162857d12f6 0x15f2437c86f1571 0x2ae63b1878505d2 0x2a622b7c4250add)) (q (w 0xbc41684b1f86d6 0xae43e34b658f0a 0x1f1c1d0860e96cf 0x1fe03f816096db) (w 0x3c405284f914a5 0x18d631a8658814b 0x196438f81230f41 0x132e08784ca96df))) (q (q (w 0x25125b8c2611541 0x279c081c103021a 0x27da5b9c9e70212 0x4242654b7581ca) (w 0x2dde1af89148997 0x124c455889708bd 0x45c10b881496f3 0xfd44c54815823a)) (q (w 0x51c0b68afe96f7 0x2bfe224841d088a 0x1c4638886b7055d 0xa6414b801713b1) (w 0x2dfe0af810496fb 0x190a5c0c429009d 0x16c43214b83907a 0xd525c2c5d10d1e)))) (q (q (q (w 0x202a5c3c023003e 0x2e2e0398b8983e6 0x260223dc47b0dd9 0x22941d9498183f2) (w 0x2e364ae83c505ea 0x1a425c7c4011359 0xf4c4864b91894a 0xa8c15283aa921b)) (q (w 0xf1417a8a389727 0xbd42054a3992ba 0xbc455d861c972b 0xa1458c89de972f) (w 0x187420d8199032e 0x10044d3419985ea 0x1db6407876c850b 0x6ca407cafb0e11))) (q (q (w 0x55424749a7863e 0x5561cf83a30aee 0x117244cc5771131 0x269a57dc48f07ca) (w 0x124c22e845f041e 0x2bec1a84907920e 0x2bee184870a934f 0x2c66343835916d5)) (q (w 0x1bb25b5c3090e11 0x8644024b998952 0x2e7616086aa9737 0x25f25cfc63904e9) (w 0xf561e9811707aa 0xd4c4ec805d08c5 0x2e8e3e980dc9743 0x2dd64b98b750f59))))) (q (q (q (q (w 0xf1417a89530759 0x2dd444f4ba592ba 0x141437887c70d8e 0x1eb455e89f6974f) (w 0x8cc5d385db113e 0x1bb43e383a50b7a 0x12a437886c70d0e 0x273a5d3cb9b0a0a)) (q (w 0x12a452449cf8546 0x8c455e4a49974e 0x25de04c8976957b 0xeb25d3c4290815) (w 0x1f1c4738b950662 0x117c0f08b789753 0x27dc1e683b1014a 0x15dc27c87c707f6))) (q (q (w 0x23e20f0c469091e 0x133c22048f988d2 0x25cc13e8992899f 0x25741d0890d1752) (w 0x247c5d449738852 0x10a44ae8973139e 0xd5401289e492e7 0x2ea61e282bf12ae)) (q (w 0x29245cd897314a1 0x12a423d4a518a0a 0x23144b182ae88f7 0x11ec462c429121a) (w 0xea41d3824b074a 0x2e6c2828a4914a2 0x29460398ba288f7 0xf94157833106a1)))) (q (q (q (w 0x292c1e682f507f6 0x83c4ef8b331392 0x15dc24788ab120e 0x292423d846909f2) (w 0x1f1a107c5050432 0x2e945ca447b86d2 0x8cc58c4907939e 0x12a434386ed0b7a)) (q (w 0x83c10c87cb08f6 0x129438742338a0a 0x1f2e3e5847a8e1f 0x292649e83a9120d) (w 0x11ec3768b9b109a 0x141425486f10d8e 0x68c4264b19841e 0x2eae0c2819a9737))) (q (q (w 0x1b1c3768b9b0465 0x2c64282836b0952 0x1fac3464233841e 0x1bfc3f382310496) (w 0xdac1b782331282 0x141410783591632 0x79c3f6420f8726 0x2a0c58f83aa8467)) (q (w 0x118a125c29f0542 0xa6414b8b7d0466 0x263a107c219041e 0x8ce48f8b951106) (w 0x1cc2282c3310eed 0x2e34119849b13ae 0x1bfe52983af0e56 0x1cac5c68233113d))))))) (q (q (q (q (q (q (w 0xebc52986ff0d8e 0x1dde12a85708dff 0x17ac32e80b9136d 0x196248fc5ad0b8e) (w 0x1fd24c7c5a903e6 0x2aec5d549b78246 0x66420f861d0802 0x15dc17f827b1322)) (q (w 0x14141df83b305ea 0xdac529872b171a 0x22620ccc3af0dfe 0xecc17a81990f12) (w 0x2e3417f850504f6 0x1bfc1b585770e56 0x232a0ccca53075e 0xcc443f42ff950e))) (q (q (w 0xdb41df43af855e 0x141606381088767 0x15dc22a8949107d 0xe8c1b581550eda) (w 0x4bc1f64155873e 0x58c117439f8596 0x166c3e087748dff 0x1db636486830c92)) (q (w 0xfaa282c0c90a09 0x28442d047898282 0x1a2432785070bba 0x1f06583817c8a0f) (w 0x239a465c0f11561 0x1fba4a4c331066e 0x15c23f7c2f505e2 0x1ff42d749d784be)))) (q (q (q (w 0x126c391865f0bda 0x2ea41df803301e2 0x9744da883f04c2 0x275c2b8872b121a) (w 0x14a21d1c1990746 0x17b63bc852983ea 0x2e4c4a48b950755 0x243639583a31472)) (q (w 0x126c3988afb0dad 0xeaa486c3a3121a 0xe8c48682ab055a 0xbd453b841e855b) (w 0x2e3c20f490d85e2 0xbc417a861d088a 0x19624ebc3ab0fde 0x2262529c71f0246))) (q (q (w 0x141a53bc8e708aa 0x29dc1ac83730f82 0x98420d841f029a 0xab44eb80330726) (w 0x15c43f782f105ea 0x2e4c51c89490756 0x141e3bb872b0746 0xcec4dc88ab1365)) (q (w 0x1cc3e847778662 0x26ce19d88988f83 0x268400387a3011d 0x23a40b081a7120a) (w 0x107c55d840114aa 0xbc430e84450836 0x252413183ab05ea 0x28e45c982ad041e))))) (q (q (q (q (w 0x152c39585070746 0x9741d1820f0cda 0x28442cf408f8a0e 0xefc50080f10bb6) (w 0x7d43788199136a 0xab6047864d0d0e 0x25241d58b951099 0x28e45c986c70de2)) (q (w 0xab404786ed0e56 0x19ac12a808f0df6 0x167a156c08f041e 0x146c55880f10eea) (w 0x18bc091817f0ed2 0x6640aa825f0de6 0x1934107866b0de2 0x5560478687055a))) (q (q (w 0x13fc1e083ef1275 0xbd4486841b088a 0x48c18486f705e2 0x66633587ef0c5e) (w 0x1bcc0cc89490755 0x5545c98a390dda 0x193410786c70e56 0x23c3358255011e)) (q (w 0x83c335825d041e 0x1c45d1408f811e 0xafc4ab83550242 0x2af44d54155878a) (w 0x99c2e78671118a 0x173c05c81551476 0x19ec0fa866b04ce 0x6665ba826882ab)))) (q (q (q (w 0x19dc156c3f10bd9 0x2ea433981230332 0x19ec0fa81550066 0x55633085b70c82) (w 0xec405280e501ed 0x554234848f13ee 0x11ec3e3839d0742 0x23c40283a50ce2)) (q (w 0x25cc50f4155841e 0x666047820f0cce 0x13e445489c9148d 0x5540cc84690842) (w 0xe943e3847b100a 0x28dc1078671011e 0x2c520aac20f0cce 0x252c58a4199920e))) (q (q (w 0x83c33889410cce 0x6641d643a3811e 0x13f45d441999292 0x1f1c23d896e8757) (w 0x1c3c37843d587aa 0x1876252871c8a0f 0x212a317c51f1095 0x1bcc387c1230f92)) (q (w 0x169c05c8a508e3b 0x48c25285c10bca 0x12cc4a645e58c3a 0x684038845f0c66) (w 0x48c26687a103b2 0xcc2f2861d0c5e 0x17960fa83cd04be 0x1c72317c7d301c1)))))) (q (q (q (q (q (w 0x179612f80330bca 0x2cd238ecb910d0d 0x1f1c130871d0bca 0x55412f83d50a0e) (w 0x18a432643d5811e 0x202a1eac3d50bcb 0x1294527462983ea 0x137e26f851e8f47)) (q (w 0x1b3c1ea87a3113d 0xf542528a4287ab 0xf543678a450d9e 0x1e8e091882287ab) (w 0xf5c12f83ab055d 0x2e944ae89530742 0x1f260aa808f078a 0x90c3d6840313bd))) (q (q (w 0x8cc462804f0482 0x23c1ce83a10852 0x192453785ec8467 0x2c7436886cd07e2) (w 0x17b634184038daa 0xa6c156c1230559 0x45c08d870d0e32 0xe843e38711023a)) (q (w 0x1e4c38f411d873a 0x1c461f885288e1b 0x146c3b4830d0e19 0xcc545883d04ea) (w 0x13ac280870c8e33 0xcc2e185e71256 0x16fc49585e28e1b 0x16fc09187108b7f)))) (q (q (q (w 0x9d428d851f09ca 0x20e426845bf83ea 0x16fc2e385eb0e23 0x16fe01987190e1a) (w 0x1bcc37b81f50559 0x17b408e85bf0df6 0x554119825f0066 0x47604783d50f92)) (q (w 0x21f2156c0730c5d 0x97c01985ed023a 0xf543e481550466 0x1f240aa82330c6a) (w 0x1c3c38f411d87aa 0x48c29442338e5e 0x1c043a5851f0b7f 0x17b60fa830904ea))) (q (q (w 0x2854201823316d6 0xcc15589070806 0x23c4a4825f075a 0x273c1ea87c902aa) (w 0x241c5074233823a 0x273c0478949075a 0x8cc34486830d1a 0x47608e83d50f92)) (q (w 0xc2c119caf30dd9 0x23c08e83a50d9e 0xc642af8b6e87ab 0x131c11785570342) (w 0xac4016815f0192 0xdc45ce83550a7a 0x1e443f85a9063e 0x18bc038807300fa))))) (q (q (q (q (w 0x1ad438f85e70246 0x113c0fa85ed0c26 0x9844078a15081e 0x97c01983ab0806) (w 0xe9c1d483d5118a 0x9143f38941074a 0xdc6047811d02aa 0xe9c1d488c5141d)) (q (w 0xe943448683048a 0x1a1c0aa8b91011e 0xab208ec11d06e2 0x12942cf42ad8246) (w 0x95408e43718b4e 0x1f9c5d3411d82aa 0x7861b581e08757 0x12d21eac3370eed))) (q (q (w 0x1fc42ff840114ae 0x1db2201c5ef079a 0x11a44558359108e 0x904591844c8aaf) (w 0x90c20185570486 0xf544f884b70482 0x11a40aa8393102a 0xf56047811d03c2)) (q (w 0x25243f88b2b13e1 0x4742348155079a 0x2d32201c9cf011e 0x27c4121844d93be) (w 0x84420189a70662 0xdcc2bb84f91156 0x11a40aa81e107aa 0x8ba0f0c08f023a)))) (q (q (q (w 0x292c04d841713aa 0xec4052828101ca 0xfdc4fb831f15be 0x5541b587c7091e) (w 0x10841e987c908d2 0x396047811d03c2 0x193c34489b70e01 0xfde130815487ab)) (q (w 0x1a1c2dc8ae10ba1 0xf541db87eb0aaa 0x277c455835907ee 0x27c411882410486) (w 0xcc07289cf1292 0x11a40aa839304be 0x4740f084210f92 0x3960aa8255011e))) (q (q (w 0x123c1ff83a510b1 0x250423483a906ca 0x47407282450fce 0x19aa072c08f02aa) (w 0x4761078675094a 0x47608e825d01c9 0x23142d98abd13ed 0xe743e38a3b0f5a)) (q (w 0x1984338808f0742 0x55610780e5023a 0x19b44e78ba50331 0x19c408e808f02aa) (w 0x13b20aac20f0cce 0x165433b820307e2 0x25dc5ce83591492 0x19b41d1807b0ce6)))))))))) (q (q (q (q (w 0x5541d483a51282 0x474072808f0726 0x83c33d86610ce2 0x39412b80e504ba) (w 0x25c40585ce823b 0x123c0f689f700e2 0x11a43e587c709f2 0x107a04bc6610ce2)) (q (w 0x8c425b82f1151e 0x2e944a489f1075a 0x19842348097139e 0x20141318033041e) (w 0x25e047811d01ca 0xd9445489a111d1 0x11a41d484db1282 0x83c40280970ce2))) (q (q (w 0x95c047811d01ca 0x1aca047c0e504ba 0xa6414a84a50836 0x92c22e84b3012f) (w 0x23c14c82970d4a 0x239c4a48322811f 0xa6455740e5811e 0x11a421a82af023b)) (q (w 0x158a0aac7d510ee 0x21bc2e6419991c6 0x9f40cd41e18b3a 0x92e13080f6841f) (w 0x14320eec1dd0f51 0x11b4598427d8246 0x1eec0aa43238c32 0x51459c415588d2)))) (w 0x5d4247849508da 0x15dc5548a0507fe 0x747 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(19,1058472916629209118),(25,1425454),(26,72846525446946367144100034),(33,113812742463627),(36,113812943519879),(38,113261375897743),(39,1062978719843991756),(45,711654513434615946),(61,9150620989088540336225),(63,932347389125427371),(65,118477903405421912725274630),(71,133605495595214),(75,15839289435),(82,5050921698178590417467968480026775),(89,123615100178952994481725446),(93,711654509138894875),(102,102265185861787),(103,64080595611984007657504902),(106,1292583674616979482),(109,170976138706966),(114,69521389061617488005497026),(127,11289920815357093109778),(129,614090803558139176332473483398),(130,873792345753075846),(131,873796743799586950),(132,124804368777350),(133,14905419600110310195234),(134,873791246241448070),(135,873793445264703622),(136,873797843311214726),(142,16376553667),(143,1026919682631073959),(147,9187577560622870315189),(153,819750800968704134),(154,1035929631336022183),(155,1035923583082487942),(156,1035927981531652230),(168,481920898283561007),(169,10994736881380184383498),(170,76473745663681218024767700),(172,972895730301067431),(174,9150548930945954291766),(176,837765199746654346),(177,1053937981860438154),(178,1053944579064422538),(195,8707921662516351344815),(204,1616822506151526422),(206,131954281685166),(207,31435871654542306642878486),(209,139104932995265),(210,12470512453668838203410),(217,837769598330101906),(218,1089971177462849682),(222,7626493056676983223126425174900802),(229,139104060121269),(230,1121523863249158325),(238,102266997989522),(240,963870386419859479),(259,132506990420141),(260,1982647),(263,797232803100295329),(281,15705309280),(285,2515266397298923014271456770277404),(286,851266649557827642),(293,864793943598137496),(310,2398346976348290105366),(317,1026942225236975816),(318,3800277004654618165270),(319,16242262202),(320,75264635255000071962632344),(322,1121528812863414441),(323,869298093518282912),(327,188030850195478),(333,74960116241692341310070841),(342,3800281511003024515097),(346,1468220762757849094),(347,1468229559387742214),(350,1139547609419407541),(353,571983915489858026226276548746),(358,73450914556265487358607560),(359,1035941177416278150),(360,1053969320827805900),(366,247615514129579598823825883142),(368,9335151511563211866284),(369,12175328519691929477130),(373,113263389532298),(374,139104597450925),(383,65289927304997659861041304),(386,1044962121035997319),(394,1058470170803527855),(395,8412728726838417309849),(396,194621209395299),(398,1117015867252736089),(400,117661972979858),(401,616567590220394194411441193128),(409,133605831123122),(410,7896134288640320413774),(422,9335079445720152416409),(434,9187505488733838868674),(440,15704719384),(463,1040455773166362759),(465,9187573055922456150217),(469,76473708761182573486997692),(471,68916926147300526074118294),(472,9335174022963675021472),(473,123709487841433),(481,1085494518286508233),(483,1139544312226742453),(484,16242229475),(485,16242262243),(486,15705358563),(487,36271648864090106494255138),(488,626472622171585122908642017474),(496,468430990793367590),(499,15571148995),(505,626471715551038917278556504230),(515,1117024664621465768),(516,1080992019110232232),(517,9150670557827942875336),(518,1117024664621220008),(528,9335174031210683580598),(531,2515288693821595256373964144181282),(537,972895731106570441),(540,1080994218401956011),(541,129206509478086),(542,1135039063399170220),(550,76473745663674068514472104),(552,1819518576525467666),(563,13724936101522781667380),(572,9335169527061367193780),(573,76472970819354333613318338),(574,1135043461982617780),(582,6862891406993494630427),(599,563014281361817665),(600,16242032718),(602,1139547611231748280),(609,175929981149225),(610,14315123789751604543522),(611,14942159955973048975366),(612,15089733908562725388294),(613,76171182131329593450250374),(614,3449143),(615,176479200444520),(616,409853407164358685),(617,3547439),(618,20871389240),(619,3318025),(620,3318037),(623,2629913),(624,3547417),(625,3416349),(626,3383583),(631,3547423),(632,14647165183078376472610),(633,436899197472727065),(634,3186987),(635,3318099),(636,1139547611231617208),(637,3055923),(638,1094503917571219657),(640,3481903),(642,1022419930287661190),(643,1917157),(644,711649014735487006),(645,5132063721132041249219137427275970),(649,3547447),(651,8855486620551492485288),(652,1035908187906162790),(654,9335174030106943537182),(658,3547457),(659,1089970077414260850),(660,1042418959786412277015595376678),(661,9298276039463033012434),(665,3383631),(667,3481935),(668,75264192600716640590979254),(670,1080944184179867760),(671,3383639),(672,3449175),(674,3514711),(677,1080977172749623354),(680,3514721),(681,85765866643483),(685,1085497268340605101),(686,3449191),(690,1089989317391147143),(691,1360143716006092842),(692,963853886832238615),(693,4464621031976145272902),(694,4464634545524142039128),(695,8744301688622559010872),(696,2064570),(698,9187505488733570433170),(699,16711983320),(700,614091710584585833374241325254),(702,69823436044572409723961478),(703,123709555318987),(706,1044962120431968425),(707,7416487435122425118868),(708,222109000089699),(709,1121530461929537689),(711,968361341193633816),(712,7626800096939443895885715120914528),(722,69518842983037269615321177),(728,463901001343295510),(729,12281397278),(735,1042418959786412277015595376687),(740,1139539913106628796),(741,138550679658550),(746,16912924726),(747,8486430102296889712670),(751,8412728725738905682080),(752,12483739702),(754,15704965174),(759,136905372827879),(761,819735405792378934),(763,837749804301860922),(765,864771402066083904),(767,1026919683100868776),(768,927840490828922958),(770,963869287847886934),(772,80273610948698),(773,1008886590141939808),(774,3383607),(775,1053960524197888201),(776,972895730904776839),(778,131956429209654),(780,1099011914909532372),(782,128658296324187),(783,1135006073687965820),(785,12214837302),(786,2150183023526277184971203076702218),(788,544971292730974230),(789,3579082729298489442329),(792,1139543211440201929),(793,1013428126947156118),(795,1080977172481187894),(796,1116992773347090489),(798,1094503917571096746),(799,1121523315305160857),(820,8265105217604838694970),(828,8486466157489234174016),(851,9335079445720152146073),(853,8412683683694915035271),(855,252231819058208793),(863,614091710621479301175191879814),(866,106115086639158),(871,15705161806),(895,579412764798963876194101182602),(897,128657894359136),(903,544992184123187247),(904,614087779435331782344005902365),(910,15705047104),(914,16108044400),(915,133056612188246),(917,2064618),(920,16913399920),(922,2064626),(924,1117015866715603057),(925,118761685925959),(926,3383655),(927,157784281153592),(928,124833028122279330242093078),(929,20871241766),(930,1364647868610920486),(931,197365491646502),(932,9150670556728431075526),(933,9150621011627119288416),(934,292766964282376230),(935,35738154688538),(936,9150666047626010296409),(937,1288079525166702614),(938,783720354011013254),(939,29058670648),(940,24092614712),(941,19260776504),(942,3449209),(943,544992735422586936),(944,544999333566095416),(945,118761685901447),(946,1094503917638443206),(947,8412692696941886718105),(948,3383599),(949,4464634536726975152184),(951,29319808829440772280672285),(952,4464580488031405129753),(953,1982698),(954,175926222970905),(956,28186255416),(957,544999332492353592),(958,207262304403512),(959,3481959),(960,15839617219),(961,13893189703),(962,127008023109834),(963,102266796220470),(964,1044962120432033961),(965,9187577560622870315190),(966,2482463),(967,13892698183),(968,1008925627905581208),(970,131954281029696),(971,9335174029561080512725),(972,1523819),(973,157240632238111),(974,8965991420966902775942),(975,932354531118497878),(976,11437526296992653131814),(977,463906499505610799),(978,20334239770),(979,157233854013465),(981,139104596893867),(982,139104396075240),(983,1121523864993988761),(984,1139547611231568050),(985,1139543212648317130),(986,21542199318),(987,35738154688534),(988,123708548317337),(990,1121523315976560841),(991,963850593868234838),(992,292764214899236889),(993,707150362641645626),(994,1134987379708313724),(995,9335079445721964413122),(998,4464634531777360658488),(999,292764215704494102),(1000,292764214899187734),(1002,16980418780),(1003,2810143),(1004,396364600662286358),(1005,1026942225639629000),(1006,252231819058208790),(1007,9150548936445525671993),(1008,9150593984536427307062),(1009,3514655),(1010,9150593972441799458873),(1011,16980418748),(1012,16309330098),(1013,436899747295928380),(1014,14430003350),(1016,1139547611231699122),(1017,1094504467595583658),(1018,35738154819622),(1019,127008023109774),(1020,1139547611231748312),(1021,2744607),(1022,463901001343295513),(1023,2941271),(1024,932353986195079302),(1025,128657290551497),(1026,1917114),(1027,15503745190),(1028,13208413754460270542886),(1029,35737886253078),(1030,21542330410),(1032,25841073643542),(1033,16174620839),(1035,132505715417264),(1036,3481969),(1037,123615100291544634567647238),(1038,8412728725739107090582),(1039,1139539913106604205),(1040,127007485706375),(1041,35737886384166),(1042,27649384504),(1043,118211392684167),(1044,118211392954503),(1045,1695939),(1046,1035877396009836583),(1047,1035927975893524519),(1048,113809588076679),(1049,16616688737389691836617105506075492358),(1050,1693488165703065656),(1051,13872496542762679066649),(1052,9150620988537844391975),(1053,35738154819626),(1054,1116998270905163831),(1055,8412728729037172129949),(1056,13872496542762075086873),(1057,13208332681418425950255),(1058,139104060145781),(1060,129207784038539),(1061,175929981149239),(1062,131947905630287),(1063,13872496541113814548536),(1064,1139543212648317098),(1065,931027632943218496799532130360),(1066,1139544862318485724),(1067,7084261359569871495198),(1068,16107962574),(1069,2398346976349900914710),(1070,2066283061724846440470),(1071,139104060407989),(1072,111230510447942461341704295),(1073,132506990731465),(1074,133057014022241),(1075,133054732320865),(1076,1139544860908855483),(1077,909835989265530944),(1078,3023191),(1080,15101296729),(1081,972895730905194646),(1082,1013428127551529110),(1083,1139547611231781084),(1084,307044495029306091031446962228),(1085,1288131758478802975),(1087,8412710711340798935190),(1088,9039931536143424225474),(1089,8412728726839155589314),(1090,7084401006900703273116),(1091,11437373169657520209951),(1092,123709823377565),(1093,9187505493132019597506),(1094,41377150591097325750922362480007495854),(1095,71333707672649395509747776),(1096,1697914241036337190),(1097,8412728726288393060509),(1098,13208413754460270772294),(1099,7084382990303103352984),(1100,9187577558973267247304),(1101,19260629034),(1102,1035947225669820618),(1103,16106864719),(1104,139104060383445),(1105,76473745663680668939780263),(1106,133605831188693),(1107,9335142504913780195529),(1109,136905573990569),(1110,138554707198038),(1111,3579078226246335963158),(1112,1288077324264357913),(1113,1094498968359362743),(1114,1099011915513651410),(1115,4464621029226359300152),(1116,136905372786864),(1117,226507516026905),(1118,1288115259294605334),(1119,932353986195153054),(1120,1139539913509298381),(1121,1099011914909311159),(1123,13872496542763753201720),(1124,129758144356491),(1125,9187505493130475708569),(1126,396364601467592726),(1127,133605831155925),(1128,1094503917571219669),(1129,1085494518957400233),(1130,1917111),(1131,76473524289237686672859340),(1132,1139544312227045589),(1133,119311374639250),(1134,1139544860908757149),(1135,108202698242195238399959087),(1136,13893189767),(1138,3800425643785433899033),(1139,69521204589670402503540930),(1140,837768498281513018),(1141,132506990280809),(1142,1058472370632253645),(1143,391843957598208031),(1144,136904298954967),(1145,76473561160204537420161218),(1146,1121523315976634537),(1147,851278747542053002),(1148,9335174031210683621561),(1149,9298276039463032750258),(1150,1121529913046130869),(1151,1040450275608510671),(1152,1067478468093370536),(1153,1121530463808970968),(1156,355825057190371354),(1157,1044962122311000233),(1159,128656753656006),(1160,9335151511563212128460),(1161,139102986313901),(1162,8892393559566422908984),(1163,1139545411805782232),(1164,1139540462862344379),(1165,76171292834334579537576138),(1166,194076217974844),(1167,708176662587380121594640662619),(1168,851275998628765834),(1169,70730646913613846516662466),(1170,132506923172013),(1171,1121529913046163637),(1172,1139544860908806301),(1173,157236269932573),(1174,1020159315771765876592269074488),(1175,103674724075314193145274424),(1176,5132066196407620016681475903127746),(1177,1139543212648267957),(1178,7637861874256401481862),(1179,1085489020795371696),(1180,1062978719844114637),(1182,76473450479740094625972418),(1183,972895731106177177),(1184,9335079443521531822237),(1185,235851754471512),(1186,9150666051479267508390),(1187,1085494518957662409),(1191,623996742166823858302160109778),(1192,1094504467595583690),(1193,1139544311555875029),(1194,1139544311555596466),(1195,127008761258150),(1196,157236001693727),(1197,3579082729848245280797),(1198,73450951463264434129584322),(1199,1040450275608019079),(1200,1089975025887764626),(1201,9335137998014275797193),(1202,1139543212648243401),(1203,76473450479738993033724076),(1204,1103514961828012178),(1205,11437373169657520111647),(1206,1139547611097555175),(1208,123709823836361),(1210,139104395591853),(1212,4464621029226359300121),(1213,7969961822627082592394),(1214,8560329705972183711912),(1215,1139544862318362829),(1216,571996609764109550677863374870),(1217,75264598474127207284015278),(1218,1504258906229694538),(1219,1085496717980852429),(1220,139104395583661),(1221,70126220951343373106135234),(1222,9187505488733100589209),(1223,8855256894083166642233),(1224,132506923630797),(1225,139104396075184),(1226,1139540462862344349),(1227,1139539913106481325),(1228,1139547609687875765),(1229,132506721919145),(1230,71032804572534009650282690),(1231,1612416766616059942),(1233,1139540462862180509),(1234,463924642386927654),(1236,9335174030111171870889),(1238,864788446912536744),(1239,463924642386993199),(1240,2398346975799809351702),(1241,75264487744115471537578184),(1243,463906499774046255),(1244,1121529911972421813),(1245,12483543070),(1246,1139544862318100653),(1247,9187573052624927908041),(1248,8670987639222433071242),(1249,842268797427597446),(1250,227052842377241),(1251,133057014775922),(1252,1139544861915488429),(1253,1089989871509561545),(1254,129207784562827),(1255,123160135016604),(1256,873796744135131270),(1257,1288079526777315350),(1258,86871888846983),(1260,8966135548799832473746),(1261,1974501),(1262,129206508961931),(1263,124806650757288),(1264,9187564043225576104141),(1265,8486470663288824971398),(1266,8523413684433464967302),(1267,127007485845639),(1268,1040450824827379878),(1269,1040455773166624934),(1270,69823878766432928203858114),(1271,69823804979453883109982342),(1272,9335151502765642449052),(1273,102264380407942),(1274,15033311322),(1275,128107534688406),(1276,1445686270402904102),(1277,127008760782983),(1278,1040450275608436886),(1279,8486511180284925698087),(1280,123709554942109),(1281,626467483757213892971438072002),(1282,136905372827849),(1283,129207784546474),(1284,927847083938684992),(1285,1080987069697228864),(1286,113262180835386),(1289,12617969311018801094687),(1291,1080987069697146934),(1292,1085496717980688557),(1293,1080987069696950302),(1294,123158188138560),(1296,16912728094),(1297,8855094756801476567119),(1298,113262180704314),(1299,13825949774),(1300,9298276039463032791218),(1301,1094503917571063974),(1302,8486466149785069477952),(1303,1094503917638443174),(1304,1860043827621675046),(1305,121510397894802),(1306,1139539913509134509),(1310,1139544310817661106),(1311,1139543212648366256),(1312,73450730012249808406995078),(1317,1139547611231781052),(1318,7600878270131204579382),(1321,8855473083357954695207),(1322,1121521114201645228),(1324,133605831221461),(1325,1657391190910009447),(1326,1094498968694874259),(1327,16241639454),(1328,1139547610761617589),(1329,15704768542),(1330,1053941280395296874),(1331,136905372410025),(1332,1026919682631098536),(1333,1139544862318485692),(1334,7896161342680993431751),(1335,8486430115490425069607),(1336,65289927305004256930644102),(1337,1139544311555645621),(1338,3800421135787424473114),(1340,1441187618913443865),(1341,7932973744041330139274),(1342,9187311814154826997899),(1343,1094503917570834541),(1344,837769598330101899),(1346,9187406391946964574286),(1348,9150688561780017922200),(1349,123708548309145),(1350,128655343943704),(1352,1121530463808970936),(1353,139103321694361),(1354,1139539912234213546),(1355,1085496716705767594),(1356,14497276099),(1357,1094498968627724434),(1358,292766413452714010),(1359,1139543211708489904),(1360,14362820694),(1361,68010194465714654228742200),(1362,2398342472748662759446),(1363,139102986346675),(1365,1139547611231649980),(1366,8744783633163631526082),(1368,9187505493130475733149),(1369,76473450488747293545136322),(1370,9335174031210683621558),(1371,1139544311153205436),(1372,8671010164919097745602),(1375,626472924476817976968210743453),(1376,1139543212647915689),(1377,1139544311555612853),(1378,9335147005214604058805),(1379,1139543212648358057),(1380,128657223270486),(1381,72846377841457033391915177),(1382,113643491624268673533354039),(1383,16913006656),(1384,9150404801458388541468),(1385,1982589),(1386,1135043453593067613),(1387,157783073046566),(1388,211692274780987414),(1389,175926222970921),(1390,108202661326189092844003375),(1393,138550679789622),(1394,194071923007543),(1395,3210026235790281293849),(1396,75264635291046463315312792),(1397,1139547609419391129),(1398,9335174031210079502548),(1399,71335294353922738880110792),(1400,534854176828936406932898627730),(1402,188572083085343),(1403,133056612122702),(1404,136905372827817),(1406,1080949679992332315),(1407,8892393622247847755963),(1408,20605062336577204562979010959798190108),(1409,1085497268139008167),(1410,963870381855465495),(1412,1103507265045233832),(1413,6863008500583537827867),(1414,129205704016046),(1415,132506654736553),(1416,25841342079002),(1417,129206509101195),(1418,1080966171660509242),(1419,139104597156028),(1421,1121529912375025817),(1422,9150512902143969075257),(1424,1121530463137374361),(1426,139104395698349),(1427,8523413675636834746439),(1428,626468692683038006252437831874),(1430,1026919682966642856),(1431,1049464069583937707),(1433,1139535513248047272),(1434,16644915320),(1435,15705358438),(1436,8966144558197707735208),(1437,15436062822),(1438,626472924513693461712236642456),(1439,1982650),(1440,12483493912),(1441,16241590296),(1442,98967590600794),(1443,9150512885652569923662),(1444,9150422813660022513722),(1445,1094503917571096749),(1447,5132066197314019215469570044534936),(1448,1058470170803527819),(1449,8892384612848831684784),(1450,1094498966211584147),(1451,15436562534),(1452,139103321718941),(1453,9150593984536695742522),(1454,13208765039629923311714),(1455,103908211286054),(1456,16107651184),(1457,16107626608),(1458,1053969321230524623),(1459,626466576952150699860255367362),(1460,12886425664),(1462,626468390451578603943856038082),(1464,14362599510),(1465,614090803558053607940425924746),(1467,72846488039967586714583065),(1468,616567893005251421378190950552),(1469,616566985868164853188513087682),(1470,133603750527158),(1471,8670843515787013144710),(1472,9335137998015013961932),(1473,9150449851754151936057),(1474,69520318997307479908802582),(1475,118761685377159),(1476,292764214429425686),(1477,35737819144217),(1482,74962293182703810289180872),(1483,1085496717645291693),(1484,15033172027),(1486,8412683683695116361863),(1487,1441288232415461441),(1488,73450582442805770187129014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3821eac42d0ab5 0x225c23043f789de 0x100e23583310926 0xd1a26dc7d7068d) (w 0x8c16c44ed8566 0x1f1c44583a285b3 0xe741d0861907a6 0x1f1a1d1c469023a)) (q (w 0xdac2bb848f07fe 0xe8e234811d0746 0x123606e87530919 0x176432585b10dc1) (w 0x155e5c3857c8a1b 0x2a722adc11515e1 0xc4438340b7816e 0x167604c86108abf))) (q (q (w 0x3822f6c9f70811 0x137c05146119136 0x4ec41944df84ea 0x5f402a802f003a) (w 0x134c07080df02fe 0x1322309c1bb09de 0x5f402a801d005e 0x1da407080df02fe)) (q (w 0x11d4481462f89ca 0x17bc0ba88b88c6b 0x4f609e83ce8e1b 0x149413a861304e5) (w 0x184e1f78acc879f 0x48c38cc0811021 0x1d7428d88528ea7 0x24b23b6c4e909ca)))) (q (q (q (w 0x97432d47778a36 0x6fc18788788f27 0x12141db84af0656 0x147c291875d0aa2) (w 0x6fe101827509be 0x3fe23384fb01fd 0xd0c26f81b700a6 0x97432d807715ce)) (q (w 0x1f344978b3f0952 0x1ccc2d582310406 0xdd41bb84bd0dce 0xc9425583591106) (w 0x1aec38a82a90672 0xc4438383370df2 0x1cb442a877280a7 0x14e19c833700a6))) (q (q (w 0x1b9a0dbc0750f6d 0x1aec1ac835b1572 0xcae1f282fc864b 0xce623b81cb0922) (w 0xdd627484cd12d5 0x1c1c1bbc96d10c9 0x119e38a86bb1116 0x8a413c80d704a1)) (q (w 0x17241de82f7103e 0xce41bb87070f8e 0xb942178a950836 0x1aec38a84670546) (w 0x10bc1b2889c81af 0xf2435d87150836 0x2b42b440d781ae 0x97403889cb0cb6))))) (q (q (q (q (w 0x11e40e581cf0c22 0x10a4502893d0976 0x53443286bb0e2a 0x25041d287070752) (w 0x18ec12286bb0e2a 0x14fc1a141cf82b6 0x1e3c1a242f78626 0x25404885fa8673)) (q (w 0x119e26d80dc86ef 0xaa44c883f907a1 0x2b2c3d644af8546 0x137e57a834689b7) (w 0x190a27dc2f105d5 0x5bc53445fb8ea6 0x1d4e24981c91156 0x1e3e4158a03121d))) (q (q (w 0x281415785ef11d9 0x10d41ff89228f53 0x264c22488b90896 0xb6402447bb9056) (w 0x1f26133803285b3 0xf9a125c2450495 0x18e45c147cb87ea 0x1f4e05c89088c73)) (q (w 0x1aca3ebca990d41 0x218c3e347ef8f02 0x3da407c3bb0966 0x10dc4d14815874a) (w 0x23d44d483ca9067 0xbea423c4010ff2 0x18023fdc0e10ff6 0x240c23b88470e1a)))) (q (q (q (w 0x10d43de80ce90a7 0x277c00a80110016 0x11dc429870d0bde 0xfd41f3884707b2) (w 0x149a067c9030c6a 0x11dc532849f893e 0x1254247843714ce 0x18d63fc87ad088a)) (q (w 0x299424fc7f1093d 0x10dc21489df0bfe 0x211e31a840113b6 0x29a4428849f0031) (w 0x54008800b0bfe 0x18d420089db13be 0xf2442887728033 0x2c94224816d1496))) (q (q (w 0x1bfa00cc8470032 0x21fc1308a7d00b6 0x27c4198825f0f76 0x1f1c21a84290886) (w 0x276c4cc8a611282 0x70408c863507fe 0x6423b84930392 0x16c214827e80b7)) (q (w 0x6423b84930396 0x25043e389f080b7 0x81402d8aab0806 0x11dc57584930392) (w 0x18d41ff84010032 0x6641580cf13b6 0x16e45e848d0cd5 0x15441db80e50669)))))) (q (q (q (q (q (w 0x1f1c36482710a46 0x26f425c82310726 0x124c1ff81ed041a 0x10dc365869d091e) (w 0x39614282bd0c02 0x199c57b815710a1 0x11a41e486d30946 0xa1415e860101ca)) (q (w 0x2e5c0b784be81cb 0x1a0a106c43710a2 0x396067801901ca 0x18c4de82430365) (w 0x117422f8aeb150a 0x39427c846916f2 0x108425841b38032 0x277c1218a2684ff))) (q (q (w 0x26a427c8a4b0396 0x394214827f0792 0x2bda072c0cf0032 0x6407283cd0366) (w 0x114c1a340cf819e 0x9fe59d87228367 0xd0a142cb1d0d05 0x76a03ac35f00ea)) (q (w 0x1f7c39f40db81b6 0x1a1412984b51256 0xca129c23101a2 0x37c2ec42bd84be) (w 0x1ee441f83bc866b 0xe661cc83b68807 0x1b2221c75b01bd 0x7240e6406d867a)))) (q (q (q (w 0xcf61f2848e839b 0xbea229c80d04e9 0x104c297807d056e 0x1394229862f01c2) (w 0x78440544138a66 0x42c0f78822891b 0x1a143fa8adb046e 0x1da428d86030dba)) (q (w 0x2d4263825502fe 0x15434f86031542 0x5fc28187e3066a 0x18b4286807d0246) (w 0x1562ec864b07b6 0x1f7c18888cb0db5 0x16ec12a86851046 0x2a8428681e100aa))) (q (q (w 0x48c1ed86df0d42 0x2a84130862d0c96 0x2d612a8aa080ab 0xcd637384a10db1) (w 0x1bac247c49b0db1 0x53453f8440893f 0x1da41f4817d07de 0x212c411851b0242)) (q (w 0xf1455a86e90fbe 0x1bac36c84a50dc6 0x154370864b091e 0x176436e83cf0ae6) (w 0x1a14301869f16e2 0x15619a80b50c5a 0xcd608c847705c1 0x156550825f00a9))))) (q (q (q (q (w 0x100a247c3370705 0x2b1c302440381e2 0x10a425d82410486 0x14361f78760898f) (w 0x180622286e90fbe 0x1a1426384650bde 0x10a455083c904aa 0xf2e02a86e50796)) (q (w 0x1802263c50d0889 0x1194342860508ee 0x15437284290976 0x11de55086050482) (w 0x11da1e5c3cb1159 0x1eb40ab814704aa 0x1b9445688511326 0x1c9c55083cb00aa))) (q (q (w 0x1f7c20084b48797 0xf2c02a86e503da 0x11943004477816a 0x90c21b89bd1496) (w 0x1a141e580550dca 0x1b62286caa1016a 0x17be21486e3094a 0x11a437487df098e)) (q (w 0xf2c02a86e508ca 0xc82300c0b50d0a 0x12ea030c33100c2 0x15437286010bde) (w 0x111c40b8ab28bdf 0x1fe42308145065e 0x5162348401096a 0x1b944cd82530db1)))) (q (q (q (w 0x9842ec83cb00aa 0x90430282450b76 0x2d42f7850d1542 0xfe42df86e084a7) (w 0x514374825307de 0x181423b82710a3e 0x17bc1188241044e 0x1a1412f862d0a1a)) (q (w 0x1b7c32586a1016a 0x2a841e580550dca 0xf045184055893e 0x128434340b58a36) (w 0x213c32a42538d2a 0xb4c3ed43cb8cba 0x14f2223c3010606 0x1982063c0c70192))) (q (q (w 0x19da064c67b03ea 0x392062c6f7018a 0xc9c0d240e5927a 0x1ea20d2c345068e) (w 0x98459f43278856 0x127e1ad891488ef 0x264a192c325076d 0x1436428896702da)) (q (w 0x5be25f816f0839 0x20ea2ddc4291329 0x1d3a2dfcb11043e 0x16fc2ecc21d044a) (w 0x18060c289668bdf 0x1ed2301cac11325 0x2e72302ca7900e6 0x12845a2462d8546))))))) (q (q (q (q (q (q (w 0x128443346358a4e 0x19c3ba87928c97 0xc41c880d30652 0x13d426c81530002) (w 0x5a409d84c50216 0x146c1398275046a 0x139c272854909c6 0x86449583cf02fe)) (q (w 0x185c3b9840f167e 0x171405c87130d72 0xe4c495878d0942 0x128439a83a50b8a) (w 0x11dc3d38a5e8003 0x196c3ba851b09ca 0x21a4217888080cf 0x180c4e340d39232))) (q (q (w 0x14c28589990c6a 0x265c1dd80d304a6 0x1c543b98b3f0f8e 0x17a2069c7350d76) (w 0x974033413b88ee 0x19e1be8b43167e 0x2c42194c25f0c75 0x2c421c8c5c50172)) (q (w 0xb9406b40018002 0x14c06982af0a16 0x1c543b9873500ce 0x2e400040538d76) (w 0xeec1d285c50df2 0x94c09d873500a6 0x2cfc1948b3f04aa 0x7d426a87a08003)))) (q (q (q (w 0x1cb4000855e80a7 0x1cd43b9893300cf 0x265c301852681a7 0x19c3b98735167e) (w 0x264c432406781a6 0x1dcc00087070e6a 0x192c0e7839081a7 0x1c1c37c8773167e)) (q (w 0x1cd40a680330002 0x94a06bc13b00ce 0xc9209dcb3f04aa 0x974399865b15ca) (w 0x2cfc32582f90032 0xe4c00087070df2 0x21441e4813b04d6 0x10a420f82f1127a))) (q (q (w 0x1c5435d873500ce 0x34c0ce80d70ee6 0x2cfc12f813b04d6 0x90412186348003) (w 0x2cfa033c735167e 0x95459f40d384be 0x244e18b3e81af 0x70406981b5001e)) (q (w 0x73e51f86f68277 0x4ee59f825d0275 0x74e3db81d30fe9 0xc96004800f0095) (w 0x27c2194c0f113e9 0xca455383370772 0x2e2c5a180a9015a 0x1284326813b0e6a))))) (q (q (q (q (w 0x25a44b08a5f0002 0x7c10481b5038a 0x1aba054c0d704a6 0xebc36c432983e6) (w 0x7d41f588ef0b0e 0x124442486fb0792 0x4cc2b9844107de 0x1bc405483cf0c12)) (q (w 0x181c35186ef0d4a 0x297c1948b430276 0x71408a81a10c9a 0x42508a6b0dee) (w 0x34c01980d704a6 0x10bc21281b5154e 0x8244b089690976 0x1f72054c7350ee6))) (q (q (w 0x1d9c24986fb03ea 0x2a4038801f013e 0x1dcc39a84bb085e 0x2d0c09d86a50de2) (w 0x12843268a5f0652 0x35c12981a10002 0xc94104896912c2 0x2a659f826101a6)) (q (w 0x2c14117856516fd 0x2c4430880b100e2 0x425086a50ee6 0x34c01980a904ba) (w 0x2c043db413b967e 0x7c2b28b051016 0x181c37780d10f86 0x8bc01b80cb0c9a)))) (q (q (q (w 0xde12e813b029a 0x128459f821915a6 0x94c52f80a90002 0xc1c171413b81ae) (w 0x1e1415b84b105f6 0x159437986090076 0x193458280810246 0x2cc297853104ba)) (q (w 0x7427280df005e 0x20ec2de851b00e2 0x91413987b70fea 0xf3c29d813b0462) (w 0x1dcc2078b3f0e6a 0x128430386a30dde 0x94c06980330002 0x19a00eca5f01ae))) (q (q (w 0xdc39a87730c06 0x94c59f821915a6 0x1bdc52f80a901ae 0xc9400084a1003a) (w 0x7659f826101a6 0x672017c3f1033d 0xaba01bc0d701a6 0x180c453819b172e)) (q (w 0x1a9437887730e6a 0x35c06980010942 0xc0c1f283c88153 0xcec05487ad15fe) (w 0xdc21484bf14d6 0x743b98735167e 0x180c39a403781ae 0xc417140a98ee6)))))) (q (q (q (q (q (w 0xbec18384530a62 0x2a40ce40318c5e 0xdc06b806701a6 0x19e10a814a806f) (w 0x2a61f783f1039d 0xc3400e83030961 0x744c986f6803b 0x425087730e6a)) (q (w 0x264c39a401d806e 0x2d7a059c0370ee6 0x94c06980330246 0x4250864d01ae) (w 0x11e40fa856e8277 0xde43cb414b8df6 0x1a94378814b1652 0x45437983c90dee))) (q (q (w 0x19c2b1899e833b 0xb3c01483cf0296 0x1dcc39a8115033a 0xdc30386a30dde) (w 0x1f045a1801d0562 0x297c06980330246 0x94c05986f708ee 0x1bcc09d864d01ae)) (q (w 0x2d12014c0010942 0x1d644044037946a 0x48c00e82b103ea 0x2cc37b80d30066) (w 0x128432680d704a6 0x10143d740678002 0x2bac01b8029042a 0x1dcc39a8b3f06e6)))) (q (q (q (w 0x48c3e08b430792 0x11dc52f80d30066 0x1bec32680d704a6 0x425086f300ce) (w 0xa458288108053 0x128432686f30246 0x297c06980330002 0x14cc018402988ee)) (q (w 0x221a018c2750a36 0xb143cf8b050366 0x183429f80310962 0x1dcc20782750a36) (w 0x11dc52f86070d46 0x1bdc00e82b10c9a 0x94c00084a10166 0xf6c069803301ae))) (q (q (w 0x2cc44f40318052 0x18d201bc0010942 0x1f1c575863f132e 0x1dcc39a8b3f06fe) (w 0x7cc5a186a50de2 0x94c01881f50df6 0x4250864d01ae 0xa401b84b10576)) (q (w 0x2cc37b89f5003a 0x610480010942 0x16aa00ec08109bd 0xfdc2b94029892e) (w 0xde0a68ad88063 0x1a72033cb990cd9 0x191c55840b39056 0x35e3e586b681a7))))) (q (q (q (q (w 0x4ee1ae80770689 0xefc1de86310f8d 0x24c1ab414b93b6 0x22ca0cec2c5063e) (w 0x67e0828109052e 0x1d3a0d9c195161d 0x27e413a41b58462 0x296c2088566838b)) (q (w 0x8261ad83b6839f 0x94e17c83650031 0x14a15bc0811015 0xf5c48040538342) (w 0xb8e1f88760859f 0xc1e33084a70d21 0x2a8a192c3131199 0x244c224437988ca))) (q (q (w 0xebe234845c8723 0x235a067c1a3019d 0x2a644bd43b98552 0xf5e15588f28793) (w 0x102a125c2550495 0x2a64473440593b6 0xf9e1f3898a8823 0x2e5223bca991571)) (q (w 0x45c26d44798546 0x128615584ae892f 0x2002072c1a301c9 0x1f2c44644af800e) (w 0x2961bf80a48963 0x203a069c65301a5 0xd840df44db87b2 0x1ee23f807a837f)))) (q (q (q (w 0x18b21ebc29f07ad 0xaac23c44df854e 0x11e62bb87528557 0x2dea250c29f0941) (w 0x45c0a244e38f96 0x5162d88032822f 0x3fa273cae30cad 0x75c0dc832d00a2)) (q (w 0x1dc0fc88410146 0x151c28984e106be 0xf3207fc53f0af6 0x24bc1a144e187fa) (w 0x14be13088048a4f 0x2012298caf51425 0xd6c3b5454984aa 0x1a9425286b28abf))) (q (q (w 0x90c12089de8acb 0xbd421c822e8adf 0x15bc25e8a4b00c2 0x1fe445583cd07ea) (w 0x1cac3b987f108d2 0x2cd42c3c805067e 0x14c432e45ab86b2 0xc4c29788d50bd6)) (q (w 0x14bc53145318b56 0x12f417a8a4a8b63 0xfec2b782af0b8b 0x4ca2f4c46907fa) (w 0x58c08b83eb000e 0x97c3d5843905a6 0x18417a822f055e 0xcfc46a84bd1496)))))))) (q (q (q (q (q (q (q (w 0x161c19785e908d2 0xa5c3f887e9079a 0x58e3b9872b100a 0x151c29282710e39) (w 0x15bc10a81e10686 0x12d40f681630462 0x1fa41e6832f0bd2 0x16ac29887f10b0e)) (q (w 0x23543b982970626 0x1524297833f0e56 0x1ec459a4163900a 0x58e3b9872b02c6) (w 0x173221cc8391021 0x204276453190ae 0x161e2b784bc89db 0x7d429782b714c5))) (q (q (w 0x152438e88d50bca 0x7d42f245ab82c6 0xc24367461791aa 0x185c22185b08c5b) (w 0x170425285bc8c5f 0x18d623288688b83 0x201431dc2550e39 0x15ba317c62f0c97)) (q (w 0x196e1e688050f12 0x196c55583a913e1 0x12d41a4836506d6 0xa641e685e90ff2) (w 0x2cd43f884690f62 0x1cac51e862f100a 0x23542d580550fd2 0x94c170462f8ee6)))) (q (q (q (w 0xa643d5808f05ea 0x1fc42348aab1496 0x16ac02a87e90e56 0x954117877311aa) (w 0xb86402862f0162 0x196e4f789fb0fed 0xb8459a861708a5 0x9540a680330e3a)) (q (w 0x18bc058822f04be 0x115447f40b1900a 0x121459b835913de 0x11a459a8617039e) (w 0x16ac02a877308ca 0x146c3b488d50bca 0x148440c851f0eba 0x201411f871d04e6))) (q (q (w 0x2c411880330e56 0xf3416284ae85c3 0x16ac02a82e108be 0x1bd4003877311aa) (w 0x17041308a630172 0x1cac40280b1048a 0xae41e842e18c5e 0x1c9408b84af058a)) (q (w 0x440098a3d05c2 0x23542d580550fd2 0x2c412182410ee6 0x45e40282610e56) (w 0x23542f289b7166d 0x2c411f871d0462 0x27b2170c72b100a 0x204c22283eb086a))))) (q (q (q (q (w 0x1fa451e82e107f2 0x23543b985ab00aa 0x48c20942e18e56 0x9cc0e987f50a36) (w 0x1a8c37a81170d9e 0x98453180b90c0e 0x23542f2862f0b56 0x1c7412285c10462)) (q (w 0x1cac40280b1047e 0x74c20941178066 0x12d20e9c2730a36 0x7b40fa8b350bd2) (w 0x12d2209c8050ee6 0x208a2f4c5e90f12 0x155c18146178242 0xfac1f7848706b2))) (q (q (w 0x104c2f48b350c2e 0x74c367879f0cb6 0x1543f48a3d166e 0x23542f287730b56) (w 0x1a9437a86a30c0e 0x98453180b9168a 0x18bc12285c1022e 0x147c3ae82410486)) (q (w 0x201411f871d04e6 0x2c411880330e56 0xf343f88b34822f 0x206408b83db039e) (w 0x9cc28d85210ed2 0x8c446a85e50ee6 0x1bd4019823f0e3a 0x17041308a630172)))) (q (q (q (w 0x1cac40280b1048a 0xb8439241178c5e 0x2e43528b45022e 0x90c317826114c6) (w 0x2c412285c10482 0x97c019872b100a 0x4a41f940b1900a 0x1bd40a88686822f)) (q (w 0x73e21e804e82a3 0x10ac2248b2f0889 0x1cc32641d3940e 0x2c0c1f4423f8b3e) (w 0x18d438e42e187f2 0x104e3f187a687d7 0x1a6221ec7a502fd 0x2a040b045578936))) (q (q (w 0x17a63cd887a8b83 0x185e18f81b108c5 0x2aac43b81770bfd 0x1d2c2c8462f8fe2) (w 0x17aa2c8c7050e12 0x32432045318a62 0x1a4c0fa872e8193 0x231c2f546358cb2)) (q (w 0x74c5c046918bc6 0x2aac0bb887683a7 0x1a56254866082ef 0x166c36a8b4712f1) (w 0x1c2a34ec6cd0da2 0x20ba350c6ed0936 0x1ace13f81230b96 0x2cda35cc47111b9)))))) (q (q (q (q (q (w 0x1aee090812313d6 0xcfc3eb8b6706a1 0x1ddc1f588408d93 0x17940fc872b0af6) (w 0x201400080b1035a 0x75c03985b087d7 0xd640d083eb0c1a 0x17941b6837103f2)) (q (w 0x201400080b1035a 0x1cac23d836b166a 0x2db404743eb8aca 0x141c39580010aca) (w 0xfae28383eb0776 0x11ee091861d105d 0x9c428d860d03aa 0x5540198b3503ea))) (q (q (w 0x251c38e823104be 0xabc43484bd1222 0x159418d845908b6 0x6b42f2872b0342) (w 0x141c40280010162 0x24fc0708a6282ab 0x1f8c2bd883706e2 0x6b42f285110c1a)) (q (w 0xafc1e6845d08ca 0xd4416a87f9166a 0x2c4395835300e2 0xfac1198001100a) (w 0x17940fa863a8a23 0x201400080b1035a 0x16c428881d68b63 0x68416a87f9166a)))) (q (q (q (w 0xd4c03881ad0bca 0x2c4395815506a2 0x12f20aac001100a 0x554157846f044e) (w 0x2014058872b0aca 0x2c20aac5070002 0x2cda288c805044e 0x76c287877f1012)) (q (w 0x104412f80330d76 0x1c40d685e50342 0x2c41a882b106a6 0x18b2208c001100a) (w 0x10d439284110f0a 0x2cd422c845705e6 0x144455584bd097e 0x2c439581550546))) (q (q (w 0x5561f582330002 0x10461e6845b11fd 0x23a22cc25f1009 0x144600081550ec6) (w 0x141c2b28803055d 0x554047841112a6 0x16c600080b10e56 0x75403881ed0155)) (q (w 0xca41b8874303b6 0x1b40208a6301f2 0x16c417883a90602 0x95438e8511020e) (w 0x1cac0d881a10aca 0x2c40d685e50352 0x404783eb100a 0x1060aa84590066))))) (q (q (q (q (w 0x104402086bb0579 0x6b42f28155011e 0x10640280010162 0xf3422b8b1705a1) (w 0x89c12f80330d76 0x2c40d685e50e56 0x1c92055c8050002 0xdc41848767086a)) (q (w 0x89c53184bf0652 0x6842b2872b04c2 0x405881ad0bca 0xfac1198507100a) (w 0x2ac367808f0082 0x201400082550e3a 0x6b423d85e48157 0x3e640280010162))) (q (q (w 0x7cc59a837306e1 0x68438e81c503ea 0x405881ad0bca 0x9540558041100a) (w 0xb3c2114041900a 0x25c420240ab8836 0x195404085e282ab 0x2a343158ac8835b)) (q (w 0xe041b783070e06 0xe8c3fc81ed127a 0xe4c00084b50346 0xffc15382a3053a) (w 0x61c03f429d8ae2 0xf4c12987db152e 0x29ac0b984290346 0x11a408e808f126e)))) (q (q (q (w 0x1fc300885080ff 0x29ac08e893702e6 0x201417c80cf08d2 0x42b8829d011e) (w 0x3c0ee87b080ff 0xbe420f84fb04f6 0x15dc06784f908f2 0x7762348a6b0852)) (q (w 0x11840b0800f11b5 0x221420f81c3030a 0x5cc1e989410fb6 0x77419b893715da) (w 0xa74402842914d6 0x15c4234811d0346 0x19c203fc07f0002 0x15820e1c6f10952))) (q (q (w 0x7761f783df1286 0x48c1098359096a 0x277c44c8b570782 0x2ad421085e10066) (w 0xe4c12b8259048e 0x1f1c376880500fe 0x4234811d0386 0x10245628ab4848f)) (q (w 0x94214ec115039a 0x4740e18941048e 0x1fc402829d08d2 0xd644ad42478002) (w 0x27243f98b691132 0x1bb42de82470f56 0x201403f83930952 0x4740e187c71282))))))) (q (q (q (q (q (q (w 0x91e25b800108d2 0xd6425a891d076d 0x1fcc5b488990812 0x11a408987ab1392) (w 0x772167c8050002 0xd645ab83c10246 0x10842f08033096a 0x96410988ab156a)) (q (w 0xb3c12888e904ae 0x12dc14e82470cda 0x201403f83930462 0x4740e187c71282) (w 0x1e5a0eec00108d2 0x27c419b8331116a 0x70c4a087c703ba 0x11a408e807f100a))) (q (q (w 0x7044ef41dd8002 0xd1a0e0c3af0f62 0xacc03b83dd0ffe 0x145c0478a271542) (w 0x17845a083c1082a 0x1fc10282110842 0x7741fd8b5707de 0x201421881c10626)) (q (w 0x1fe455844d0002 0x10c444587f909f2 0x11a408e8805139e 0x77415382a30002) (w 0x11320e0c0011496 0xa9c1c08aeb042a 0x2afc03f87f8840b 0x11a408e81dd054e)))) (q (q (q (w 0x292c0e088050862 0x1d5c5b4407f8002 0x1dfc56e803304b2 0xacc1a285470a86) (w 0xbf42f08a2700ee 0x18641e0841514aa 0xd64169836f1542 0x2d5c1028b4100fe)) (q (w 0x20140f688f90862 0x47452581c1157e 0xa9c152800108d2 0xbdc230407f83ba) (w 0x216c13881a10a36 0x2d042f08b6900ee 0x11a4226820b0426 0x72c0f682310002))) (q (q (w 0x93c1d641c1896e 0xdec1b78aa10382 0xa9415183590702 0x70603f81dd054e) (w 0x18cc02d80811541 0x178407680a51376 0x16e4e780010502 0x16c13285e91375)) (q (w 0xec4138851b09ca 0x93c12489cf16d2 0x1fe445582d5089a 0x4740f681cb0382) (w 0x774153800108d2 0x16e03f84b70462 0x12d403fc2d709f1 0x16e00081dd00b6))))) (q (q (q (q (w 0x26ca052c88b0929 0x127433240ed866e 0x16c2b841c18d86 0x49e236812680b7) (w 0x2aa0e5c1230e8d 0x6641ef4127824e 0x2d5c2f080770246 0x1ec20ccc1a11682)) (q (w 0x9c40d0851b05ee 0x17845b4807715ce 0x7b4109820b1682 0x26341ac8aab0462) (w 0x10bc45583651542 0x11a408e8877100a 0x15c402d87d50002 0x9644d88b6883bb))) (q (q (w 0x6642f0803300ee 0xfbc5508aab0462 0x1ec40d083c107fa 0xb5c157832f1682) (w 0x222c0ee8b4f096a 0x10bc455898d06ca 0x11a408e8877100a 0x15c402d87d50002)) (q (w 0x2da40db89ba8333 0x2d040cc825704ca 0x22ac4c683651542 0x47455582310faa) (w 0x21dc402842f08d2 0x47602d80010ae2 0x7240e6807f0539 0x2014214811d089a)))) (q (q (q (w 0x5dc43b8aab0faa 0x16e000805b0ae2 0xd045098a4d0359 0x1fe1a085d70686) (w 0xc243668a5b0da9 0x19ec25486fa823b 0x544f9419980b6 0x12fa0d6c0110016)) (q (w 0x250415781b7886a 0x7760ae83ca839b 0x5d4102ca4b0001 0x1074307420b82e6) (w 0x23c25d86c908aa 0x46c54c87c70002 0xe840b6817302ea 0x131c0cc42139226))) (q (q (w 0x8bc05681ed16d2 0x244ea801f00da 0x39c22b80f71002 0xb543a4830310a2) (w 0x2cc26d8445080a 0x11941d282f9077e 0x237c321406d8976 0x14d4330855d04ba)) (q (w 0x19e444782fb0952 0x1a1c342868f0d06 0x9260fa84c6848f 0x14c2138c7210caa) (w 0xa0631c8a8b0fa6 0xa04263883907c1 0x101402a82710566 0x29d2138c44507de)))))) (q (q (q (q (q (w 0x16cc55086730172 0x195a138c27104ba 0x1ca412e84c703ea 0xb6c16f841f0cea) (w 0x131c12e8ad08503 0xa0413885c70b6e 0x12a401984bb08ca 0x19ac05b85da84e3)) (q (w 0x19342cf825d1516 0x16f426381f50406 0x97414240b78df6 0x9c436a84c7144e) (w 0x10141f78247016e 0x12ec23283a5088a 0x7944f240b78066 0xa5c149880708c6))) (q (q (w 0x2dc26d8299001a 0x64c08c806d0976 0x244c0b6817302ea 0x16da036c2130416) (w 0x154c33580b90176 0x2ee1fd87c6816f 0x2c20bac4691155 0x29e42d6420b8342)) (q (w 0x236424b42138d2e 0x2c2c32642478852 0xa060ba844c84e3 0x13bc2a089d3068d) (w 0x163214ec53b0a6a 0x15f2153c5eb06be 0x1d8c3c283030076 0x1e5c15c899c859f)))) (q (q (q (w 0x33c23b83030602 0x2452040cf85f2 0x1dcc0d480b085a3 0x5be218816e85a7) (w 0x1132154c2a9064d 0x13e40ba85770392 0xd9c1a941c99556 0xf244ab42df8636)) (q (w 0xbde1e282bf09fa 0xa8419988cf14e1 0xe9c55b42a18636 0xc9e12f89e4860f) (w 0x210a19bc7ad0d25 0x108c32180330782 0x1274330825d04be 0x174449584e90aba))) (q (q (w 0x16e4343835301c6 0x1a641dd88930662 0x10a444182af0bbe 0x1a04346841f0856) (w 0x1a3c18082fd0562 0x2be44d640e38f0a 0x105c2058449031e 0x106c2148ace8683)) (q (w 0x1e14180868d0682 0x20fc44440e381c6 0x264c301819a8683 0xdbe1308b6886cf) (w 0x17445b4825d0bf5 0x28ac347868506de 0x1a521bdc0210046 0xca1c0c64304ba))))) (q (q (q (q (w 0xe3c233437b86f6 0xa7417d82dd071f 0x19e413186430102 0x1a141bd80470d06) (w 0x28ac00d85f90d16 0xdbc2e880210046 0x97c5b4401b8d0e 0xe043fe8596808f)) (q (w 0x174434780470066 0x7c319868706de 0x840118a2b0036 0x11c1b7804c8043) (w 0x10ec49e8692809b 0x2b3c340868d0622 0xd540108689009a 0x6e011801f0036))) (q (q (w 0xcda010c25d00b5 0x2ab2011c3ef07e2 0x15ac34b88f101da 0x38c349886b0562) (w 0xbe434786810d1a 0xae4435404d884a 0x155a026c2f9009a 0x13434487950852)) (q (w 0xec424841f0782 0x1a1c00d804b0eaa 0x5dc0e4403b808e 0x10a449c8b80808f) (w 0x243c45f8a2a809b 0x13f415740e38576 0x95c1b340ed91a2 0xb7600f88308393)))) (q (q (q (w 0x270219bc4690b89 0x198c1e7436785ca 0x5f410f80fd0cde 0x13bc06f84d30fd6) (w 0x19b207ec3b70aaa 0x17aa1b7c5dd0bde 0x1544104867b0b7e 0x17aa1bdc17d0a06)) (q (w 0x173a1c0c67b0bb2 0xd6c3f580fd043a 0x235207ec37b0702 0x98c0e4421d85ca) (w 0x3f20e4c25d0ae2 0x1b4489836f0726 0x167455081c91326 0xcc470821d127a))) (q (q (w 0x98c2b881c316d2 0x3412b826504ba 0x1b646a80010042 0xfbc1f8830516ad) (w 0x3f60cc806d16c2 0x726101835f0ebd 0xb6420381490ab5 0xeec1ce87c701c6)) (q (w 0x2d04353831701e2 0x98c55082650392 0x840068009103a 0x95c5b4819900da) (w 0x87416e800101fa 0xc44033402191c2 0x9740368b610042 0x8412e85708043))))))))) (q (q (q (q (q (q (q (q (w 0x446181c28043 0x8601083d307b2 0x1b62cf849b0b5d 0x2b42a080751681) (w 0x4840f1818109fe 0x3b4189805912ae 0x8742318aa1055e 0x5c5a583c5033a)) (q (w 0x6640d780b10fd2 0x16612e82651376 0x7ac5b081ed05c5 0x1645ab813712ea) (w 0x5b43d5846508de 0x98c01981610226 0x6bc0cc8b690ae2 0x53412e802104ae))) (q (q (w 0x97401089f30002 0x84132893480b3 0x11540da84ba80eb 0x4844d240ad8ae2) (w 0x29c40081eb0562 0x194238806f0d4e 0x33405b80ad08c2 0xcc03388d9074a)) (q (w 0x994131807b1376 0x6643f480170042 0xf042b8825716d2 0x6bc05883c516ae) (w 0x6bc058841504ba 0x1f341018b4080cb 0x11941dd8359062e 0x12fc25c80670462)))) (q (q (q (w 0x87420a806500f6 0x1fa400b83c500ea 0x844f981af0162 0x15c412b8b690332) (w 0x15b45ab406584ba 0x1be0cc835901da 0xeec033811700f5 0x10c45b0801500de)) (q (w 0x214423284b3084a 0x117c20e8a071586 0x2c40cc857100ca 0x27cc00b81af0fd2) (w 0x4010825d00b2 0x544e688d4802b 0x2d843c1856a80b3 0xe420f84250852))) (q (q (w 0xba42b8819913ba 0xf0400a803996ae 0x23540008059078a 0x21b41a3401584ba) (w 0x2a8422e83130882 0x27ac15883f307de 0x4a45158807145e 0x1c41e28ac5035a)) (q (w 0x109400081c3002a 0x23542148b610862 0x296a02cc25d0ae2 0x2d5c13289bb0062) (w 0x10942148b6100b2 0x15c40cc801500e2 0xe2018c8d504ba 0x2144f98a9b0782))))) (q (q (q (q (w 0x2da455081c91682 0x8400a81e704ae 0x2d5c1f8800111aa 0x2dda01cc25d0332) (w 0xe45a08b610406 0x27cc04980851542 0x66400a80211192 0xc412e825716d2)) (q (w 0x27445aa403991aa 0xf144a882e913e6 0x235401887810072 0x5412e80210002) (w 0x86254867a802b 0xc64f2834f13b1 0x1f6a01cc8f110b1 0xbf41678b6509fa))) (q (q (w 0x58202cc08f058a 0x10ac1ea8449030e 0xd42032ca9705ca 0xf945d0406f867a) (w 0x1741ab407586a2 0x17622e846107ca 0xd4403a83e50c2d 0x1c2202ec05d0916)) (q (w 0x1d632785a10ee2 0x12fa03dc2b31541 0x109a042c243086e 0x7e40ec409385de) (w 0x2b606a80de814f 0x33627485410671 0x248206ac1470b09 0x207c20f88c9031e)))) (q (q (q (w 0x16bc3e3842f097e 0xb94180859f0936 0x168c2cc888306d2 0x12642d340e38b36) (w 0x99440040fd8b5e 0x38e0718040822f 0x10ac0aa4137861a 0xdac09b85a90556)) (q (w 0x4de2d185991106 0x5b4534885f00d9 0xfe421585a30fe6 0x10ac22480011322) (w 0x4dc2d185991106 0x51c3e3806c828f 0x51e2d1859906d2 0xbd40aac95d0001))) (q (q (w 0xd244a741878b32 0x168c25580290af2 0x4dc1b1836906d6 0x18e43e64029828e) (w 0x58413182590b2e 0x8c40b782e70452 0xf14232841b0fe6 0x142c1eb842f097e)) (q (w 0xd8c1ac80290b5e 0x38c17c8137030e 0x1664441836b0b5a 0xa602083690b46) (w 0x2d02071c2c5059d 0x2ec3fc413784c2 0xa41dd40bb808e 0xe9407b85de8053)))))) (q (q (q (q (q (w 0x16642d1806d0742 0x954014c029026e 0x22841c241379682 0x20a3c42912ca) (w 0xcdc00041879456 0x6762108000831f 0x6be14c82950629 0x1c0438283f100e9)) (q (w 0x2c2203ac70913fe 0x1cc09b41b587b2 0x7262318000826f 0x8e20f1c3130782) (w 0x20f3c4f10a2a 0x23c43b41eb8f62 0x4de09b85688407 0x24058879d0ee5))) (q (q (w 0xb44000421d801e 0xaae1d0878e8473 0x2be2068149015d 0x5264a784731169) (w 0x1b5a167c7f30001 0x69c00042d18936 0x6a60d48000834f 0x20d5c1ab0001)) (q (w 0x11c400042d988da 0xbbe22f800085c7 0x2182c45d0001 0xf14000431588c2) (w 0xce63ce8000866f 0x219ec4570001 0x1154000436988b6 0xdee234800086df)))) (q (q (q (w 0x21c0c46f0001 0xc7c000431b8636 0xe762358000863f 0x20d8c1b10001) (w 0x21dc00043a18a56 0xea646c8000874f 0x21d8c3b90001 0x254c00043b9929e)) (q (w 0xf263b28000878b 0x21e9c8a50001 0x26fc00043338666 0xf864c1800087ab) (w 0x21f2c9510001 0x15e400043f38c32 0x10263c58000880f 0x2205c91b0001))) (q (q (w 0x29640004411924e 0x108627e8000883b 0x2213ca290001 0x23ec00044358fe2) (w 0xb36166800088ab 0x222bc9550001 0x26e40004459896a 0x11764ec800088b7)) (q (w 0x222fca730001 0x13e400044619556 0x119e562800088c7 0x2234cac30001) (w 0x2a6c000446b91fa 0x11be55a800088db 0x2238c4b10001 0x22d400044738c7a))))) (q (q (q (q (w 0x11e65a7800088ef 0x223dc8a30001 0x28f4000449794ba 0x12c635f80008933) (w 0x2047c08f0001 0x2df400044b58a52 0x136e59c8000896f 0x2191c3230001)) (q (w 0x1fe400043af875e 0xe8e1d1800089df 0x2278ca2f0001 0x113c000419f833e) (w 0x13e63f48000889f 0x20bbc1770001 0xa04000444d889a 0x91e12380008503))) (q (q (w 0x227ec6b90001 0x5d400045078c5e 0x142e30b800082eb 0x2093c1270001) (w 0xc1c000405980b2 0xbde17b8000860f 0x2076c0ed0001 0xc4000401b8036)) (q (w 0x11e02380008063 0x2150c2a10001 0x17400042df85be 0xee01d800080bb) (w 0x205dc0bb0001 0x80c00043c7878e 0x144658d80008407 0x662000c1490001)))) (q (q (q (w 0x4da0a4c5e103ea 0x4f422040f581ea 0x191c3298402827b 0x194c1be83408a2b) (w 0x30c06f43418c8e 0x22c41c6852686fb 0x95432186390eda 0x190424d865f074a)) (q (w 0x19742e681e10952 0x5760ae80550b26 0x19340ae82610bc1 0x197c12585c882bb) (w 0x220c1de83eb0936 0xeec32686470ca6 0x92c1d285ca8497 0x5760ae864d0bc2))) (q (q (w 0xe9449484650909 0x178428f865f0eba 0x190c31c82750936 0xd6432e864d0d8a) (w 0x2ac450083410497 0x3ae323865301d6 0xeea1a0c1ed1015 0xdae1b5838d811e)) (q (w 0x191c329840302b9 0x1e1c5ac865e82bb 0x3c412583ba8a2f 0x1e1c32f83a50a2e) (w 0x92c1df451780b6 0x1752069c51501a6 0x188c11d424b874a 0x1edc0ff81fb02d2))))))) (q (q (q (q (q (q (w 0x23c40f0880b0c22 0x57412f86210496 0x173406885f10ca2 0x190c28b821901d6) (w 0x34c078859301e6 0x1c741248b3481a7 0x65c596885101d7 0xb8c1ec84650892)) (q (w 0x17fc078c37b05c2 0x7241ec82e305c2 0x8140b98a9e81e7 0x65e21b815d82ee) (w 0x7ee2af830b0509 0x7ec34487e5098d 0x7fe21b839083f7 0x812125c437040d))) (q (q (w 0x157a142c24f086e 0x8cc38e805503ea 0xe941c981d10082 0x93c25d8465097e) (w 0x8ce1428b35086e 0x1414341801b0091 0x2da4344822f0616 0x7bc11d401b8492)) (q (w 0x9cc56d82750952 0xfbc1ef85630a4a 0x1bec3908839088a 0x6c38b861b0d2e) (w 0x214416783c1067a 0x64c59681cd0066 0x8cc20789930fde 0x44c08c81d10956)))) (q (q (q (w 0xa1406881670236 0x119425f83a5060e 0x81c21b824f0976 0x1dbc2e7401b886e) (w 0x16dc335866d0cd2 0x120a024c1d100aa 0x820e6c1f50efa 0xcc10c815103f6)) (q (w 0x8419580f08043 0x2e5c1c9824b0326 0x16402a844505e2 0x46c4e78205080a) (w 0x12ec19d83ad053e 0x10dc4ba8173097e 0x732010c1d10036 0x12fc33d817311d6))) (q (q (w 0x3aa02cc437010a 0x29aa078c24b086e 0x2e5c1d68381164a 0x8400d805901e2) (w 0xeb45cb871c80b3 0x90c25f84bb0676 0x6c21b80590cc2 0x10dc0ae80210496)) (q (w 0x8423282ec8043 0x1661d181768043 0x6645b48149098d 0x119410c824b03a2) (w 0x10dc4ba81730976 0x3241bc866081e3 0x10dc04284b90cf6 0x2114263408580b2))))) (q (q (q (q (w 0x19ec0648661164a 0x22442414151886e 0x1c7451a80230782 0x924011c68f0246) (w 0x54412184bb08ca 0x1f1c43189890066 0x46c21b80f1010a 0x92c0e8802100b2)) (q (w 0x14c405c80ac82bb 0x16e40ae883d1516 0xe4c00d82490d0e 0x54412184bb08ca) (w 0x3c408d80850f8e 0x744125802100b2 0x26dc39040ad886e 0x262401980ad0d2e))) (q (q (w 0x10dc08d87c710c6 0x84078808500b2 0x1a92010c1d10496 0x10dc0108059812e) (w 0x16621b80588043 0x119434b802316d1 0x1f1c43189890066 0x46c25f84bb00b2)) (q (w 0x10dc0108231040a 0x2d442840238496 0xfbc390883904ea 0x24943d684c7165a) (w 0x10dc08d81130232 0x2cd402980b0810b 0x1194011808501f2 0x1f1c43189890066)))) (q (q (q (w 0x46c25f84bb00b2 0x10dc0108231040a 0x1c4437d402383a2 0x14e0e881f515a2) (w 0x1a5c25481f703cd 0x14c34585f90d0e 0x6ec41e8a8b0a62 0x218c4c480330046)) (q (w 0x74425580590f8e 0x92c00d81670236 0x8411884bf040a 0x92c0754023886e) (w 0xcec1d68b9708ca 0x6c25f80230976 0x10dc0108231040a 0x8614381328037))) (q (q (w 0x1c00989ed13c9 0x8612b80208047 0x1fea029c4cf04e5 0x2b54384405985b6) (w 0x25e0fa826e810b 0x13e438d82270fcd 0x2b637881c30936 0x5402f82dd013d)) (q (w 0x12c12f85f6813f 0x17c00f86090952 0x7e04f834f0606 0x27c00f834f095d) (w 0x27c1a7801f0086 0x272021c265003f 0x12e021805f05ba 0x146401981230fa1)))))) (q (q (q (q (q (w 0x15f42c782670be6 0x17c14b807106ee 0xd2c00f80950086 0x27614b80e28087) (w 0x12c02182e90081 0x136a021c01f04b6 0xba4087810d0222 0x22c044805f052e)) (q (w 0x10e056801f0086 0x10e021852f003d 0x10c00f80e90601 0xd42021c433003f) (w 0x10043d7404b803e 0x22605682ae80bf 0x1d9a04fc0ad0f8d 0x2b440e40b5815a))) (q (q (w 0x3a605686aa81c7 0x222a075c0ad1105 0x2b418b40f1815a 0x43e05683b881f3) (w 0x2a008c0ad0021 0x2b41b2400b815a 0x46e05689308223 0x26320a8c0ad1279)) (q (w 0x2b4203415d815a 0x64e056894082e7 0xd320e1c0ad0bfd 0x2b42ba41cd815a) (w 0x7de056827a83cf 0x2bba0fdc0ad08e1 0x2b45344207815a 0x92605683d08467)))) (q (q (q (w 0xc8a125c0ad09b5 0x2b4201424f815a 0xa16056844684f7 0x392143c0ad1659) (w 0x2b459440e5815a 0x47e056811e852f 0x1132129c0ad04a5 0x2b4140429f815a)) (q (w 0xabe05685068503 0x2920d6c0ad0359 0x2b415440a5815a 0x33e05680ce8553) (w 0x3b20e9c0ad03a5 0x2b405d40ed815a 0x605680008177 0x8a155c0ad0555))) (q (q (w 0x1dc0534023815a 0x29e0408aa480ef 0x2b634f8081051d 0x1a8a04ec09d11fd) (w 0x44404e42dd894a 0x12a435142e193c2 0x97c24e866285db 0x264c0c282ce862f)) (q (w 0x1ac418b86c10852 0x261c076418585ba 0x6c4b34317866e 0x1ac419b849d0d82) (w 0xc8e10c818505ba 0x74a195c3170139 0x1a8c24d86c108be 0x198c144832b066e))))) (q (q (q (q (w 0xcee16e86b10646 0x48419989570111 0x7d4443896b0342 0x7ec33f89870d7a) (w 0xbec34d8255066e 0x151c2a185130a6e 0xcec34f8081051e 0xa2c0c283230cc6)) (q (w 0x1ac40e88289051a 0x9842e9418585ba 0x198a0c2c18503f7 0x6160c2828f85da) (w 0xbb6360849b0d45 0x26ba191c25f051d 0x1ab4313828b0522 0x616147825f030a))) (q (q (w 0xcee148828b1085 0xbec056809d0d35 0x14fc299828d0516 0x2b639e833b0d5a) (w 0x11bc17641fb83f6 0xa3616e86b103a2 0x7bc0f881690c49 0x134c2b3827504e6)) (q (w 0x1ab419d85630a4a 0xc2fe86a9051a 0x189c16e867f0432 0xa2c3ac88948007) (w 0x7d40c286b50522 0x57c5b984fa83df 0x18c11584c10ba6 0x1b0405682cf07ca)))) (q (q (q (w 0xd64212847705de 0x121c2208465095a 0x61435a82890906 0x7ea056c3370d7a) (w 0x6040a68a0701da 0x2b41f784f10242 0x14843b4875d1032 0xcdc13a851b0a3e)) (q (w 0x1af40fa81ef0d5a 0x1ac433f82890006 0x61a001c62705ba 0x95400140ad8256) (w 0xcdc32d4003851e 0xe19180028303 0x191412b85ef0cfd 0x198c19186270006))) (q (q (w 0x191413285d304ba 0xaac1dd40038006 0x21441438992830b 0x7be19b88d308ce) (w 0x4640d384270585 0x11c4bf81108233 0x208417541f186f6 0x71c11680ab140e)) (q (w 0x50c18281c908ba 0x27ec00480070792 0x71e0c38131066e 0x83a0fdc3370839) (w 0xef401a844902da 0xbdc0448173140e 0x7ec19087f7011e 0x341e48143038e)))))))) (q (q (q (q (q (q (w 0x1c004833713f6 0x222097c187025e 0x49c1ce848b0afe 0xcdc097840907f6) (w 0x4c400683c90286 0x24cc08f412f830e 0x1fdc076838c8263 0x62c0c884b7140e)) (q (w 0xcdc4f2818704be 0xc0c175416d825e 0x11740fd8320838f 0x11cc50381c7001e) (w 0x61c12f818b0322 0x5b4097833713ca 0xcdc0f281c882db 0x7941994191830e))) (q (q (w 0x71e0b68187066e 0x6440e381590641 0x61c19b8a0701da 0x566007801302da) (w 0xd420682a30815 0x69c23584690666 0x56401f83e50156 0xf240a183370026)) (q (w 0xbaa01ac16d030e 0xa8c12e89c1002a 0xf240a18337081a 0xd40c3816d025a) (w 0x122c0fb83ba8157 0x49c0f282ef0392 0x5660a1833707f6 0x7940f7811908a9)))) (q (q (q (w 0xcdc0ac80ab03d2 0xd40b683c9030e 0x281c08b82ea8157 0x4b401a80ab08e6) (w 0xcdc0c3812f02da 0x294218810e806b 0xb3c09481df036a 0xcdc503808912ae)) (q (w 0x245c29c810e814b 0x11b419080a508ba 0xafc17583f3001e 0xb3c04482bb05aa) (w 0xcdc50380ed08e6 0xeea052c0350526 0xd41498a0701da 0x29619b80a507a6))) (q (q (w 0xf4c259808f07e5 0x107404440ab8776 0x3b419b80ab0576 0x2ae01a8293085e) (w 0xeec08bc34914d9 0xea402781550546 0xcdc01a82930156 0xaec17280888233)) (q (w 0x122410941298526 0x13a4272875d0a36 0xfbc013813701c2 0x99c28b8a930c72) (w 0xd6412882631216 0x8c4114827911ee 0xef40e48465036a 0xe9c1dd816f10be))))) (q (q (q (q (w 0x55408c83d7097e 0xf9401f8129009e 0xa4c19b80ab0752 0xb32055c0a5006a) (w 0xc1408788f10916 0x2ac01a8337022e 0x55415181178776 0xa4c19b8129009e)) (q (w 0xcdc20e83e5006a 0x22417a8116809f 0x7ec02780350526 0x9740078160822f) (w 0x60c0da897d08da 0x102c22583f3027e 0xa8c4ab82d5057e 0x10640558035066e))) (q (q (w 0x7ec052804f02e2 0x9c0f08ad88233 0x23d41bf83bd01ce 0x974099811508fa) (w 0x4840c6803306ce 0xb2417a80ab029a 0xb141f98089139a 0x46408b8301066e)) (q (w 0x13c20c80350526 0x11f2073c1fb014a 0x251208ac11507fa 0xfcc1f48115049e) (w 0x45c4c382c501ce 0x5c40fd81190112 0xa4c05280ab009e 0x7c201ac337006a)))) (q (q (q (w 0x48c21e404f811e 0x105c1e28088814b 0xc7c08240ab885e 0x2d453d84df06a6) (w 0xae411c40e78546 0x179a08ac31f06ae 0x1a4c08a80910f82 0x97432c8a5304aa)) (q (w 0x16a417b815b0066 0x4560af86b701ce 0x294c01bc0370bcd 0xcc0388099012a) (w 0x45408282f702b6 0xda04ac6b702be 0x39c2d485e700e6 0xcc52986590d6e))) (q (q (w 0xde0af82f702b6 0x2164022c045104d 0x2541aa80eb006e 0x1adc0af81050582) (w 0xde12e82a3022a 0x256398808f097d 0xcc0a682311075 0x246404a869302b6)) (q (w 0xdc39880ab011e 0x29ec1a940958d6e 0xa5c1ac875106de 0x57c23283810ed6) (w 0x12ec382872f0d6e 0x18d425f8393013e 0x2ac12a8015040a 0x8c43a640998d6e)))))) (q (q (q (q (w 0x95452986930132 0xdc04a80150302 0x56c019814d0e62 0x11e42708458806f) (w 0xe5c1ca8878812b 0xe2c1c740998006 0xbba055c29d05f6 0x2c419b84f1106a)) (q (w 0x75c0ec81a10242 0x27f2073c4cd0eba 0x4563f6808901da 0x1784079830916c1) (w 0x125c23b8067144e 0xf94172831f0a16 0xf1408a8035085e 0x4c2079c041066e))) (q (q (w 0x5cc0c383f9041a 0x3cc08282cb0792 0xfc17282f10406 0xa8c2178a0707ca) (w 0xcdc3f683c5022a 0xeda08bc04101e7 0x1d742a88481010a 0x1a840bd84ff0a06)) (q (w 0x10440d482ef08ca 0xcc2b881570466 0xfbc1ac839f022e 0x61c09581210792) (w 0x257c0768a07029a 0xb2c01a83370fda 0xc7c150810e810b 0xd4a007c337001e)))) (q (q (q (w 0x1fb407681150636 0x10ac01a8858821f 0xfc1f289cd022b 0x2143f6800f020a) (w 0x3e19b810f140e 0xb9c3fb81150835 0xfe19b810f1092 0x62c09981130b81)) (q (w 0x1740e484f10356 0x41418f850b092e 0x2143f6800f007e 0x3cc19b810f140e) (w 0xfe1c483b6801f 0x11da026c04d1265 0x74a000c00105c6 0xc7c1a9404d809a))) (q (q (w 0x1cc202ec08706e6 0x18d4411408788c6 0x4d4398847b01e7 0x2d8c012844f010a) (w 0x1a4c12f80330242 0xd3c0e4410f84aa 0x113c00783370792 0x43c09c81330286)) (w 0x87cb6304be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117021915708014773),(1,67),(2,14499438098204019736582),(5,98967590600839),(7,1058472920454709362),(8,98967590600843),(10,1695927),(12,76473745654660274002067534),(13,139104395567159),(14,391858252256043039),(15,14161666199),(16,7121289984850552684678),(17,571996610391708740530277302411),(19,1058472916629209118),(20,1013428126544494616),(23,299615645461810701747874029590),(24,4685796232327918672648607372558470),(25,1425454),(26,129208120254578),(27,8855495619503067586672),(28,1121528263376298190),(29,581901339631788872761827516480),(31,1585320401255989275),(32,1917143),(33,972895730905194647),(34,118211392823431),(35,139104932823256),(36,554661821994100195746759786551),(37,972895730905170071),(38,1139543212648317134),(39,9335174030109829611714),(41,508966138500620348),(42,14362787926),(44,914274159763382294),(45,2039994),(46,136903627317395),(47,9187564034427402395801),(48,121510397894811),(50,8892389103253648261258),(51,15033909344),(54,16912678936),(55,75264635322574959376261330),(58,5030631862445970836595770831593519),(59,11437526309087280939033),(61,963872581751529543),(63,846820507706706249576388157522),(65,118477903405421912725274630),(66,8671010164364979265650),(67,1121528263107608688),(68,116561924391106),(71,14832820430),(73,307042076882518938999410982946),(74,626472924144758580237777051800),(75,1441218405574606903),(76,307044495029306098179413598260),(78,127008090284239),(79,1139534415615557826),(82,463901001343295514),(83,26296534919090934823247901),(84,76473228853040000707387482),(85,3357699278018126798870),(86,1058472919314014343),(87,614090803631881119930512515220),(88,1917106),(89,1597518),(90,977399330331181209),(91,837756402578743323),(93,9335174024612942643394),(98,1080966172666748955),(99,8855279414832968810608),(100,9150449853955188408377),(102,10589363421503380185110),(103,626472924181616040139476713614),(105,123707273224246),(106,127006882013353),(107,136904701403248),(109,2029367048982220718102),(113,1013428127551553686),(114,76473745654670719161221198),(115,15533198908101577072662),(116,968386083359498375),(117,1013429227600052418),(118,1058472920589369538),(120,1121520016837673154),(121,614090802119094935114110853158),(122,8301904116411758010391),(124,1013429226861772953),(126,138554169819160),(127,849264348114804446113095409689),(129,614090803558139176332473483398),(130,873792345753075846),(131,873796743799586950),(132,124804368777350),(133,14905419600110310195234),(134,873791246241448070),(135,72544220114969130140229744),(136,1121515618656944322),(141,626472924366164548418442690754),(142,111230326025547615587631201),(143,98967590600871),(147,1121525514999775400),(155,1013393482733314071),(157,12618009843414642122777),(158,7464223873909382567510261274869794),(162,783682963702538262),(163,76473708761182572614697112),(164,102266795728953),(165,9335137992516180656288),(168,9335137998014409965762),(169,10994736881380184383498),(174,1121515617918664857),(177,128654806810711),(178,1053944579064422538),(185,9150666053678626570438),(186,139104932790441),(187,139104932823213),(192,8671010164368804855982),(194,9335106470618532085967),(195,129208120033446),(199,139104932700348),(201,1139532215182966941),(203,139104932995245),(204,1523832),(206,1139547610694828214),(207,6899906536317224304774),(209,139104932995265),(210,846853145309220564801958363154),(212,12550840499),(214,102266662387880),(215,129205704024239),(216,12550824083),(217,132506654728361),(219,1139543211641512124),(222,7626493056676983223126425174900802),(223,2454453846526653377813762602639382),(224,16913031354),(225,98968060395688),(226,292764765796057126),(228,15168323762),(229,1616848894766211114),(230,1139534413803561113),(231,76171182131347189663367340),(238,7626800098753644282063944331755574),(240,963870386419859479),(241,11946188883),(243,1121515618388508818),(245,139104932741298),(255,139104395952301),(258,139104932954300),(259,8707921672962383143112),(260,1585333595798208599),(261,1916979),(270,128655881101459),(281,98967590625448),(285,2515266397298923014271456770277404),(286,851266649557827642),(287,819738701105192983),(291,76473450479738444486033577),(292,76473708761179823499968706),(293,117659825176744),(297,626472924402972461026116124864),(310,2398346976348290105366),(312,837769589873172507),(317,123708078530713),(318,3800277004654618165270),(319,16913317990),(320,1139547609419382956),(322,121510599188622),(331,76473229078270016700874946),(333,74960116241692341310070841),(335,1139547607003398312),(339,9150296712869919252510),(340,75264524660117768198791362),(341,9335106470618532126927),(342,3800281511003024515097),(343,9335174021863827734696),(346,1468220762757849094),(347,391848905467682847),(350,1531950),(358,8671014676764995207368),(359,129758144553130),(360,138552290271310),(361,15705006261),(364,16712114357),(367,118211795427478),(368,9187564043225576104130),(369,16980549813),(375,16376414386),(383,65289927304997659861041304),(387,139102516641949),(394,16376283314),(395,8892389116448593273026),(396,194621209395299),(397,14430150867),(398,1117015867252736089),(399,14430134419),(400,117661972979858),(402,950307905725521942),(403,8523413684433800577158),(404,292764215704543257),(405,8892389116448459055298),(409,15168348338),(410,9335174029561348718773),(411,15772475619),(412,873801144060690566),(416,101709187899414),(436,15235440819),(437,136904298913998),(440,15704719384),(442,10588822942266880737311),(445,16980582645),(446,157236269932555),(448,16980549845),(454,123709555400910),(460,1585335794821455960),(462,16712114389),(464,1135043460707549394),(465,1139547611097473245),(467,139104932954332),(468,139104060448981),(469,76473708761182573486997692),(471,139104932872402),(472,1139542662825386197),(473,123709487841433),(481,1085494518286508233),(482,139103389278421),(483,139104060145845),(484,129208187412678),(485,931005871429744064899861381174),(486,15705358563),(487,130869909619371662761017375),(489,15168413909),(490,1121525515335426249),(491,1139544861915750605),(496,9187564045425673175214),(499,8560329705974532849870),(501,15705317591),(507,29058392086),(514,1117025214578606280),(516,1121530463406276790),(520,136904365793461),(521,235848935399449),(528,129208120189129),(538,139104932872370),(540,74961887138102021258993686),(541,129206509478086),(545,35737886253082),(551,115),(552,1819518576525467666),(553,35737886384170),(555,139103388999858),(556,139104932921528),(557,136903292051637),(558,1017928976990388370),(559,139103389049013),(560,139104932823228),(561,139104932790456),(566,124259176693906),(567,1139547610694869174),(569,129208120066218),(571,134156191064274),(582,64684246675877799494352927),(583,8265136759850902552728),(588,139102651064498),(591,72846488039973085749190712),(592,9335169526511544410281),(600,74962293205203111694647430),(602,127243907094936548807204902),(603,13087752374),(609,175929981149225),(610,14315123789751604543522),(612,15089733908562725388294),(613,76171182131329593450250374),(614,3449143),(616,409853407164358685),(618,20871389240),(619,3318025),(620,3318037),(625,75264524642109967430238414),(626,3383583),(627,138554170064950),(630,103366957998188231465033759),(631,139104932921560),(632,129208187412646),(633,436899197472727065),(634,3186987),(635,3318099),(637,121509860958346),(638,139102986346653),(640,3481903),(644,711649014735487006),(645,124259243876499),(646,9335137998015013798062),(648,136903694655641),(649,3547447),(652,1035908187906162790),(654,9335174030106943537182),(658,3547457),(664,9150449851754554531870),(667,3481935),(670,1080944184179867760),(671,3383639),(672,3449175),(674,3514711),(676,1917121),(677,1080977172749623354),(680,3514721),(686,3449191),(690,1917123),(691,1360143716006092842),(695,1139535512979595432),(696,2064570),(707,9335151504415446753448),(708,222109000089699),(709,1121530461929537689),(712,7626800101776549316084055187292256),(722,69518842983037269615321177),(725,15704932439),(733,9335137998014611202205),(740,1139539913106628796),(746,16912924726),(747,8486430102296889712670),(752,12483739702),(754,15704965174),(758,8855486620552029077654),(759,35738087710751),(761,819735405792378934),(769,139104396075177),(770,292766964819157017),(772,80273610948698),(773,1008886590141939808),(774,3383607),(776,25841342078998),(777,113647623771502378138214455),(778,131956429209654),(783,1135006073687965820),(788,544971292730974230),(792,1139543211440201929),(794,9150666030035837517881),(795,1080977172481187894),(796,1116998272919207993),(799,1121523315305160857),(805,1916992),(813,8523413693780991590574),(828,8486466157489234174016),(840,931005871429635980159749652510),(846,614090803521155593099473961025),(848,16913268832),(855,252231819058208793),(857,1135033562148757543),(902,136905372786861),(903,544992184123187247),(908,391843407305424927),(914,16108044400),(917,2064618),(920,16913399920),(924,1117015866715603057),(925,118761685925959),(926,3383655),(928,124833028122279330242093078),(930,1364647868610920486),(933,9150621011627119288416),(934,292766964282376230),(935,35738154688538),(941,19260776504),(942,3449209),(944,544999333566095416),(945,118761685901447),(948,3383599),(952,4464580488031405129753),(956,28186255416),(957,544999332492353592),(959,3481959),(968,1008925627905581208),(972,1523819),(977,463906499505610799),(979,157233854013465),(982,139104396075240),(985,1139543212648317130),(987,35738154688534),(990,1121523315976560841),(991,963850593868234838),(992,292764214899236889),(994,1134987379708313724),(996,1302574),(997,136905372786883),(999,292764215704494102),(1004,396364600662286358),(1006,252231819058208790),(1008,9150593984536427307062),(1009,3514655),(1013,436899747295928380),(1014,14430003350),(1026,1917114),(1029,35737886253078),(1032,25841073643542),(1034,76472860120859546169360536),(1035,132505715417264),(1036,3481969),(1037,123615100291544634567647238),(1041,35737886384166),(1042,27649384504),(1044,118211392954503),(1046,1035877396009836583),(1047,1035927975893524519),(1049,1139543211641249949),(1051,13872496542762679066649),(1052,9150620988537844391975),(1053,35738154819626),(1061,175929981149239),(1062,131947905630287),(1063,13872496541113814548536),(1068,16107962574),(1069,2398346976349900914710),(1070,2066283061724846440470),(1072,111230510447942461341704295),(1080,15101296729),(1081,972895730905194646),(1082,1013428127551529110),(1091,11437373169657520209951),(1100,9187577558973267247304),(1102,1035947225669820618),(1111,3579078226246335963158),(1115,4464621029226359300152),(1117,226507516026905),(1120,1139539913509298381),(1123,13872496542763753201720),(1124,129758144356491),(1133,119311374639250),(1138,3800425643785433899033),(1140,837768498281513018),(1142,1058472370632253645),(1146,1121523315976634537),(1159,128656753656006),(1162,8892393559566422908984),(1167,708176662587380121594640662619),(1173,157236269932573),(1177,1139543212648267957),(1195,127008761258150),(1196,157236001693727),(1201,9335137998014275797193),(1202,1139543212648243401),(1205,11437373169657520111647),(1214,8560329705972183711912),(1215,1139544862318362829),(1216,571996609764109550677863374870),(1218,1504258906229694538),(1219,1085496717980852429),(1223,8855256894083166642233),(1225,139104396075184),(1243,463906499774046255),(1245,12483543070),(1248,8670987639222433071242),(1250,227052842377241),(1254,129207784562827),(1255,123160135016604),(1263,124806650757288),(1265,8486470663288824971398),(1266,8523413684433464967302),(1267,127007485845639),(1268,1040450824827379878),(1273,102264380407942),(1275,128107534688406),(1277,127008760782983),(1279,8486511180284925698087),(1283,129207784546474),(1284,927847083938684992),(1285,1080987069697228864),(1286,113262180835386),(1289,12617969311018801094687),(1291,1080987069697146934),(1292,1085496717980688557),(1293,1080987069696950302),(1294,123158188138560),(1296,16912728094),(1297,8855094756801476567119),(1298,113262180704314),(1299,13825949774),(1302,8486466149785069477952),(1305,121510397894802),(1306,1139539913509134509),(1321,8855473083357954695207),(1325,1657391190910009447),(1329,15704768542),(1331,136905372410025),(1333,1139544862318485692),(1335,8486430115490425069607),(1348,9150688561780017922200),(1352,1121530463808970936),(1354,1139539912234213546),(1355,1085496716705767594),(1356,14497276099),(1360,14362820694),(1382,113643491624268673533354039),(1383,16913006656),(1387,157783073046566),(1390,108202661326189092844003375),(1396,75264635291046463315312792),(1406,1080949679992332315),(1410,963870381855465495),(1414,129205704016046),(1416,25841342079002),(1417,129206509101195),(1418,1080966171660509242),(1424,1121530463137374361),(1427,8523413675636834746439),(1433,1139535513248047272),(1434,16644915320),(1438,626472924513693461712236642456),(1440,12483493912),(1442,98967590600794),(1444,9150422813660022513722),(1448,1058470170803527819),(1449,8892384612848831684784),(1451,15436562534),(1453,9150593984536695742522),(1454,13208765039629923311714),(1456,16107651184),(1457,16107626608),(1460,12886425664),(1474,69520318997307479908802582),(1476,292764214429425686),(1487,1441288232415461441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8c41228afd0e9d 0x1a4c13085e7045e 0x294c268411384aa 0x170c12f84730066) (w 0x179c08980c7007a 0x1cc437b803704c2 0xf65b1831f0a7a 0x31e0198a531045)) (q (w 0x95431a869304be 0xf45b1873103d6 0xf601e81c9066e 0x196434989b70e3d) (w 0x18142d4808d001e 0x95411885e70d26 0xcc01b822f04c2 0xf45b1865904be))) (q (q (w 0x44e1658186811b 0x3a452987c10b51 0x91412f85c90066 0x2d8c32c85e70196) (w 0x1a4c01e8009000e 0x44c130873104aa 0x23c046810f007a 0x32c12285c8822b)) (q (w 0x454160808904c2 0x1adc398808f0932 0x23401e8009000e 0x1f0402285e6800f) (w 0xcc0748a530b52 0x44c41482c7152a 0x2d8c32c810f007a 0x71201ec2550d26)))) (q (q (q (w 0x2a5407485a903e6 0xb1c019818114a6 0x95434986591052 0x44404340458342) (w 0x144c0ea81ed0c6a 0xbf415883e30ac6 0x97c1e0803314a6 0x11cc5a8871f152a)) (q (w 0x6c4022810705d2 0x1adc12a803d0342 0xdc5b186590e62 0xf14011403d8e4a) (w 0x97c1678337085e 0x1a4c0ce80f28047 0x2d8c011803314a6 0x9843ee85e6808b))) (q (q (w 0x18d2043c65900e2 0xfbc04381ed08b2 0x76c287877f07be 0xf041b489e300e2) (w 0x19640198a53008a 0x41c011871f0342 0x2d8c00381b10d6e 0xdc01e825f04aa)) (q (w 0x8e3988725089e 0x1a4c31a8b63018d 0x1cc45b1846104aa 0x89c01e825f011e) (w 0x1c94227803d000e 0x2140128112800f 0x113c0118007004b 0x24400740078e4a))))) (q (q (q (q (w 0xde09180768047 0xedc1cc81b90131 0x13943ae854d090a 0xf606e885d09d2) (w 0x1322003c00716c1 0xc00240458006 0x1de001881a800b 0xf3a042c0030379)) (q (w 0xc0df40878006 0xe604780388007 0x94a046c0d9016d 0xd7447240918346) (w 0x10ac46480648133 0x1a426c845080cb 0x6e40518051065a 0x1444e284dc80a3))) (q (q (w 0x1abc2098581106e 0x17b2028c36100e6 0x1172034c4ef02ea 0x62c1f640a3866e) (w 0x2de08481050526 0x2dc063c9c102c9 0x2de08282950212 0x42419340cb84ba)) (q (w 0x32c05b81050526 0x2a641b6809a816f 0x159408240cb8fda 0x37402b81a481e7) (w 0x142404080ab04fa 0x15143f184f704c2 0x1efc56e85890566 0x72c20782610196)))) (q (q (q (w 0x31c0cf85f301e6 0xcc2278109052a 0x53408280b70a32 0x15c281817a80af) (w 0x67c2f98123029a 0x31c01980b70a32 0x15e08282950212 0x126c36187b31445)) (q (w 0x182c30482950212 0x2cc08280f300ae 0x6bc2b24057820a 0x15e082805713e6) (w 0x20a028c8af00a1 0x1ac0444083800a 0x2ce19b897c80d7 0x442002c0050a59))) (q (q (w 0x10c43a40b7831e 0x31e21783a68087 0x78a065c1a10fb9 0x48c56e81db0342) (w 0x15ec289874081e7 0xcdc02641058b06 0xa5402b8422820f 0x7d40534017802e)) (q (w 0x15e32685bd0df6 0x29e32080490cf5 0x43e171824d14d5 0x2562089c1f5056d) (w 0x1142ac411586ea 0xb4436340458632 0xbe40838804822f 0xd440241198ae2)))))) (q (q (q (q (q (w 0x2040078aa08253 0x27c1dd412d80e2 0x4c608c8a26825f 0x4ce41984fd11d1) (w 0x199404e83171009 0x18c41e141358262 0x6cc09941398326 0x3e209fc6650272)) (q (w 0x8c415580f7036e 0x9b401a814b030a 0x20409f808d0092 0x5413486410192) (w 0x198433d81351542 0x4c422780d90cca 0x6245a940498952 0x27416283170606))) (q (q (w 0x126024857081ef 0x46402480150d8d 0x4c641d803281f3 0x2d1209ac4d5110d) (w 0x15c09c84fd0366 0x6c13480f71542 0x46436386a501b2 0x3e432686870cd6)) (q (w 0x12642c85710092 0x15e1ac809d16b5 0x12622781290091 0x153c01f40f7802a) (w 0x15c09680e7007a 0x19ec32080c90cda 0xd407b80490cde 0xf640284a9089e)))) (q (q (q (w 0x37428f821f012d 0x19ac096875b01ce 0x193440286fb03ea 0x2da422780f7007a) (w 0x255c03580ae807b 0xfe076833709e2 0x12613185ef0065 0x15e33d82090cd9)) (q (w 0x1ae0fa80e70ef1 0x24a057c1f50885 0x7f41008a5b02d6 0x1d7443884868127) (w 0x3b61f8826f0a3e 0x91a07bc3110189 0x6540d640f98942 0x466134801b1326))) (q (q (w 0x36451280150c82 0x4a62b88805021e 0x19b41d280f90265 0x19942b888050252) (w 0x3de04680f70253 0x2182096c0151419 0x3b429082311032 0x66409680c904ea)) (q (w 0x15c41d2803d16ae 0x4a406280f70cda 0x98c09840c5811a 0x3b408c827081db) (w 0x15c440280d9021e 0x2d741aa40ed811a 0x121c2ac83590632 0x1f439e875d00ee))))) (q (q (q (q (w 0x216c28d851f00e2 0x1241388149012e 0x113c07686f707e2 0xf45ab81990f32) (w 0x181c112821f0446 0x52442d40778952 0x1dc0248271160a 0x3142548223043e)) (q (w 0xf74047807a80ef 0x1eb44b283ef0776 0xc2c33683a90492 0xf0406f84e90aba) (w 0x19cc3328429009a 0x5600a8667100a 0x15cc28d809304e5 0x37c043844309ca))) (q (q (w 0x5433b82630066 0x19f433d85f50cde 0x190200ac7990ce6 0x1dc00a867b015e) (w 0x258c2024015807a 0x1eb416a840480f7 0x41424340978852 0x1240a48442815f)) (q (w 0x1ea00ac077002a 0x12ac2b840498852 0x180c4ef4015802a 0x2d4439808880ef) (w 0x2da2062c2df00f7 0xb940714015802a 0x84424840e38602 0x11d404440ed85b2)))) (q (q (q (w 0x31c088804681ef 0x4661fd80888223 0x113c094c0350a91 0x1524083884c825b) (w 0x1bb4363849d0dfa 0x41c58a41318952 0x19b433385490ae2 0x47a096c12d0262)) (q (w 0x95c2f0411f8256 0x4ce1ce858a8263 0xd1209cc9590261 0x3342a089fb164e) (w 0xcdc12c813909d2 0x4b412b835b0a92 0x1bb2066c1310102 0x12a437d80cd0252))) (q (q (w 0x28a066caa1089e 0xfc01080090642 0x230412c850d060e 0x15242b880ef066e) (w 0x29c24d8b41047a 0x36413583b509e6 0x19945508257025a 0x19b2010c0cd0cd6)) (q (w 0x113c06680210252 0xcac21081728043 0x27412b8549096e 0x16c0968021058a) (w 0xfe3e582e08043 0x36c06e822115ad 0x1160808044813b 0xfc4053c74502f5))))))) (q (q (q (q (q (q (w 0x2d5c5b08199105e 0x2d5a066c07d008a 0x88c11280cd04fa 0x128c20780c1017a) (w 0x53c02240bd8952 0x157428083df02f6 0x11606f84e909d6 0x2d840cc882f07e2)) (q (w 0x103c03c807d16ae 0xcc05e84a90946 0x95c010854904b2 0x276417809c8183) (w 0x152412b80bd0182 0x12a401082590066 0xd5205ec2570c2a 0x23c2dd4097812e))) (q (q (w 0x2c14046c571011a 0x54404b40c184ae 0x2c1404bc05b0ae2 0x1c406080cd80ca) (w 0x1782060c02104ae 0x8412b8b5704fa 0x88c11280c10066 0x2a2060cb0d0952)) (q (w 0x10a425f804504ee 0x23c417807d00f2 0x2d5c2f085710332 0x129c254802104ae) (w 0x12a412b8b050946 0x1960328096808b 0x95c03880cd0089 0x1782022c4a90042)))) (q (q (q (w 0x8412b84a9013a 0x3040198b0d008a 0x11605e854904b2 0x1f403c80050569) (w 0xf0405340058102 0x1ec54a88c1029a 0x19dc1f886650ae2 0xcc091805b0cf6)) (q (w 0xb7c010867304b2 0x20455080730b2a 0x1c412b80450c82 0x1e6022866d0a96) (w 0xae405a804b00f5 0x7e4028404b8112 0x14633d85951692 0x1ee46083c50095))) (q (q (w 0x2d6c1a1838700ad 0xf7c1e0807b1542 0xfdc2a385550ac6 0x1994335857100a2) (w 0xcc091805b0cda 0x19b403c854b0ce6 0x16c33d867707e2 0x19cc12b864104b2)) (q (w 0x1462a48021008a 0x1c404080651541 0x11412b86410cca 0x48c408802100a2) (w 0x8433982590066 0x15e02282570c82 0x23412c80a50065 0x8433980811542))))) (q (q (q (q (w 0x15c02882570c82 0x9640a24033808a 0x84339803300a3 0x152402282570c82) (w 0x3d41d98aa08067 0x19040198081026e 0x19cc320805104ae 0xeca022c02104ae)) (q (w 0x1784582823f01ea 0x2ba028c03304ae 0x27c25e405783f2 0xefc55082790086) (w 0x231c1ac835f08ca 0x2d040fc8057020a 0x17840288033039a 0x12a4352857104ae))) (q (q (w 0x2d5c0cc83f1008a 0x289a010cb610042 0x865b08021061a 0xa640068013002d) (w 0x6b414183c6801b 0x6c07c814b1326 0x95c2f085710852 0x4e02d80210066)) (q (w 0x3e459983c70359 0x15c4214801b009a 0xcc12b80130bc2 0x702009c05b0042) (w 0x4c14c82950f66 0x26ea009c8050042 0x1dc2009c01304b6 0x424081401787e2)))) (q (q (q (w 0xce0bc819a8043 0x25f2022c17907c1 0x5e44f2405182f2 0x1960bc850c80af) (w 0xc203cc1790cb5 0x5e40c0403182f2 0x2360bc80b280fb 0x124a04bc3ff0111)) (q (w 0x26ea04ec3fb01ee 0x147a00ac013002a 0x1f2400a409f896a 0x29e0098b68814b) (w 0x6640528b570e1e 0x2a60478110814b 0x3a2052c05b0149 0x25c24a40af858e))) (q (q (w 0x260204bc15d0266 0x28c5a48595069e 0x3c01180710116 0x4c01e802703a2) (w 0x19ec052844f066e 0xf43e480268117 0x28e22780a50026 0x279c58980630219)) (q (w 0x1194028847705de 0x2b34242866707de 0x1545ad875d0612 0x19b413a808b0a3e) (w 0x9c33080c90cee 0x74425b8013007a 0x113c19b80a300ca 0x8c0184051814a)))))) (q (q (q (q (q (w 0x8e19b8025001e 0x71410d82210e99 0x1d7430984f08063 0x9d4018851f0242) (w 0x15405381f500ce 0xf401380a30046 0x744052844f0026 0x29401a819900a2)) (q (w 0x1252009c571089e 0x23d2011c15d013a 0x4a018c3fd07ce 0x109409e401380b6) (w 0x14615d8088807b 0x13a009c0131009 0xfe21f80d7007e 0x13e0888285019d))) (q (q (w 0x2272009c0130bc1 0x28cc0234063882a 0xaa4072406591b6 0x16c00a406785f2) (w 0x16e386851c802b 0x4e00a82650025 0x4a00ac065075d 0x954009408b8432)) (q (w 0x28e0d48012813b 0x4a052c2410025 0x57c00940a782ae 0x2d619c80128167) (w 0x4a05ec22f0025 0x22c0a940c1848a 0x33612e80128193 0x4a067c2bd0025)))) (q (q (q (w 0x8b400940d784c2 0x36e113801281b3 0x4a06ec2290025 0x90c00940df8362) (w 0x3a6208801281cb 0x4a077c45b0025 0x22c11d40f588be 0x4065a8801281ef)) (q (w 0x4a081c56f0025 0x28640094105946a 0x22e04580fe8213 0x4a07fc2d30025) (w 0x142c009410d8b0e 0x4e10e80128223 0x17ac39084ed0da9 0x15403f87e106b6))) (q (q (w 0x104009801480ff 0x1bec24d87368027 0x4e009872a802b 0x1962094c39d1131) (w 0xd6439d412d83ba 0x4ce48f86fa8263 0x29ba09bc5730125 0x33c0fa8823061a)) (q (w 0x17e10a805e8273 0x9ba079c0f3068d 0xcd209ec1fd046a 0x8c459e40a5814a) (w 0xdec40587b703da 0x2a40f08a0b1436 0x105c03080bc827f 0x85c25d80a301de))))) (q (q (q (q (w 0x118c0ba80470206 0x542030c19d06f6 0x2a4030813f0f22 0xf5c07840bd819a) (w 0x2a403080bd027f 0x15a054c37b019a 0x2f60678337057e 0x20640a2c11d0b21)) (q (w 0x9d428f85210eba 0x10bc04480bd1416 0x12fc2328381084a 0x5260038639097a) (w 0xcdc00781110135 0x14c08e874a8137 0x1d842d2877a80a7 0x109425c84650b22))) (q (q (w 0x8c4060813300a6 0x1394047814900a7 0x206428f875d0a36 0x26c50582750a42) (w 0x2a431c844f000e 0x11942128144823b 0x139402984bd097e 0x206428f875d0a36)) (q (w 0x18e450582750a42 0x2a408e8025011e 0x1f62029c44f000e 0x9c02b811d8562) (w 0x15422780cf066e 0x196452981148267 0x1d434e83090bce 0x61a0a2c6391416)))) (q (q (q (w 0x414005812b023a 0xcdc013813301ea 0x1540f0831d028a 0x2a422780cf00a6) (w 0x24cc0ff807680a7 0x26a03bc04d011e 0x264347409b804a 0x174434486830b2e)) (q (w 0x17ac045813a8133 0x16342ee85cd0bae 0x41c04c880b0956 0x14c03b805503c2) (w 0x14e0548639089e 0x1a3a045c44f0069 0x2662e88643055a 0xf5c23287a70d21))) (q (q (w 0x22c1ac80eb0796 0x147c3ae851b09ca 0x26404783bb04ea 0x18e4029808b0052) (w 0x12fa08ec0cf0152 0x10a407c804d0206 0x2a4047811d000e 0x2642cb404d80a6)) (q (w 0x26640582a6811f 0x179c2f188b70bd5 0x18e404780991016 0x26640a83ba811f) (w 0x7840478147077e 0x14c045804d00aa 0x13606680a9019e 0x6ec40c803d059d)))))))) (q (q (q (q (q (q (q (w 0x13ac07d814d02d2 0x38440886110f6e 0x263c01ec0cf07b6 0x7840138a0b091a) (w 0x112029c44f0136 0x33c23f805309c6 0x116227809b066e 0x13a2029c48d1415)) (q (w 0x190c34b895901ce 0xb32047c44f004e 0x4152800b07f2 0xc9419b81090742) (w 0xc7409980530017 0x9c02680450c72 0x113c04d81e100aa 0x9c405808e808b))) (q (q (w 0x22c0224053889e 0x165c0398b84808b 0x1b2047c5d10c86 0x126c11f409b80e6) (w 0x2a6405809b0cbe 0x2a42e687a30bc5 0x7cc03640a9819e 0x11404780a90baa)) (q (w 0x11606680cf009a 0x13cc343404d8082 0x1a240268055011f 0x1f3a054c5970ba2) (w 0x43415740e78416 0x2561bd809515d2 0x25407cc1ed04e9 0x3ec31c880a81f7)))) (q (q (q (w 0x38407f84e50a36 0x2a4022804103c2 0x3f40d0832881c3 0x13402a84e70b56) (w 0x386054804501c2 0x39a07dc0e70b19 0x173402680e783c2 0x11405480e10b1a)) (q (w 0x2a61058328809b 0xdc2070c0450c95 0x11407085e50152 0x16341f580e68153) (w 0x13405485d10b9a 0x11606b80cd008a 0xe8c4bf80f1008d 0xff4166404786f6))) (q (q (w 0x29c0e782330546 0x12d2026c33701d2 0x27fc38087090e96 0x40a054c0cf0c9e) (w 0x4fc03040e18c06 0xd8442740e786f6 0x160c02786390d2e 0x1a3c344807307ee)) (q (w 0x17442cb803b0c86 0x11406780cd00fa 0xd2421d81e6809f 0x1f400f831f00d2) (w 0xbfa034c0cf019a 0x1a40f580db016e 0xc440544069819a 0x1a45cf807d0a3e))))) (q (q (q (q (w 0x13c0678007019a 0x121a027c045000e 0xbc00f85830262 0x1cc07183f707e2) (w 0xec321868f0d2e 0x334067807d0ba2 0x3ac0218088805f 0x33c0be814d152a)) (q (w 0x12641b182fe8077 0x146c3b4803b0636 0x13c014802f04ea 0x33400380690c72) (w 0x23c3444029808a 0x154017c5d10b2e 0x3e422c403b819a 0xe0c2a382d70a4a))) (q (q (w 0x154189832f0686 0x13e1ac80cd03c2 0x7ac06d80630409 0x11bc0ce8061009e) (w 0xa401d8045019a 0x255c08f8056809f 0xccc08282970576 0x334067833708ae)) (q (w 0x7641c3882c80c3 0x15441a1812d076e 0x148c306853f0eba 0x2e7c02a851b0a3e) (w 0xc740f0805500ea 0x70c16480ac80c7 0x3d44e68105016a 0x18a030c33700c2)))) (q (q (q (w 0x33c01d804f0c72 0xa40228061019a 0x1a5c0918016809f 0x165c32186930d1e) (w 0x48c40585e2802f 0x18343ae812d03b2 0x78413a851b0a3e 0x5e02a8639002e)) (q (w 0x33c014804f01ce 0xa60228061019a 0x24410280dd152d 0x7c4fb404f8852) (w 0x10a420287ad0092 0x17aa00fc061009e 0x12621485dd093e 0x78402a802f1016))) (q (q (w 0x2640a5404f8c72 0x7c0338147009e 0xa602280cd0052 0x36c0c7404f8082) (w 0x1e44247811a80c7 0x85c0a0817513d2 0x29402280cd012a 0x3c4031816280cf)) (q (w 0x15423f80670176 0x18e01480cd009e 0x1972033c0cb0b55 0x164c32c864f0006) (w 0x3ea001c44f0ca2 0x154017800300ce 0x18c31c802903c2 0x243a001c0cd009e)))))) (q (q (q (q (q (w 0x6141c282a30576 0x11403180030762 0x192001c04f0052 0xf3421a83af01be) (w 0x5c02780030052 0x33402780cf0006 0x3bc53381c28007 0x33402a832503d6)) (q (w 0xd640cb837b1522 0x13c0f0801900b6 0x11400182f9019a 0x66027803a802f) (w 0xa400c880b14c5 0x13c00b863903c2 0x3540194019819a 0xc52017c2bb102e))) (q (q (w 0x2a2419784bd01b6 0x6140ff802f070a 0x33c00b80190556 0xc022804f0052) (w 0x2545338216802f 0x13c066804701d2 0xa400b83cd0006 0x1a3c09181148007)) (q (w 0x6631c85d10c86 0x17ac45d860d006d 0x202c2c685cd0bc6 0x33c0f080550032) (w 0x13c0668639002e 0x2e2403640038006 0x660018ace802f 0x3342ea809b002d)))) (q (q (q (w 0xc51080190006 0x15c19980508007 0x5e06680cf016a 0x61c05181430385) (w 0x24164846d0792 0x35c0014009802e 0x10c41024003813a 0x14440ba82810206)) (q (w 0xa9409440178006 0x17744ff88108033 0x158c26680f28053 0x25641fb84e90a8e) (w 0x33c341868f0cf2 0xd0404b402f8102 0x202c0fa84388067 0x9c0058132806f))) (q (q (w 0x49a005c055089e 0x18fc04484cb05ce 0xdcc1ea80250222 0xee22783370006) (w 0xc450381190119 0xe7401d80cf009a 0xc623783370812 0x724189801d0ba9)) (q (w 0x281c17e80d90562 0x1ef4103808905e6 0xe7401d80550062 0x9c19b846f0812) (w 0x1fac014401d889e 0x154067802f0102 0xe4c1028231142e 0x23b4063842f1436))))) (q (q (q (q (w 0x5c1ac837302ba 0xa600e8003033a 0x1c01483110d41 0x33c3598810805f) (w 0x28842ea80550102 0x7600e8029005e 0xcdc01281110995 0x1845674029889e)) (q (w 0xbe34486931412 0x8404480b3140d 0x9408883c5017a 0xf2010c44f066e) (w 0x9c040805303ea 0x285c0108055089e 0xc600e8061005e 0x196431a808100a5))) (q (q (w 0x7401080550062 0x45a010c44f004e 0x15c08082b100b2 0x1f4012802900e2) (w 0x113c19b80cf001e 0x20403580148053 0xbc010802900aa 0x175400e844f004e)) (q (w 0xe1c10440218042 0xa62a385551426 0x18a4017c439019d 0xee09c87388063) (w 0x1f8c1f1837d0009 0x159c27f85030aba 0x1c8430d88390df6 0x7d4229400585f2)))) (q (q (q (w 0xf0454a814d000a 0x1c401d807b018a 0x8400e80030062 0xba002c0cf143a) (w 0x15404086290102 0x740108005005f 0x4dc3db4005943a 0x12ac20780871016)) (q (w 0x197432885f1019e 0xf7c09280828063 0x2c442b180c3017e 0xc05080cf010e) (w 0x3141e08a95029a 0x17c4001833f00f6 0xee03886550ca2 0x160c10483950109))) (q (q (w 0x1f8418780870aaa 0x18dc018803b00aa 0x193432a865d07e2 0x142f886510c9e) (w 0x84067844f143a 0x27a002c4ab003a 0x9d4091803187e2 0x173429885e30bd6)) (q (w 0x8400e80050ba2 0x45402a4005819e 0x1c32c863514a6 0x9fa003c0cf0bce) (w 0x7d413a86b30062 0x175456780cf002a 0x740108007000a 0x3841024005819a))))))) (q (q (q (q (q (q (w 0x41a003c429033a 0x204055401d80c2 0x1a0c03b8055145a 0x1400e86870c86) (w 0xd6c1fb80288043 0x8400f80550102 0x190c34486970d0e 0x2aa010c005000e)) (q (w 0x1bec36a80810566 0x1dc02a865d0e42 0x1fa014c01d000e 0x14ec2a389850716) (w 0x1c03b8055010e 0x195432786510be2 0x44c32680cf0c92 0x7403b80550052))) (q (q (w 0x197441c87188053 0x25ac24f89fe8063 0x7d4425851b0c1a 0x59c07b403b8852) (w 0x1fac10081fd0536 0x12fc1c989150c06 0x12ac2da810f0182 0x19442f880070852)) (q (w 0xeac4e784be807b 0x3441cd87eb0462 0x193c00e8429007a 0x1c00f87e10c9a) (w 0x7c02a80310076 0x7406780210052 0x1da00ec005000e 0x14c40248055003e)))) (q (q (q (w 0x14003801d0ba2 0x1a841858116800f 0xba4304401d800e 0x10b454b841f015e) (w 0x7e0018b45014e 0x107c05782e90f89 0x187c053842d152e 0x17c02e801f0936)) (q (w 0x7e00183730a22 0x2040194021800a 0xc01080550552 0x1c0028acf003a) (w 0x1c51080070baa 0x14dc17d8116803b 0x13c409081db0a1e 0xb6c00881a107f2))) (q (q (w 0xd3c08080010392 0x1c402b84b10562 0x33c00780250222 0x622783370212) (w 0x1a8400a835b0015 0x15400e8007000a 0x1400080550102 0x1c2ea801d000e)) (q (w 0x261c4e680088003 0xcdc084800100f2 0x208a000c005019e 0x33c00a81f50d66) (w 0x1c56785d5000b 0x1c510801d0002 0x5c0ce4001819a 0xbd446484ca800f))))) (q (q (q (q (w 0xe41dd87630096 0xc1bf801900ba 0x1c6402a40098116 0x1c35980090017) (w 0x22c067800306fe 0x2c00f836a8013 0x22c06786b30012 0x1754001837f000e)) (q (w 0x4001837f000e 0x9ec26885b88013 0x1a1c0918003019e 0xd406786430d1e) (w 0xe32005c001089e 0xd4017800306da 0x2c0048001089e 0x107c01684fa801f))) (q (q (w 0x13d421480c9097e 0x53404984c50cb2 0x8dc0be82750986 0x146c139813d0462) (w 0x139432f88190a02 0x16d4495849b09d6 0x193432e80d30caa 0x33c00785f10ca2)) (q (w 0x42278035081e 0x4ba007c00b0012 0x46001836d0086 0x4402a8081006d) (w 0x462278035019e 0x4422780350009 0x4004800b001e 0x135c092802a800b)))) (q (q (q (w 0x804280810b02fe 0x110c2758237046a 0xc050892b0e9e 0x195432e86510be2) (w 0x34c2da80b9019e 0xd400580050c9a 0x16000844f0012 0x1e001837f000d)) (q (w 0x400385311045 0x9c2f181230ba2 0x33c00285cd089e 0x606680051442) (w 0x221c30688250c95 0x1bc0f580550342 0xfec04483d30662 0x57401184ef03da))) (q (q (w 0x5dc072820505ea 0x2941bd8b21053e 0x16000872b0006 0xfc00d8b210495) (w 0xc1fa80ed06f6 0xe00080050e56 0x400183cd0025 0x298a001c0010bca)) (q (w 0x4d2001c0030002 0x2c40fa80550342 0x192a002cb350082 0xc00080050002) (w 0x453180010bca 0x604e80d7019a 0x8565001a 0x0)))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1412,Z2691,Z3994⟩,⟨Z531,Z1644,(R (R Z3092 u59 59) u64 64),Z4066⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3540,Z4135⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2269,Z3863,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),(R u61 Z1465 61),(R Z2751 u125 125),Z4017⟩,⟨Z565,(R u98 Z1732 98),(R u63 (R u61 Z3136 61) 63),Z4082⟩,⟨Z917,(R Z2112 u109 109),Z3617,Z4156⟩,⟨Z1235,Z2369,Z3931,Z1235⟩⟩,⟨⟨Z341,Z1533,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4034⟩,⟨Z632,Z1781,(R Z3229 u128 128),Z4101⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3719,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),Z2488,Z3956,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u127 (R u95 Z1595 95) 127),(R (R Z2961 u123 123) u125 125),Z4050⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1867,Z3439,Z4118⟩,⟨Z1070,Z2242,Z3791,Z1070⟩,⟨Z1370,(R (R Z2619 u55 55) u59 59),Z3974,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1428,Z2696,(R Z3998 u109 109)⟩,⟨Z543,Z1659,(R Z3097 u64 64),Z4070⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2019 40),Z3561,Z4139⟩,⟨(R u95 Z1163 95),(R u61 Z2286 61),Z3875,(R u95 Z1163 95)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1475 95),Z2781,Z4021⟩,⟨(R Z612 u68 68),(R u98 Z1739 98),(R u63 (R u61 Z3140 61) 63),Z4087⟩,⟨Z952,(R u34 Z2126 34),Z3632,Z4160⟩,⟨Z1268,Z2375,Z3936,Z1268⟩⟩,⟨⟨Z346,Z1541,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4038⟩,⟨Z652,Z1791,Z3327,Z4105⟩,⟨(R u82 Z1011 82),Z2198,Z3741,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),Z2538,Z3962,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z484 u2 2),(R u95 Z1600 95),Z2992,Z4054⟩,⟨(R u95 Z767 95),Z1894,Z3463,Z4122⟩,⟨(R u18 Z1081 18),Z2254,Z3823,(R u18 Z1081 18)⟩,⟨(R u95 Z1384 95),(R (R Z2642 u119 119) u123 123),Z3978,(R u95 Z1384 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1436,(R u61 Z2709 61),Z4008⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),(R (R Z3119 u123 123) u128 128),Z4074⟩,⟨(R u82 Z903 82),(R u40 (R u8 Z2031 8) 40),Z3578,Z4146⟩,⟨(R u95 Z1172 95),(R Z2298 u47 47),Z3922,(R u95 Z1172 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1500,Z2788,Z4025⟩,⟨Z618,Z1746,(R u61 Z3184 61),Z4093⟩,⟨Z963,(R u98 Z2148 98),Z3670,Z4164⟩,⟨Z1280,(R Z2379 u109 109),Z3940,Z1280⟩⟩,⟨⟨(R u1 Z414 1),Z1547,(R u61 Z2919 61),Z4042⟩,⟨Z671,Z1796,Z3337,Z4110⟩,⟨Z1038,(R (R Z2217 u111 111) u123 123),Z3762,Z1038⟩,⟨Z1341,(R u34 (R u18 Z2561 18) 34),Z3966,Z1341⟩⟩,⟨⟨Z512,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2998,Z4058⟩,⟨Z816,(R u98 Z1936 98),Z3488,(R Z4126 u109 109)⟩,⟨(R u82 Z1109 82),Z2258,Z3830,(R u82 Z1109 82)⟩,⟨Z1399,Z2652,Z3983,Z1399⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1447,Z2736,Z4012⟩,⟨Z558,(R u98 (R u65 Z1695 65) 98),(R u63 (R u61 Z3126 61) 63),Z4078⟩,⟨(R u82 Z910 82),Z2089,Z3613,Z4150⟩,⟨Z1226,Z2332,Z3927,Z1226⟩⟩,⟨⟨(R u65 Z232 65),Z1522,Z2802,Z4030⟩,⟨Z622,Z1777,(R (R Z3224 u125 125) u128 128),Z4097⟩,⟨Z969,(R u98 Z2157 98),Z3686,Z969⟩,⟨(R u18 Z1297 18),Z2474,Z3946,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z441 65),(R u127 (R u95 Z1588 95) 127),Z2948,Z4046⟩,⟨Z724,(R (R Z1850 u68 68) u104 104),Z3418,(R Z4114 u109 109)⟩,⟨Z1059,Z2223,Z3774,Z1059⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3970,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z524,(R u95 Z1635 95),Z3013,Z4062⟩,⟨(R Z827 u72 72),Z1958,Z3496,(R Z4130 u109 109)⟩,⟨Z1129,Z2265,Z3854,Z1129⟩,⟨Z1404,Z2680,Z3987,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1413,Z2692,Z3995⟩,⟨Z536,Z1646,(R (R Z3093 u59 59) u64 64),Z4067⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3542,Z4136⟩,⟨Z1156,Z2271,Z3864,Z1156⟩⟩,⟨⟨(R u65 Z127 65),(R u61 Z1466 61),(R (R Z2752 u119 119) u125 125),Z4018⟩,⟨(R Z588 u16 16),(R u98 Z1735 98),(R u63 (R u61 Z3137 61) 63),(R Z4083 u109 109)⟩,⟨Z935,(R Z2115 u109 109),Z3618,Z4157⟩,⟨Z1248,Z2370,Z3933,Z1248⟩⟩,⟨⟨Z342,Z1535,Z2898,Z4035⟩,⟨Z633,Z1782,Z3317,Z4102⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3721,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2513,Z3957,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u127 (R u95 Z1597 95) 127),(R (R Z2964 u123 123) u125 125),Z4051⟩,⟨Z755,Z1877,Z3452,Z4119⟩,⟨Z1072,Z2250,Z3792,Z1072⟩,⟨(R u95 Z1372 95),(R (R Z2620 u55 55) u59 59),Z3975,(R u95 Z1372 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1429,Z2697,Z4000⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),Z3111,Z4071⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u8 Z2020 8) 40),Z3572,Z4140⟩,⟨(R u95 Z1166 95),(R u61 Z2293 61),Z3881,(R u95 Z1166 95)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1478,Z2782,Z4022⟩,⟨Z614,(R u98 Z1740 98),Z3177,Z4090⟩,⟨Z953,(R u34 Z2134 34),Z3639,Z4161⟩,⟨Z1271,(R Z2376 u109 109),Z3937,Z1271⟩⟩,⟨⟨(R Z347 u72 72),Z1542,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4039⟩,⟨(R Z666 u109 109),Z1792,Z3328,Z4107⟩,⟨(R Z1021 u68 68),Z2200,Z3756,(R Z1021 u68 68)⟩,⟨(R u82 Z1329 82),Z2539,Z3963,(R u82 Z1329 82)⟩⟩,⟨⟨Z498,Z1606,Z2994,(R Z4055 u109 109)⟩,⟨Z807,(R Z1900 u109 109),Z3464,Z4123⟩,⟨(R u18 Z1094 18),Z2255,Z3826,(R u18 Z1094 18)⟩,⟨(R Z1391 u123 123),(R (R Z2645 u119 119) u123 123),Z3979,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1438,(R u61 Z2720 61),Z4009⟩,⟨Z554,(R u98 (R u65 Z1689 65) 98),(R (R Z3120 u123 123) u128 128),Z4075⟩,⟨(R u82 Z906 82),Z2064,Z3579,Z4147⟩,⟨Z1212,Z2329,Z3923,Z1212⟩⟩,⟨⟨(R u65 Z221 65),Z1503,Z2789,Z4027⟩,⟨Z619,Z1763,Z3220,Z4094⟩,⟨Z964,(R u98 Z2151 98),Z3680,Z4165⟩,⟨Z1282,(R Z2380 u109 109),Z3943,Z1282⟩⟩,⟨⟨(R u1 Z415 1),Z1552,(R u61 Z2931 61),Z4043⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 Z1827 98),Z3339,Z4111⟩,⟨Z1048,(R (R Z2219 u111 111) u123 123),Z3763,Z1048⟩,⟨Z1349,(R u98 (R u82 Z2577 82) 98),Z3967,Z1349⟩⟩,⟨⟨Z518,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3001,Z4059⟩,⟨Z819,(R u98 Z1937 98),Z3491,(R Z4127 u109 109)⟩,⟨(R u82 Z1113 82),Z2259,Z3832,(R u82 Z1113 82)⟩,⟨Z1400,(R Z2671 u36 36),Z3984,Z1400⟩⟩⟩,⟨⟨⟨Z88,(R u61 Z1454 61),(R (R Z2747 u119 119) u125 125),Z4013⟩,⟨Z559,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u61 Z3127 61) 63),Z4079⟩,⟨(R u82 Z912 82),Z2093,Z3614,Z4152⟩,⟨(R Z1229 u72 72),Z2333,Z3928,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z233 65),Z1525,Z2804,Z4031⟩,⟨Z628,Z1778,(R (R Z3225 u125 125) u128 128),Z4098⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3688,(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3950,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u95 Z1589 95) 127),Z2958,Z4047⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1852,Z3424,Z4115⟩,⟨Z1064,Z2229,Z3784,Z1064⟩,⟨(R (R Z1367 u31 31) u59 59),Z2594,(R Z3971 u109 109),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z525,(R u95 Z1637 95),Z3015,Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3517,(R Z4131 u109 109)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2266,Z3858,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1406,Z2681,Z3988,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1424,Z2693,Z3996⟩,⟨Z541,Z1649,(R (R Z3094 u59 59) u64 64),Z4068⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2010 u111 111) u119 119),Z3543,Z4137⟩,⟨(R u95 Z1157 95),Z2273,Z3866,(R u95 Z1157 95)⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1467 61),Z2753,Z4019⟩,⟨Z597,(R u98 Z1736 98),(R u63 (R u61 Z3138 61) 63),(R Z4084 u109 109)⟩,⟨Z936,Z2117,Z3619,Z4158⟩,⟨Z1260,Z2371,Z3934,Z1260⟩⟩,⟨⟨Z344,Z1536,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4036⟩,⟨Z634,Z1789,Z3319,Z4103⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3722,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),Z2525,Z3958,(R u82 Z1322 82)⟩⟩,⟨⟨Z455,(R u127 (R u95 Z1598 95) 127),Z2965,Z4052⟩,⟨(R u95 Z756 95),Z1881,Z3460,Z4120⟩,⟨Z1075,Z2252,Z3800,Z1075⟩,⟨(R u95 Z1378 95),Z2623,Z3976,(R u95 Z1378 95)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1430,Z2699,Z4004⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),Z3112,Z4072⟩,⟨(R u82 Z901 82),(R u40 (R u8 Z2021 8) 40),Z3575,Z4142⟩,⟨Z1167,(R u61 Z2295 61),Z3919,Z1167⟩⟩,⟨⟨Z194,(R u95 Z1484 95),Z2783,Z4023⟩,⟨(R Z615 u68 68),(R u98 Z1742 98),(R u61 Z3182 61),Z4091⟩,⟨Z961,(R u34 Z2137 34),Z3644,Z4162⟩,⟨Z1274,(R Z2377 u109 109),Z3938,Z1274⟩⟩,⟨⟨(R Z350 u72 72),Z1545,(R (R Z2911 u104 104) u128 128),(R Z4040 u109 109)⟩,⟨(R Z667 u109 109),Z1794,Z3333,Z4108⟩,⟨Z1023,Z2205,Z3758,Z1023⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3964,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z510 u66 66),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2995,Z4056⟩,⟨Z810,(R Z1903 u109 109),Z3465,(R Z4124 u109 109)⟩,⟨(R u82 Z1103 82),Z2256,Z3828,(R u82 Z1103 82)⟩,⟨Z1394,(R (R Z2646 u119 119) u123 123),Z3980,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1440,Z2732,Z4010⟩,⟨Z556,(R u98 (R u65 Z1692 65) 98),(R (R Z3122 u123 123) u128 128),Z4076⟩,⟨(R u82 Z907 82),Z2065,Z3601,Z4148⟩,⟨Z1215,Z2330,Z3924,Z1215⟩⟩,⟨⟨(R u65 Z226 65),Z1512,Z2793,Z4028⟩,⟨Z620,(R Z1768 u36 36),Z3221,Z4095⟩,⟨Z965,(R u98 Z2152 98),Z3683,Z4166⟩,⟨Z1285,Z2435,Z3944,Z1285⟩⟩,⟨⟨(R u1 Z417 1),(R u127 (R u95 Z1583 95) 127),Z2946,Z4044⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z1828 98),Z3341,Z4112⟩,⟨Z1053,(R (R Z2221 u111 111) u123 123),Z3764,Z1053⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3968,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z519,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3003,Z4060⟩,⟨Z822,(R u98 Z1948 98),Z3493,(R Z4128 u109 109)⟩,⟨(R u82 Z1115 82),Z2261,Z3848,(R u82 Z1115 82)⟩,⟨Z1401,Z2678,Z3985,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u61 Z1456 61),(R (R Z2748 u119 119) u125 125),Z4014⟩,⟨Z562,(R u98 Z1730 98),(R u63 (R u61 Z3128 61) 63),Z4080⟩,⟨(R u82 Z914 82),Z2100,Z3615,Z4153⟩,⟨(R Z1232 u72 72),Z2367,Z3929,(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z238 65),Z1529,Z2805,Z4032⟩,⟨Z630,Z1779,(R (R Z3226 u125 125) u128 128),Z4099⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),Z3704,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z3951 u109 109),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u95 Z1592 95) 127),(R (R Z2959 u123 123) u125 125),Z4048⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1854,Z3432,Z4116⟩,⟨Z1065,Z2230,Z3787,Z1065⟩,⟨(R u95 Z1368 95),(R (R Z2615 u55 55) u59 59),Z3972,(R u95 Z1368 95)⟩⟩,⟨⟨Z529,(R u95 Z1640 95),Z3017,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3536,(R Z4132 u109 109)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2267,Z3860,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1407,Z2682,Z3989,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,Z2695,(R Z3997 u109 109)⟩,⟨Z542,(R Z1658 u128 128),(R (R Z3096 u59 59) u64 64),(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2014 40),Z3560,Z4138⟩,⟨Z1158,(R u61 Z2282 61),Z3868,Z1158⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1474 95),Z2778,Z4020⟩,⟨Z603,(R u98 Z1737 98),(R u63 (R u61 Z3139 61) 63),Z4086⟩,⟨Z950,(R u34 Z2119 34),Z3620,Z4159⟩,⟨Z1265,Z2374,Z3935,Z1265⟩⟩,⟨⟨Z345,Z1539,(R (R Z2907 u119 119) u128 128),Z4037⟩,⟨Z650,Z1790,Z3325,(R Z4104 u109 109)⟩,⟨(R u82 Z1009 82),(R (R Z2196 u47 47) u59 59),Z3724,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2537,Z3959,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z483 u2 2),(R u127 (R u95 Z1599 95) 127),Z2990,Z4053⟩,⟨(R u95 Z758 95),Z1888,Z3462,Z4121⟩,⟨Z1076,Z2253,Z3813,Z1076⟩,⟨(R u95 Z1379 95),(R (R Z2641 u119 119) u123 123),Z3977,(R u95 Z1379 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1433,Z2700,Z4006⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128),Z4073⟩,⟨(R u82 Z902 82),(R u40 Z2025 40),Z3577,Z4144⟩,⟨(R u95 Z1169 95),(R u61 Z2296 61),Z3921,(R u95 Z1169 95)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1498 u125 125),Z2787,(R Z4024 u109 109)⟩,⟨(R Z617 u68 68),(R u98 (R Z1745 u66 66) 98),(R u61 Z3183 61),Z4092⟩,⟨Z962,(R u98 Z2145 98),Z3651,Z4163⟩,⟨Z1277,(R Z2378 u109 109),Z3939,Z1277⟩⟩,⟨⟨(R Z351 u72 72),Z1546,Z2912,Z4041⟩,⟨(R Z668 u109 109),Z1795,Z3335,Z4109⟩,⟨Z1037,Z2211,Z3760,Z1037⟩,⟨(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),Z3965,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z511 u66 66),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2997,Z4057⟩,⟨Z815,(R u40 (R u34 Z1917 34) 40),Z3467,(R Z4125 u109 109)⟩,⟨(R u82 Z1107 82),Z2257,Z3829,(R u82 Z1107 82)⟩,⟨Z1395,Z2647,Z3982,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1441,Z2733,Z4011⟩,⟨Z557,(R u98 (R u65 Z1694 65) 98),(R u63 (R u61 Z3125 61) 63),Z4077⟩,⟨(R u82 Z909 82),Z2077,Z3602,Z4149⟩,⟨Z1223,Z2331,Z3925,Z1223⟩⟩,⟨⟨(R u65 Z231 65),Z1514,Z2794,Z4029⟩,⟨Z621,(R Z1770 u36 36),Z3223,Z4096⟩,⟨Z966,(R u98 Z2154 98),Z3684,Z4167⟩,⟨(R u18 Z1296 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3945,(R u18 Z1296 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1586 95) 127),Z2947,Z4045⟩,⟨Z711,(R u98 Z1839 98),Z3357,Z4113⟩,⟨Z1058,(R (R Z2222 u111 111) u123 123),Z3773,Z1058⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3969,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z522,(R u95 Z1634 95),Z3004,Z4061⟩,⟨(R Z824 u72 72),(R Z1955 u104 104),Z3495,(R Z4129 u109 109)⟩,⟨(R u82 Z1120 82),Z2262,Z3849,(R u82 Z1120 82)⟩,⟨Z1403,Z2679,Z3986,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u61 Z1457 61),(R (R Z2750 u119 119) u125 125),Z4016⟩,⟨Z564,(R u98 Z1731 98),(R u63 (R u61 Z3135 61) 63),Z4081⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3616,Z4154⟩,⟨(R Z1233 u72 72),Z2368,(R Z3930 u109 109),(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z239 65),Z1530,Z2859,Z4033⟩,⟨Z631,Z1780,(R (R Z3227 u125 125) u128 128),Z4100⟩,⟨(R u82 Z997 82),Z2170,Z3716,(R u82 Z997 82)⟩,⟨(R u18 Z1308 18),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3955,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u95 Z1594 95) 127),(R (R Z2960 u123 123) u125 125),Z4049⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1866,Z3434,Z4117⟩,⟨Z1069,Z2233,Z3789,Z1069⟩,⟨Z1369,(R (R Z2616 u55 55) u59 59),Z3973,Z1369⟩⟩,⟨⟨Z530,Z1643,Z3071,Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2006 u104 104) u111 111),Z3539,Z4134⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2268,Z3861,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1411,Z2690,Z3992,Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
