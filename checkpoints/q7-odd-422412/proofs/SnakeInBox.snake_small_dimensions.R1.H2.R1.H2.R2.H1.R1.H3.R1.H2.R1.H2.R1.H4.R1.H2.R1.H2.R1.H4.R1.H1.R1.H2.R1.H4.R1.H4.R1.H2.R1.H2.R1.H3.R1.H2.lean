import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 783718705347707014) (lf 14027399305) (lf 139104127639757)) (node (node (lf 936836693155217544) (lf 15435874339) (lf 936836693155217544) (lf 936836693155217544)) (lf 1450033) (lf 132506252353743) (lf 942167)) (node (node (lf 12416393365) (lf 131954281152576) (lf 12416393365) (lf 12416393365)) (lf 1515577) (lf 15101239449) (lf 3162407)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (lf 7084401006900703232156) (lf 1859683) (lf 3228003))) (node (node (node (lf 13355901063) (lf 10469425180) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 129206509461643) (lf 1657386792527724592)) (node (node (lf 14161191059) (lf 113261375242286) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 63228026183699) (lf 2072701)) (node (node (lf 85231410240267290920763402) (lf 123159127523406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184553) (lf 121510733439179) (lf 3211577)) (node (lf 53330676293649) (lf 12953559217) (lf 7047274535) (lf 3457393))) (node (node (node (lf 13624254603) (lf 10603642910) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 13758980237) (lf 7718330419)) (node (node (lf 17044108140551) (lf 14630469686) (lf 17044108140551) (lf 17044108140551)) (lf 32439284424723) (lf 5704933397) (lf 3195139)) (node (node (lf 8043618172539944263826) (lf 133055269191766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12550824107) (lf 68725987057693) (lf 3293509)) (node (lf 7084274890716363292816) (lf 1876173) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 5301739527) (lf 11678277678) (lf 5301739527) (lf 5301739527)) (lf 15906218155) (lf 1712209) (lf 139104933028083)) (node (node (lf 711652314142883974) (lf 12483076154) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416622771) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3359063)) (node (lf 1482915) (lf 127008023044231) (lf 130307900137643) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 1663051) (lf 139104396091565)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 123709085556881) (lf 712759)) (node (node (lf 32437673631771) (lf 13825065027) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 16711950489) (lf 3326251)) (node (node (lf 35736342749201) (lf 138554169589866) (lf 35736342749201) (lf 35736342749201)) (lf 1581215) (lf 1089997568963535010) (lf 3342697))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 58827831877675) (lf 1053955576194228362) (lf 132507057660081)) (node (node (lf 12013756563) (lf 15369355310) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 133605361361107) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 128656685744206) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120764072) (lf 120960977617050) (lf 3506491)) (node (lf 88521357598865) (lf 106115557171377) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 909820593553113227) (lf 113260301500446) (lf 909820593553113227) (lf 909820593553113227)) (lf 8633913991695749628042) (lf 15906611405) (lf 134706483585203)) (node (node (lf 30238650327059) (lf 15435874358) (lf 30238650327059) (lf 30238650327059)) (lf 133603213615283) (lf 1745107) (lf 3326211)) (node (node (lf 1286173) (lf 14630559834) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 123709890977949) (lf 3342663)) (node (lf 352291) (lf 47834058006599) (lf 136905372803241) (lf 3506557))) (node (node (node (lf 3154370571) (lf 12483584058) (lf 3154370571) (lf 3154370571)) (lf 15906349229) (lf 53331750412305) (lf 139104664576181)) (node (node (lf 31337759301653) (lf 131953878499386) (lf 31337759301653) (lf 31337759301653)) (lf 12685090997) (lf 118211661586583) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 15436914790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3490139)) (node (lf 1482925) (lf 1646665) (lf 129758144315562) (lf 15369109520)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 120410416455883) (lf 9298240007368016167084)) (node (node (lf 5570207763) (lf 16643981347) (lf 5570207763) (lf 5570207763)) (lf 35737416605713) (lf 132505178546321) (lf 8121131065)) (node (node (lf 50031738724379) (lf 15435874371) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 1117010369560772760) (lf 3457327)) (node (node (lf 35736342732825) (lf 136355683172466) (lf 35736342732825) (lf 35736342732825)) (lf 105565599940766) (lf 893029) (lf 3506539))) (node (node (node (lf 106507) (lf 128653330300956) (lf 106507) (lf 106507)) (lf 90067113590792198824411146) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 133052584837166) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 133605092909203) (lf 139104127525053)) (node (node (lf 120407060603019) (lf 138552290541646) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272303001626) (lf 1810525) (lf 3375425)) (node (lf 106113677893785) (lf 680003) (lf 127008761233574) (lf 3211639))) (node (node (node (lf 112709673787531) (lf 15369224222) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 1695823) (lf 134156727763122)) (node (node (lf 84023517546404981246148614) (lf 16643981366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8929061900174174208146) (lf 1810645) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 131956025983066) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 121510733389981) (lf 3342667)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 85771570872336))) (node (node (node (lf 5301985311) (lf 13825761358) (lf 5301985311) (lf 5301985311)) (lf 3288719403) (lf 62128917192721) (lf 9150688575524852891828)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 16443220149) (lf 14430150809) (lf 3490079)) (node (node (lf 2080595991) (lf 16241279077) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 193520556802128) (lf 3408225)) (node (lf 1368103) (lf 5436416009) (lf 68727060930667) (lf 133050571571216)))) (node (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 12416589993) (lf 120410282221707) (lf 1974385)) (node (node (lf 5570256915) (lf 11677384750) (lf 5570256915) (lf 5570256915)) (lf 62126769446929) (lf 8855446076609906933904) (lf 136905641238713)) (node (node (lf 50029859659787) (lf 16643981379) (lf 50029859659787) (lf 50029859659787)) (lf 106115288703129) (lf 1558296054712647754) (lf 3326259)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 1941733) (lf 3342701))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 6241755149) (lf 1990771)) (node (node (lf 117108525703317) (lf 12885426230) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 139104060407996)) (node (node (lf 120409073901723) (lf 15369683030) (lf 120409073901723) (lf 120409073901723)) (lf 12685107371) (lf 53332555816989) (lf 3506497)) (node (lf 123708011454621) (lf 1679561) (lf 66528037642281) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 133051511095326) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234829) (lf 114363102478534) (lf 68727597867123)) (node (node (lf 118208171548823) (lf 113262180548666) (lf 118208171548823) (lf 118208171548823)) (lf 7852171315) (lf 14832803989) (lf 3375385)) (node (node (lf 121506572230805) (lf 15033213024) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 139103322218701) (lf 3539279)) (node (lf 434217) (lf 118210990497927) (lf 1630362445917470762) (lf 9664118800))) (node (node (node (lf 114910844559501) (lf 14631067738) (lf 114910844559501) (lf 114910844559501)) (lf 11879702699) (lf 114912858316945) (lf 991335)) (node (node (lf 10268893321) (lf 123158187999296) (lf 10268893321) (lf 10268893321)) (lf 3825655831) (lf 16711868617) (lf 3227941)) (node (node (lf 1318945) (lf 16913309820) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 1585320401323032608) (lf 3514795)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 110016824881924623227781164) (lf 86871619387416))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 1035920284480454790) (lf 1908937) (lf 139104127639725)) (node (node (lf 936845489248239752) (lf 15436374118) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622125) (lf 123709085573265) (lf 942135)) (node (node (lf 12416393353) (lf 133053792796736) (lf 12416393353) (lf 12416393353)) (lf 35737953558581) (lf 16711852185) (lf 3309863)) (node (node (lf 18144022437905) (lf 138553901154406) (lf 18144022437905) (lf 18144022437905)) (lf 9298023808194401697964) (lf 106994141352965631956762658) (lf 3309923))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 129207314768011) (lf 1657386792259289136)) (node (node (lf 10403111059) (lf 117659421818926) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 102158438002440724053245970) (lf 1711436585663037532)) (node (node (lf 87421711769747) (lf 13825253454) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184537) (lf 121510733439131) (lf 3359035)) (node (lf 88521357631641) (lf 12953559201) (lf 6913024039) (lf 3482023))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 14832771277) (lf 7718199347)) (node (node (lf 30238650343447) (lf 15033172022) (lf 30238650343447) (lf 30238650343447)) (lf 63225878470707) (lf 7852499029) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 136353804124246) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12550824091) (lf 123709890978005) (lf 3342661)) (node (lf 8265006124671624773784) (lf 1876181) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 3154370577) (lf 442403) (lf 3154370577) (lf 3154370577)) (lf 12685025453) (lf 53331750412365) (lf 136905641320661)) (node (node (lf 963853893275631750) (lf 15369453626) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685058227) (lf 14430134471) (lf 3375389)) (node (node (lf 8117288054694580748428) (lf 133055940280416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95509714830349899516968988) (lf 9298167940976811344076) (lf 3359067)) (node (lf 1417385) (lf 963883583378350214) (lf 129758144512202) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 123155503644696) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 132505178579089) (lf 13798705061769037660214)) (node (node (lf 50029859676187) (lf 14362001475) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136281) (lf 16711753881) (lf 3375405)) (node (node (lf 53328528793617) (lf 133057014022256) (lf 53328528793617) (lf 53328528793617)) (lf 1532079) (lf 1089999767986790562) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 119857237147676) (lf 92919001391241) (lf 92919001391241)) (lf 58827831894059) (lf 1053962173263995018) (lf 132506789224625)) (node (node (lf 14161240211) (lf 126455514972206) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 133604958691475) (lf 139104664527069)) (node (node (lf 102814874558611) (lf 131955220676686) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 120960977551514) (lf 3522875)) (node (lf 123705863954585) (lf 869298094524989600) (lf 127558852821158) (lf 3309941))) (node (node (node (lf 9887797121270329483274) (lf 117658348077086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 14832738445) (lf 133605898215603)) (node (node (lf 47830836371475) (lf 15704342582) (lf 47830836371475) (lf 47830836371475)) (lf 133602810945683) (lf 14832804051) (lf 3350935)) (node (node (lf 51131384569877) (lf 15369715802) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026797) (lf 139103053766869) (lf 3375433)) (node (lf 417827) (lf 56630151028807) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 5301854219) (lf 12886237248) (lf 5301854219) (lf 5301854219)) (lf 15906218125) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 31337759285257) (lf 133053390143546) (lf 31337759285257) (lf 31337759285257)) (lf 12416622741) (lf 118211594469526) (lf 3359007)) (node (node (lf 8117414157133615890572) (lf 15705350250) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3539291)) (node (lf 1876141) (lf 5436416071) (lf 1062978719843958954) (lf 126453501706256)))) (node (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 12416524455) (lf 129206509478091) (lf 8855504637150434525356)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 132506252353681) (lf 8121032761)) (node (node (lf 32437673615379) (lf 15704342595) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023593) (lf 1117015867118911640) (lf 3522863)) (node (node (lf 53328528777241) (lf 138554706460786) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 958565) (lf 3539307))) (node (node (node (lf 221195) (lf 131951865233436) (lf 221195) (lf 221195)) (lf 90068884478223274941366282) (lf 6241755211) (lf 132506990543024)) (node (node (lf 46731190542357) (lf 136351119769646) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 133605361344659) (lf 139104597410012)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 53332555817045) (lf 3408193)) (node (lf 123705863938201) (lf 811075) (lf 1908841) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 126454441230366) (lf 112710479093899) (lf 112710479093899)) (lf 3288702989) (lf 5436465227) (lf 1099011914909499570)) (node (node (lf 87421443301523) (lf 16912449590) (lf 87421443301523) (lf 87421443301523)) (lf 1089973376418857106) (lf 2007253) (lf 3383707)) (node (node (lf 121506840682651) (lf 133055537627226) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 139103053766813) (lf 3359055)) (node (lf 1466531) (lf 118211393167559) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 101553310987325458780586000) (lf 9298262528114529304756)) (node (node (lf 10268893333) (lf 113262583201856) (lf 10268893333) (lf 10268893333)) (lf 9002857885867424759956) (lf 15101255881) (lf 3522847)) (node (node (lf 1288047087694594070) (lf 16242221170) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 106115557138589) (lf 193520556802080) (lf 3440993)) (node (lf 30239724216359) (lf 12101532530700077023240) (lf 68726792478765) (lf 136349106503696)))) (node (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 129206375243915) (lf 62129722695761)) (node (node (lf 5570453523) (lf 102266258800686) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 8855446076609772716176) (lf 16712114361)) (node (node (lf 50031738740763) (lf 16912449603) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 1558296054712647706) (lf 3359031)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 2007269) (lf 3285391))) (node (node (node (lf 5033517067) (lf 10603487262) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 14027432139) (lf 7852679267)) (node (node (lf 954862087250813074) (lf 548918) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827363070096) (lf 1089990970954113170) (lf 1139544861982818492)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 12685107355) (lf 68725718605853) (lf 3522881)) (node (lf 106113677861009) (lf 1745097) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (lf 90673421238059478307651596) (lf 13960339658) (lf 68727329415221)) (node (node (lf 118207768879239) (lf 117660227125306) (lf 118207768879239) (lf 118207768879239)) (lf 4094107701) (lf 1761367) (lf 3424537)) (node (node (lf 103914386186381) (lf 15369764960) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 123709890863261) (lf 3342673)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 1630362445917274154) (lf 102264245534736))) (node (node (node (lf 114910844559497) (lf 15033172003) (lf 114910844559497) (lf 114910844559497)) (lf 11879702695) (lf 123709085573321) (lf 991319)) (node (node (lf 12416393367) (lf 15369502784) (lf 12416393367) (lf 12416393367)) (lf 3691405351) (lf 14430052505) (lf 3260709)) (node (node (lf 18144022470681) (lf 128658296356966) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472861) (lf 15101305041) (lf 3539297)) (node (lf 127005338443943) (lf 13490512009) (lf 139104396091627) (lf 10939990040))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1646729) (lf 130307900154029)) (node (node (lf 936845490254913676) (lf 15704342563) (lf 936845490254913676) (lf 936845490254913676)) (lf 62125695688749) (lf 132505178595473) (lf 843863)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 16711950537) (lf 3244331)) (node (node (lf 35736342749209) (lf 131957099724906) (lf 35736342749209) (lf 35736342749209)) (lf 1581243) (lf 133606435250403) (lf 3342691))) (node (node (node (lf 891803995751907463) (lf 105563585773596) (lf 891803995751907463) (lf 891803995751907463)) (lf 1400875) (lf 1053962173398221003) (lf 132507057856721)) (node (node (lf 12013723795) (lf 119858445107246) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 120410953392339) (lf 1711436585663037500)) (node (node (lf 87421711769739) (lf 15369617486) (lf 87421711769739) (lf 87421711769739)) (lf 136901614182553) (lf 120960977617098) (lf 3391803)) (node (lf 88521357631633) (lf 12953526449) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 13624369291) (lf 105563719991326) (lf 13624369291) (lf 13624369291)) (lf 8633859947400709554314) (lf 15906513101) (lf 134706483716307)) (node (node (lf 47830836387863) (lf 827446) (lf 47830836387863) (lf 47830836387863)) (lf 92487031301390908245950482) (lf 6241820693) (lf 3260675)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 846779546229620890) (lf 123709890977997) (lf 3211591)) (node (lf 8265006124671624741008) (lf 125358554317000) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 5301854225) (lf 1335350) (lf 5301854225) (lf 5301854225)) (lf 15906250925) (lf 62127843434569) (lf 136905641320629)) (node (node (lf 963857191810515078) (lf 126456320278586) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170901) (lf 14430134423) (lf 3391773)) (node (node (lf 8117414157133615939732) (lf 136354475212896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 8265136760400524181660) (lf 3391835)) (node (lf 1482921) (lf 1035941177416278150) (lf 129758144512170) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 15369175064) (lf 1335443) (lf 1335443)) (lf 3288670217) (lf 99739700883462732043010058) (lf 139104127393965)) (node (node (lf 1812111379) (lf 16241279011) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 132506252353737) (lf 2039929)) (node (node (lf 32437539397651) (lf 14630469699) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542169) (lf 1117015867253227720) (lf 3359023)) (node (node (lf 53330676293663) (lf 136355548954736) (lf 53330676293663) (lf 53330676293663)) (lf 1532063) (lf 827491) (lf 3391851))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 58827026554891) (lf 1053962173398212746) (lf 132506990739664)) (node (node (lf 14161436819) (lf 128654538260526) (lf 14161436819) (lf 14161436819)) (lf 106114751733905) (lf 133605361377491) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 133054732320846) (lf 120407060603027) (lf 120407060603027)) (lf 33539064422427) (lf 990912328639266970) (lf 3277117)) (node (lf 123705863954577) (lf 581699) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 86321394720907) (lf 119857371365406) (lf 86321394720907) (lf 86321394720907)) (lf 3288703019) (lf 15906480269) (lf 134156727894226)) (node (node (lf 30238650327047) (lf 16107044918) (lf 30238650327047) (lf 30238650327047)) (lf 133603213598867) (lf 16443416787) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 126458467762266) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 121510733455517) (lf 3162443)) (node (lf 811043) (lf 47834057990151) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 3154370567) (lf 548899) (lf 3154370567) (lf 3154370567)) (lf 8707709976289488486540) (lf 62128917192781) (lf 139104933028021)) (node (node (lf 10330428900450345598996) (lf 136351925076026) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16443187381) (lf 15101255893) (lf 3408159)) (node (node (lf 1302559) (lf 16107044965) (lf 1302559) (lf 1302559)) (lf 103916399599773) (lf 9298167940976408625308) (lf 3318163)) (node (lf 1876149) (lf 7047028807) (lf 129207784521898) (lf 128652524994576)))) (node (node (node (node (lf 319495) (lf 133051108442136) (lf 319495) (lf 319495)) (lf 11342766217) (lf 113813212455051) (lf 9298226494919463764140)) (node (node (lf 5570224147) (lf 16912449571) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 8265082710607389065360) (lf 1693419988130267192)) (node (node (lf 50029859659795) (lf 16107044931) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023577) (lf 1794139) (lf 3162419)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 35738221944865) (lf 1876195) (lf 3178861))) (node (node (node (lf 352267) (lf 133051376877596) (lf 352267) (lf 352267)) (lf 129204361732267) (lf 6241787981) (lf 132506722107568)) (node (node (lf 86321931657363) (lf 138550143057966) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 981902380739747986) (lf 139104597409980)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 1414162721943142426) (lf 53332555817037) (lf 3440961)) (node (lf 106113677893777) (lf 696393) (lf 62129454243913) (lf 3277175))) (node (node (node (lf 95118293082253) (lf 128653464518686) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 1504246261309063238) (lf 133605831098546)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 1745045) (lf 3293453)) (node (node (lf 86322065875085) (lf 136354072559706) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860077) (lf 139103322218709) (lf 3408207)) (node (lf 1859747) (lf 127007486189767) (lf 59930564976683) (lf 10939924496))) (node (node (node (lf 5436088337) (lf 14362632278) (lf 5436088337) (lf 5436088337)) (lf 1360113478899417126) (lf 123709085573325) (lf 9298276040562678857908)) (node (node (lf 10805780631) (lf 117660629778496) (lf 10805780631) (lf 10805780631)) (lf 3825655859) (lf 16711950551) (lf 3178789)) (node (node (lf 10671579287) (lf 16643981413) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 1585320401323032608) (lf 3473761)) (node (lf 30239724199943) (lf 14027399367) (lf 68727060930637) (lf 138548129792016)))) (node (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 129207314800843) (lf 1657386792527921232)) (node (node (lf 10403094675) (lf 105564793733166) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 1728595) (lf 16712016057)) (node (node (lf 50031738707987) (lf 117661569302606) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 1558296054712582170) (lf 3408183)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 1892455) (lf 3375473))) (node (node (node (lf 10403029131) (lf 10940039198) (lf 10403029131) (lf 10403029131)) (lf 129205167055019) (lf 14832738507) (lf 7852679219)) (node (node (lf 1237015) (lf 13825065014) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 6241820755) (lf 3162371)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 103916399648939) (lf 68725987057749) (lf 3547567)) (node (lf 123705863905425) (lf 1876169) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 2080514059) (lf 138549069316126) (lf 2080514059) (lf 2080514059)) (lf 11879686315) (lf 13960339654) (lf 68727597867061)) (node (node (lf 118208171532435) (lf 119859250413626) (lf 118208171532435) (lf 118208171532435)) (lf 7852204085) (lf 5839151127) (lf 3490073)) (node (node (lf 121506572230797) (lf 126458870415456) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311917) (lf 139103322218653) (lf 3277139)) (node (lf 1384611) (lf 118211393151111) (lf 1630361895557480490) (lf 105562780467216))) (node (node (node (lf 114910844690577) (lf 15033720928) (lf 114910844690577) (lf 114910844690577)) (lf 11745452199) (lf 132505178595529) (lf 991287)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 3691405335) (lf 16711868569) (lf 3309861)) (node (node (lf 18144022470673) (lf 131956831289446) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971869) (lf 15101304993) (lf 3162467)) (node (lf 127004935774343) (lf 1712329) (lf 132507057873101) (lf 95667712540696))))) (node (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 15638012041) (lf 139104396091597)) (node (node (lf 936845490254913672) (lf 15704809578) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416622121) (lf 132506252353741) (lf 843831)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 15101141145) (lf 3309867)) (node (node (lf 53328528793625) (lf 136355146301546) (lf 53328528793625) (lf 53328528793625)) (lf 1581231) (lf 1053968771944571042) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 113260167282716) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 981897982156300426) (lf 132507057856689)) (node (node (lf 14161207443) (lf 123156980039726) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 133605092925651) (lf 1711436585662906428)) (node (node (lf 102815008792731) (lf 126457662455886) (lf 102815008792731) (lf 102815008792731)) (lf 864792845361676440) (lf 990912328639266970) (lf 3473723)) (node (lf 123705863954589) (lf 12953460897) (lf 128108608413863) (lf 3539313))) (node (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 14027432077) (lf 134706483716275)) (node (node (lf 47832447000599) (lf 1876022) (lf 47832447000599) (lf 47832447000599)) (lf 92487031319405306755432466) (lf 7852433429) (lf 3293443)) (node (node (lf 8043618172539877081226) (lf 123159932829786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1548349) (lf 139103322218715) (lf 3293511)) (node (lf 319523) (lf 1630279) (lf 136905372803273) (lf 3473789))) (node (node (node (lf 5301985297) (lf 12482723875) (lf 5301985297) (lf 5301985297)) (lf 12684992653) (lf 62128917192783) (lf 139104664576213)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 14430036119) (lf 3490077)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 9298167940976811344028) (lf 3473755)) (node (lf 1876137) (lf 1035945575462789254) (lf 1062978719843958954) (lf 123154966773776)))) (node (node (node (node (lf 89070240874630) (lf 126454038577176) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 99740291233316286277107722) (lf 9298240007368016167116)) (node (node (lf 3422724115) (lf 16241680498) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 123709085524113) (lf 8121131113)) (node (node (lf 32437539397643) (lf 15033172035) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023605) (lf 1008923978503880856) (lf 3408175)) (node (node (lf 18143888220177) (lf 138554572243056) (lf 18143888220177) (lf 18143888220177)) (lf 1433759) (lf 860261) (lf 3457387))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 1679437) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 120410953375891) (lf 139104664395965)) (node (node (lf 102814874558603) (lf 136353267253326) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001642) (lf 120410617757850) (lf 3350935)) (node (lf 88521223381137) (lf 614467) (lf 127558852591782) (lf 3162487))) (node (node (node (lf 95117487743115) (lf 123155906297886) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 16241279030) (lf 47832447049751) (lf 47832447049751)) (lf 837768498751226002) (lf 14295916693) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 128657491050586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 139103053766861) (lf 3293515)) (node (lf 1368227) (lf 56630151012359) (lf 9150634525732254580904) (lf 83572547584016))) (node (node (node (lf 5301854215) (lf 13825064995) (lf 5301854215) (lf 5301854215)) (lf 1433647) (lf 62128917192777) (lf 9298276040563618513108)) (node (node (lf 10330428900450345598984) (lf 138550948364346) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12685058197) (lf 16711868629) (lf 3440927)) (node (node (lf 2214846491) (lf 16108003440) (lf 2214846491) (lf 2214846491)) (lf 139100906021037) (lf 1843297) (lf 3375457)) (node (lf 1026919682631073954) (lf 7047094345) (lf 1941613) (lf 131951059927056)))) (node (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 15637749927) (lf 129207314784459) (lf 9298240007367613317292)) (node (node (lf 3422773267) (lf 16912769148) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 8855446076609906966672) (lf 16712114409)) (node (node (lf 32437673615371) (lf 16241279043) (lf 32437673615371) (lf 32437673615371)) (lf 94300641405253634983526424) (lf 51133398212635) (lf 3309875)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 1908965) (lf 3244397))) (node (node (node (lf 614411) (lf 136349911810076) (lf 614411) (lf 614411)) (lf 102815948431499) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 12482723894) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 1089988771796639890) (lf 139104597278908)) (node (node (lf 120407194820747) (lf 14362124374) (lf 120407194820747) (lf 120407194820747)) (lf 12685107379) (lf 68725987057755) (lf 3473729)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 62129454243881) (lf 3342711))) (node (node (node (lf 112710479126669) (lf 131951999451166) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 114363102478534) (lf 2007157)) (node (node (lf 87421443301511) (lf 12482797626) (lf 87421443301511) (lf 87421443301511)) (lf 3825639475) (lf 16443482325) (lf 3211543)) (node (node (lf 103914386186389) (lf 138553095848026) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860061) (lf 123709890928797) (lf 3457359)) (node (lf 368681) (lf 127008023060679) (lf 1630362445917470794) (lf 95667175669776))) (node (node (node (lf 97316510998665) (lf 14630469667) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 132505178595533) (lf 991347)) (node (node (lf 101715094462601) (lf 119859653066816) (lf 101715094462601) (lf 101715094462601)) (lf 3825655847) (lf 15101255833) (lf 3195173)) (node (node (lf 87971601793174) (lf 16644874360) (lf 87971601793174) (lf 87971601793174)) (lf 106115557073053) (lf 193520556703776) (lf 3490145)) (node (lf 56628540203047) (lf 1646791) (lf 110016824868412175078228012) (lf 85772107743256)))) (node (node (node (node (lf 11208417415) (lf 95667980976156) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 120410416439435) (lf 1657386792527921200)) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 50031738707979) (lf 119860592590926) (lf 50031738707979) (lf 50031738707979)) (lf 106115288604825) (lf 1558295504352788506) (lf 3522871)) (node (lf 53330676293657) (lf 12953559225) (lf 7047274595) (lf 3408241))) (node (node (node (lf 11476770955) (lf 95668115193886) (lf 11476770955) (lf 11476770955)) (lf 129204361715851) (lf 15906480331) (lf 7718330451)) (node (node (lf 17044108140563) (lf 14362001462) (lf 17044108140563) (lf 17044108140563)) (lf 32439284441139) (lf 7852433491) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 131955757547606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399648923) (lf 68725987057741) (lf 3178821)) (node (lf 123708011454609) (lf 1745101) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 2080514055) (lf 11677319203) (lf 2080514055) (lf 2080514055)) (lf 12684992683) (lf 13893189830) (lf 112434528969722038816768052)) (node (node (lf 118208171532423) (lf 123157785346106) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 5839052823) (lf 3522841)) (node (node (lf 103914386137229) (lf 128657893703776) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311901) (lf 139103053717661) (lf 3342675)) (node (lf 1417379) (lf 127007486173319) (lf 130307900334283) (lf 9664225296))) (node (node (node (lf 792721505079361672) (lf 1876131) (lf 792721505079361672) (lf 792721505079361672)) (lf 96768768688294) (lf 114912858284177) (lf 942183)) (node (node (lf 10268876937) (lf 128655746220096) (lf 10268876937) (lf 10268876937)) (lf 11437233557518980268054) (lf 16711950549) (lf 3326245)) (node (node (lf 35736342749213) (lf 133056342933606) (lf 35736342749213) (lf 35736342749213)) (lf 139100905906333) (lf 123709823778976) (lf 3195235)) (node (lf 127005338427527) (lf 15638077641) (lf 132507057873069) (lf 10200989720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22722fbc5910bed 0x1f724cbc28f0532 0x265e4cb87d7051a 0x24bc4ccc46708a9) (w 0xf124cdc98d12ca 0xfd422d499d87fa 0x1f34375499f88be 0x5cc4d0c7310dd7)) (q (w 0x26963e687309347 0x116a4d3c11b02e5 0x1b4439d49a988f2 0x1ee24d5c39d0e77) (w 0xa641ce47b98f76 0x26be08d88de935b 0xf124d8c5850b51 0x1f3438649b389f6))) (q (q (w 0x26de0c68576936b 0x1c8a4dcc6eb0edd 0x26f63b789bb8f9a 0x26fe42b84710fa5) (w 0x1c324e0c1a10aed 0x1074292470d934a 0x271610b85d09387 0x26724e3c3dd08bd)) (q (w 0x272e22e89c98876 0x1e724e6c43b08b9 0x11fc1e249cf8f9a 0x1b4437949d188f2) (w 0x274e230845c8de7 0x20ca4eac28d0739 0x15da4ebc9510a72 0x228a4ecc471033a)))) (q (q (q (w 0x23424edc8b30cf6 0x22fa4eec67b0d12 0x27744efc9430cfa 0x272e4e5845e93c3) (w 0x278e33c867d1191 0x278c46886871301 0x6340c487e69303 0x74c166800e93c7)) (q (w 0x279e241845c93cb 0x1bd438ac7bd0e29 0xe5a4f4c1db058a 0x9d438689eb869e) (w 0x27be00d802e93db 0x1ad24f8c2e1059d 0x1cc24f9c25f04c2 0x17ec31649f59376))) (q (q (w 0x27e626489c893ef 0x27ee29585290afe 0x1dc24fec6610ca1 0x20fa4ffc7c30f8a) (w 0x3a500c389070e 0xdec42e4a0390ea 0x1de43bb4a05908a 0x15d4504c739140f)) (q (w 0x1d5a506c39b1417 0x26e42ba47578f46 0x1f0c3e28732941f 0x284e3e687629423) (w 0x1b3c3944a158ede 0x28663e28724942f 0x285c3b44a1b8dda 0x21e643c800e942f))))) (q (q (q (q (w 0x3a50eca130f81 0x21ac0074a1f912e 0x21f643e800e90d7 0xf12434c869001d) (w 0xf6c22b4a2188f6 0x28862a28a209447 0xf142ac84750afd 0xf12512c5070a02)) (q (w 0x14aa513c5590aaa 0x28ae2a78a298822 0xe6a4d9c4f11365 0x1b343884a2d9412) (w 0x166c1c086b48e23 0x28be0f581ed0b32 0x5060a180090281 0x3a0a1c4750789))) (q (q (w 0x1c6a43fc3c510fe 0xaf4198471b8f9a 0x16642cd86b29463 0x1d863e687609467) (w 0x28d6497867d1179 0x22e251bc0a301c9 0x28ee47a8a398d12 0x28f642086891095)) (q (w 0x1c4a432c865001d 0xc244a147138da2 0x234a51fc8f5117e 0x153c1e24a418d12) (w 0x1d863b0876e9487 0x1bc23e1c7c50f85 0xc244b246cf8d9e 0x2592378c8c311f2)))) (q (q (q (w 0x234a522c9350cf6 0x289646388bd144a 0x21d649c887503dd 0x1ad2523c73f076d) (w 0x7ba524c5990b36 0x216a44bc979112e 0x2782525c84b0cf6 0x293e27b8a4d8a12)) (q (w 0x2946420867d10b5 0x1b2e0ed86cb0dfd 0x1bfe2ca859b0c9d 0x240a11ec23d0bd1) (w 0x2412529c9050cee 0x259252ac8b90cfa 0x1c7252bc8c30cfa 0x1984327471d9432))) (q (q (w 0x296e2c285e494b3 0x1dbc3a9c7cd0ea5 0x297e3e2876494bb 0x1172530c3db08b9) (w 0xa8c4c74a6387a6 0x16f449d4a65916a 0x181c3194a67927e 0x7ec2e085ae94d3)) (q (w 0x116c21e857e94d7 0x29be20f852494db 0x29c61a7834d1071 0x3a539c861001d) (w 0x166c326487190e2 0x18142f34a758b2a 0x18d22f3c413046a 0x1a7a53bc211042e)))))) (q (q (q (q (q (w 0x18d253cc5970b36 0x126a53dc3fd0806 0x117422f83fd0876 0x29fe36687a094fb) (w 0x20b44b3853b128d 0x97c13485e89503 0x166422286169507 0x2a1e3e6878a950b)) (q (w 0xcca544c3df08b9 0x1e2a545c3570456 0x273e2ec861f139e 0xe643c5c9a50f15) (w 0x78c0f48328951b 0x2a4654387c0951f 0xcc2549c5990c29 0x2a5e1cc8a9593ea))) (q (q (w 0x1bd454cc7bd0d79 0x8b454dc1db0002 0xa043194a9d844e 0x1afc35e8000953f) (w 0x1afe1fa83e68d7b 0x11723cfc7c30f3d 0x195c3524aa18042 0x2a9609a887c9547)) (q (w 0x1afe22f86bf08b5 0x1c9639287c50e1d 0x2a9e1838309102d 0xcca554c9f50731) (w 0x8ac4594aab93ea 0xc1c45b4aad91da 0x2ac609c8528955f 0xf12559c41108bd)))) (q (q (q (w 0x1b443954ab588fa 0x7542ca85888da3 0x1cae4dd87c08b13 0x2ade02180450bd9) (w 0x117a55cc5ef0d49 0x17ec2f24abb883a 0x1e843668736957b 0x1aca3d0c39d0d9b)) (q (w 0x152c5214abf8bf6 0x14a2560c5251487 0x1e8c3c74ac38276 0x1ae417886b2958b) (w 0x2b261618330958f 0x1e32565c22b0bb5 0x11f422e478d8f8a 0xd1c2f786b8959b))) (q (q (w 0x2b462df862c959f 0x1cfc3a6c7bd0e99 0x2882569c3b7081a 0x10742974a218a86) (w 0x22bc14587ee95ab 0x1aa256bc26f051a 0xc2c4824ad98be2 0x11ec1ea845c8617)) (q (w 0x2b7626483c495b7 0x188256fc4ad0a5d 0xf6c22f4ae18be2 0x2b962a283c495c7) (w 0x2092573c5450a49 0x8c2754ae986ae 0x13441e24aeb803e 0x2bbe22183fd15db))))) (q (q (q (q (w 0x173a578c06711e5 0x173e3168633043a 0xf12579c4d30789 0x13aa57ac4ed09e6) (w 0x13442944af787ba 0x14141e24af9878a 0x2bf61fb83c495f7 0x2b9257fc2e30701)) (q (w 0x11422d4ae58a86 0x2c0e1fb845c9603 0x3a0a1c47b0285 0x1f04354447b8ff6) (w 0x2a6439f46d38da6 0x2a6a3fdc3b70002 0x19d254cc2bf0582 0x3a582c6af05e2))) (q (q (w 0x12341e241dd83ba 0x2c1e2d9869e891b 0x1aca584c3fd0afd 0x13242924b0b89a6) (w 0x161e2ca8586961b 0x15ca587c3f707c5 0xefc2b44a2d945a 0x11c42bb45678ace)) (q (w 0x2c463bc87a48ad3 0x2c4e2a784170a55 0x14a458ac4d70c99 0x15242944b178952) (w 0x2c6e1fb84ea9633 0x226458ec0630fb1 0x110c2258082963f 0x2c8e4dc85729643)))) (q (q (q (w 0x10f42944b2582e6 0x3140b94b278a5e 0x2cae3e286ec9653 0x2cb60df84890afd) (w 0x2cbe1ff83f50b5d 0xcca598c5850c99 0x286e0848b291436 0x14a429280450851)) (q (w 0x2cce1af83989653 0x1d8a30ac4490c29 0x175a369c5190da6 0xfec0174b358be2) (w 0x16f431a43fb803a 0x1d965958764966f 0x2cae08d851d134e 0x2ce628385010789))) (q (q (w 0x123257dc4ff15f5 0x42c28e448d890e 0x99430a4b3b8816 0x1d9a30ac6350c5a) (w 0x14643c7c78f0f46 0xf123d1c40b0bba 0x2cf653d862f0c16 0x5ca59fc9b90aed)) (q (w 0x5f43fb4b418212 0xf6c2754b438f9e 0x2d1e29b851c968b 0x15ca5a4c40908b5) (w 0x2d3628d8b4b942a 0x1dda5a7c6010bc5 0xa5c30f47779622 0x297422a45b98b72))))))) (q (q (q (q (q (q (w 0x2cfc0b94a5d8aee 0x2cfe233861c9623 0x15ca5a8c467115d 0x1d0c1db4b538ee2) (w 0x2d5601381048e87 0x22ac5abc6871131 0x2d6e50886a896b3 0x116a5aeca011139)) (q (w 0xd3c44d4b5f8902 0x1a144554b61913a 0x2d9612089e496c7 0x2d9e16780090485) (w 0x2cca5b4c9b902e5 0x1c7a5b5c77b0e76 0xe345b0471f8e7a 0xcc25b0c83f1402))) (q (q (w 0x2d8c4514b6d86ae 0x18743bb857096c7 0x2dc60bc857e96df 0x22cc5b9c67d1131) (w 0x1614326866316eb 0x119c3104b7796b2 0x8c5b28b6696f3 0x19d42e285a90b56)) (q (w 0x19542f682e703de 0x18145ac85850c9a 0x2ddc1e2843f0c02 0x15d25b3c8a910c2) (w 0x1ef439f4b7b942a 0x16a239fc3b70efa 0x2dbc2d98b7d89c6 0x288c29b88a108ce)))) (q (q (q (w 0x10fc3008445116a 0x129c25683c5114a 0x16145b385ef1152 0x1a2444c4b7f96b2) (w 0x2dfc5c1c8a31703 0x13d45c14b7f915e 0xf8a5bfcb7f114e 0x16a45c2c5ab0046)) (q (w 0x2e261ef85b0970f 0x27162d489c50b61 0x27144ed84e316cd 0x2dfc5ac88a90b0a) (w 0x2dfe210845a93b7 0x22a44ed85fd15b9 0x11845a449db96ce 0x2e2e08d8b6096cf))) (q (q (w 0x1aca5c6c32f066a 0x10242f44b8f8cc2 0x104c22d4b91844a 0x2e560d087d69727) (w 0x1472573c41715cd 0x1d041db4b978236 0x1d0620b8524876f 0x193432a82e70ce9)) (q (w 0x2e6e366839a9733 0x104c5cec47708b5 0x61c0cf8b5c973f 0x2e865cf83c496bb) (w 0x8941a08b8d1135 0x1de43b44b8d857a 0x2e9609e852e9747 0x1d8e1cc89a50ec5))))) (q (q (q (q (w 0x109a4d2cb6b0ae5 0x2dae2f285e3008e 0x199c5d3c5550d65 0x14dc35988b49753) (w 0x13442bf4bab8a62 0x150e2a189c2975b 0x90a5d7ca270d65 0x19325d8c33d04be)) (q (w 0x1a5c5c34bb389a6 0x104c35c8b9909ea 0x22a45d983c5087a 0x178c0238bb10c9a) (w 0x2d6452d85850caa 0x2d1a5d9c86113b6 0x1f043b486a71716 0x1c8c39487cd0ef2))) (q (q (w 0x14dc1a08b8d1136 0x1cac3534723916a 0x229435c87228ed3 0x2ddc1e28417087a) (w 0x195c4548bb3114e 0x11c5d884090c9a 0x296c2c286550bc6 0x1c8e43089db16b2)) (q (w 0xe723e6c5bd0c59 0x8544f74861860e 0x161e0ea85869137 0x802168c1d305a1) (w 0x166c3374201839e 0x19c62cd86708cdf 0x162a339c59b0ce5 0x744121458b83aa)))) (q (q (q (w 0x91e0e882468487 0x80a122c1d10489 0x74c1694203839e 0xb3e0e982ce85a7) (w 0x92233ac59b0ce9 0x1664309424983a2 0x17362cb85cc8c27 0x185a2e8c5970ba1)) (q (w 0x166430746178b32 0x18462cc86108c1f 0x2c124f7c1d313e1 0x74c5d849f189ae) (w 0x8ce0e48232960b 0x103a1e8c3ad07a1 0xebc206440f875e 0x16ee2c785ba881b))) (q (q (w 0xb1a32fc5930cbd 0x72c16242c78396 0x17e62c885f8858b 0x8c2251c3b10945) (w 0x71c0fc42318392 0x160e0e6858283f3 0x2a720e5c1cb13d1 0x1b1c00049e98392)) (q (w 0x1b2636480008d8f 0x2360c6c10001 0x1b1400046c38d86 0x1b1637a81da8003) (w 0x76a37ac6f703b5 0x1bec0ed46f78df2 0x76e37e81da8df3 0xfca12dc70b04b5)))))) (q (q (q (q (q (w 0x1ed434543f38e96 0x1bf63d8868a8df7 0x1a2a385c7b70d15 0x1f14372468b8f5e) (w 0x1b6e3dd86da8dcb 0x1b9a36ec7790db9 0x1cf436f46e78ef2 0x1ba639e86e88dbf)) (q (w 0x1c0239ec7bd0ef9 0x1ef434547018f7a 0x1d2e3df877e8d17 0x1bd2360c7bf0d81) (w 0x1ecc3c046f58f7e 0x1b0e3d986c28ef3 0x237bc7b30ded 0x1e6c37c40018f36))) (q (q (w 0x1b563b686d48df3 0x1d3a3a3c76d0e8d 0x1db4363474f8eda 0xede3b683b68d8f) (w 0x1c62384c72f0e11 0x1cbc36447198e5e 0x73e0e7800e8d93 0x3a0f0c1e1001d)) (q (w 0x74400741d583aa 0x74e0e9800e83a3 0x3a0efc1df001d 0x220c007472f907a) (w 0x1df6447800e8edb 0x3a3bfc88b001d 0x224c0074781903a 0x1ebe443800e8f37)))) (q (q (q (w 0x7ba007c7d5001d 0x2c0f74007800e 0x3600681ee8017 0x7be2c683b30b05) (w 0x27c22c1c5950b15 0x5ec50d458b8b36 0x90c0f482ce8b1b 0x12d23d8c0ad0682)) (q (w 0x1ece05681d307c2 0x2db23daca190661 0x1c0e947b78222 0x14c42bf47bb8016) (w 0x1efe21e845a8f7b 0x193a3e2c34d0731 0x18ca3eac4b5015a 0x181c5d7481d8892))) (q (q (w 0x220e30385ce907b 0x1882443c32d0bb5 0x1172445c39b0d9a 0x424198488f89c6) (w 0x27c6208845a9127 0x2c523dac7b50dd9 0x133432a4a1b8996 0x169422e44cd8c9e)) (q (w 0x18d41328a92953b 0x1d9428f4b158c5a 0x1adc13486128ecb 0x14725bbcba716db) (w 0x14ec08886a9143a 0xf243fd4b8b86ae 0xd3c5cd43c9879a 0x2e365628b34879b))))) (q (q (q (q (w 0xe6a5cdc5810bad 0x29c25a4ba796b6 0x2ece2c086549763 0x156c24481b70afd) (w 0x2e0c27a8b74976b 0x340038a72976f 0x12743284a738016 0x5125ddc2bd1773)) (q (w 0x12745d94145800a 0x16f430a4bb3857a 0x17bc1408ba6977b 0x2e9e2de862d0c6a) (w 0x1a9a5dfc3670d71 0x1cec1cc4bc18f86 0x17c420586d29787 0x22c434188988da7))) (q (q (w 0x2f162f786329163 0x1ada5e3c9a10731 0x98430b4bc986e2 0x178c5e6c5ed1797) (w 0x2f462f8861c979f 0x1aca5e9c6d10f6d 0x2f563358b6d96da 0x2f5e20481070a55)) (q (w 0x2f3a5ecc4090a49 0x1b343114bcf883a 0x14ec28d4bdb873a 0xbc435c4bdd8216) (w 0x19c6178867097bf 0x5ac0b3809d0175 0x1acc33886b897c3 0x2f8e21e85e28ce3)))) (q (q (q (w 0xa042458b950735 0x2e6a5cac62f0c5a 0x281c4e04b9b8bde 0x2e5424587390fae) (w 0x22a453949c18c5a 0x18b423089c094e7 0xdfc44e8a730b82 0x1ae4334834706f6)) (q (w 0x207c29886071756 0x66451649c18a72 0x2f9600b83d0972b 0xf125f3ca070ae1) (w 0x14625f4c55f0ac2 0x161424e85e30812 0x1b2c3cc4beb8e46 0x2fb61128a5a8f33))) (q (q (w 0x175a585c4d11615 0x67c1cc4a8d951a 0xf5c2df85a897df 0x2fce1eb85a897e3) (w 0x18ba5fac58517e1 0x11525fbc63307fe 0xacc31a4be597ca 0x2fee2c28b9897f3)) (q (w 0x1d1425183b517c9 0x26400086c10eba 0x147428c8033002e 0x1dbc3a98a1308aa) (w 0x3640bb43b58ae2 0x2ffe2c285e297fb 0x300633384a70c99 0x193a601c3d70b5d)))))))) (q (q (q (q (q (q (q (w 0x105c2f14c058cd2 0xdcc0054c078bfa 0x115401b840e9813 0x302e2208080881f) (w 0x1e22606c2b30755 0x7c10047898d96 0x3046355862c981f 0x1a9c609c9ff0ae5)) (q (w 0x305e5048572982b 0x97c1214c198732 0x30760988ade9837 0x307e2d883f90b55) (w 0x2e52610c33b0d71 0xbc433a4c23869a 0x2ffc21e8b6a984b 0x2f42754c278b0a))) (q (q (w 0xcfe19f86b89853 0x27da507ca0f02e5 0x193a615c3fd0806 0x12da616c6690592) (w 0x15fa25bc52b0156 0x41c5184c2f891a 0x12d2618c5290ca2 0x1872619c4270012)) (q (w 0x13b461745f58bea 0xee42df8b14986b 0x30e63038670986f 0xe6261dc6cb0f59) (w 0x8941974c3d8602 0x15442a683c4987f 0x17b42248bca9883 0x195c34f4bcb8bc6)))) (q (q (q (w 0xe6435383011887 0x1dec3b8873b0f86 0x2e9e5d384610aea 0x1c1637b87050465) (w 0x1aa25d3c5bd174d 0x15041ab857513fe 0x311e0118200988b 0x16a2624c6070d65)) (q (w 0xe72623c5ab188e 0x17f42f14c4b8602 0x313e2e383c4989b 0x314627c84ef0789) (w 0x2fca629c5c30b51 0xfdc5c34bf38b86 0x1cec6254c558b52 0x142c28183c49897))) (q (q (w 0x31662fe862c98af 0x1ae225bc4b70a49 0xe6262dc6031506 0x4b42944c5d869e) (w 0x31861a7839a98bf 0xf1c2718bd914b9 0x2d3e20b8b4e97b3 0x318e336836b0d6d)) (q (w 0x308658986011841 0x1ae2632c5b30b51 0x31a63018c6786fe 0x188a635c25d0569) (w 0xdfc53943cd879a 0xd3c5164c6d86fa 0x207c63686b698df 0x18d2636c5310a72))))) (q (q (q (q (w 0x123462c4c7188c2 0x119c3b8857098b3 0x16f45f588af14be 0x14dc5f5cb5913b6) (w 0x2ffc4554c738806 0x12b420b88a30d0a 0x13241e28c73114a 0x22a4201872313b6)) (q (w 0x3154271872298e7 0x2d644d8858507ee 0x22c45ba8c730e47 0x12cc32a4c7388a2) (w 0x229c63988b498eb 0x276c5d58bea98e7 0x198422887230806 0x290c5c74723914e))) (q (q (w 0x276e45489db1757 0x100c27c89b116c5 0x1c8c45289db07ee 0x1c8e5ba88b118e6) (w 0x22ac1da85bd16a1 0x2dba4edc85f113e 0x276a5a8c4670be2 0x22c431c84db16ae)) (q (w 0x2dd445685370816 0x2dbc2de8b6296df 0x2dd42d98b51115e 0x1a7a5b1c537115a) (w 0x15cc332877b1896 0xaac158819f14e6 0x2fe431a889d0502 0x119c23488af0fae)))) (q (q (q (w 0x217c44f83b508c2 0xed65ba88b10c72 0x2dd427e87fd16ae 0x217e205853709b6) (w 0x18da3b1c34f0ec5 0x22b25b7c60b0556 0x2e9a42fcb6310be 0xff461b4b63869e)) (q (w 0x22d442f8b8297d7 0x31b242fc8a70e46 0x276e45589db0b8a 0xe64625ca090aed) (w 0xdec233889d033e 0x1adc40f88af068e 0xc0429885391382 0x22ac4ed869f076a))) (q (q (w 0x314427e87fd16ae 0x102c31c88a909b6 0x22c45ba8661115a 0x227613486b6876b) (w 0x229c42f83b51705 0x16f42c343b58e46 0x1a5c5a8864d115e 0xb3a42fc8ad0b66)) (q (w 0x194417080a90686 0x30c0b948ab8d3e 0x1f0c3538b61115b 0x15cc3bd87710de6) (w 0x14924e0cb5d1132 0x29ca4edc449087e 0x18dc3eb82b116de 0x27023ebc46108d2)))))) (q (q (q (q (q (w 0x1ff442f88ab0cae 0x3144593810709fa 0x22c425688a916ea 0x27062a78b8e90bf) (w 0x31444ed885f116a 0x22c45ba88a9095a 0x229439188a71706 0x119c588485f876a)) (q (w 0x16f427588af017a 0x1a5c32685870b4a 0x2d5e27e87fd030e 0x41c5ec8c291621) (w 0x19943eb4b5d8a52 0x2d7423388af1156 0x4a441f818716ae 0x14a44ed87fd020e))) (q (q (w 0x22a42568c5109fa 0x1cfe39f81ee8faf 0x2e0a455ca070f21 0x22d42a0881f0fae) (w 0x1c8c4538b751162 0x217c29883b5114a 0x12b44ed8c508e47 0x1c8c5c78b830faf)) (q (w 0x2dd4454885f0a62 0xed645883b5114a 0x2f42391c4430789 0xb24328481f88ce) (w 0x1f5c4e0485f8cca 0x15403f47d798a2 0x22be30486b4914f 0x22c61e28607171d)))) (q (q (q (w 0x193245ac4a91486 0x16145f947d58faa 0xed65db83b49383 0x116a5abc00301c1) (w 0x8742e64b5d883a 0x2dbe2fe83c496c3 0x2b4a5bac3db0b51 0x13244e1403b8076)) (q (w 0x2f463038c569707 0x12da5ecc4e31395 0x104c1e24bf38822 0x31b613082429853) (w 0xf12639c6030d69 0xefc5f94bd597aa 0x31de3bb862097e7 0x19c263ccc410a55))) (q (q (w 0x2e0a338c3c50c02 0xf5422b4b8389a2 0x31362098c4c98f7 0x1b2a63ec3bb0ac9) (w 0x72a63fc293052e 0x11845304c8185ae 0xedc3d5865e9907 0x22a427789ca876f)) (q (w 0x10f457647ab87b6 0x32162d985ae9153 0x193261dcc3b0cbd 0x32262538c878cc6) (w 0x322e259813b0a5d 0x22cc1da87ab1141 0xed65c088a316b2 0xf143d5c4131351))))) (q (q (q (q (w 0xed65b983b49167 0x288c5acc43f0c59 0x116a5b9c4770b7a 0x104c22b4b81887e) (w 0x2ad623b8ab488af 0xf1423e85c71629 0x30ac58583c4991b 0x26ac3bd4c8f8bf6)) (q (w 0x324e10c86349923 0x2c5264ac2e3059d 0x11dc4f84b5996b2 0x32663bb8576992f) (w 0x274c2bb4c9b8c3a 0x12cc62f49d3940e 0x32761ef85ae98bf 0x2d1264fc4c90971))) (q (q (w 0x2712650c0ab0146 0x30e2651c5a90806 0x2bac1004c39877e 0x314e1ea8c52994b) (w 0xf12653c2110401 0x1ddc3114ca9888a 0x32b609181769957 0x19c2657ca170665)) (q (w 0x30c5954671944e 0x32ce269869e9963 0x289a65acaef0d65 0x32e62bf8cb78a0a) (w 0x1ada65dc6970d65 0x11243164cbd8cd2 0x32ec3164cbf878a 0x11d457d4cbb8c0e)))) (q (q (q (w 0x19ce26986729983 0x15a62388c770ad1 0x271263bc1110a35 0x14dc6374cc38b0a) (w 0x27841ed898098df 0x331e0918864998b 0x28b24d2c5411349 0x2342664c35f0a82)) (q (w 0xd341cd4ccb862a 0x333e0338898999b 0x334629b8a0b18c1 0x234a669c5850bd9) (w 0x11e42154cd586be 0x4946634cd788be 0x33663668ae0998f 0x210266dc0711179))) (q (q (w 0xc5460c4cdd80e2 0x3386038889899bf 0x338e08981170d91 0xd641cc82dd0d4d) (w 0xa0c14386c499cb 0xd3c5558c60850f 0x45408c86c699cf 0x156c2ab83c499d3)) (q (w 0x33b629c8c2299d7 0x33be1a4830d0731 0x1f62534c48b14d1 0x2c4324cf180ca) (w 0x2082679c8c7001a 0x33562ad855919aa 0x22f267ac27b0b5d 0x14e45a64cf79396))))))) (q (q (q (q (q (q (w 0x33ce0038cf299f3 0x1932632c58118c9 0x22f267dc4d30992 0xe3c4204cfd80ca) (w 0x340644c806519ff 0x3342681c3871171 0x2262682c1a10516 0x161467d4d07871e)) (q (w 0x342e26484b49a13 0x22e2686c4450bd1 0x34464208d0f8712 0x1492689c18b0342) (w 0x1ada68ac52b0156 0xe244204d1786fa 0x13fc62c8afa9a33 0x346e0fd85aa98b3))) (q (q (w 0x10aa5d8c4c91761 0x285428c4d1d8876 0x231c6794d1f8ae6 0x3486241857e99e7) (w 0x204042821b07f5 0xddc1b98cf29a47 0x59c04e816a9a4b 0x98c13286b8813b)) (q (w 0x34a610b82029a4f 0x2f365ff85851799 0x3154695c4030789 0x31d2696c5851a12) (w 0x193a63ac86513ca 0x22f2697c2c90cca 0x4445454d3180ce 0xc6418f8cf29a67)))) (q (q (q (w 0x34de1ea83c49a6b 0x13f44054d399456 0x2b62378c3070de2 0x2a2e1ab8a8b0e56) (w 0x9fa69dca430a51 0xe040f182630406 0x34fe21d84949a7b 0x21f26a0caab0735)) (q (w 0x2940e94d4381be 0x14ac26587229a8b 0xb9c16747238a5e 0x11726a3c6550c9a) (w 0x27e422e4d1d9a3a 0xf7457b845f13f3 0x13ac1fb83e49a93 0x353625686549a97))) (q (q (w 0x12b432682e70ca9 0x353c16786549a9f 0x2c9c57c4d51895a 0xa6466c8c6095f3) (w 0x354e06f8d4899b3 0x355606f80dd10f1 0x16a42d882170401 0x356609281769aaf)) (q (w 0x230a6adc19f1011 0x4dc55246f18de2 0x35761eb8d56954b 0x178a392c725065d) (w 0x23e2636c5ed18da 0x100c2d74d5f8712 0x358e58d8af89ac3 0x359640380dd08f5))))) (q (q (q (q (w 0x1c8a6b3c3db0b61 0xfd622f845b07ea 0x15e26b4c3db1aad 0x15922bccae10eee) (w 0x35ae35b86b50892 0x126a6b6ca7912ed 0x2dd44b4449b8886 0x21826b7c5950b2e)) (q (w 0x27e45a24d71851a 0x2f624fcc3db15c6 0x1c3413a4bd98992 0x35ce20485dc8e1b) (w 0x2be627583d715f1 0x35d609485530a55 0x35de001800901c5 0x32ca6bcc5bd0b55))) (q (q (w 0x32ce2d58c470426 0xafe15f8353065d 0x32e26bdc3d51ac1 0x29b457d4d7d9982) (w 0x2dbe53d8b6e94db 0x120c22d4d7f8c66 0x360e2e3862c9b03 0x16642908c510fa9)) (q (w 0xcdc2f285ed0d6e 0x1984326864f0682 0x7b4695869e9b0b 0x3614695c2cf13de) (w 0x1984327864d015a 0x17ac19e82ce9b0b 0x1acc35a843d05c6 0x33ec6c2433d8c02)))) (q (q (q (w 0x193c32680ad067a 0x18d430b433d8cc2 0x1a7c19381e30432 0x315c1e289c90806) (w 0xe142f285ed0b32 0xcf469583411a5e 0x33ec327864d015a 0x179421f85ec8bd7)) (q (w 0x1fbc03288569a57 0xf3442e4d859256 0xf36235829900ca 0x361e1e686890fc5) (w 0x1f84498829919cd 0x1944214d879b0e 0x1f626c4c8d90fb6 0x28ec6c388bd079a))) (q (q (w 0xf360bc8d851b12 0x14ac041857f020e 0xf843d983fb0a1e 0x116c0ff838f0b62) (w 0x79411281d10486 0x2b41a082cf03d2 0x355c27183e29b0b 0x361e001823f16fe)) (q (w 0x8946c283cd0209 0xf8401082e513de 0x9e400e808308b6 0x16c43d9852b020e) (w 0x90c1c781d103fe 0x2b41a082cf03d2 0x17346c38243070e 0x111421f844d0bfa)))))) (q (q (q (q (q (w 0x7a40f283b90892 0x2b46958341059e 0x16c42e643cd8b66 0x138c13c827d0c66) (w 0x106c21d87d50486 0x1a7c1e685e3082e 0xb3c4f781e503d2 0x17ac1dc8d2b0682)) (q (w 0x193c32680ad067a 0x19c3f743cd99f6 0x1c43e945eb9256 0x18c3f047b380ce) (w 0x326a6c2c7b31092 0x1c44274c9b88ce 0x36260448d849b0f 0x1f726c5c0570111))) (q (q (w 0x363647c88450316 0x17926c7c5410ae5 0x1a244994d918bfe 0xa343d04d939182) (w 0x36566c283b48f43 0x365e47980711089 0x25cc00580070ef9 0x2c00388689b33)) (q (w 0x12e26cdc00d11c6 0x1cba6cec5230996 0x3442880070016 0x344354d9f90a2) (w 0x368647d80070016 0x18d4549c4451525 0x16142d84da38c5e 0x369e2c285aa9b4b)))) (q (q (q (w 0x1aca6d4c4cb0969 0x180c2f2489d913a 0x11a4238892a9b57 0x14dc29c88389b5b) (w 0x36c624686349b5f 0x18ba6d9c06711b1 0x1e140f74db58bf6 0x102c22a4db78d96)) (q (w 0x15fc223816a9b73 0x12c46a54dbb8ab6 0x14bc59384289a97 0x36fe03387d89b7b) (w 0x255a6e0cd310fb1 0x36be6d7882b0a82 0x370e3f28067123d 0x184a6e2c6610d69))) (q (q (w 0x16cc2d54dc78892 0x2ee632b8bb89b93 0x3722540cdaf1501 0x17c442a4daf8b02) (w 0x1ad46e386b69b93 0x122424783c49b8f 0x37361308d9e9b97 0x110c5138a430ac9)) (q (w 0x14aa6e7c4d717d2 0xee424c4dd18262 0xefc24a4497892e 0x12663448840892b) (w 0x30da6e9c4670ae9 0x2afa61bc3bb091a 0x32d25efc5fb17be 0x373c35c4dd58cc2))))) (q (q (q (q (w 0x16f43174dcf8d6a 0x3766022813e9baf 0x376e336836b0d69 0x15bc28a84d10ac9) (w 0x289c4274ddd8292 0x2fa4426881b1bba 0x214431a85c71486 0x37766ed8c630892)) (q (w 0x15ca6efc85115dd 0x1fe4422819f1922 0x1a7c62b83010636 0x3246298866d10a2) (w 0x189c6488cb7109d 0x11246ef8ddd0502 0x32de4288c631bb6 0x324a6eec2190c6d))) (q (q (w 0x324e4288aef0b92 0x2bbc6498c110d3d 0x15da608c5c910a2 0xe6439c8a0718e2) (w 0xd1c42287f9033e 0xc0419083250432 0x31c62e4869f0d6e 0x2164649c6831081)) (q (w 0x304463886611bbf 0x2bec2438cba98e3 0x30444288c71109e 0x32de65b8c719b3e) (w 0x20f6428883d15f5 0x181c62886851095 0x214c34b88510d66 0x2a7c6764de18b7a)))) (q (q (q (w 0x181c35a8375108a 0x1344426881b078a 0x37845218be915de 0x1a5c6cf883d109e) (w 0x210c42885c90b8e 0xa04648483d996e 0x181c57d884f0c6a 0x2bbc316885115de)) (q (w 0x30446cf4a9f90a2 0x1a7a54fc83d153e 0xba434f4c118642 0x2a7c638866d0d6e) (w 0x102c426483d907a 0x31c6205851c953f 0x214a648c4910789 0x4cc2944cb78b7a))) (q (q (w 0x378e20185d09bc3 0xb126f2c69d0442 0x1c0c38b81f903b2 0xccc00a80970d8e) (w 0x26d44dd8275065e 0x379e11583970e62 0x37a64dd80330665 0x8ac1cb8de70e62)) (q (w 0x37a61158de89bcf 0x21326f5c22b0bb1 0xfdc4d84ded8a6e 0x246364def8806) (w 0x2d946cf81fb059e 0x161432686550cca 0x37ce1ed8a3c9be3 0x5a26fac5c50b55))))))))) (q (q (q (q (q (q (q (q (w 0x17446234df7868e 0x12d26fcc1e3046a 0x1cba6fdc3e3000a 0x37ea6fec3e10962) (w 0x1cba6ffc3c5082e 0x30ce61984b30846 0x37323d9c0830f65 0x2e1c6958bff0b8a)) (q (w 0x37f41fb83c51bfe 0x198c6f9858510a2 0x37c26e6ca510cca 0x367c2e285ab0046) (w 0x29442c28bff04c2 0x7ec5b282429be3 0x367c2e285ab0046 0x1d626feca510b0a))) (q (q (w 0x5a44cc881b17a6 0x13d4054809f109e 0x21241e383e30e5e 0x1416743e3857a) (w 0x97c11c884307c6 0x21343e688571bfa 0x10ec21e843f0882 0x34ac6f88409082e)) (q (w 0x198c6f98851078a 0x161432a8a510cca 0xf8c1eb8a3c87c7 0xb3a1f1c85d1b9a) (w 0xf8c1e64759815a 0xcf21f1ca510b0a 0x34ac57e4bd38b0a 0x198c33282cf16ca)))) (q (q (q (w 0x24001858510a2 0xf345288bd307c6 0x1eca6e6ca510b0a 0x2a1441f8211042a) (w 0x98411f803f1b3e 0xf5c61947b39092 0x21442f68d2b078a 0x2f4c1f180031be6)) (q (w 0x3734266865514a2 0x37cc3d9483f8b0a 0x17142d5804717fe 0xf8c41f823b1b3e) (w 0x3734327866517a6 0x8445b7858514a2 0x2ffc6cf85c50b56 0x199441f80470476))) (q (q (w 0xf8c6e6864f099a 0x16144288a5117a6 0x17f42df83c48477 0xc11f8d5687c7) (w 0x1cba3d9c23b0b0a 0x193c12180ad03fe 0x29443328d2f0c9a 0x8ec2c285b103d2)) (q (w 0x146ab47b38f66 0x133434b8674907f 0x1a8411c87590c9e 0x16c410b87b31b3e) (w 0x2a1611d89b10b0a 0x294241fc83f059d 0x1954542885d0cc2 0x8d411c883f0c9e))))) (q (q (q (q (w 0x16c410b87b31b3e 0x1ece11d89b10b0a 0x170c1e286630799 0x1ecc695823b1362) (w 0x8ee52888510b0a 0xb421ffc3ff0ba1 0xb461738649015a 0x1ece2a284190a4d)) (q (w 0x20fe24e8ba318ed 0x2a161bb83731b3d 0x1ae401e844d00b1 0x2ce202cc16502d6) (w 0x1a1c65b4ba38772 0x367a619c84114a2 0x216265bc3210636 0x37c64298dcd8476))) (q (q (w 0x368c34f84d316dd 0xee4215899e96df 0x37f62e48da29be7 0x213a456c17b1159) (w 0x278e4f187d30342 0x5926ffc0571365 0xfdc01088a9146e 0x1c445e845d08b6)) (q (w 0x226408283891082 0xa8403c80771bfe 0x101404042a1918e 0x26ca6ffc50d146f) (w 0x38064638aef0f7e 0x37fc701cdbb1671 0x231c57784d11c02 0x37fe1d582a102d6)))) (q (q (q (w 0x2bbc6ff87bf18ad 0xeac150816b118e 0xab467980b719b6 0xe841d283a7054e) (w 0xe2442083871132 0xe244208387163e 0x13743798b408543 0x14e42b98b4d0ef6)) (q (w 0x38060c08dff8212 0x20445e844108b5 0x381644c8071163e 0x22f2703c6010d71) (w 0x3804460807113e2 0x22fc46182a11042 0x231c27e850918ae 0xe2442083871132))) (q (q (w 0x1172150c385116e 0x381445e82ad07f6 0x22641d38071163e 0xfee1c48841070e) (w 0x27c646684671179 0x74a1fdc2a107f5 0xbcc2e680a91512 0x134c26a869f02ca)) (q (w 0xfdc6918041078a 0xab422e845b19e6 0x2c7c45e82b3054e 0xe941d388c700e2) (w 0x21041c388990742 0x74e1fd82a10712 0x2264463807119ed 0xfdc1c48841070e)))))) (q (q (q (q (q (w 0xe9646384d1078a 0x116c691804100b5 0x2c7c45e82a708ba 0xfec1d281d300e2) (w 0x21041c38899074e 0x3612020c2a10712 0x22646608afb165a 0x231c5778389070e)) (q (w 0x2c44084882080b7 0x1354062818702d6 0x11e462b83c50ffe 0x1c458f88bd00f2) (w 0xe9c45f805b1186 0x22dc1c388990742 0x231c5778461070a 0xe24420804107fa))) (q (q (w 0x2c7c23c88bc80b7 0x16c628889900e2 0x21041c388c70082 0xab467940418712) (w 0x15244fd405b854e 0xa8621d8d0c83a7 0xe1c1c48b1f1081 0x50a1fdc05b074b)) (q (w 0x1f6267bc57f09da 0x331422e4cfd99fa 0x21041c3889919b6 0x3382686c0410712) (w 0x38061c48841070e 0x33144fc8c0f0b5d 0xacc1ff898113c2 0x343470088bd163e)))) (q (q (q (w 0x210402083fb03ca 0x10646383870712 0x373c35b844515e5 0x28321fdc3fd15de) (w 0x2b92506c34d0332 0x35c4324c0f89e6 0xefc2874d0d81a6 0x13945d84e018772)) (q (w 0x36760558d9c9763 0x1eea4f1c9e31b19 0x11f46c147bb801a 0x2c0e1fe8b0288fb) (w 0xf8a378c3930de1 0x29d45cc43e38b32 0xede2c983b69733 0x37f2664c1991991))) (q (q (w 0x7b462b4d8383c6 0x2cf60f58b3c9b1b 0x308266fc19f19bd 0x60441c4c218a9e) (w 0x238c6cd4dfd92ce 0x133433a864e9b37 0xc002813e9c0b 0x382e1528db09c13)) (q (w 0x2e164d885851709 0xfd20a2c0030289 0x169c6944e0d883a 0x281c2b940238046) (w 0x24c423487f49a53 0x38462058b8a9c1f 0x2daa709c43b084d 0x16643174e158b32))))) (q (q (q (q (w 0x1f0c56c4e178b2e 0x176270dc7711c33 0x64c4124e1d8be2 0x16ac60f85d09c3f) (w 0x388e02a80849c43 0x17942f180470485 0x11c12e82429c4b 0x16ea713ca5b17fe)) (q (w 0xbc434f47898f12 0x1f9c23589209c53 0x38ae20e899e88d7 0x38b62f28d2b0c2d) (w 0x1e6a717c3810d6d 0x25dc003800b001a 0xc21086be9c63 0x38d6205851e9c67))) (q (q (w 0x2c5271bc40b0bb9 0x38271cc62d089a 0x28743534e3b8146 0x101c0174e3d97ba) (w 0x38fe2ad8af4880f 0x1c005800d03a9 0x340e74e418b2a 0x391637c872c9c87)) (q (w 0x374a723c4ad0c99 0x3043644e1b9c36 0x1dc42a08e189c93 0x2e962118ba49c97) (w 0x1e7e56c879f15c1 0x393627583f715d9 0x393e2c383e10b5d 0x1f4a728c60b0c65)))) (q (q (q (w 0x2ee4353428f851e 0x8ec42a4bb98a36 0x19cc34f485990b2 0x3902729c3210b8a) (w 0x304634f8c110636 0x2bf62de8cb315f9 0x32ce26d80df1ac9 0x2034005800d08f5)) (q (w 0x1eba6b2c80d000e 0x25ac006800b000e 0x3400381d08f5f 0x2c00388709cab) (w 0x18ba72bc925001a 0x18d272cc69f0d5a 0xabc2e48e5b87f6 0x35b472d4e5d83ce))) (q (q (w 0x373c3194e5b8d1a 0x19ae33583c50c0e 0x1ad435b860715d9 0x35b472d85c70cd6) (w 0x189c34f45c78d1a 0x424415466b8d6a 0x19ae33585c69cb7 0x10272fc5bd188d)) (q (w 0x346cc8e618d06 0x19ac2cd86610cda 0x171e2e382a91cba 0x3662335c38714e5) (w 0x39043dd8a590d06 0x1a346b68a73801a 0x33cc2e3837506f2 0x35b62e3837506f2))))))) (q (q (q (q (q (q (w 0x1f6a6ccc6610d3d 0x102c4a34db39b66 0x46c72d4e5d9242 0xabc2e48e589cb7) (w 0x2caa2e3c5c71ada 0x1a0c3be4d6d8816 0x18245398cf28efb 0x171c190831b0b32)) (q (w 0x33cc343876c94e7 0x39662e3831b0642 0xc6c190868719e5 0x396400389690b8e) (w 0x39662e383210636 0x3964005868712d1 0x171c18d832119e6 0x165c1d4862e9cb3))) (q (q (w 0xc845398e59001a 0x166c35a85c70636 0xc6c5398e59001a 0x9bc72f85c70642) (w 0x171c18d83211c82 0x171c190831b0cd6 0x18bc34c88ae8753 0xea41bc82a90b8e)) (q (w 0x1a1c4bf43a994e6 0x33c06188068b37 0x19ae38e83348b8f 0x1a6645b822b1195) (w 0x2c006800710f9 0x65c0c987ce8e3b 0x44408d881a832f 0x1ffc06288be915f)))) (q (q (q (w 0x61c3f340c58b8e 0x256c38e497f8306 0x34003876c8e3b 0x18d23b6c9690016) (w 0x12b46b14a73890a 0x2b7c20188a89cb3 0x22b2731c4ad0a52 0x8e46d54e658212)) (q (w 0x399e03889209b57 0xe6a734cd871241 0x6141cc4e6b851a 0x113430b4e6d860e) (w 0x168410485ba9cdf 0x19be269866e8413 0xb1432f87190f59 0x154c35b471985b2))) (q (q (w 0x1eb64a289331052 0x39c634186891281 0x265e56b89971201 0xada56bcb5b13d5) (w 0x17c46f54b5b8432 0x20a42ad8b389ce7 0xb3a73ac4f71272 0x14ec71e4e778012)) (q (w 0x32bc28e4e3d86be 0x1b6637586d89cf3 0x39ee13582650109 0x118403a80850fc5) (w 0x14c40b3407582f2 0x1f8c031884a9cfb 0x3a0639d8bee9cff 0xeda236c46d0be9))))) (q (q (q (q (w 0xe6429f853d05ba 0xede2f88ad90d4a 0x17d629f853d0e85 0x9d2741c4230bd9) (w 0x19746db47258e4a 0x7fc5c446598cb2 0x2e2663f87848cbb 0x36de13a801503f1)) (q (w 0x14f431d846f0e7d 0x2b643528ae10a7e 0x1ccc39b87c314fe 0x11bc2bb463b8736) (w 0x18ee2f8863a8e7f 0x3a1648e80711095 0x14fc29e846715a5 0x2b64570873f0a6e))) (q (q (w 0x1ce43e18a7f140e 0x2b4e1cd87330e6e 0x582743c12b1405 0x1c046db4e89809a) (w 0x161449d47018d8a 0x2b0a6dbc6871ce2 0x28fc1ce4e8b8966 0x2fb62f78bec9d1b)) (q (w 0x15044998c5f1051 0xf42747c5310a6e 0x311a1e8c6c90e92 0x1a4460c47498422) (w 0x2f5c2ee4e91982a 0x2f5e4dd8a870666 0x2d7a749c1170d79 0x16f434f4e95883a)))) (q (q (q (w 0x22fc6db864e9d2f 0x7ec6fa4e99927a 0x24ea74dc5851beb 0x21d474d8e9d8d0e) (w 0x22fc74c89e10cca 0x22fc738893d046a 0x3a66032891c846b 0x299c6eb82611b45)) (q (w 0x21d274fc59d127e 0x2fac264850f063a 0x3a7c74b829f0536 0x2a7431a4ea1927e) (w 0x1cfc1db4a9d8902 0x2a1c39d8a070f82 0x17c42ec87930f22 0x15bc0c68ea1076f))) (q (q (w 0x174c11286a11216 0x3a8e13c8e9e9d43 0x24cc41481b313f5 0x41c08d81090a62) (w 0x39b41998ad9100e 0x2a1c39d86d10f82 0x3a8c2f885d90f26 0x278433e8ea1126a)) (q (w 0x193c32885810b0e 0xd3c35088bf1272 0x174c112884b11ea 0x27ee31c88db046a) (w 0x3a7c14f829b10e9 0x2e244f54e9f927e 0xafc2ec82f503de 0x1cec3688a87065e)))))) (q (q (q (q (q (w 0x17c435287cb0f82 0x1a1c332893b1d3e 0x24dc4fd865713c2 0xd3c35088bf10e6) (w 0x8d42e9822511ea 0x22fc738863911b6 0x27ee20985e8846b 0x13345c4cdef0789)) (q (w 0x1a1c6db893b1a56 0x3a7e49e88bf1272 0x3a7c750ce71117d 0x32345c087cc9d3f) (w 0x21d25c0c4ff0902 0x1f3431a860b053e 0x3a965da8b389d47 0x22fa753c7e31052))) (q (q (w 0x10fc58a4ea99d3a 0x16f4350845b0f9a 0x3ab623089b69d57 0x14dc01d4eaf9d56) (w 0xedc39f853f0a7a 0x3abc49f8ad9166a 0x174c49b890b08a2 0x26da01dc18d0c72)) (q (w 0x18d415287e308d2 0x26da1dbcead0b7a 0xede1db893f08ce 0x16042f88aa30c9d) (w 0x2474757803b127e 0x2a1c3e18a07076e 0x19f439887330e72 0x24d40c6839913c2)))) (q (q (q (w 0x2cd2756c5d3117e 0x50c3988a871692 0x14244034eb19272 0x12a47588e6d1d67) (w 0x3ac632786510b02 0xbf42988b71134d 0x26ec50983310a36 0x1ef275ac11b0dd6)) (q (w 0x1f041cc8ad902f2 0x1ef61a78eb50e62 0x120c3f1818919b1 0x1ef44994eb588c2) (w 0xd3c3288eb1093a 0x293c4034eb19d6a 0x1a943e5873b1cda 0x17c47588eb58cae))) (q (q (w 0x22fc49c8b81127e 0x27842e9834f0d42 0xa9403287e29703 0x24e42de84ff1b62) (w 0x142406281729d63 0x1024298852b020e 0x2a1c3e18b3515b2 0xe6439887330dd6)) (q (w 0x15fc73a88069d6f 0x3adc0bc818502fe 0xd3c45f87bd1266 0x13fc6e547bd93c2) (w 0x118449c8cd90fc6 0x5fc75388069ceb 0x1ef473a81850312 0x160424e89e11272))))) (q (q (q (q (w 0x17c475a864f0ca2 0x2e0448e8eb1127e 0xd3c45f8ead13c2 0x2ad475547bd9096) (w 0x16f47514b819272 0x2c44083852c9ceb 0x191473a84611392 0x315c4998b8118aa)) (q (w 0x14c429b86630cca 0x24e42de8ba71d2e 0x272c48e452d831a 0x16cc2d285031936) (w 0x63449c864f0d3e 0x7bc2068b349703 0x1e143a88b3f08da 0xa4c63f80330f12))) (q (q (w 0xe6c4d381730e7e 0x1bcc5438a7f140e 0x1f043e387c90e76 0x2e0432b86a50f96) (w 0xbe4296893f0be2 0x21cc49b8935031a 0x167431c85d3069e 0xc0c18283090602)) (q (w 0x201c2848307100e 0x3aa43de8a3f060e 0x3a7c42588f5117e 0x236c45f82351ce2) (w 0x5fc7538934846b 0x201c49c818d0312 0x133425a446d830a 0x175428e452d8caa)))) (q (q (q (w 0xe3c11a47518d52 0x1ef63b78572846b 0x12325c0c5371645 0x297c5dc4e7589fe) (w 0xb0419a4bb98f86 0x8d61c382349d3f 0x192c56a81531385 0x2d72751c41d0bda)) (q (w 0xa4454d4ea7888a 0xe6c06483050606 0x1b3c39881730732 0x1ca44dd805f00ba) (w 0x24ca755c34f0662 0x3aac083811b03a6 0x24dc4858ea50fc6 0x24ea756c8731272))) (q (q (w 0x24fa758c687076e 0x24f4757803b0c76 0x24ec758891d1d46 0x24d433e89e10d0e) (w 0x2a1c45f89371216 0x281c39987c30e62 0x5e4140839b0e72 0x7a474b82ba8077)) (q (w 0x27bc168893b03ca 0x14a44f08687059e 0xec2a481b718be 0x42411289331052) (w 0xcc419781070236 0xa041cd87311376 0xd3c11a82bd117e 0x5e446d884b11ea)))))))) (q (q (q (q (q (q (q (w 0xaee06686bc8077 0x14a44f782d11d2d 0x236c5b185311d1e 0xb447478d468a93) (w 0x281c6db83cd0aea 0xe6c66c8739127a 0x152449f829908e2 0x24cc4f086871276)) (q (w 0x1f8c75581070236 0x242c0d981af126a 0xaf445f8873126e 0x5e446d834f046a) (w 0x7c4112827e9d1f 0x1c6c4dd82ff065e 0x3141838e6d0e62 0xd3c751c8bf100e))) (q (q (w 0x363c28489349d5f 0x281c3988399147e 0x42419887291376 0xec7578e8f1052) (w 0xd3c11a82bd02f2 0xee46d884b11ea 0x107449e863b1669 0x152449f83f50812)) (q (w 0x1a1c758893b123a 0x24e449b890b13c2 0x1ce45038a87117e 0xcc408d8933020e) (w 0xa041cd87311376 0x236c11a82bd069e 0x15240e989348a93 0x46c08489331052)))) (q (q (q (w 0x1cc44dd8331020e 0xaf449c82810736 0x74e46d834f046a 0xe6c39c8a07076d) (w 0xbe41cc43b7869e 0x26ec2a4c9a70e62 0xd3c08d83311702 0x18d42228c568c77)) (q (w 0x3a3e49c85bd1bae 0x36dc1e682d115a9 0xedc66c891d127a 0x24ec4f0829908e2) (w 0xaf431d89330d0e 0xb4646d88bf046a 0x59c0b182ef059d 0x315c620805718be))) (q (q (w 0x24e416887e30a16 0x212c31d893313c2 0x236c45f8235057a 0x315c02b807e85a3) (w 0x3aac50187e3004e 0x242c08380a90262 0x236c4398939126e 0x212c11a82bd117e)) (q (w 0xb44747893e876f 0x24ec31d8933076e 0xaf445f89e10d0e 0x236c01d81d3046a) (w 0x212a168c8f51096 0x1b3c2a443b79d5a 0x46c19887291376 0x363a2a4c84b1266))))) (q (q (q (q (w 0x4241988729140e 0xaf416888290c77 0x212c47a834f046a 0x142451f42d191b6) (w 0x26ec398839915ab 0xedc41481090662 0xaf445f82d1126a 0x212c47a834f046a)) (q (w 0x23d4236803b11b6 0x74c75742d19096 0xec1688807030a 0x23d411a82bd11b6) (w 0xee45f8e711096 0xea0e9c2810735 0x34a4394403b871e 0xd5c31d42358662))) (q (q (w 0x46c29b8a0e85a3 0xee1c3803a876f 0x18ee1be837f10e9 0x36644a1c67d1285) (w 0x251431d821d0432 0x3aae5c789e09d1f 0x1adc756c66113c1 0x3ac66e289e09d5f)) (q (w 0x250a5fbcbf71485 0x3a3c35b89438cc2 0x1bac4d389330aa6 0xc1c4a2839d0e62) (w 0xb40434e8f8502 0x177c2eb893c9d6b 0x3ade2f785810812 0x41c08d852b1265)))) (q (q (q (w 0x26ec17e83309d73 0x3adc75c81731d77 0xe6439886eb150e 0x3ab432786b3068e) (w 0x3af642588f5117e 0x315c75fc6010b0d 0x29646cc8b8f0b8a 0x24e475e8301147e)) (q (w 0x12745a64ebd8c76 0x194449a811b1d83 0x154c357855d1266 0x1abe4258ebd0a62) (w 0x1dac37982fd134d 0x127475686509d7b 0x22fc2a48ebd0a36 0x23d442589330236))) (q (q (w 0x3b0676086508a93 0x46c76086ab1d61 0x154c2ae8933126a 0x236c3578eaf0a62) (w 0x1aae01d89451096 0x1abe45f8e8f1095 0x250c3278eb70d65 0x1bac54381731d72)) (q (w 0xd1c75749438e62 0x201c06289431cda 0xec4258945117e 0x2c8c4d3494391b6) (w 0x157449989351d1f 0x250c758c5310aa6 0x23d446d86ab018a 0x1aae01d89451096)))))) (q (q (q (q (q (w 0x1cc43758ebb1681 0x23d41a688bf0736 0x250e46d88290212 0x278275bc53918ed) (w 0x3ae655f85871d2e 0x326c21f89a91239 0x36643f185b318ae 0x3ae449f89e10532)) (q (w 0x9a41c0894305d2 0x24e432786b30bde 0x251447a8eaf126a 0x1ab475549438076) (w 0xec4a28eaf1286 0x250e42586ab149a 0xe644d4c50b147d 0x24d42a48a43182e))) (q (q (w 0x14c447a834d1272 0x1b4475e83308a93 0x151c4998c770ed6 0x22fc328849d0a92) (w 0x212c08488f5069a 0x25144a18ead0a62 0x236c35588290076 0x250e1fd857e8a93)) (q (w 0x293608486eb1159 0xd3452687311cd9 0x23d44258829100e 0x22fc46d86ab0a92) (w 0x1ada355cea10a93 0x3afa526c2e305ce 0x366462b864d0b8a 0x18ec1678325015a)))) (q (q (q (w 0x19845c786b706fa 0x251449c8ea113c2 0x2bfa31dc03b0d56 0x19845c786b704d2) (w 0x251431d8ea113be 0x250231dc03b0d56 0x236c15e82c30a92 0x1abc7384549917e)) (q (w 0x22fc403884b018a 0x3992355c84b1d46 0x20a4357c1090f6a 0x22fc403884b0d56) (w 0xd1c75789448d57 0x152431d88f50d56 0x9fa31dc8db0076 0x18ec73846ab83fe))) (q (q (w 0x46c11a463b917e 0x154c2ae8933126a 0x2a5211ac5311096 0xc435e47b58212) (w 0x1b145a080c9019a 0x1b9c367815104a6 0xc1418183310e52 0x24dc485839b0732)) (q (w 0x14c447a88bf10e6 0x8d441487b50212 0x285c5cb40319096 0x1af401a8037066a) (w 0x46c0b980c9019a 0x6bc2488eb4806b 0xa5414b87e3127e 0x24dc48580350d8a))))) (q (q (q (q (w 0xe74591828110e6 0x24cc49a8c171352 0x20a42a98be90aba 0xc41a5834d0692) (w 0x212c47a88bf1272 0xd3435740318a62 0x201c0628eb11052 0x236c2a4863b0062)) (q (w 0x23d401d8945117e 0x23d4425846d1096 0xd627f8c2e8063 0x1ada01dc4d502d5) (w 0x14046e5423589a6 0x198435b42538afe 0xe6417a83308a93 0xc61c780308c77))) (q (q (w 0x126e4cf849b08b5 0xc2357c37910e9 0xbec1974031870e 0x134c59e46e784ea) (w 0x299c6eb8e9716de 0x1ed649d8939127e 0x2a8a4d4c0711239 0x277e52d83cd0bde)) (q (w 0x2bf254ac0310721 0x2a8e2c289b1189a 0x315c2fe848b0f99 0x1a9257ec939127e) (w 0x26ec3e186e717da 0xd3c3988733136a 0x22ce62988b295ff 0x1a9c3e4cbe70f91)))) (q (q (q (w 0x105c62b4b23869e 0x14dc49981290a56 0x24742338b230a62 0x201c3f18afd1166) (w 0x6640cf81a11052 0x3a7449c8aff18c2 0x1ed2459ce711b6e 0x22cc140828d0d36)) (q (w 0x36dc1e686570cc6 0x25147388e9d0b3a 0x1b9a459c8bf1146 0x1c9257ec9b51376) (w 0x1cc44f582f505ee 0xc9a392c34f15fa 0x18d422281e918ae 0x299c6eb8d831b46))) (q (q (w 0xa0414687b5127e 0x22cc49e822b0e4a 0x24d44f08e9d0b3a 0x228c45f88db1272) (w 0x2a5447a89450062 0x124c5d68d7e8f6b 0xa2c49f87e3035a 0x22ce49c8281051a)) (q (w 0xf1257fc5b3188d 0x2c8e3198a7b0892 0x1e0c2f981ef1bd5 0xb0435e86c70d8a) (w 0x37a419782bf0586 0x7d40f989bb150e 0xd3c4f589ed0e62 0x171443a4b3d8456))))))) (q (q (q (q (q (q (w 0xf342d5824b0cca 0x2504363858503b6 0x7d40f982c30582 0xafc199803303e2) (w 0x24dc48589ed065e 0x26ec1a788bf10e6 0x277a160c9eb0e62 0xb041128e710b0a)) (q (w 0x22fc4f587330f86 0x3aca160c93b069e 0x1a1c16082c3860e 0xb064a288bf1166) (w 0x212459c2c313d9 0x124c2bf8afb0896 0xa2c49f87e3035a 0x250649c8281051a))) (q (q (w 0x22cc0fb82c31679 0xb0449e822b1282 0x23d454a87b513c2 0x22fc43989371216) (w 0x236c4a280311146 0x133c50d816883ef 0xfc6a383f5096a 0x334c63680090086)) (q (w 0xb0601889390b0a 0x351a161c22b1279 0x2d746368009096a 0x314c1e284790826) (w 0x1c4031891d0fc6 0x24e46db83cd0cc6 0x1a1c49d80311146 0x299c53947b5917e)))) (q (q (q (w 0x1d3c20648b3927e 0x10cc29b840d8f06 0x39cc2ed8ad903de 0x1c9c4dd8ac50f82) (w 0xa141448a99065e 0x242c14088b30be2 0x10ce48e8873126e 0x10e429b840d03dd)) (q (w 0x96c3548deb0bb6 0x1e2212dc7c10be6 0x2b8430f82d508de 0xa9c49f88750be2) (w 0x21cc49b82b3055a 0x39cc6d7861e881b 0x96c20688b30be2 0x7c40f98727158a))) (q (q (w 0x18e434682750dce 0x1e74343893b123a 0x35cc1fa425b95fa 0x338c499878503de) (w 0x1e3419981070236 0x10cc12d870f1432 0x1c4031891d0fc6 0x1ed449e806900da)) (q (w 0x228c43989391216 0x7dc46d89450062 0x96e45f86870c72 0x24741608c531851) (w 0x36dc1e6866300e2 0x24ec01888a31272 0x3a4a160c8bf0d0e 0x17c430f44338226))))) (q (q (q (q (w 0x10cc33582fe8dcf 0xa2406286c51532 0xeac45983010646 0x24dc48582750502) (w 0x22ca335c8bf10e6 0x29fc562840d1ce6 0x10cc0f783350e4e 0x7cc13986c50e7a)) (q (w 0x21cc49b890b05f6 0x247403686870d1a 0x9ce03187e300e2 0x103649f82b31165) (w 0x1e143638ce31d3d 0x103473981ef0f06 0x19ac3878a190f1a 0x24743f181b504e6))) (q (q (w 0x1a4036807100c6 0xd4c41482c1127a 0x96c1a3835706aa 0x22fc439890b0d0e) (w 0x236c4a280311146 0x2e2212dc63903ee 0x24ec1e686631a56 0x8ac49e86871b6e)) (q (w 0x236c49c825b044a 0x24d401888a3117e 0x212c45f89e11ce2 0x9ce06482ba84b7) (w 0x1f8c0df848314d9 0x24e40388063123a 0x96c45189e11096 0x2bea12dc03103ee)))) (q (q (q (w 0x96a15dc57f0ab6 0x22fa0fbc1f70712 0x375c49f425b8d0e 0x9d42f78281051a) (w 0x161449e822b0bb2 0x1cc41cb42c18b02 0x181c1e2435395fa 0x24fc6eb8a7b0992)) (q (w 0x8ac1a98281051a 0x29643288db7127a 0x198449c82bd05ea 0x22fc6db833c86ab) (w 0x1f8c4598c54881b 0xa04146828b14ce 0x1c4456282750582 0x24f4115832f0e4e))) (q (q (w 0x24ec45f8355081a 0x375c5e888068583 0xa34398893f17de 0xcbc1a989bb0502) (w 0x103417b893d0456 0x236c49c82c106aa 0x7dc01888a3117e 0x22fc738893b126a)) (q (w 0xb0647a825b13c2 0x67c1a9cd290f21 0x315c49e88071bd6 0x154c3ea85810b0a) (w 0x17bc298855f0ac2 0x24e43308dc50a92 0x1a1c738893b126a 0x27841a68829068e)))))) (q (q (q (q (q (w 0x22fc46d88f50582 0xb060fb80311146 0x5c41aac3891095 0x1abe1ba86ae8cd7) (w 0xde435785c51821 0x15cc03a85708d5f 0x9941358791140e 0x11242f786131bd6)) (q (w 0x1abc35b8dc50a62 0x24ec1d48a590b02 0x371203ac93d0cc2 0x16043578deb0bde) (w 0x286c5ea46af8cc2 0x1ada388c3bb077e 0xdd42e1874f9486 0x1f544f782cf1b32))) (q (q (w 0x1abc3268711015a 0xaf41978727158a 0x8ac33083a91272 0x236c0fb8bd3127a) (w 0x2f4c03a80311146 0x24d4160825b1276 0x236c01888a303ee 0x2b645f8e7113c2)) (q (w 0x1a603680690d8d 0xa1414481db06aa 0x21cc49b890b04ea 0x1d62142c3a9127e) (w 0x184c52c864d03d2 0x1c4633386b68513 0x24f422486af0511 0x2f4c3308dc50a92)))) (q (q (q (w 0xd1c01888a311b6 0xb040fb83a9015a 0xa2612d893b13c2 0x188430f83ef0b75) (w 0x1d2357c25104ae 0xa123c1ce71057a 0xbfc16782db0116 0x184c0f4871f00ea)) (q (w 0x19ac6e285490892 0x1b4449a8783066a 0x1c4c206893d0456 0x22fc73882890f26) (w 0x27840fb825b0752 0x228c16080ad068e 0x1b1a03ac8db0062 0x1cb41b1810f021a))) (q (q (w 0xd52142c1db0df2 0xa141a887ad0236 0xcd403a81f503e6 0x184c368824b0f06) (w 0x24f422487930456 0x19846e285490512 0x27841d48e71081a 0x21cc49b890b04b6)) (q (w 0xc445188bf11b6 0xe4c49a81f70d42 0x1d605683470582 0x15fa056c5fb0c65) (w 0x212a0f9c1ad0926 0x6fc69041f5818a 0xa162688b2284b7 0x20a2144c4810c69))))) (q (q (q (q (w 0xd1c1a685490aba 0xc1c56a88068583 0x2bf21a8c8f5117e 0xe5c398840d0586) (w 0x236c1608351117e 0x1d454a894103ee 0xc445188f513c2 0x32e2160c8bf1ce2)) (q (w 0x18c3f181bf0906 0xe2442589391d0a 0xc445189e10582 0x2ee2018c07503ee) (w 0x39e203ac5370236 0x10c1fa41f78816 0x28c403a42c18bda 0x102c5cb40758236))) (q (q (w 0x97413285e88587 0x37a456985da86a3 0x1cc4543822b0be2 0xd561a7828d0736) (w 0x18cc31a860b189d 0x120e2458c9086c7 0x8ac197436386c6 0xac415588748c17)) (q (w 0xcbc04b8c808c27 0x100c5b040978666 0x100c5f4466b9b32 0x17e238fcd990a92) (w 0x124431a472d8f32 0x19b46e344918b7e 0x1e0e3c685dc8cdb 0x1f8a3ccc53b1771)))) (q (q (q (w 0x2b2a3d6c28d1166 0x123c51347b58816 0x6f60de8252891f 0x94e2ab848d0575) (w 0x18ba46dc05502d5 0x14dc4aa493b96de 0xdb46794941932a 0x19449749df86d2)) (q (w 0x29b62e08a7293db 0x2da254ac0651241 0x2a665a6857309ba 0x24c21b0ce4506c1) (w 0x14dc3534acb80ca 0x181630285e895a7 0x375a56ac0711251 0x206a57ec26904c6))) (q (q (w 0x8e43024b2380e2 0x2a5654a884e8c0b 0x2cf646485bd1199 0x1fba565cacb0fe9) (w 0x1fbe6d687e108ce 0x2c923f8c0650fe1 0x17142d74b258216 0x2da60368ce896c3)) (q (w 0x1fca5b7c0711259 0x1a144644bd180c6 0x11a448f4bed8d12 0x313e2b985770a6e) (w 0x1a7c26884030a1d 0x172415886349903 0x336c4204c91890a 0x6b9c6891a43))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(17,15637995687),(24,14362820694),(26,9187564041576979857568),(29,8117526762517664342156),(32,12953460790),(44,626464157735231702525732356240),(45,869293696008462390),(52,14942159963120948469778),(58,8458542304514273450104985848602655),(75,52174511276858908223245567086349860904),(78,8117414157133615882380),(86,1139543212648169648),(98,117657944973335),(160,981886983952629915),(161,1026944424327389391),(162,981886983818403975),(203,684626314707345437),(222,1026944424863801489),(229,282280554095039643588122443794),(231,91819019944070),(232,94018043199622),(233,1441249191900184608),(234,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(249,1085491220019667089),(250,963857191877132311),(251,264946977058585754074440089626),(252,10847144912192706764806),(256,95668787273862),(257,126455112851590),(260,1621361843598065703),(280,10994520702001000833034),(281,10994736874783114616842),(282,139102986608828),(285,1094503917570736158),(286,1062978718233223343),(289,837765199746654346),(290,1053937981860438154),(291,1053944578930204810),(292,1053944579064422538),(297,75264524628598619060306077),(301,1013430876330533009),(313,117570471175457090184601610),(322,1085492869354619056),(323,117269494144196338226946082),(324,1085495068646301872),(327,5829819707764255350814),(336,129206643695786),(349,9187505493131415257245),(351,11585118260682304167978),(352,71032804635591001771688075),(353,104576031414278396255363103),(354,11289920813158069854226),(355,11289920815357093109778),(359,102266662445202),(360,37782510797047329315872797),(361,133053390676114),(389,9150449786876590481433),(414,1139547611231772898),(415,9335115471767922434203),(424,129206173704365),(425,199567870754848),(426,20771479611373918284407259527203119136),(432,2515266397298923014271456770277404),(433,75264524628591469214933137),(466,12953190454),(468,139104932995265),(474,1425454),(475,309514329630138465305336471574),(484,16617114724944771795730637837180223498),(486,1121530463943221474),(488,2069018727022511956627962493747206),(497,8892398125847945208020),(505,15200585535083281694728),(506,1026941125456904346),(509,139103523446972),(511,1117024664621293736),(515,1049431082355728518),(518,9335174031210683482198),(519,827043686533867342118183862342),(537,117570471193471488694116358),(555,1058460275534569670),(565,8265069165717538734161),(566,963817603619627039),(573,684627416971264024),(574,1121528814205788361),(577,1085492868750647441),(582,1085492869623087313),(583,9335079445721964486801),(584,1085494517279621265),(586,8265100726655300206736),(587,1080987069898670224),(588,10603913246),(589,8855446083207043825808),(593,12470512451469814947858),(603,8929215044004330766538),(614,133605831123122),(662,8966135553199758000274),(673,8670983144970466771151),(676,1139547611231649980),(691,1135030266232520860),(692,4169450602747650113553),(700,309519165923789313519569469472),(705,16242262243),(707,15705358563),(708,16242229475),(709,136355885326525),(710,26296350451642499535708185),(717,133056342933559),(732,13577348635934797078569),(733,13282196222757367775272),(739,963853886832238615),(742,1080992019110232232),(743,74962293209726508034818248),(744,1117024664621220008),(755,8670987641972487217325),(757,1080977169931173935),(762,123315045737123898500644930),(763,13429788191944845393964),(764,13429788193594314162220),(770,1058458625931436205),(773,11585037196439035723823),(775,1135039063399416012),(776,1135039063399415980),(777,8892294512816187121750),(778,76171219020335037466517712),(779,1135039063399170220),(797,792376528217830102324822147098),(812,2535600817310809674953263623241762),(814,1040455772629491847),(815,13724918087124272185396),(821,76473745663680668939780273),(822,76473745650166568704188588),(823,138555110105330),(824,626472622208501129055070486728),(825,138554908754100),(826,1135043461982617780),(837,14352107383980324208694),(844,1053944571010342955),(853,1040428282691272839),(855,911232676665532739478851264552),(862,14351864145614343323654),(863,1035945575932575878),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,3514655),(872,3547451),(873,309519165923766794971811274812),(874,3318029),(876,2351385),(877,3449113),(878,3514649),(879,3547417),(882,3416349),(883,13577366650333239771184),(884,3547421),(885,3383583),(888,1008924520473960505),(889,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(893,14757935753601934344246),(894,14462787848422581518390),(895,16309330098),(896,411078048925814595148352666896638757109794),(898,2150183021712667094620374800023562),(900,3350827),(901,15053083658781287170102),(902,1445681871819456550),(904,1139544311153205436),(905,3547439),(906,3186995),(908,36272091640008663909163026),(909,3383607),(910,1008905284121591904),(911,76473745663674069051441309),(913,8412701700842472407194),(914,37781330205429361757511722),(917,3121467),(918,2515296122368525333366585419956258),(919,711649014735487006),(925,3547457),(926,3187043),(927,1585329197751541792),(928,1058466873409683661),(929,15052993570294320398402),(931,3318087),(932,8560329705971848167591),(933,3219811),(934,3187019),(935,9335151504965135564988),(936,7708172341677700124820318760296474),(937,3383631),(939,3481935),(940,116010960453811),(944,2892119),(945,12802603372845937917984),(946,1292583126337929242),(948,1418702609883824188),(950,1035926881885814886),(955,3023201),(956,3252579),(958,1089951383434608695),(959,1080944184179867760),(960,702641815480746012),(961,1878059875062857770),(964,2434149150677748454006948261855266),(965,2974017),(966,3416427),(967,2974043),(972,1032515441575152628214060523546),(973,1116972981198831736),(975,37783101309053563100954672),(976,13614206068893428342816),(977,32342381650910976496230442),(981,129206509478033),(982,41376562317021060765335333297044447248),(983,1053941280395296874),(984,950357939344203914),(985,8302021236950171861131),(986,109411771653779054783848495),(987,11585118278274758623261),(988,3449209),(989,1026919683100868776),(990,226505905635360),(991,121509995208909),(993,3416445),(994,11806208973589243494429),(996,209463475404880),(998,1121528814205984976),(1002,9003105606939157643476),(1003,9335174031210213761239),(1015,1080977169931051089),(1016,1089950282311917599),(1021,2028448957264014187361744988487686),(1038,1085489020191482032),(1039,111225787599529900205940815),(1054,9335174030106943537182),(1055,15828256725347812728861),(1068,1040418382992457758),(1071,1121529911972421813),(1072,11806208971389683367961),(1074,80273610948662),(1076,837749804301860922),(1077,864771402066083904),(1080,927821796849270862),(1082,963869287847886934),(1084,981864992377716826),(1086,1008886590141939808),(1087,7822338331537795268742),(1089,626472622171585122908373622984),(1091,109411771653769707727052827),(1093,34156139261156903793066016),(1095,118211661660367),(1097,11584825526706189361181),(1099,1135006073687965820),(1101,109962371203209),(1102,139104597278893),(1107,6494033124652764766344),(1108,125359158288584),(1109,2974049),(1110,10551785325185745502233),(1111,711654509138894875),(1112,626472924476876542457211945160),(1113,616558824733213519332892262486),(1114,626472924476876542457144828104),(1133,66497856833787026402869393),(1181,623997044324478273213512941740),(1184,9298276025712023183453),(1185,9335079445721897205920),(1215,1008885483583037465),(1216,2031846),(1227,8855301942176215605295),(1228,12322934001327489499206),(1229,827018908498896205596313862214),(1230,125358554357964),(1231,13893189833),(1232,2629919),(1233,1445673074652561430),(1234,4612122903329129103389),(1235,10551947470165694996502),(1236,963883575726694431),(1237,1950094376537817120),(1238,11806425149669892161553),(1239,8264979067335235330075),(1240,1094503917638443206),(1241,125358755643545),(1242,3383599),(1243,1585320400517603359),(1244,2892063),(1245,3383611),(1246,2892091),(1247,8855148803293056737310),(1248,9187573052624927908041),(1249,1058466873409683663),(1250,74962256293719262832951494),(1251,118211393175687),(1252,125358554357963),(1253,125358554341574),(1254,113813212455110),(1255,34156139382775536758947882),(1256,1026937277300465809),(1257,1932158052883767328),(1258,11806425149669892284448),(1259,8855419025868775497821),(1260,1585329197751148561),(1261,130306826453197),(1262,2031703),(1263,851283145185796150),(1264,2031830),(1265,1008911880251637793),(1266,1094477525801844870),(1267,123708951281809),(1268,2170465435547780508135207559380998),(1269,11806479192865622130736),(1270,1117005965338861585),(1271,102266997989522),(1272,1080977166776803382),(1273,139104596893867),(1274,2629947),(1275,1139543212648366288),(1276,1040456872678252694),(1277,1062978718568915114),(1278,1139547611231568050),(1279,3121505),(1280,12952387614),(1281,963850593868234838),(1282,6973580914923319853086),(1283,3514721),(1284,2892097),(1285,1445708812874547232),(1286,29319845686888028321480733),(1287,29319845686869884500394006),(1288,3121473),(1289,3383643),(1290,2892123),(1291,2842939),(1292,3416379),(1293,133605831188693),(1294,3121499),(1295,1134987379708313724),(1296,8412728729038447321295),(1297,1040449725382910154),(1298,8301755493230639169590),(1299,1139536065151606984),(1300,990912328437964954),(1301,1139531116141191322),(1302,3579082717203525926944),(1303,1139536612692541596),(1304,1414228693312036890),(1305,16980418780),(1306,16644685902),(1307,936859234150260876),(1308,12885614656),(1309,14362869824),(1310,14362591262),(1311,1117010368217661497),(1312,16912449623),(1313,1139536064883155144),(1314,136354475982944),(1315,14315123807345938333762),(1316,16980418748),(1317,136353804435486),(1318,139102986346675),(1319,1843353),(1320,16644292638),(1321,136355683762240),(1322,16644571200),(1323,16644833376),(1324,1139547611231699122),(1325,1094504467595583658),(1326,3579028681705518579744),(1327,3416411),(1328,127008023118031),(1329,118211460325577),(1330,9298028305192797995054),(1331,9187528005075795230806),(1332,1139543210634641553),(1333,1085494517078286505),(1334,8892371088853192482961),(1335,990912328639307915),(1336,1134992872366907451),(1337,1085495067438088337),(1338,16309330130),(1339,132505111175335),(1340,16711983288),(1341,16174882992),(1342,1080987069764386960),(1343,3481969),(1344,1135030266030686301),(1345,129206173802669),(1346,7121294485151041167390),(1347,3383659),(1348,127007553347719),(1349,309519165923766777377276010522),(1350,267427390867211971266286649376),(1351,136352328261805),(1352,3121515),(1353,1135037413930442924),(1354,1008919576832638993),(1355,19647258443769736931311642),(1356,29319845736439717038383130),(1357,2028404384168011861222355525255174),(1358,8892371099851597406384),(1359,8043492043707663343646),(1360,114363102060679),(1361,5050921703014810276834640255377582),(1362,8265127720761850642528),(1363,1116976274834137143),(1364,1418669620776599584),(1365,1445688469694529562),(1366,9150422825756194070571),(1367,837705268711596057),(1368,990912328639144095),(1369,120410416455878),(1370,1085492868750647503),(1371,129207784136843),(1372,1711498158918238268),(1373,129207314800838),(1374,1139543212648317098),(1375,1139544862318485724),(1376,9335079442422691348680),(1377,990912328639144083),(1378,3481963),(1379,139104060407989),(1380,11585073225236054728730),(1381,1135020365459718175),(1382,132505044328646),(1383,139102985756733),(1384,1085497268072218825),(1385,14020088509750865256508),(1386,1053955569616281631),(1387,309517654212968340240143417392),(1388,14020088508102268911676),(1389,127008694198473),(1390,125358487208136),(1391,1094495120404332698),(1392,13577366650333239574576),(1393,127008023109834),(1394,1026944424931451080),(1395,1058469622188753101),(1396,7084252354570109820987),(1397,118211594215559),(1398,125359158296776),(1399,15302631633),(1400,927847080649941009),(1401,134705476894920),(1402,125359426822348),(1403,968389382498336903),(1404,69823878784448976383066262),(1405,136904500322508),(1406,1121528813870096557),(1407,1040455770414841961),(1408,114363102093451),(1409,1695945),(1410,851278747542053002),(1411,136905573728361),(1412,123709823721632),(1413,16980476117),(1414,120960977641674),(1415,117661570228358),(1416,3579028655864109285398),(1417,1139539913039519898),(1418,9298244509318241714380),(1419,1094498968963555482),(1420,1013430326775750810),(1421,118211594494102),(1422,79168461463583),(1423,95667175735327),(1424,995408229403074696),(1425,711654508333490204),(1426,29319845736409480401494038),(1427,120410617782426),(1428,8634067138824709456076),(1429,27808651491856696322809878),(1430,1013430876196315281),(1431,127007620407462),(1432,1099011915513651410),(1433,11806479192865420607517),(1434,13356005721448725102666),(1435,1121528813870252208),(1436,125359426732185),(1437,104576031414278396255133725),(1438,1121524407836917814),(1439,13577312604388730871887),(1440,10551803340134145040406),(1441,5756068777307792465944),(1442,1040449725517127830),(1443,12765709902292852490266),(1444,13960339531),(1445,190771777732640),(1446,3579082731498653351962),(1447,1139539913509396685),(1448,37783101309060161311834191),(1449,228704928890912),(1450,55616491349509745386070151),(1451,711652314142883979),(1452,9298244509318241714379),(1453,8855301948225745174700),(1454,129207314809039),(1455,132506252337354),(1456,1121523314097201318),(1457,5050916748228279694518374927654944),(1458,8966176068551625236614),(1459,13892198475),(1460,122407096840666035289055259),(1461,8707921672962785788108),(1462,9335151511563212128460),(1463,1089984367172116511),(1464,123709823778849),(1465,9187564043225576104141),(1466,1044962122311327951),(1467,626471413208890032881827225804),(1468,13577312604388260962352),(1469,1562802403186180128),(1470,1044962122311327955),(1471,129206576603275),(1472,1292601819042373664),(1473,129207314849999),(1474,73450914556265487358607560),(1475,8560329705974331457736),(1476,8966176092744169717964),(1477,4612172457219889520669),(1478,15680295474736128606282),(1479,1139547611231781084),(1480,129758143275051),(1481,129206576603341),(1482,3579082717203525926941),(1483,12765561280205473407007),(1484,9298276039463033012434),(1485,1630433372470599754),(1486,132505044361418),(1487,132506923425997),(1488,8892389114798990287048),(1489,125359426707609),(1490,1058466323049701515),(1491,5050916748228279694518374927663136),(1492,1139544312227045589),(1493,76473745663678469782593736),(1494,123709354016928),(1495,9335151509363786260680),(1496,14631461015),(1497,133597307232307),(1498,123708816728209),(1499,15100919854),(1500,1032515441575152628765896966170),(1501,134156726722611),(1502,623997044324487282064988283088),(1503,1139540462862344379),(1504,1878069771875614780),(1505,1950094376806318112),(1506,132505111232621),(1507,1292568831210225696),(1508,1139544860908806301),(1509,9298240006267967611082),(1510,76171292834334579537576138),(1511,76171182131347190535807180),(1512,1116971880478531615),(1513,1139547611231772903),(1514,626472924366164552817562976456),(1515,1022604971449958754996294475818),(1516,125358755700943),(1517,34155991687204313848217632),(1518,12765709898993713274909),(1519,1139543212648267957),(1520,544757697290793403921059741836),(1521,1062978719844114637),(1522,827042477460455760500823244872),(1523,235851754471504),(1524,1139536064882999453),(1525,1135039612953878729),(1526,1884247),(1527,11806353092076122865689),(1528,1085494518957662409),(1529,8929215044004330725581),(1530,8966203116541158547657),(1531,76473450484243694521901232),(1532,1085495067505336465),(1533,623996742166823858302160109778),(1534,968361891486449817),(1535,1094504467595583690),(1536,1139544311555875029),(1537,1044962121573015718),(1538,1139544311555596466),(1539,1085496717980950733),(1540,68915893012521213693763723),(1541,7674768884197953249416),(1542,8892199941622528737425),(1543,1026944424931451095),(1544,9187577554575019221164),(1545,209463475404832),(1546,4612208489316651335712),(1547,176478126571552),(1548,3579082717203525992480),(1549,851282595832750218),(1550,8966104026352293486731),(1551,127008761258150),(1552,1139539913039519931),(1553,3579082717203458818077),(1554,1135043461982617789),(1555,73450951463264434129682638),(1556,8670996651920655474888),(1557,139104396075209),(1558,1139544311555645621),(1559,8892357587952868163744),(1560,777500098112323837167787278395),(1561,132506788806686),(1562,8892357587952868188320),(1563,76171219020334487710736585),(1564,9335169527061703000269),(1565,2434178864865468816020628893401122),(1566,1441253589946695712),(1567,1414224295265525810),(1568,1026942225773822109),(1569,136904768422005),(1570,37782916796570231252451357),(1571,1044962122310992040),(1572,1139544862318362829),(1573,176478126473248),(1574,1085496717980852429),(1575,106393515834313753963528209),(1576,136904500240588),(1577,1121523315976560841),(1578,1044962122311319758),(1579,136904500150425),(1580,9187564045425740382433),(1581,1139539913106604205),(1582,11806479192865622130720),(1583,1094495670428213395),(1584,11806479192865622065184),(1585,1139547609687875765),(1586,127006881423459),(1587,1139540462862180509),(1588,1139539913106366621),(1589,7084346957107501006992),(1590,8670987639222433071242),(1591,37782510941170765541015584),(1592,12765628834750780792858),(1593,1139544861915447469),(1594,73450582456301171074187318),(1595,12765561280206010277917),(1596,8412701696994047139994),(1597,1040445877025063113),(1598,8265136760399987286172),(1599,123616834470152191827386402),(1600,75264635291046463315312792),(1601,127008023109713),(1602,127006881923177),(1603,1121529913046376658),(1604,1121529913046393045),(1605,1094495119531794579),(1606,623997044324487280414646984908),(1607,1139543212648333516),(1608,1121528812259319953),(1609,10604142622),(1610,103916332540050),(1611,132505849684173),(1612,202866405539872),(1613,4169450606599229530144),(1614,1044962121035858055),(1615,133055538421906),(1616,1040449725315375251),(1617,9150666051479402201286),(1618,968389380283891879),(1619,97318457368710),(1620,1067478470241165512),(1621,1589832797848731696),(1622,720663362091008147),(1623,1562782060006162458),(1624,227808473021290068920909422617),(1625,7932816107608877383704),(1626,1139544861982884049),(1627,9187347845151808798750),(1628,9335174022963675136160),(1629,9335174030110165172429),(1630,1139544311153000629),(1631,72846340947973834312122568),(1632,1121521666642026703),(1633,614091710584585833374241325254),(1634,16644694215),(1635,716158662817660982),(1636,563003284097728541),(1637,1116928445541433369),(1638,11806208973588706623517),(1639,95662813659153),(1640,309514329630138468605683433504),(1641,1094503917571096746),(1642,8302030241391251529782),(1643,70730204169238078947467402),(1644,309519165923712737481087778833),(1645,113253321924639),(1646,86866720636975),(1647,4464548965583463874585),(1648,95662813659167),(1649,123615100291544634567647238),(1650,114859759342597481028821024),(1651,37781330205425513064038426),(1652,122407096840658888262115334),(1653,1026944424931295389),(1654,3579078213603831447581),(1655,11806208973589042167833),(1656,79170139242527),(1657,98967590600758),(1658,1044962120431968431),(1659,8412728728488423055520),(1660,3579078222947868188698),(1661,16309305557),(1662,113259361779743),(1663,11744493598),(1664,43434333552657),(1665,11744575542),(1666,309514329630138468605683425297),(1667,10670751790),(1668,133606435250389),(1669,119861130453138),(1670,716156463526002742),(1671,10670833718),(1672,4295409694),(1673,53329938096145),(1674,120960977551507),(1675,1139544860908757149),(1676,12952453150),(1677,1044962122311000233),(1678,8634058125027915120778),(1679,3579082731498653696032),(1680,113260301303855),(1681,7674741838960152158348),(1682,869298643206905910),(1683,139102986313901),(1684,235851754471456),(1685,129207784546474),(1686,73450914551760238463795404),(1687,1121529913046163637),(1688,113253321924625),(1689,94905289007702009469853725),(1690,869296444452053046),(1691,8523422699330979070151),(1692,626467483757186866425871523994),(1693,9335079442422691332250),(1694,4665429634943577759864229121458310),(1695,8265082710607321956496),(1696,19647258443765338347929626),(1697,67707778714526292569571424),(1698,98416425255046),(1699,1094498968359354514),(1700,1026938926433222791),(1701,73450730012249808406995078),(1702,1094498968963571890),(1703,1094498968963571893),(1704,8966135553749580988562),(1705,1026938926433296519),(1706,8043748777478558138458),(1707,1040455772025503878),(1708,720663362091008139),(1709,8043465016613079097377),(1710,8523413693780588871814),(1711,123155973406784),(1712,127007083511974),(1713,8412701704141543784598),(1714,810742502202212376),(1715,1040455773166624934),(1716,8523413693780991524998),(1717,76473561110659443088392348),(1718,264946977058585753522872246294),(1719,125908511481958),(1720,96718234826095207838384153),(1721,113260301574191),(1722,1139531115805270173),(1723,117657945956491),(1724,1121528813870399654),(1725,127007486189734),(1726,9335174022963675127968),(1728,123708951314577),(1729,9298280541963685331113),(1730,113260302041135),(1731,1008893184392683567),(1732,515045322516402924517489442863),(1733,62871706577752443885592712),(1734,136902889349273),(1735,1585335794820972573),(1736,1085496717980573866),(1737,14631485530),(1738,113261375897744),(1739,927847086958313519),(1740,1139547611231748280),(1741,837768498281513018),(1742,133055739748507),(1743,810742502202261534),(1744,864790096045736000),(1745,9298244509318241452204),(1746,1094503917571063974),(1747,1094503917638443174),(1748,995415378779332754),(1749,1139539913509134509),(1752,8892375604000980631728),(1753,927843787483856943),(1754,1139543212648366256),(1756,12322906976431257542726),(1757,8301958174457740894356),(1758,8634062630277010899082),(1759,79170139242543),(1760,113259361779759),(1761,981897978128842799),(1762,1139547611231781052),(1763,9335151511563211866284),(1764,8633787863964255625246),(1765,1026944424327389329),(1766,1058472916629209118),(1767,9335115476167445512380),(1768,990912328102027403),(1769,12987016787981905813536),(1770,9335174031210750705873),(1771,1121528814205984944),(1772,7490215850328657715346),(1773,1139547610761617589),(1774,8892393620597372297385),(1775,16241639454),(1776,990912328639144093),(1777,136355549880488),(1778,16108036281),(1779,1271288134118283426971757827006145081196797986),(1781,13355929156955920621615),(1782,8043492053604476100638),(1783,133606435250377),(1784,1058432781501906974),(1785,1053962173465305226),(1786,1121523315976298665),(1787,8117274542246028476477),(1788,614090803705735664516096958635),(1789,65894353330339971014918343),(1790,9298167905236373741599),(1791,29319808824921777947009053),(1792,123159665287320),(1793,68917073599631733669699732),(1794,9298276039463032750258),(1795,1139539913106628796),(1796,837756402579759239),(1797,72846340947976033335107729),(1798,1058471271456170138),(1799,9298086833846011830353),(1800,37782916841612276182507549),(1801,981899631557959818),(1802,8671001163217602461900),(1803,16175112368),(1804,15385147569556775731260),(1805,309519165923789313519502458912),(1806,13356005721448725102634),(1807,7084252339176946802713),(1808,9150666051479267508390),(1809,7674638263316085186705),(1810,8707921672960638042284),(1811,73450951463264431780536494),(1812,1121523863249158325),(1813,129207314800841),(1814,9298240006267967209642),(1815,626471412470831097305934168220),(1816,1116991675178483832),(1817,1058472370632253579),(1818,12765628834200420999194),(1819,13355924648408021327914),(1820,9298244509318241714317),(1821,711653963477475462),(1822,37783211917454912755327005),(1823,1026944424931418269),(1824,124806650757288),(1825,68915413320611904489603206),(1827,1099011914909573335),(1828,1012654900665982928595003260938),(1829,106692315775975040330727453),(1830,8412710711340798935190),(1831,8634121186418619629703),(1832,1085481873164337325),(1833,76171514204268461733347497),(1834,8412526040113959207050),(1835,927840490828922958),(1836,8966144560948835467414),(1837,981870484633411611),(1838,8265123242997524987979),(1839,9187564043226314031272),(1840,12953460851),(1841,8966167083895043580058),(1843,1008919572671488031),(1844,1008919576832639023),(1845,11806425149670160719904),(1846,11806208974138932191257),(1847,1135039063398908045),(1848,16242098231),(1849,109412398870107956040917039),(1850,1121528813669064913),(1851,102266662445195),(1852,27808651491857247890653210),(1853,1067467472507240593),(1854,6936696433977169379421),(1855,963857191340261423),(1856,15975317252734481530905),(1857,1058470171944239243),(1859,64684431138816591129526358),(1860,56825417187140972093513867),(1861,1094495670428459155),(1862,792356586439530684903776976928),(1863,29319845736424323875594262),(1864,37783396411922745173442592),(1866,1085496717913841871),(1867,1121530463808970936),(1868,963883575726563345),(1869,9187573052624927580329),(1874,1026944420635943057),(1875,1067482319001608397),(1876,15436791894),(1883,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332e5538ccb0ffd 0xc2e553830b1005 0x136c06280c70ff1 0x2a9e11c8d90818f) (w 0x2a8a578caf10fb9 0x2c72a4aa38b7a 0x364633087d49aff 0x178a4fdc60113f5)) (q (w 0xdac38e4c299852 0xd6c0ed4dad86de 0x27541cd8313061e 0x14e4592435b851a) (w 0x36be53a8972964b 0x215a6dbc6211201 0x1c442d4de980e2 0x2de61468b789c8b))) (q (q (w 0x1dec39d839b15e1 0x2de43bb8dd29cab 0x374c3bb8b3e9ccb 0x119c6558dd29d0b) (w 0x3a4e2058b469957 0x263a6f6cded10b9 0x275274ec83306be 0x2a6274fcdd31412)) (q (w 0x11a46824a998236 0x210a682c7d911a6 0x209a750c8d900e2 0x1f9a751c91f0222) (w 0x9c41994eab80ca 0x3ab639c87290736 0x3abe410867d106d 0x202711c2ab1c45)))) (q (q (q (w 0x3ac662b847900ae 0x59a743c12f1d0d 0xadc03f4eb380aa 0x20dc1af89949d6b) (w 0x9b61a3826c9d73 0x58a75dc11b116d 0xdfc7594ebd80ae 0x3afe05b81049d67)) (q (w 0x3b0605b837d02c9 0x3b0e35982f10701 0x18d2556caad130d 0x1cc431d4ec58b82) (w 0x18ee37686eb1432 0x257a536c2b114d9 0x1b840904ec79cba 0x37c204cc0990d86))) (q (q (w 0x1c3a090c6870d06 0x7c413a85810f06 0x24a42f8892a8d87 0x1e0e1b488748dc3) (w 0x37c649880670fe9 0x3aa2520ca411289 0x171434f4ea997da 0x19e44294ec9864a)) (q (w 0x343bf4ecb90b6 0x209a766c00b000e 0x99c0b14ecf8332 0x34fc3e64ed18706) (w 0xf143008c289a7f 0x3b56332869e9da7 0x209276bc1811049 0x181c3e64ed98a72))))) (q (q (q (q (w 0x87412e8d7e9db7 0x2c006877c9dbb 0x23223beccf3000e 0x233a76fc6830cfe) (w 0x21522cdcedf0b36 0x1c44264ee180e2 0x2a5654a87e69dc7 0x3b963dd800d0a59)) (q (w 0x3902773c2a91c81 0x38c2774c37906ea 0xc7c69a8eeb8cfa 0x19f44604eed8632) (w 0x17147744eef92aa 0x7a41ba8dc69dd3 0x3bce6f4892a9de3 0x215a710c2011c41))) (q (q (w 0x1eec296428f851e 0x37f66fe885c9deb 0x3bde474822b1309 0x3be6469867d1329) (w 0x2d0277dc07114a1 0x4844204efd8302 0x3c062cc8e249dff 0x23b2755ceab109d)) (q (w 0x3c1645b8f038cfa 0x213a783c7c115b1 0x67c4804f0980c6 0x61c4014f0b9026) (w 0x67c3fc4f0d831a 0x19f44c64f0f831a 0x1a1c4074f11919a 0x390477a4f138ffe)))) (q (q (q (w 0x1c43c4ef5801a 0x1fda78ac00d0016 0x206a78bc1870302 0x3c5e78b87f90326) (w 0x3c524b7c96f1d99 0x6743e84ecd9296 0x1fe20cbc1970fee 0x1f3a78ac18b033a)) (q (w 0x3c5678a87d3030e 0x209a78cc6e11261 0x20ca78dc8050326 0x1aa278ec8130326) (w 0x2ea78fc9310dc2 0x3c860b0816709b2 0x3c8e0da82a70755 0x3c961bb83731d99))) (q (q (w 0x143a793c7bb14b1 0x172e6cc8cfb0b96 0x2a22794c5fb1c49 0x13e42e64f2b88c2) (w 0x3cbe0da80849e5b 0x3a3a791c3771e45 0x2982747c537030e 0x110c2b14f31890a)) (q (w 0x3cd61df85129e67 0x3cde477822b1311 0x59279cc43f0a55 0x165c2d44f3b868e) (w 0xd940da83aa9e7b 0x3d0612085ec9e7f 0x390e00580071c85 0x272a639c37918e5)))))) (q (q (q (q (q (w 0x6d40b24f4387b6 0xabc2e08da29e8b 0x139c5874f4783c6 0x119c4024f498042) (w 0x3d3603287f29e97 0x19e44b44f4f925e 0x3d4e56c89509ea3 0x184430784451cf5)) (q (w 0x253433c89548c1f 0x4dc53a8e588c23 0x10040174e7b895a 0x24ba200c07f010a) (w 0x101a7aac7f300ce 0x9ac73744078446 0x265e137899684d7 0x398a659c0d91965))) (q (q (w 0xc8c7764e638b2e 0x30de1de8c369cdf 0x2782729c1e51ca5 0x15545bb440d881a) (w 0x1e262c7878896ef 0x1cb20e6c1cd0cb1 0x60416845918b22 0x75e0eb86ae85a3)) (q (w 0x24ea1b1c1eb06c5 0xef45d146599c2e 0x1cb63338b768d5f 0x2b5a0e6c5930399) (w 0x385c142493b869e 0xd8e1558362850b 0x269256bc1811649 0xeec24a49a58332)))) (q (q (q (w 0x2c961308d7e892b 0x24a25bbc11119f1 0x1fca5d1c7ed00ce 0x20c267cc7e30cf6) (w 0x17c44af4eed8222 0x14465d685109eaf 0x1f425d6c5570075 0x2d0c3fc4f598306)) (q (w 0x21740bd88389687 0x3d761b9871c9eb7 0x3d627afc17b1681 0x30ba7accb4302f6) (w 0x19449345018a02 0x3d860bd882c985f 0xcca7b1c0650fd5 0x2eec63b4f65844a))) (q (q (w 0x3d9e4dd8a130662 0x2b9e2568ae715e9 0x224a7b4c4ad0a49 0x286c5cc489386ae) (w 0x206c0c787d29ed7 0x1f6a5a1cf591686 0x3d8a7acc8d900ca 0x28546384f63836a)) (q (w 0x3db608885391ba6 0x38b27b7c11118e1 0x3c3c4224f7183a2 0x6743ee4f739e1a) (w 0x23540cf88009eeb 0x3de626b86509eef 0x36e27bdc04708b5 0x11fc22c4f7d88ce))))) (q (q (q (q (w 0x3a260d78e8888ff 0xe6a35dc5ef0d75 0x1cec4ea470d8e1a 0x326664c86229eff) (w 0x32643bd86931efd 0x200a349c28d0aee 0x6bc0824f759eea 0x3b5c4224f7f816a)) (q (w 0x3a0e11f8e829daf 0x23da7c0c4a70ca1 0x63440d4ed99db2 0x212276bced70332) (w 0x14a27c1c8f3031a 0x6344294f858aa6 0x38d44794f8791fa 0x1cba7c4c8ff11ee))) (q (q (w 0x5a2397c86b031a 0xa6c7664f8b85ca 0x220e44183c49f1b 0x3e3e29b834f1d21) (w 0x3ca655e825f1e51 0x11725fbc6b117ed 0xe3c1da4f91956a 0x3e5617483809f27)) (q (w 0x3e5e05480ab0ca9 0x3e660d0819f0f9d 0x3e6e42a8c711091 0x158a7cec1990f01) (w 0xd3c03a4f9f9436 0x22747174fa19432 0x3e8e15e860a9c5f 0x90a7d2c41115f5)))) (q (q (q (w 0x2eba7d3c5e906a2 0x3c027d4c3b90c02 0x3e02780c59503d6 0x10642924f818cce) (w 0x165c2cc862c9f57 0x106409e852a9f5b 0x328e79e8ca29f5f 0x2ca2561c4af1585)) (q (w 0xa3430f4f3d9f56 0x3ec61c383b49f57 0x8942f44fb39b0a 0x3ede2088af49f6b) (w 0x2d12063c0c703e9 0x13b47a141f5817a 0x14862908bca9f73 0x1af27ddc1950f9d))) (q (q (w 0x2ca27dec10d021e 0x1f427dfc3bf0952 0x1fda7e0c1910336 0x77c7b84fbb9f76) (w 0xd7c56c4f7183aa 0x79c1938a789f87 0x3f0c4774fc583da 0x3f1e41188e711d2)) (q (w 0x24f449f8fc31289 0x8446c14fc99052 0x3f2e72f85bd0b56 0xe5a7e6c42b08bd) (w 0x336445b4fcf8d9a 0xd3c3cf4fd18fb2 0x3f562fd8b6a9fa7 0x22e27ddcfc11f75))))))) (q (q (q (q (q (q (w 0x2a2c466430b8616 0x2a2e46988cb1042 0x26244988c7112ad 0x109621e84249f83) (w 0x253a554caa90665 0x82c37c4f539ea6 0x339412685930eba 0x1a9c25f84a318c2)) (q (w 0x8ac56a4fd78732 0x17c47084ad599ce 0x23dc47f88f3120e 0x1f42708c901104a) (w 0x146a3e8c18902fe 0x1a1c47e4fd98236 0x12547994fdb9172 0x232c33e89869e67))) (q (q (w 0x3f7e11587249fbb 0x202c72e8cb1109d 0x2532658c8c312be 0x213a7f0c8c10d0e) (w 0x25fe78a880b12fe 0x23fa78acf831241 0x23da7c1c95f031a 0x287456c4fe3831a)) (q (w 0x3974427834f172e 0x23e44b0894712be 0x3f8e7f1884c9fcb 0xed27c1cf8310a9) (w 0x1f0c3a84fe780e2 0x317439887331426 0x33ac18a8ea31552 0x13cc1a7892f100a)))) (q (q (q (w 0x247c47984f509ee 0x24844948931124a 0x284c6384aa98a62 0xed415287dc9fd3) (w 0x20944228d3300ca 0x241a699c28118c2 0x1b446998839199a 0x22bc638876b0e76)) (q (w 0xa943f248398502 0x396c56a8065076a 0xa04426895711ee 0xed415287ec9a67) (w 0x262447f8ad500ca 0x34cc457883910aa 0x3eb41428ceb0502 0x20e6298857b09e6))) (q (q (w 0x33ac4028191104d 0x249447984f709e6 0x2b647884ad59242 0x39e2699ca130f82) (w 0x20aa72dc40b115e 0x29c472d884d02fe 0x200c0bd88449cb7 0x8ac72d4feb904a)) (q (w 0x21540bf88309cb7 0xa941da8feb1cb6 0x3eb41428ceb1686 0x14c42bd84f709e6) (w 0xa9411583b49cb7 0xd3c08d82851cf2 0x397442789e30886 0x259c4a3895f11f2))))) (q (q (q (q (w 0x13442988e5b0ac6 0x6143fb4e5b95aa 0x4441ab8e789fdb 0x3f6a7f8c40b1fdf) (w 0x23da7f9cf13033e 0x67c4084d5b9ab6 0x13f440c4ff591fe 0xc4c18889951fef)) (q (w 0x3f0419685db0b22 0x1cec5098a87073a 0x1dec3b7834b0692 0x22544c48573145a) (w 0x240423385788627 0x17cc61d432d98de 0x82c444896d097e 0x317456c8ad30d52))) (q (q (w 0x221a1a4c34f19ca 0xd244808ad90be2 0x31c42058519065a 0x2a1c509877b0e76) (w 0x15cc3b887c30ede 0x23dc1a78f52865b 0x1fb40d280848693 0xd2423387c88697)) (q (w 0xb0c422457992a2 0x284c63088f711fe 0x15cc3bd876f0e76 0x2e5c7c788448b23) (w 0x1dbc509840b065a 0x2547eb45f38ae6 0x269c7ec834f0666 0x215444288ff0236)))) (q (q (q (w 0x1b4450987c30be6 0x1dbc3b8873b0de6 0x2b622f9c5730ef6 0x63442b84670f92) (w 0x28542b847c9869e 0x24044228467172e 0x17cc7c1840b0f92 0x31c22f9c56f0af2)) (q (w 0x2a1c509840b110e 0x112450d856a8f93 0x3fc23f6cc270b0a 0x3fbc59148858456) (w 0x221e7ee840b0456 0x268a444c3871fcd 0x38524b6ce6d0186 0x28c45dc49a38b2a))) (q (q (w 0xee41dd85629463 0x17745d985189647 0x26ec205822b0c16 0x257a5d9ca871426) (w 0x31843988bb318de 0x66c3f34bb9869e 0x24ba3f3cf991016 0x3d3261dc9211d22)) (q (w 0xd3c61d8a571d22 0x30ee4f18a5114aa 0x284c7d08ec7172d 0x318439887331866) (w 0xa047f089e31fb6 0x286c2b184490c66 0x185461d8bbd0b0e 0x30ce79985311f5a)))))) (q (q (q (q (q (w 0x30ee42986871081 0x3e7a70ac2a50721 0x3b1e61385850892 0x1cc439989bb1461) (w 0xcc44fa8c5c9463 0x257434388c293eb 0x2076221881c9e67 0x3d4e08d8caf1fb1)) (q (w 0x28d27c1c5811ed5 0x11242e74f8f9112 0x22244904f998886 0x3f5e343876c9f3f) (w 0x20727cfcf9f109d 0x22f27f7c43d06a2 0x3cba7fcc9270d0e 0x3cbe22584430566))) (q (q (w 0x3fee4c1868711a5 0xd3c78f4ffd9d8e 0x34cc1614fff91e6 0x2602161ca511fba) (w 0x1dc46e94d338fda 0x7b42ca8e04a003 0x401625882cea007 0x26144198ef71fe1)) (q (w 0x2ecc3e04ef78656 0x1dbc2b8500795b2 0x23e42f887c908ce 0xd3c479890111fe) (w 0x207c1e38c648f93 0x2a1c53f8db90bae 0x119c3e087c70ea6 0x1f1e2058ad90be2)))) (q (q (q (w 0x25ee4bd86871195 0x287656c8a1d18e1 0x3a3a03aca1900e9 0x372442b4c658186) (w 0x37260dc82ba9b73 0x25f64be86871199 0x194747c6870fb1 0x3b8a7b1c1b51ec6)) (q (w 0x40261c383b50712 0x402e0c68b7b172d 0x28c2554cad51551 0xd3c75789eb0222) (w 0xa1452a8ccb0502 0x17c47764ad58a62 0x332c1cb893b1462 0x384477b834f051a))) (q (q (w 0x14c41c783b515aa 0x2aa427a84f70af6 0x20e21cbc56f0fda 0x15ee2b78aa91cb6) (w 0x15ec708834f0585 0x2aa427a8531072e 0x13d4777856f0fda 0x165c5be8a748587)) (q (w 0xb0e1618e3f0b2a 0x3fb21cbc4f51301 0xb0c1cb457b82fe 0xe5e7a889768587) (w 0xe1c1da8389110d 0x14c43f68a351dde 0x400a161c2c309ea 0x1fb60f68a75200a))))) (q (q (q (q (w 0x1fb471f82c31301 0x2342161c32b09ea 0x1c944f58ad30d22 0x2ecc11587310f82) (w 0x295c52a8fdd069e 0x30ca3f6c38f076a 0x14c43f6832b1c2a 0xa141408a351d8e)) (q (w 0x134416185630886 0x119c1468fd28fdb 0x3c4452b8a551fba 0x3f9241cc38f076a) (w 0x1fb441c85f38be6 0x18e429884db146a 0x1fb677782c31d8e 0x20147ff819f1825))) (q (q (w 0x258241cc92111e6 0x401c4af48879eae 0x3c1c785493b92c2 0xcb631c832d1766) (w 0x23fc146819f19a1 0xcb44c2881108ce 0x251a196c7c91276 0xcb47c945798af2)) (q (w 0x2ef441c85f30af2 0x3b1c3f6868d09fa 0xf0431c853109b6 0xb0c26885630886) (w 0x3c547d08b52865b 0x90c2f445799092 0x1fb619689808f93 0xed432786d11f45)))) (q (q (q (w 0x15cc1c786570ef6 0x20e61a7819f182a 0x248447988051252 0x146450b860a9277) (w 0x1934327849d057a 0x2ecc3e086a70cae 0x23e44af834f0816 0x1dbc7f98572942f)) (q (w 0xa2c1a54a319766 0x20440cf8bb90502 0x161c50b834f1462 0x24ec1c783b51fb6) (w 0x112c22185670b0e 0x13f419684d10ac6 0xd2e29882c30fda 0x23dc4a38839129d))) (q (q (w 0xb0c298834b1012 0xcb42c387ed09fa 0x247c2bc88f28697 0x61465845799242) (w 0x20e647c884f1016 0x3dcc2c882810509 0x3f8429885791072 0x136c1a585790be6)) (q (w 0x158c22186390a62 0x13f419682c309a2 0xbd404b434b8fda 0x82c12a8fb5065e) (w 0x1b443e18c5d0d52 0x1dec3b885930e76 0xd3c2b98a2d182a 0x3f6c27e85311fe6)))))))) (q (q (q (q (q (q (q (w 0x1fb41a586391e66 0x158c224843d065a 0x3e7a196c4d10586 0x3e3c528434b8712) (w 0x164619685798712 0x22f22f9c5f10f69 0x1dec37981730186 0x21240c3811b0ae6)) (q (w 0x3eca3f6c531100a 0x319446648399e5e 0x3b8249dc81310ae 0x15c43b78a870be6) (w 0xe1c1da893b08ce 0x14c41c487ed1072 0xd2c26885630ace 0x402448f47ed89fa))) (q (q (w 0xcb416185910fda 0x247c23389508b23 0x16447638f328fdb 0x348c3ec493b8586) (w 0x127405e80c309d6 0x61c0328b4d076e 0x3c4c08d8f6308ce 0x110c41c8eff12fa)) (q (w 0x14c427e8ff90896 0x260449d83891fc2 0xb0c2b385631d8e 0xb0e196859109a2) (w 0x3be2196c40b1669 0x2e5a2c8c2c309ea 0x3be241cc18d1696 0x1a5c31b493b8586)))) (q (q (q (w 0xc4c2c382810c9a 0x12744bc8619177a 0x24c44c4840b0a32 0x15cc3b78a1312ae) (w 0x14c427e8819033e 0x3b426084a28627 0x234c05e875f060e 0xf1c00b84eb0d92)) (q (w 0x1274189898f1332 0x102c08f811d0a32 0x18e426d89891f82 0x255c498891b112a) (w 0x284c3a9877b0dbe 0x20640cf85730ede 0x24ec7fe853109fa 0x158c2178449120e))) (q (q (w 0x25e4577896709a2 0x2d2a189c2c30b22 0xe2442e8b97030e 0x255c4c4840b0a62) (w 0x3ff427e88191262 0x16444b383131276 0x3dbc7ee42c38586 0xc4e5098eef1d5e)) (q (w 0x130652a8ccd1d5d 0x295c52a81991d5d 0x79c2cb8c468b23 0x3fd44af46378b2a) (w 0x4441a68e78912b 0x20b472e822b1277 0x19f440b4a1792be 0x20b40bf884e9463))))) (q (q (q (q (w 0x2952554ced711f2 0x2b5652b8a51031a 0x2b42248c2a50921 0x3eb45f48bf11736) (w 0x402c3b38461158a 0x29547ee840b18e2 0xf125a5c11b0a62 0x30042b24b539aba)) (q (w 0x2df661385850892 0x26025cdc3b918f9 0xc3c3624bb996fa 0x304e2ae8a56861f) (w 0x23e44b0846b17b5 0x1f9c7ba88f897b7 0x319677d8a349867 0x289a63ec8af0661))) (q (q (w 0x33b44134ccd89e6 0x1dec39d84c09abb 0xa045548a570ae6 0x2bbc298838f050a) (w 0x23e2260c32b145e 0x3b3c4794a17942e 0x15cc189876e9c2b 0x285c189c591146a)) (q (w 0x333426083b50a62 0x130619582c3145e 0x16465cd8b7d1f31 0x15942c884c11ddd) (w 0x13441958a2f199a 0xb0c60984c18586 0x28d45a58a508b23 0x16ba50bc38f1302)))) (q (q (q (w 0xfdc5f882810d86 0x2bbc5f482850806 0x28d4115840b0c6e 0x285c1da89811fba) (w 0x164626082c30b22 0x37aa361c9a3191d 0x16447774a17950e 0xb0c26085610d86)) (q (w 0x16465178ccc8983 0x1b0e19582c314ae 0x20c44c2828d19d9 0xc4c3614a2f91fe) (w 0xcac16185910a62 0xcac16185911772 0x16461618c130627 0x1b040f781c90bb9))) (q (q (w 0x1d1408f811d0e96 0x2f9463883ad002e 0x1d4c5098a871332 0x102c23385710ede) (w 0x3f7451a8f110b3a 0x136c28983e91302 0x47626886390a62 0x29d41cb84e31945)) (q (w 0x130408e89b30b2a 0xb0c18985610aba 0x37bc4c0411d8b22 0xe5a08fc4d10a26) (w 0x47c4d98599184e 0xc4c2b0855d023a 0xe7208eceef0586 0x15e408e411f9996)))))) (q (q (q (q (q (w 0xe1c5548cb0823b 0x39e411583b5071e 0x257c4168e5d0222 0xa12189c4fd09ea) (w 0x2964171838104c6 0x35ac19587cd0b0e 0x112422182c30cc2 0x47427a84d10aca)) (q (w 0x2ecc7518332872f 0x8ac3bd876f0da2 0x38542338f0a8983 0x28ba2bcc5730ae2) (w 0x2eec28d45918982 0x1dec36888af18fa 0xe3c361c76f1426 0xe5c2bc8591076a))) (q (q (w 0x35ac1a3831309fa 0x47427a866109a2 0x15ca1cbc5310586 0x16464948f1b0982) (w 0x20c43a2c1111ecd 0x3c72260c76f0982 0x16442b9857108ce 0xe5c1d48fb10982)) (q (w 0xd1c27e85310626 0xb0c33084d11ad6 0x1592189c11d09ea 0x64c5168281103a) (w 0xd1c4a385311056 0xb0c33084d11ad6 0x47427e880909ea 0xc1c460439791ee)))) (q (q (q (w 0x13063bd873b17de 0xd1c29888f70ae6 0xb0c33084d11ad6 0x13f4404882b0326) (w 0x47427a8313128e 0x36642e28fe08b23 0x3bc41bc8ecd0642 0x35ac18985910752)) (q (w 0x47433084f509a2 0x3a043b543138586 0xd1c1bd851911f6 0x292424e83010816) (w 0x29d453c896b101a 0x2fa44ad894b124a 0x13d416185310626 0xc4e08e84f909fa))) (q (q (w 0xccc328883f0e51 0x2a0c38e822505c6 0x19844fb85c90bd2 0xfca1bcc111068e) (w 0x1d0c23283cb0b6a 0xe6c1cc8c7f01d6 0x2c4059837912c2 0x3d9c39886e3029e)) (q (w 0x257447c81110322 0x21ec490880b105a 0x198427a8959121e 0x31da059c34709fa) (w 0x28b44128111195e 0x90c021817702f2 0x2ec47a9883d04f2 0x8941718651093a))))) (q (q (q (q (w 0x17a454182811c82 0x27dc05685c90bc6 0x2b61a386610656 0x20cc146819f1459) (w 0xed43a287f7104a 0x15e43b786c3071e 0x13f433080b3015a 0x1a1c41040ad868e)) (q (w 0x3ae3a280b3905e 0x1dbc1c48f170ae5 0x13d4056834b01d6 0x2b61a384fd0cc2) (w 0x23dc1cb84c10af1 0x251c27e8809068e 0x110c224843d015a 0x13446b58565085e))) (q (q (w 0xb0c1898b7d0cc2 0x3ae08e84f50a62 0x2c41e78fbd029d 0x1e5c3a686f7081e) (w 0x32ac12a85f70f2a 0x1d4c53f85b3167e 0x1dbc3ba8d990dd2 0x374c10283210ef6)) (q (w 0xdd44a88ecd08ce 0x64c07583a918e6 0x251c404882b129a 0x24344a48877123e) (w 0x112421e8347015a 0x15946b5842f0886 0x1344350853116fa 0x13f4161866109ea)))) (q (q (q (w 0x2b618985d3023a 0x2b42b089a317d1 0xb0c08e84f90626 0x1cc47f48fdc815b) (w 0x3abc528839b0216 0x2cec42d40eb946a 0x284c4978837130e 0xe7466a87310cfa)) (q (w 0x3ae208ec5311996 0x29540758cd50cfa 0x9e6298881d0502 0x15ec75781910ff1) (w 0x3c141c682791fd6 0x2b426884f70ad6 0x160419642798ace 0x1f0424e8a871732))) (q (q (w 0x23a41af8fc70da6 0x239c477882311aa 0xa3478842c391b2 0xa3408e40eb81d6) (w 0xe3452a80eb1d3a 0xe2c5db856b0a62 0x9e429880ad0586 0x64440d40eb8ace)) (q (w 0x15ec1c6811d8ff2 0x15ec08e431394aa 0xc4c075411d9fd6 0x14c405682790586) (w 0xb0e1af8ef881d7 0x3be47ee8a1d1e21 0x42c7574313946a 0x3aa189ca510626))))))) (q (q (q (q (q (q (w 0x3f0a075c56709ee 0x2354474832d1522 0x236447388ef1046 0xc4c1618eae8697) (w 0x16041a5838d14aa 0x14c413c80eb1436 0x3ae7778d33015a 0xe1413cc0ad1e09)) (q (w 0x42c45640eb81d6 0x205c41b885b11a2 0xc4e1c68ee28587 0xd2e61d80711ff1) (w 0x3aa1bcca111cd5 0x2ef2075c56709ea 0x134428985630782 0x132c7bc43979646))) (q (q (w 0xcc03080988797 0x1dbc509851918e2 0x18620584690aea 0x19f4476881d18a1) (w 0x1943ed82a5116e 0x2364471838f1086 0xf1204cc38b015a 0x155c2ad8c370c6e)) (q (w 0xfce1c68d94879f 0x238c13c8aef1779 0x31941da4279815a 0x26413c840f871a) (w 0x158c221839684f3 0x9e41cbc4d109fa 0x26604c80eb079e 0x3f8a13cc38d1e29)))) (q (q (q (w 0x2644c0442f871a 0x684032806088cb 0x237c40e82a50fb6 0x235c46a84f50ac6) (w 0x14c443388d911ce 0x286c0758149015a 0xe2c23280990b0e 0x239434388b680c3)) (q (w 0x264265c0ad0983 0x1c461d4557871a 0x2641a583b48acf 0x3e32030c0610aae) (w 0x110c316881d0b92 0xc4c46e45578892 0x13d42b18557114a 0x247c46e86111a5e))) (q (q (w 0x2642c38a1b00c2 0xf3c1cb4061815a 0x158c7978db28133 0xfca189c3b509ea) (w 0xc4c27a85631e5e 0xe1c04c85871436 0x1840758465015a 0x1a8c2dc81cc80c3)) (q (w 0x29fc56287c1065a 0x14641ae87671426 0x2662f8840b0da6 0x7362338be70f21) (w 0x237c0e68f830659 0x23b404c849d1c7e 0x239c47788d511d2 0x167429888e311b2))))) (q (q (q (q (w 0x73609581d48133 0x264207838b0131 0x26605680eb00c2 0x1e746e9839515c1) (w 0x119c3c88a87140e 0xe47f4879c8627 0x1c2463f823115c2 0x2cd42ed81ef0f0a)) (q (w 0x119c1ae83590626 0x237c20587c70be2 0x238447788d511d2 0x167443388d911ce) (w 0x2a4456c423184de 0x259c4af8961065a 0x24a437085d8872b 0x1bc45ed43979262))) (q (q (w 0x7ec5b043cf91f2 0xf840ff85b087e7 0x14c41c58230881f 0x13d403080ad0c72) (w 0xc4c3cf42318132 0xed4196828d08ce 0x23bc46a88e911be 0x35c2232c8d911ce)) (q (w 0x22f4402819f182e 0x155e49088f31256 0x1bc4196878b13a9 0x259c4af88f912c2) (w 0x73609781cc8ad7 0x217442b8db91cc9 0x5e42b580711b2e 0x36122bcc5571e42)))) (q (q (q (w 0x9740f1802f1642 0x241668345048a 0xed41c681cd0af2 0x217c2c084f50a62) (w 0x1654628844b09fa 0x54c0408d848af3 0x215419688568af7 0x1dbc543807110ba)) (q (w 0x3c840bc856b0ae6 0x641da85570af6 0x141f084eb01be 0x3144577844b0af2) (w 0x1654591885f09fa 0x13d4118858108ca 0x2b403080eb0132 0x1e8c770432d8a62))) (q (q (w 0x257c44a85728ad7 0x15ee44389668af3 0x175c2bd8f730ae5 0x2b143b785790816) (w 0x49c28d87671426 0x8942b54579820e 0x155c2bc8345071a 0x127432583b509fa)) (q (w 0x8c42c08465065a 0x184075809909ea 0x3e6a196c531015a 0x9e4735456b80e2) (w 0x228478f87cb0e76 0x263a13cc8f31256 0x16ba2bcc9071cd6 0x1a7c27185918426)))))) (q (q (q (q (q (w 0x15e460a86570ca2 0x3dcc2b9877b0e76 0x17141a3838d066e 0x13f42ab839509fa) (w 0xda472083b5068e 0x1604232832d06da 0x2b403080eb09ea 0xcb611880990a62)) (q (w 0xda61f081fd0b5d 0x17c473284fd1eed 0x235447488df076a 0xe5646c88e711de) (w 0x15d21bcc37915b1 0xbdc38044659caa 0x39ac2c782db04ae 0xa346558e9f1cca))) (q (q (w 0x1244f241c7838e 0x138c32a83430682 0x28542b5458f9aae 0x49c6c38f730ae6) (w 0x2c82093c557020e 0x16cc00d8c990502 0x37a423385a90b62 0x5e41c68d87038a)) (q (w 0xed42ab81271e42 0x14c42c7800507c2 0x13f4697844b09ea 0x39ac56c88fe824f) (w 0x1cec3e185791bd2 0x3dcc2b9877b0ee2 0x13f41da838d1b0e 0xe54093834704f2)))) (q (q (q (w 0x8c41968a1b0ac6 0x2b4298809909ea 0x266030842501d6 0xe2c452842f1cc9) (w 0x17c477784f5128e 0x237447b894f12a2 0x14c404c891f12ae 0x144a030c061015a)) (q (w 0xe24750409981b6 0xe14093c387076a 0x159a030c0ad00c2 0x3fe41c583b5071a) (w 0x18603080ad0982 0x8c6224843d0479 0x156c03089a31c7d 0x3b1c26540eb81d6))) (q (q (w 0x3bfa11ec0eb00c2 0xed41c68ff900e2 0xc1c74f42798462 0x9e411e432d833e) (w 0x3ac76384d10ac6 0x238c666806180c2 0xc1c74040eb815a 0x35ac400877b068e)) (q (w 0x14c426884fd0ae6 0x22dc46f88230332 0x314211ec66111aa 0x3c1411e82798ac2) (w 0x2b407588e300c2 0x3912056c0ad024e 0xed451a867d071a 0x3372075c0ad0716))))) (q (q (q (q (w 0xe2c1da80eb071a 0x1cd2075ca35015a 0xe3405641278db6 0x1c41c58898847b) (w 0xe5645e838d1082 0x30042ac85991711 0x1842c28b7d184e 0x206c0ca87d2884b)) (q (w 0x25940c6885a885f 0x230c0c688408997 0x15ae37987928acf 0x19aa2bcca9f10a9) (w 0xe2c056458f8432 0x65c3f784648b73 0x37746cc4465932e 0x161c52c87bb0b92))) (q (q (w 0x119475545f78f9a 0x2d6c10f85570112 0x70c1da85c51b32 0x395c1968d6488cb) (w 0x36846d68cf312de 0x2962196c36f06d6 0xcb42328587066e 0x110c225823d0bee)) (q (w 0xd1c358836b06de 0x3f142688d6b0aca 0x13d433080ad0a62 0x16e41da806101d6) (w 0x11967208f26865b 0xcb607584fd0659 0xf3a2dcc4f501d5 0x24021e7c8f90fce)))) (q (q (q (w 0xf3c0cb8a2d1956 0x18b20cbc557132e 0x2140cb43cf8b92 0x87c6c441978b66) (w 0xf3c2c781971b32 0x390427e823d0386 0xdac1b784430896 0x35ac2b283470d62)) (q (w 0xe2c1da85b909a2 0x109433080ad0a62 0x184075832d067a 0x9e20cbc0ad070a) (w 0x3ac0cb83711492 0x326a030c061015a 0x1f4421740ad8b66 0x19f4341899081d7))) (q (q (w 0x8f633b88d0832f 0x19ca13cc197119e 0xcb66eb8e970c12 0x210219eca331161) (w 0x116a063c0c5018e 0x199477243cf96b2 0xd4431944258faa 0x165457d43518bfe)) (q (w 0x15542ac85470faa 0x2392217c4f50cc2 0x36122aac82f06ae 0x18c1da45658712) (w 0x16e62088a228b1f 0x65c4b984ef1e85 0x2dbc2fbc59b1ce2 0x192e1af86a68c23))))))))) (q (q (q (q (q (q (q (q (w 0x19ae17e82f9152d 0x39c2339c38b0769 0x65a358c19709fa 0x3142361ce7109ea) (w 0xa946eb8635088a 0x39c40cb89730b7a 0x166c6ef8611076a 0x1ce450389b68c23)) (q (w 0x2a6a370c4670da7 0x1ac03782df011a 0x15dc3bd86df01da 0x1b8473680c31622) (w 0x245c4b88293052e 0x20540c28307111a 0x1b0c4b184670d62 0xe72370c5f7125a))) (q (q (w 0x61418386e10da6 0x258c23386b1102a 0x262c2fb892d0d86 0x24b43f88ddf0c22) (w 0x240a308cddf0bee 0x377c2fb892d1112 0x1dec2bb46118c22 0x17de2fb892d08ce)) (q (w 0x1ac440a8d711f25 0xe2448146c38c22 0x17dc39d86c30dc3 0x19c7c945f78c22) (w 0x1bc627a89628d87 0x17de73881970bee 0x17dc370819f0de1 0x18443588815032e)))) (q (q (q (w 0x105c5ac45f79ce2 0x14ac25289c918a2 0x254c41a81290a52 0x2d8c29885370a82) (w 0x1b862de89731326 0xa042308c4b0739 0x375a37bcdb513ee 0x16ac1088c510c0e)) (q (w 0x16f44b986f70b06 0x20540cf86e1060e 0x240c1c688eb0d62 0x18442fb898b0712) (w 0x1c260cb8e710b36 0x1c2472f86f70b05 0x23ac183819f0dc2 0xe241c7838d1206))) (q (q (w 0x184435888151ce2 0x65c2fb898b0b7a 0x65c73886f10b36 0x17de2438eda832f) (w 0x15d2358c0570105 0x5aa231c4630a6a 0xf1407a844d0892 0x2343fd40f58a1e)) (q (w 0x49c07644c5898a 0x99459b412793aa 0x83c3c446e18f9a 0x3b404681728de3) (w 0x65c467408d817e 0x1bde5778162832f 0x202384caef0111 0x1e40b5474582ba))))) (q (q (q (q (w 0x1d2e2ae894280f3 0x58a35dc3470d75 0x17423a6c04d024a 0x101401745d183ca) (w 0x1e2e18383988f0b 0x29fc1cd86bb16f1 0x15dc3bd87750e76 0x39aa35dc467051a)) (q (w 0x60c401479586be 0x4ec0538dbc8f47 0x1fc6204851e8fa3 0x1fee06f80dd10d5) (w 0x2e8240ac5bd18b1 0x3dec024447d88fa 0x2bf41718ef4903b 0x160c10985490ca2))) (q (q (w 0x3a5c2de85a90b5e 0xc2e665830a9057 0xfe01f8047089d 0x20c60d68dcb0afd) (w 0x319a138c2710769 0x10ec5b548358c12 0x97c35c483d8bc6 0x20fe3048abd1fde)) (q (w 0x5ca43dc18512d9 0x1214319488789ba 0xc41c6884a911b 0xe14018446d88da) (w 0x1402236c46d11ea 0xc2280c6af19d6 0x14dc2b946af871a 0xa0462b8e8c9143)))) (q (q (q (w 0x5ac02c808700ae 0x22842308531128a 0x380c49a8b110ae6 0xcec09989331272) (w 0x1cc4743802903c6 0x2f40b986eb0ede 0x11b408386af1096 0x3cc018838511ea)) (q (w 0x229619289e080b3 0x1f8c49f8a3f1359 0x24d475285010a12 0x23d423689391142) (w 0x1bac457c76f0e62 0x22c601881331266 0x15fc3f184751d31 0x212c49c8ea51672))) (q (q (w 0x95435448cf8d5e 0x33940ed835d0736 0xdc39d87c30d8e 0x14dc5a3877b0ee2) (w 0x284c46789351142 0x22940828159115e 0x23d445881730192 0x11b44858873126e)) (q (w 0x4408386af1096 0x3a1c0148205117e 0xc4099893300b2 0x2fa411a850c914b) (w 0x39fc339423587ee 0x22c475282349163 0x1abc19d8939004a 0x84c0188e870052)))))) (q (q (q (q (q (w 0x22944a28059064a 0x22c211ac031070a 0x32a2458c0310d5e 0x1ae4458808107fa) (w 0x41405c815502b2 0xe144528945046a 0x3a1c49c802900b2 0xca2014c0310676)) (q (w 0x22202cc69b05da 0x21d4132860d133a 0x8d649c80b702aa 0x41407a850b13c1) (w 0x24e42698059046a 0xa0451f89aa81eb 0x15cc0448c570ef6 0x14c4577815d0ac2))) (q (q (w 0x11b449c80f50d6e 0x23d449a8e87004e 0x1d7434184a281eb 0xdc3518001097e) (w 0x5cc28e87c30192 0x2d343758a130ee2 0x251429b88af1142 0x11b4485887301ea)) (q (w 0x4cc49981071096 0x22fc357833b0022 0x24d40188e870052 0x462f789391d4a) (w 0x251407aca071141 0x1641ce86b50e72 0x8d647a846d0602 0x2044a2815d0d71)))) (q (q (q (w 0x2c443758461115e 0x212c23680bd02e6 0xcec0998933020e 0xc474380270d5e) (w 0x4449c8ea5126a 0x9cc18286c482bb 0x2d1c39d8037073a 0x284c3bd835902e6)) (q (w 0x22bc4508a2d0dd6 0x1ae412589450a6e 0x41405b815910ea 0x21cc49b823502ba) (w 0x41c425846d1216 0x1abc19d81331266 0x3a1c0138029117e 0x24e475289350062))) (q (q (w 0x2782008c01111ea 0xde02b802998ae 0x24e4743802700fe 0xe1401880110502) (w 0xdb43c140118062 0x57649c8ea482b3 0x20211ac1af0021 0x24e42bb8461006e)) (q (w 0x57449a81af08da 0x3ac448e42658056 0x1cec4ea8071147e 0x11b449c82650ef6) (w 0xe1447a802b035e 0xa74451884b0062 0x2e479d839884cb 0xff462b83c5147e))))) (q (q (q (q (w 0x26dc3bd873b15de 0x21c03f846100ae 0x6bc236893904ca 0x23d4015815d126a) (w 0x212c11a8031070a 0x8d6038867282bb 0x184c0438485123a 0x7940d7815d127e)) (q (w 0x57642580310056 0x572132c9d11351 0xe2c018415d8d5e 0xb4577808084e7) (w 0x8dc024843d078a 0x59c05c80b51406 0x56449c805502c2 0x6bc008803102ba))) (q (q (w 0x8de6c689e08093 0x2dc0b081650896 0x5640d7801110ea 0x126024803102ba) (w 0x112c02a823710e9 0x6bc008816102ca 0x46018815d02b2 0x21d402a82650101)) (q (w 0x24e400880b9016e 0x228c0ae86af1096 0x12401381af04e6 0x24f434488ca8023) (w 0x1a7c32385aa8093 0x368a0acc2190422 0x21d40ac8ec507f6 0xc9c34f41599272)))) (q (q (q (w 0x397c55a86470a06 0xb240ac81e30dc2 0x24fc7548939068a 0x278445f868714ce) (w 0x566018838b070a 0x39fa0aec2e91c51 0x2bf40ae887514da 0x8de3438a67127e)) (q (w 0x184c42f80ab03c1 0x22cc2428b011512 0xe3449f86871cfe 0x912132c38b076a) (w 0x184c16483451ef6 0x22cc55184850556 0x3aa449c893f046e 0x22fc738868713c2))) (q (q (w 0xc41c583b5071a 0x11c1fa8d0a84e7 0x7a442f82450012 0x1324328429d8716) (w 0xd047bd89d10cc6 0xe7417b827485db 0x2bfa17bc73b0e26 0xca62ec861f0b02)) (q (w 0xa3417b87930f4e 0x375c520893f0be2 0x78c12e82611b8a 0x39c44f08ea908da) (w 0xed41c288f5117e 0xc419c82250716 0x9141768e7e897f 0x39c44f08939097e))))))) (q (q (q (q (q (q (w 0xe2c1da838d117e 0x2512122c0490062 0x17bc2f8845b1baa 0x16042ee85d90812) (w 0x2512176c9390b56 0x20a42e2835f1b32 0x1f8c164801110ea 0xd1c4038063068a)) (q (w 0xe741cd8301060e 0x39c44f08ea908da 0x23d41c6884b117e 0xc41c583b5070a) (w 0x17c46ed8944897f 0x171430f88750bde 0x39fc13982ed0b66 0x1cc44da827503e2))) (q (q (w 0x39c44f08ea9097e 0x1e4c1228049071a 0xe2c1da82f70f4e 0x22fc018838511ea) (w 0xdbc6e2427388da 0xca42f785f1128a 0x1e4c73889e11d52 0xe2c1da82f70f4e)) (q (w 0x22fc018838511ea 0x562176c1e308da 0x9cc1768159846e 0x22fc73889e11d52) (w 0xc41c583b5071a 0x1eb211bc2450092 0x3aa2139c2810516 0x22fc73889e102b2)))) (q (q (q (w 0xc41c583b5071a 0x444144159848a 0x35c43ca8e7f100e 0xe3445f846d0e76) (w 0xe2c1da838511ea 0xd643c440118062 0x187c57086a507de 0x17c400887a70f96)) (q (w 0x19846238a41040a 0x3aa443986570d2e 0x1a1c33e8e7113c2 0xe1447a838b117e) (w 0x1f2c7e142ed8062 0x14ac00888290a62 0x1d3c2088a4118f2 0x314c1e282ed0faa))) (q (q (w 0x89c754893919f6 0x1240ac8e71046e 0x23d41c583b504e6 0x22fc3438031070a) (w 0x2d9c57042ed93c2 0x443c987a7166a 0x23d41c583b504e6 0x22fc3438031070a)) (q (w 0xc9c640432993c2 0x18340f18afb18ae 0x25146e285491b8e 0xbb42c086470652) (w 0x39c449c83450592 0x278445f8031070a 0x56430c82450092 0x2c404689e8848b))))) (q (q (q (q (w 0x201c063806d024e 0x171434f8301064a 0xdc443a8829040a 0x24dc1b5836f0cc2) (w 0x39c44f08ea91216 0x1bac1c6884b117e 0x39ac39a86db0e62 0x11b41c288f5068e)) (q (w 0x2c6018838b076a 0x195c32785810651 0x2c452085f10d4a 0xcdc73587330f86) (w 0x8dc0ac8245068e 0x9cc738846d0092 0xe1447a838b076a 0x278445f86870062))) (q (q (w 0xd741f787888163 0x187c310820506b2 0x34ac2f78b250d4a 0xf143d387cb1852) (w 0x24fc00886570cc6 0x290469783cd18a6 0x21cc20685851546 0x39c433e8ea91272)) (q (w 0x23d41c583b504e6 0x22fc3438031070a 0x14ec6c9412793c2 0x3a1c09d88291f92) (w 0x11845808a891406 0x443d387cb15c2 0x12434382730d42 0xe1447a838b076a)))) (q (q (q (w 0x49c05882650c32 0x22fc7388ea913c2 0x148c68540118062 0x1984328813b8156) (w 0xd0c00889450a92 0x278409380b10676 0x26a401888bf1ce2 0xe341c5884b076a)) (q (w 0x7a415b40118062 0xc6c76a40b183ca 0x11742088d36824f 0x289a0acc9d108b6) (w 0x15da11bc1bd0a0e 0x14e428e424588ce 0x3efc58483c484cb 0x9ce12d81bf165a))) (q (q (w 0x143a176c1e90cd9 0x6cc280432589a2 0x19241a185288367 0x5cc36c80ec8653) (w 0x24625180950122 0x2a6a132c11104c9 0x834009825105be 0x3bc1ce808d01da)) (q (w 0xa4414a830e811b 0x22a2106c39b0732 0x94622d845d07ee 0xb7e2928dd90a51) (w 0xe620bfc17f0f89 0xd3c73c408d811a 0x23b418488d4861f 0x77c0ee82b68613)))))) (q (q (q (q (q (w 0x254408d88e88677 0x103678688f88687 0x91a25fc28d04e9 0x9fc7bd82610bc2) (w 0x9862fe847c848f 0x179223ec6cd16f1 0x91a280c6b904be 0x223422d845d0046)) (q (w 0x8e24282a514e6 0x91e210823f0bd9 0x5ca160c41d0581 0x302a291c6f3017a) (w 0x11f473545e58876 0x184e1dc89b288fb 0x1016082840515d9 0x1e20a9c1530e89))) (q (q (w 0x6ec044407980fa 0xa16577828480fb 0x214c4ae8187101d 0x213c0c2840c8c8f) (w 0x2b4a206cf731016 0x2b82324c39b1422 0x1a040cb466d851a 0x1a8e5da8afa8d37)) (q (w 0x213a357c19f1e95 0xa3432446b59bda 0x24c449088f3123e 0x11ac4b046499256) (w 0xa34373446b8fde 0x1b3640988111032 0x13e001804f0801 0x259c49088851059)))) (q (q (q (w 0x2a0446f894712be 0x42c4438bdc8803 0x36e236cca130dd6 0x1f0c35486d90476) (w 0x14ec34d87310e66 0x13fc246862c8477 0x1aa42de884f0bde 0x214c1af823b174e)) (q (w 0x1f0c42d884510a2 0x1a1439887330db2 0x1be211dc53b0cf6 0x164c32f87a910c6) (w 0x33943548259098e 0x1f040a8814f0c96 0x126408586d90dc6 0x14ec33d86810d12))) (q (q (w 0x2ccc1af839b0416 0x42e344823b1172 0x2c7a0a8c5371531 0x966039823b8716) (w 0x198c74b8503064d 0x12660f181e906c6 0x131e29b877b0ae5 0x59c4e887bf0ac5)) (q (w 0xc443ff81af0a06 0x1a445e82db03b6 0xed403889d51cd6 0x5cc08381150716) (w 0x2334263873b0de6 0x9643ec80550932 0x7ac34d86a10a2a 0x19ec46888410496))))) (q (q (q (q (w 0x136c75488631176 0x42c410836d118a 0x92e34488c31472 0x92c26e81711699) (w 0x1a2442088c30a6e 0x7ac73a86e08497 0x22f40a182ba84b3 0x1540db8bad09bb)) (q (w 0x7ac11a838b163e 0xfbc378436d86da 0x20841b6824a8b27 0x19ec344884111a2) (w 0x324445e424b8216 0xe2c1da8b1f00e2 0x33a4065817286db 0xd7438081db13d2))) (q (q (w 0x1c4c379839b06b2 0x1a8c461464b8e76 0x369c465864b098e 0x19ec46886850d36) (w 0x231446388631176 0x3aa434488cd051a 0x6dc043465f89b6 0x131c33688c308c2)) (q (w 0x22ec342864b0f4e 0xa3434488c510c6 0x9ac2248df6898f 0x1c3409580a1078a) (w 0x74432a84cd1852 0x2d9462982250482 0x131c02485851c5a 0x7c410881fd042a)))) (q (q (q (w 0x1b414688bd0cbe 0xe2c1da8b1f00e2 0x8142e2836d119a 0x19ec468869b0d42) (w 0x1a2446384db1d52 0xf7c1df8fcc8143 0x4bc09581cd096a 0x4ac14e83448257)) (q (w 0x231c1da8071117a 0x34bc2c2885f0592 0x28467989df0716 0x210446888211d52) (w 0x145433d868909b6 0x28e4085824b0d36 0x143a050c689116e 0x2cdc2698a7b091a))) (q (q (w 0x1872095ce171d2e 0x117a10ac3eb07da 0x9ae1e2824b939a 0x196214ec2a91cad) (w 0x153c5f943458b92 0xfae0ff8c1e86db 0x34ea263c3dd1565 0x18d230ec3bb094a)) (q (w 0x1664592464b8b92 0x19666f589848b33 0xeaa32fcf851551 0x1f7234dc2ad063e) (w 0x3ac412884502fa 0x1846341861081d7 0x1a6a36cc6610c99 0xefc39641bb8376)))))))) (q (q (q (q (q (q (q (w 0x1b8e2a78c388d37 0x3ea2373c1a50e99 0x29bc79e43c18782 0x1be629d8ff08de3) (w 0xa12380c0090fa1 0x78c02742859c2e 0xf0e1e1861c809f 0x373a30acfad0c29)) (q (w 0x724382461d9492 0x1cb630386b88e0b 0x12fa26ec8c709b9 0xef430941c7838e) (w 0xcb60f4832c877b 0x20aa309c5370f8d 0xc640034745957e 0x1264549474d863e))) (q (q (w 0x91224ccdd7166e 0x17142c3474f940e 0x142e28588b48ebb 0x1e0e1b7836b1c81) (w 0x1e2635b84491b89 0x21923c1c7830d6d 0xf840ea47a79512 0x39ec72c84eb026a)) (q (w 0x32a422d47a9895a 0x18435947ad933e 0xdd61ba8cbc8f8f 0x147c28c81071cf9) (w 0x1f8e2f88c448fa3 0x202a3f7cf7711bd 0x53a407cf171ec2 0x29343dd40e981d2)))) (q (q (q (w 0x18cc76e862c9053 0x20ae69585fd107a 0x212e40480c31181 0x51c0a0803d02d5) (w 0x5067688164807b 0x1f743fa8cd10fc9 0x334442247db8fb6 0x21ce426884310ba)) (q (w 0x1faa43ac11b1c69 0x39dc12148859d1e 0x12c41668654910f 0x182c56787b49147) (w 0x2e3c13487ba914b 0x2412457ca590a92 0xc2445b44cb8996 0x22c64158fd48613))) (q (q (w 0x28d210fc21f0049 0xc4c59a48b380e2 0x3f7429b840b0c26 0x3c447778ef9146a) (w 0x22ac6e9431394aa 0x19d626986749157 0x22fe2a48269171d 0x175a467c2f918b9)) (q (w 0x3bbc51a8fdd0816 0xc4e1898a5691d7 0xeda47ac34f10f5 0x14e441c49038186) (w 0x215c14c87d2922f 0x21ce439891d908a 0x24c2496c0d51efd 0x23d447c49338a6e))))) (q (q (q (q (w 0x19943348994926f 0xa8c2c788849273 0xc4a2c7ce970566 0xc4e2c089810b0a) (w 0x23ba057c0d5015d 0x208e538882306be 0x59249ec6691a2d 0x24cc48f403d807a)) (q (w 0x187c2338f189267 0x16642f646238c46 0x4d443545998bc6 0x180462845ed826e) (w 0x132402184b70bd2 0x250e21185250a56 0x180435c8c1b0bd1 0x250e2a78943082e))) (q (q (w 0x32fa4a2c2810509 0x19324a5c4d115de 0x119c47945218a42 0x108c60e494d9202) (w 0x2566577825092a7 0x308a4b1c46711d1 0xa7c325496d8502 0x25be33283cc8c97)) (q (w 0x2a44fe49718b32 0x2b7432840ab8156 0x21fa4b9c669149a 0x1c720800d099a) (w 0x1e4b9800b0f76 0x25ce3bd873b1cd5 0x1aa467282550d89 0x262e1cd83990416)))) (q (q (q (w 0x105c4c8cc511301 0xaf46a685871327 0x3da429481070662 0x26424cec4ad12d2) (w 0xaf41988107164e 0x14c435386570ca2 0x28644b484ad133a 0x934382499d8f86)) (q (w 0xe6198832f0072 0xc563fc831510b5 0x1cb65f4872d0789 0x268e1b383710239) (w 0x36040de85071151 0x26ae01388a69353 0x26b6354872b0665 0x2bca4e6cbb515e9))) (q (q (w 0x1172501c55d1612 0x3b2c50ac3db15de 0x182517c85109ea 0x28f44288a2f181e) (w 0x28be2de894a90a3 0x206a428c8511bbd 0x18245684a3380c6 0x241473688169473)) (q (w 0x202418388f6947f 0x22e40c487d894cf 0x29be04f816294db 0x188253ccebb1181) (w 0x2b7c0304a839f9e 0x2a4e0028d4a9523 0x175a54bcb2718a1 0x1402218c431086e)))))) (q (q (q (q (q (w 0x111459b44378c06 0xefc13045019bae 0x180e5c18ab484c3 0x11c43cf8eff10a9) (w 0x217442b83570a82 0x28cc0398063051e 0x16147cb40739e12 0xd34555817e851f)) (q (w 0x12e21c804a9467 0x1cc221cc55f0e21 0xe741da855f942e 0xa0413d819f0bde) (w 0x259431685af0b02 0x2fc453d83fd130e 0xf5c5fa84f30b7e 0x20dc4ca84390e5a))) (q (q (w 0xd1c4bb834d069e 0x288c0304711920a 0x181c35c854f087a 0x2a6e5308060942f) (w 0x1adc54d84ad1949 0x29dc13d8e410cd2 0x2fc453d8a390b5e 0x285c1e283d70b7e)) (q (w 0x20aa1ebca4907f6 0x20ae7e585bf980e 0x67c71b82f70f25 0x3cdc46989891262) (w 0x3d1c7734a179032 0x285e50b89569493 0x27ae1ce89eb0fdd 0x1fdc40581991005)))) (q (q (q (w 0x20b60c8882c94f7 0x2a6e5c18e2b0789 0xcca1f8c3f10989 0x141c57244c58ed2) (w 0x17ec5f18fd48a0f 0x375c1088e5e8ed3 0x2bec6404a9f9af2 0xf42551c66118ae)) (q (w 0x5c019849f0942 0x284c22a8c710a32 0x210200bc40b0ea6 0x6cc3d1403394da) (w 0x6ca1e8c8fb0fba 0x6140c487cf0fd2 0x34245c441b387a2 0x127e06b817687a3))) (q (q (w 0x13405d82ef02cd 0x31044e142ef8012 0xeec70684a91c12 0x146608d851e8943) (w 0x1e8e480899715c1 0x1fa640b818510b5 0x31b23c4c6610f11 0x26844d348fb8826)) (q (w 0xa0413649a198ba 0x2982136c39d0732 0xa3464c49c3956a 0x1054028881c94db) (w 0x19dc41b40519602 0x2aae7748c10903b 0xf0435b889d0b0e 0x13fc33085591b22))))) (q (q (q (q (w 0x30418b43c195f6 0x72c36387210cee 0x24c16b81db0dea 0x17bc6eb8bec8ab3) (w 0x33bc46886a501a2 0x1b1410686d705ba 0x23141a786bd0d82 0xa5414088bb10c6)) (q (w 0x360c4c0420d8522 0xc46a489f90406 0x1cc43e0820d0196 0x17c4dd827f117a) (w 0x8bc2ac833100ca 0x1a842e9832b044a 0x23141a78063076a 0x2f445d8863118e))) (q (q (w 0xa4614882950502 0x1ffc4fc84fd1301 0x83406580bf0062 0x19445e805d00be) (w 0xccc4dd87310f82 0x231c1a7832b0522 0x1a04068420d817a 0xc4438b86d7058a)) (q (w 0xb5c2ac86c70d82 0x26ec198805f0126 0x339c398822f0452 0x23141a7820d0736) (w 0x33ca068c8bb10c6 0x17bc317829b053e 0x16f416a82d90d4a 0x1a044ee8bed058a)))) (q (q (q (w 0x3f843f8845a841b 0x19546a68ab5093a 0x27e42c3859b19f6 0xaf4463820d0062) (w 0x187c3478718841b 0x1a9431e84c30532 0x83446685f115b2 0x17c04986c70e2e)) (q (w 0x19419888bd00ba 0x26ec50987c314fe 0xcac39887330e6e 0xd3c03183b50ba6) (w 0x17605e88bb10c6 0xe6414c80d11199 0x1761a7805d18c2 0x9e42de832d1b45))) (q (q (w 0x1bf202fc6391dbe 0x1a342ce812b09b6 0x195c2ea86a48127 0x35447f0864f0a3e) (w 0x39c04985871d52 0x65c390868d062e 0x174c350830100be 0x1bc435588648127)) (q (w 0x14c428f88c1095a 0x1a4435286a70baa 0x24c46889e11302 0x65c162808b0136) (w 0x1bd4466871500be 0xa5414c83010d8a 0x8a415e82d70502 0xcc46308399044a))))))) (q (q (q (q (w 0x297c3e187310666 0x5cc37686eb1432 0xcac462886300ba 0x18c1da86a10ba6) (w 0x19ac0b9405d869e 0x1761a7805d0c76 0x17e06f80dd0f35 0x1ea409a81391aa1)) (q (w 0xe346a340939cb2 0x162c328409b895a 0x1c4478840d1992a 0x1a2400883991ae2) (w 0x24144c08683032e 0x27343f9420d8cfa 0x6440cd8a57106e 0x1cec1068291833e))) (q (q (w 0x241418585dd0f26 0xe3c1c483b5155a 0x26c2c0838d11da 0x14bc2048423130e) (w 0x37402f8817026e 0x44256809301b2 0x260434181970d12 0x4202fc67d12ee)) (q (w 0x19f44bb86890522 0x2d475e89b28137 0x35644bb849f0f36 0x191444e429181b2) (w 0x120c4e282b70626 0x15c0fe807f0102 0xef44d984eb004a 0x48c3cd83e1004e)))) (q (q (w 0xe3c4bb80610522 0x6843f98d5909e2 0x293c52b8199106e 0x205c06c898100be) (w 0x19f41c489050136 0x65c344801102f2 0x205c06c89f90d06 0x260434480110136)) (w 0x19f41c4890512ee 0x137 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,626471110534650209514506518696),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1753174),(11,562165579976300144974562315531499812175906),(17,1085481322133446801),(20,125358688534681),(24,14362820694),(25,864777999537848353),(26,9187564041576979857568),(27,8412679154253744447629),(28,52174349017582079009859655311515041832),(29,8117526762517664342156),(30,4462669911486872350414054800654482),(31,8707854109071897878667),(32,12953460790),(36,15705227370),(37,9887873682463994781706),(39,6494033124652429222027),(40,936862535705043083),(44,134703060820136),(45,869293696008462390),(46,309517350985362219609727647761),(47,136354139988023),(48,1094496220117393614),(52,14942159963120948469778),(57,623994323613861535828511416337),(58,1032515439619671655611281924127),(60,66498631664601462463430801),(62,62871263855890825760309384),(70,29233222134314315883381309761762851770956257607690),(72,56162195229558589182323228187994308633),(73,73450766964291902169669782),(75,52174511276858908223245567086349860904),(76,74961665925842512251117703),(77,136350112604193),(78,8117414157133615882380),(80,58034269075629479643529248),(85,1139547611231117459),(86,8596691704486682026016),(87,64987511238522682488291475),(88,1080969475833340078),(89,15436316700),(98,117657944973335),(99,117658348617751),(104,74962366929137810728763538),(116,5760432126540293277546574053056535),(117,864778000343892001),(122,1932112966128984096),(133,58034269075629479643316253),(142,864778000343957537),(143,11807033183448947097632),(144,129203219914782),(147,1121529913448865973),(149,75264524642103368145567896),(157,121510397894811),(160,5111711971772808855189187672096916),(161,1026944424327389391),(162,981886983818403975),(168,37782510941182860168790047),(169,8154397715624180719752),(172,8523422703179605336209),(174,136904768463029),(191,11806208973589243486237),(203,1982578),(217,72846082531392026856136735),(221,869298093518168209),(222,1026944424863801489),(227,3568530311641554682739263685392266027726077984),(229,282280554095039643588122443794),(230,1022419930287661190),(231,91819019944070),(232,94018043199622),(233,1441249191900184608),(234,124804368777350),(235,111234457600773039487164461),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(249,1085491220019667089),(250,1040449725517127703),(251,264946977058585754074440089626),(252,10847144912192706764806),(256,95668787273862),(257,126455112851590),(260,1621361843598065703),(262,6490985149458636393814187347017753),(266,1657386792527667271),(271,7305743912039919829127),(280,1058467422225785007),(281,10994736874783114616842),(282,12550004767),(283,1139536065151049873),(285,102814001315871),(286,16643940406),(289,837765199746654346),(290,1585329197751590944),(291,1058470171138973835),(292,1053944579064422538),(293,13893214406),(296,125359158329551),(297,75264524628598619060306077),(300,1121528813870391469),(301,1013430876330533009),(304,9187564045425471774925),(306,12765583798203610259485),(309,1026937277166190790),(310,792352958149339777467081490464),(312,11677343787),(313,601709589665870997896386060433),(316,2031858),(322,16175046832),(323,117269494144196338226946082),(324,1085495068646301872),(327,1094503917570711699),(334,72845381559633472119963726),(336,129206643695786),(349,9187505493131415257245),(351,11585118260682304167978),(352,8670996659618042208395),(353,86447346399161059162128475),(355,11289920815357093109778),(359,102266662445202),(360,4612122900030191558685),(361,133053390676114),(367,66499000698567076326113426),(374,9335174029561348718773),(375,4462655047742850250367179798225035),(379,130868618297737561342558240),(388,1116998273186873401),(389,136352327991353),(391,309512818472836928721450778650),(394,9150296712868308394014),(402,1008927826928795800),(404,9039999091788108751027),(413,72542633523834856305410182),(414,76473745663681218024734920),(415,9335115471767922434203),(417,8855419042361449373723),(418,76171514199739022441808041),(420,7707909931336695836263705259753531),(421,126457662914607),(424,1085496716772851885),(425,199567870754848),(426,20771479611373918284407259527203119136),(429,67132504457827065467285634022837059613),(432,2515266397298923014271456770277404),(433,1121528812594897041),(436,1044962121572753543),(438,9335142492817743012045),(442,1139544311153041589),(444,309519165923766780676683456544),(458,13825957942),(459,896344759624742151614636867626),(466,12953190454),(468,139104932995265),(474,1425454),(475,309514329630138465305336471574),(478,14430052505),(480,626472924476817994012654485697),(481,1139531116678127770),(484,16617114724944771795730637837180223498),(485,133605495578802),(486,1121530463943221474),(487,9298244509318241714383),(488,1094503917571309772),(491,76473524293739636361691324),(497,8892398125847945208020),(501,1040455772226838663),(504,136128400686889749762659555718424179056646),(505,1121523314097250473),(506,1026941125456904346),(509,139103523446972),(511,1117024664621293736),(512,5111746643766496111482519551737903),(514,564567458592767445992035500180),(515,128103306305670),(518,1008911880251703329),(519,1040455773166362759),(530,5050921699085469258634026959601832),(535,1139547611231690973),(536,1630361895557537869),(537,117570471193471488694116358),(539,1139539913509404845),(540,1139544310683238557),(555,1058460275534569670),(561,12986944727088460570656),(562,76473745663674068514472104),(565,1080987069696835665),(566,14362001441),(573,684627416971264024),(574,279807093454649707523289243680),(575,932356187030601873),(577,1085492868750647441),(582,1085492869623087313),(583,9335079445721964486801),(584,1085494517279613073),(586,1008923428546789520),(587,1080987069898670224),(588,5111783787710920992413176739266705),(589,8855446083207043825808),(591,720663361889706119),(592,4929207434422672393067064959680647),(593,12470512451469814947858),(603,8929215044004330766538),(607,11142342363015744405542),(608,15436562490),(610,37783211921946417352228890),(611,986406529787338887),(613,9150593972440189042721),(614,133605831123122),(622,75263934260694927893184566),(640,1121528813870227632),(643,1026944424931451033),(645,626472924476876542457144828057),(648,74961702814824861019668632),(652,12765556771658043711519),(656,623995533241026763870011367643),(657,1950141653927059482),(662,8966135553199758000274),(673,8670983144970466771151),(676,1139547611231649980),(682,8486340029207381065789),(683,594278926303804284251211939887),(687,11843296142911737389103),(690,113262650851375),(691,1008893182312103969),(692,4169450602747650113553),(693,2973983),(700,8634058098081557733406),(701,9298240005718076661856),(705,16242262243),(707,15705358563),(708,16242229475),(710,26296350451642499535708185),(711,75264635367592261804498975),(712,1044962120432033961),(713,297137347494756763937762803746),(716,1058470170803470504),(732,8523382168583667310797),(733,13282196222757367775272),(735,72846451628441024945823924),(739,963853886832238615),(741,5132066197314019215469570044534936),(742,1080992019110232232),(743,74962293209726508034818248),(744,1117024664621220021),(754,923349534779777160),(755,8670987641972487217325),(757,1080977169931173935),(758,8080538682834816122944),(761,896306371543924372040243961903),(762,123315045737123898500644930),(763,9335174030110903509197),(764,13429788193594314162220),(769,8892389114799460065487),(770,1058458625931436205),(773,11585037196439035723823),(775,9298240007368015610001),(776,16241639479),(777,571966081251154743316013768764),(778,9298244509318241820880),(779,1135039063399170220),(782,1139540462124204220),(785,7464550728467797728579036809797680),(795,15504023726),(797,86742825904327642453377050),(803,8486511167094544711713),(804,343044507239979073989135101605219794280480),(805,1121528812326477993),(812,896341132625372885811989012527),(814,1040455772629491847),(815,626465367804920604102992543777),(822,111225787599529898595065903),(823,138555110105330),(824,626472622208501129055070486728),(825,1531950),(826,138555110105268),(837,14352107383980324208694),(841,36574175444396339576037408),(844,1053944571010342955),(845,9335147007963584798933),(849,1121521666641600657),(853,1040428282691272839),(855,62265288029311899844223009),(856,7674768869354344947848),(858,9298167939323516395550),(861,5132053810958133362690667242184736),(862,14351864145614343323654),(863,1035945575932575878),(865,10670956561),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,7464550728467797485379706511810584),(871,3514655),(872,3547451),(873,1445708812069117983),(874,3318029),(876,1139547611231699154),(877,3449113),(878,3514649),(879,3547417),(880,1121528813870252205),(881,9335169527061702992077),(882,3416349),(883,8117283551094550700171),(884,3547421),(885,3383583),(888,1053963273782313099),(889,3547423),(891,68916483177718935928864908),(892,37782879876059936313393181),(893,14757935753601934344246),(895,16309330098),(896,8634062628076712550547),(898,262473513392659557448776220682),(900,68916925971635947659427976),(901,15053083658781287170102),(902,19647258394225192691089440),(905,3547439),(909,3383607),(910,1008905284121591904),(911,76473745663674069051441309),(913,8412701700842472407194),(914,37781330205429361757511722),(917,3121467),(918,76473450448206100000374941),(919,58034269170230913495998497),(925,3547457),(926,3187043),(927,1585329197751541792),(928,1058466873409683661),(929,15052993570294320398402),(930,344407132494863230745301159405556894154950),(931,3318087),(932,8560329705971848167591),(933,9335079445719749492893),(934,8412584594056007590023),(935,1932106369059119136),(936,7708172341677700124820318760296474),(937,3383631),(939,3481935),(940,116010960453811),(942,1121524965713928361),(944,2892119),(945,12802603372845937917984),(946,1292583126337929242),(948,76473450479738995382894798),(950,1035926881885814886),(955,3023201),(956,3252579),(958,1089996466230231208),(959,1080944184179867760),(960,702641815480746012),(961,9335151504415446753448),(962,92369178402950),(964,1139547611231527100),(965,11806208974138932199449),(966,3416427),(967,2974043),(970,96718677764131256539545629),(972,1032515441575152628214060523546),(973,1116972981198831736),(975,37783101309053563100954672),(976,13614206068893428342816),(977,7464521003396424265348751452274735),(979,8523332624585558409270),(981,129206509478033),(982,1067478470241149130),(983,1053941280395296874),(984,950357939344203914),(985,8302021236950171861131),(986,109411771653779054783848495),(987,11585118278274758623261),(988,3449209),(989,1026919683100868776),(990,226505905635360),(991,121509995208909),(993,3416445),(994,11806208973589243494429),(995,76473561196237732015956174),(996,71335294236807155785498762),(998,1121528814205984976),(1000,856711332602670283501880361034),(1002,9003105606939157643476),(1003,9335174031210213761239),(1005,41875103907943641509919635093391147024),(1009,309519165923789306921090285597),(1011,1008889889078911009),(1012,9150296712871999447073),(1014,8855419053355559501905),(1015,8265006138415116664865),(1021,7932964730244871307328),(1031,8264852999535111446559),(1034,9187564045425673273569),(1038,136349911769116),(1039,111225787599529900205940815),(1041,1135009371148263485),(1044,9335079442970366541992),(1045,41875732783973082076774746991415951534),(1046,8264843959344669401113),(1048,8412728728488221335697),(1050,1139543211641249949),(1052,29319845736432572427624479),(1054,8707921672962785812686),(1055,9335137998015013953709),(1061,981868287690530839),(1064,123709890478110),(1068,1040418382992457758),(1071,1121529911972421813),(1072,11806208971389683367961),(1074,80273610948662),(1076,837749804301860922),(1077,864771402066083904),(1080,927821796849270862),(1081,343044507118220237439298888728319677956126),(1082,104576031409769848825667615),(1084,981864992377716826),(1085,2398346975798534291481),(1086,1008886590141939808),(1087,7822338331537795268742),(1089,626472622171585122908642083016),(1090,15436218384),(1091,6862999541770848927915),(1092,12952657951),(1093,34156139261156903793066016),(1094,1085497266461343889),(1095,118211661660367),(1097,11585118260681968443421),(1098,8634085138375918829601),(1099,1135006073687965820),(1101,109962371203209),(1104,1585335794821455904),(1105,1094498968694907027),(1106,60153936112347144619904715392758988847),(1107,6494033124652764766344),(1108,125359158288584),(1109,13392845157603515949088),(1110,10551785325185745502233),(1111,626472924476817994562544238760),(1112,626470506330030860124707995828),(1113,136353266655263),(1114,626472924476876542457144828104),(1119,1139547611231649965),(1127,96718677547955176427749399),(1133,66497856833787026402869393),(1141,109416937314146673645944930),(1146,37781330205429360616488985),(1149,71032730763038616022532234),(1153,2535541388330094307793960826036249),(1163,29319808766378283138015261),(1166,8855301933380122583070),(1174,64986551913254707258335368),(1177,9298140911124588765262),(1179,4543735157975533664551676160458777),(1180,1103515511516266616),(1181,27808651491859996669722653),(1182,1139544311152943261),(1184,9298276025712023183453),(1185,5132066197012119819976388220764334),(1186,16175046705),(1189,1085495068847743176),(1190,8855365002463449587776),(1193,8966176086146227085451),(1196,15302631631),(1201,8855274878243026100282),(1206,6530584301838933647389),(1207,1121529913650462901),(1208,9187573052624592257192),(1209,13023910258534991126560),(1213,15705358442),(1214,16108011632),(1215,1008893188151312417),(1216,2031846),(1221,64475265903537215234865257122017591328),(1224,126459139776716),(1225,8671005667916808642763),(1227,1080969473349263407),(1228,12322934001327489499206),(1229,827018908498896205596313862214),(1230,8458366513103154531687713296842811),(1231,13893189833),(1232,309512515282083774287235506198),(1233,9334903784441547784225),(1234,563003284097794077),(1235,10551947470165694996502),(1236,1026944423991386257),(1237,53199119357155449502834823),(1238,37782916774041237999403034),(1239,8264979067335235330075),(1240,1094503917638443206),(1241,125358755643545),(1242,3383599),(1243,1585320400517603359),(1244,2892063),(1245,3383611),(1246,2892091),(1247,8855148803293056737310),(1248,9187573052624927908041),(1249,8892371100400682172623),(1251,118211393175687),(1252,125358554357963),(1253,125358554341574),(1254,1026944424528289937),(1255,34156139382775536758947882),(1256,1026937277300465809),(1257,1932158052883767328),(1258,11806425149669892284448),(1259,8855419025868775497821),(1260,1585329197751148561),(1261,130306826453197),(1262,2031703),(1263,851283145185796150),(1264,2031830),(1265,1008911880251637793),(1266,1094477525801844870),(1267,123708951281809),(1268,2170465435547780508135207559380998),(1269,6490925728341436600939762757861424),(1270,1117005965338861585),(1271,102266997989522),(1272,1080977166776803382),(1273,139104596893867),(1274,309504657079788838461712367642),(1275,1139543212648366288),(1276,1040456872678252694),(1277,1139539912234213546),(1278,1139547611231568050),(1279,3121505),(1280,12952387614),(1281,76473598022165836770574493),(1282,6973580914923319853086),(1283,3514721),(1284,2892097),(1285,1445708812874547232),(1286,29319845686888028321480733),(1287,29319845686869884500394006),(1288,3121473),(1289,3383643),(1290,1040456873080971471),(1291,2810212435535938036312250372263079756444336175),(1292,3416379),(1293,133605831188693),(1294,309519165923766794971609792538),(1295,1134987379708313724),(1296,8412728729038447321295),(1297,1040449725382910154),(1298,8301755493230639169590),(1299,1139536065151606984),(1300,990912328437964954),(1301,1139531116141191322),(1302,3579082717203525926944),(1303,9187564043226448634056),(1304,136349642842136),(1305,19647221536763092773609498),(1306,16644685902),(1307,936859234150260876),(1308,9335137995814782705837),(1309,14362869824),(1310,14362591262),(1311,792356585627693820366824071199),(1312,16913186940),(1313,1139536064883155144),(1314,136354475982944),(1315,14315123807345938333762),(1316,623994626214580122774450634929),(1317,136353804435486),(1318,139102986346675),(1319,1843353),(1320,16644292638),(1321,136355683762240),(1322,16644571200),(1323,16644833376),(1324,1139547611231699122),(1325,1094504467595583658),(1326,3579028681705518579744),(1327,3416411),(1328,127008023118031),(1329,118211460325577),(1330,9298028305192797995054),(1331,8043645190834743615543),(1332,1139543210634641553),(1333,1085494517078286505),(1334,34155991763773754454695968),(1335,66497524733845255006347404),(1336,1134992872366907451),(1337,1085495067438088337),(1338,16309330130),(1339,132505111175335),(1340,981886976972283931),(1341,8265006121922442043416),(1342,1080987069764386960),(1343,3481969),(1344,1135030266030686301),(1345,34156139261156903793131568),(1346,7121294485151041167390),(1347,3383659),(1348,127007553347719),(1349,5111761502066994175337067939487770),(1350,267427390867211971266286649376),(1351,136352328261805),(1352,8966113033551817031834),(1353,8966153565948462940307),(1354,1008919576833032288),(1355,9187505489833350545562),(1356,29319845736439718850330655),(1357,1058471271456170188),(1358,8892371099851597406384),(1359,9187564045975429071022),(1360,114363102060679),(1361,626472924476817991813362712760),(1362,8265127720761850642528),(1363,1085496717980688557),(1364,1008911880251736097),(1365,626472924513724994056789401772),(1366,9150639005139001606187),(1367,837705268711596057),(1368,990912328639144095),(1370,1085492868750647503),(1371,129207784136843),(1372,1711498158918238268),(1373,129207314800838),(1376,9335079442422691348680),(1377,990912328974688403),(1378,3481963),(1379,139104060407989),(1380,11585073225236054728730),(1381,1135020365459718175),(1382,132505044328646),(1383,139102985756733),(1385,14020088509750865256508),(1386,1117015865776390177),(1387,436899193714614294),(1388,14020088508102268911676),(1389,127008694198473),(1391,1094495120404332698),(1392,13577366650333239574576),(1393,127008023109834),(1394,1026944424931451080),(1395,8966176091094701007063),(1396,7084252354570109820987),(1397,118211594215559),(1399,15302631633),(1400,927847086018789423),(1402,125359426822348),(1403,968389382498336903),(1404,69823878784448976383066262),(1405,136904500322508),(1406,1121528813870096557),(1408,114363102093451),(1409,1695945),(1410,851278747542053002),(1411,136905573728361),(1412,123709823721632),(1413,16980476117),(1414,120960977641674),(1415,117661570228358),(1416,3579028655864109285398),(1417,1139539913039519898),(1418,9298244509318241714380),(1419,1094498968963555482),(1420,1013430326775750810),(1421,118211594494102),(1422,79168461463583),(1423,95667175735327),(1425,1135030266232520905),(1427,120410617782426),(1428,8634067138824709456076),(1429,27808651491856696322809878),(1430,1013430876196315281),(1431,127007620407462),(1432,1099011915513651410),(1433,11806479192865420607517),(1434,13356005721448725102666),(1435,1121528813870252208),(1436,125359426732185),(1437,104576031414278396255133725),(1438,1121524407836917814),(1439,13577312604388730871887),(1440,10551803340134145040406),(1441,711654513233231905),(1442,1040449725517127830),(1443,12765709902292852490266),(1444,13960339531),(1446,3579082731498653351962),(1447,1139539913509396685),(1448,37783101309060161311834191),(1449,571997215260460432664879808646),(1450,55616491349509745386070151),(1451,711652314142883979),(1452,9298244509318241714379),(1453,8855301948225745174700),(1454,129207314809039),(1455,132506252337354),(1457,5050916748228279694518374927654944),(1459,13892198475),(1460,122407096840666035289055259),(1461,8707921672962785788108),(1462,9335151511563212128460),(1464,123709823778849),(1465,9187564043225576104141),(1466,1044962122311327951),(1467,3579078222949680152605),(1468,111225344855148633803726895),(1469,1562802403186180128),(1471,129206576603275),(1472,1292601819042373664),(1474,73450914556265487358607560),(1475,8560329705974331457736),(1477,4612172457219889520669),(1478,15680295474736128606282),(1479,1139547611231781084),(1480,129758143275051),(1481,129206576603341),(1482,3579082717203525926941),(1483,12765561280205473407007),(1484,9298276039463033012434),(1486,132505044361418),(1487,132506923425997),(1489,1053955572166901807),(1490,1058466323049701515),(1491,5050916748228279694518374927663136),(1492,1139544312227045589),(1493,76473745663678469782593736),(1495,9335151509363786260680),(1496,14631461015),(1498,123708816728209),(1502,623997044324487282064988283088),(1503,1139540462862344379),(1504,1878069771875614780),(1505,1950094376806318112),(1506,132505111232621),(1507,1292568831210225696),(1508,1139544860908806301),(1509,9298240006267967611082),(1510,76171292834334579537576138),(1511,76171182131347190535807180),(1512,1116971880478531615),(1513,1139547611231772903),(1514,626472924366164552817562976456),(1515,1022604971449958754996294475818),(1516,125358755700943),(1519,1139543212648267957),(1520,544757697290793403921059741836),(1522,827042477460455760500823244872),(1524,1139536064882999453),(1525,1135039612953878729),(1528,1085494518957662409),(1531,76473450448211049077776560),(1532,1085495067505336465),(1533,623996742166823858302160109778),(1534,968361891486449817),(1535,1094504467595583690),(1536,1139544311555875029),(1537,1044962121573015718),(1538,1139544311555596466),(1539,1085496717980950733),(1540,68915893012521213693763723),(1542,8892199941622528737425),(1543,1026944424931451095),(1546,4612208489316651335712),(1548,3579082717203525992480),(1551,127008761258150),(1552,1139539913039519931),(1554,1135043461982617789),(1555,73450951463264434129682638),(1557,139104396075209),(1558,1139544311555645621),(1559,1035941170838233105),(1560,777500098112323837167787278395),(1561,1008911879848984609),(1562,8892357587952868188320),(1565,15436333086),(1566,1441253589946695712),(1567,1414224295265525810),(1568,1026942225773822109),(1569,136904768422005),(1571,1044962122310992040),(1572,1139544862318362829),(1574,1085496717980852429),(1575,106393515834313753963528209),(1576,136904500240588),(1577,1121523315976560841),(1578,1044962122311319758),(1579,136904500150425),(1581,1139539913106604205),(1582,11806479192865622130720),(1583,1094495670428213395),(1584,11806479192865622065184),(1585,1139547609687875765),(1587,1139540462862180509),(1588,1139539913106366621),(1589,7084346957107501006992),(1590,8670987639222433071242),(1591,37782510941170765541015584),(1592,12765628834750780792858),(1594,73450582456301171074187318),(1596,8412701696994047139994),(1597,1040445877025063113),(1600,75264635291046463315312792),(1601,127008023109713),(1602,127006881923177),(1603,1121529913046376658),(1604,1121529913046393045),(1605,1094495119531794579),(1606,623997044324487280414646984908),(1607,1139543212648333516),(1608,1121528812259319953),(1609,10604142622),(1610,103916332540050),(1611,132505849684173),(1612,4169432588351288246304),(1613,4169450606599229530144),(1614,1044962121035858055),(1615,133055538421906),(1616,1040449725315375251),(1617,1117024664487215302),(1619,97318457368710),(1621,34155991763780352463994912),(1622,720663362091008147),(1625,968361341193633816),(1626,1139544861982884049),(1627,9187347845151808798750),(1628,9335174022963675136160),(1629,9335174030110165172429),(1632,1121521666642026703),(1633,614091710584585833374241325254),(1634,16644694215),(1635,716158662817660982),(1636,563003284097728541),(1637,136349642924089),(1638,1139536065151606999),(1639,95662813659153),(1640,309514329630138468605683433504),(1641,1094503917571096746),(1643,70730204169238078947467402),(1644,309519165923712737481087778833),(1645,113253321924639),(1647,4464548965583463874585),(1648,95662813659167),(1649,123615100291544634567647238),(1650,114859759342597481028821024),(1652,122407096840658888262115334),(1653,1026944424931295389),(1654,3579078213603831447581),(1655,11806208973589042167833),(1656,79170139242527),(1657,98967590600758),(1658,1044962120431968431),(1659,8412728728488423055520),(1660,136353804320784),(1661,16309305557),(1662,113259361779743),(1663,11744493598),(1664,43434333552657),(1665,11744575542),(1666,5111523776171343925250159546908719),(1667,10670751790),(1668,133606435250389),(1669,119861130453138),(1670,716156463526002742),(1671,10670833718),(1672,4295409694),(1673,53329938096145),(1674,120960977551507),(1676,12952453150),(1677,1044962122311000233),(1678,8634058125027915120778),(1679,3579082731498653696032),(1680,113260301303855),(1681,7674741838960152158348),(1682,869298643206905910),(1683,139102986313901),(1684,235851754471456),(1685,129207784546474),(1686,73450914551760238463795404),(1687,1121529913046163637),(1688,113253321924625),(1690,869296444452053046),(1692,626467483757186866425871523994),(1694,4665429634943577759864229121458310),(1695,5050916749743348250800121921994896),(1696,19647258443765338347929626),(1697,67707778714526292569571424),(1698,98416425255046),(1699,1094498968359354514),(1700,1026938926433222791),(1702,1094498968963571890),(1703,1094498968963571893),(1704,8966135553749580988562),(1705,1026938926433296519),(1706,8043748777478558138458),(1707,1040455772025503878),(1708,720663362091008139),(1709,8043645190835213647905),(1710,510078447871619864547312492592),(1711,123155973406784),(1712,127007083511974),(1713,8412701704141543784598),(1714,810742502202212376),(1715,1040455773166624934),(1716,8523413693780991524998),(1717,76473561110659443088392348),(1718,264946977058585753522872246294),(1719,125908511481958),(1720,96718234826095207838384153),(1721,113260301574191),(1722,1139531115805270173),(1723,117657945956491),(1724,1121528813870399654),(1725,127007486189734),(1726,9335174022963675127968),(1727,1026919682631098536),(1728,123708951314577),(1729,9298280541963685331113),(1730,113260302041135),(1733,62871706577752443885592712),(1735,1585335794820972573),(1737,14631485530),(1739,927847086958313519),(1740,1139547611231748280),(1741,837768498281513018),(1742,133055739748507),(1743,810742502202261534),(1745,9298244509318241452204),(1746,1094503917571063974),(1747,1094503917638443174),(1748,995415378779332754),(1749,1139539913509134509),(1751,15369650290),(1752,8892375604000980631728),(1755,111230030706451772110012464),(1756,8855491084563197567006),(1757,8301958174457740894356),(1758,8634062630277010899082),(1759,79170139242543),(1760,113259361779759),(1761,981897978128842799),(1762,1139547611231781052),(1764,9187505493131415527581),(1765,1026944424327389329),(1766,1058472916629209118),(1768,990912328102027403),(1769,12987016787981905813536),(1771,1121528814205984944),(1773,1139547610761617589),(1776,990912328639144093),(1777,136355549880488),(1778,16108036281),(1779,1271288134118283426971757827006145081196797986),(1780,1080950779504353327),(1781,13355929156955920621615),(1782,9298140884736309698590),(1783,133606435250377),(1784,1135020365459718191),(1785,1053962173465305226),(1786,1121523315976298665),(1788,614090803705735664516096958635),(1789,65894353330339971014918343),(1790,9298167906338033598497),(1791,29319808824921777947009053),(1792,123159665287320),(1794,9298276039463032750258),(1795,1139539913106628796),(1797,72846340947976033335107729),(1799,9298086833846011830353),(1800,5111761502069282085085689812615227),(1801,981899631557959818),(1803,16175112368),(1804,15385147569556775731260),(1805,309519165923789313519502458912),(1806,13356005721448725102634),(1807,7084252339176946802713),(1808,74962256293718159831400582),(1809,8892267487368991449233),(1810,8707921672960638042284),(1811,73450951463264431780536494),(1813,129207314800841),(1815,76473561092630749182853276),(1816,1116991675178483832),(1817,1058472370632253579),(1819,13355924648408021327914),(1820,9298244509318241714317),(1821,711653963477475462),(1822,37783211917454912755327005),(1823,1026944424931418269),(1824,124806650757288),(1825,1026919682631073959),(1827,1099011914909573335),(1828,1012654900665982928595003260938),(1829,106692315775975040330727453),(1830,8412710711340798935190),(1831,8634121186418619629703),(1832,1085481873164337325),(1833,9298280542513239957673),(1835,927840490828922958),(1836,8966144560948835467414),(1838,8265123242997524987979),(1839,9187564043226314031272),(1840,12953460851),(1841,1094502817254269082),(1842,279807093454708262015361998880),(1843,1008919572671488031),(1844,1008919576832639023),(1845,11806425149670160719904),(1846,11806208974138932191257),(1847,106115288629401),(1849,109412398870107956040917039),(1852,27808651491857247890653210),(1857,1058470171944280203),(1858,34156139369260889183739936),(1860,56825306493165181198278795),(1861,1094495670428459155),(1864,37783396411922745173442592),(1865,104576695564622343550132250),(1866,1085496717913841871),(1867,1121530463808970936),(1869,9187573052624927580329),(1872,927843788423381039),(1874,1026944420635943057),(1875,1067482319001608397),(1876,1884374),(1878,129357461045743320324898842),(1879,16644276252),(1881,76472675437228434505547921),(1882,4868253726446106077663334818218120),(1883,12765583798204147130397),(1887,55617266144289887205113992),(1888,76472675473257231524511897),(1889,626468994619191869697254850716),(1890,1085494517749383337),(1892,1121530463137374361),(1894,981883686357368922),(1897,76473229087284912872612040),(1900,8043645193034236928064),(1901,9335174030110903369933),(1903,1884275),(1909,1116991675178483767),(1911,16644784218),(1912,9335151511563211907253),(1913,1080977170870698031),(1914,73450656238788712510881960),(1916,16913465468),(1918,10551974491763392094230),(1919,15771877406),(1920,129207985717422),(1921,136351924568119),(1922,16644522042),(1927,711652310518341665),(1928,16644964464),(1929,15436283928),(1931,711654513232846881),(1935,940910601039015841510602686524),(1937,869295894763380881),(1938,8043649714780571410522),(1940,76473450479738993235148974),(1941,127007485648977),(1942,9187559540726467059880),(1944,1085494518219399313),(1945,15436873824),(1946,1117015866649149592),(1947,9298212957725321977899),(1948,1067474072664383642),(1951,7121285486749087408273),(1952,1058470170803527819),(1953,1040456872678293711),(1954,66498041368780108440174737),(1955,9298244509318174482601),(1956,13826056343),(1958,1116971880478793759),(1959,1117005966950203423),(1962,1117005966950203439),(1964,927843787483856927),(1965,9297870667660967288857),(1966,67706967192906584519057504),(1967,10551803339584254976022),(1970,1414224295265525786),(1972,1094495670428688586),(1973,9298276039463033086162),(1974,279806791223248854758038175773),(1976,9298240006262598221958),(1982,100949475383920686996774982),(1984,1139544310817661106),(1986,1139531116342124698),(1987,8486367051903113371681),(1988,856725237389638869256136818714),(1989,66497856869826268782346380),(1991,136353267851295),(1992,1085492868750631110),(1993,1302574),(1994,7084401006901038776476),(1995,133605830647955),(1998,47153494035810483368894497),(2002,9187505493132153839819),(2003,71335294236807155986841738),(2005,13577312604388730609711),(2007,990912328303599755),(2008,1581102),(2009,113262650966160),(2011,8412728727938667241675),(2012,1040456873349406927),(2013,702645114417717281),(2015,8966171583096624423118),(2017,114852565058373786924490781),(2018,136904567160984),(2021,76171514199766513923932334),(2024,3772884750793626197420324711481376),(2027,1035926881885814839),(2028,12765561280206010277919),(2029,15436611648),(2030,16644915306),(2031,37782879758955350617096239),(2032,15436824666),(2035,11677589535),(2041,1035933477612822561),(2043,1135044009724444696),(2044,15436726350),(2045,16913318012),(2048,15348200029416728420384),(2050,8966086009753687195827),(2053,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b44c38aad03ed 0x161455b879a83ef 0x14e41a681f7051e 0x1a0c0cb8eaf028a) (w 0x19f44768eef1302 0x319c15b4145820e 0x2d3424184451282 0x12740fe807f0102)) (q (w 0x26cc275802500ae 0x48c3cd83e1004e 0x5dc08381451ab2 0x25dc4fc892f00c2) (w 0x24141c7838d1dde 0x13c404d867d0712 0x293c52b8683032e 0x17c344801101b2))) (q (q (w 0x27e47aa40259302 0x25dc4c086890022 0x9433e838f076a 0x96344801101b2) (w 0xa2c29c84691419 0x295c3f98eaf125e 0x6ac0d481a313f2 0x1a2400880d9004a)) (q (w 0x17c77789771302 0xe3c1da838d11da 0x9633e8389120a 0x161467d8def0a25) (w 0xbec45241458ade 0x6a67ef82751df2 0x1e5c14382bf0bf1 0x9543bc873d051a)))) (q (q (q (w 0x38dc3da81ef0352 0x118c0a28987155a 0x22444ba89810d0e 0x26ec4da89051dde) (w 0x1ce45038731150e 0xed404d830b041a 0xe344768389071e 0x19f44978025102e)) (q (w 0x1a24008805f00c2 0x1fca0a2c683032e 0x16041458cfb1062 0x261c5568e370352) (w 0x3bbc4bb8683032e 0x26ec4da890500be 0xc2c1068731150e 0xe241c783b50136))) (q (q (w 0x9440b838d11da 0x20c47aa41a98cfa 0x295c0d4858519f6 0x27e44978061028a) (w 0x1a0c0cb86890022 0xed402f89771302 0x351a0a2c67d071e 0x2b8a0d4cd5709d2)) (q (w 0x38dc2ee892f0812 0x16042c28987155a 0x51406f80dd0352 0x1a0c0cb86890022) (w 0x2a1c02f8eef1302 0x26c185820d0e62 0x23b41c4838f076a 0x19f40128817071a))))) (q (q (q (q (w 0x17e5048c5c804b 0x26e33e802510b5 0x12b40498175152d 0x3a5c175816a828b) (w 0x20940ae8665034a 0x3f7c7208e390df2 0xed47e584830456 0xacc15582a51f8a)) (q (w 0x13bc27e85bd0562 0x114428a80610502 0x1a0c0cb86890022 0x3f7c1c48af08357) (w 0xed40d5828108a2 0x218448341ab871e 0x1dec39d8df114ca 0x1fd4707819d0aee))) (q (q (w 0x160450b41ef8502 0xa9448383b51f96 0x20644b381ef0566 0x186419585d30356) (w 0xcf414084fd09ea 0x65c228851500c2 0x4427c84ef0d06 0x20aa0d5c0250d12)) (q (w 0x1614628838f12de 0x329a0f7c98912f2 0x26c46d3838f07c2 0x225463788fe83ef) (w 0xaa43d7420d92be 0x7bc1068f47024e 0x1454030833d0356 0x13bc27e84f909ea)))) (q (q (q (w 0x942de81f70502 0x1a240088683032e 0x25ac0a241ab88a2 0x29d40a241ef929e) (w 0x313c3f24145895a 0xed439c82a5140e 0x23dc6ad8fdf18c2 0xaa4766420d8502)) (q (w 0x255c1068f47024e 0x5140308947067a 0x13d422881ab03de 0x7dc27784fd09f2) (w 0x1a0c0cb80250b7a 0xa720d5c6890022 0x7be2de8f47024e 0x7bc479819f18dd))) (q (q (w 0x252c48f833d1262 0x24944908805028a 0x13bc27e84f909ea 0x5162de81f70502) (w 0x7be5b98d6f18a1 0x24940fbc50118a1 0x385c0fb4145828a 0x7bc0a281ab03ef)) (q (w 0x65c34480110d0e 0x35e20a2c0250d06 0xe420d5ce431c82 0x49c52441ef8656) (w 0x252c19e858503de 0x13e427785bd0c6e 0x1a0c0cb814503ee 0x16aa0f7c6890022)))))) (q (q (q (q (q (w 0x16f40f7820d8e92 0x7be344801103ee 0x194412ac4e319e9 0x6ac3328e9705c2) (w 0xa7c14d82a31f8a 0x16f40fb84fd03de 0x1a0c0cb86890022 0x14c42b98a5683df)) (q (w 0x3bbc593852915ea 0x1ce4083811b140e 0x1a240088c6100ba 0xa1e0c4867d12ee) (w 0x325452684d107ad 0x3be449c86510596 0x1fcc7188905050e 0xa9414f829b0546))) (q (q (w 0x1a0c0cb86890022 0x19f40f7885b0656 0xdd2143c281028a 0xe8471883d709a2) (w 0xa2e1c882af0552 0xa4652a82b317a1 0x441458ef91fbe 0xa040a2885b0d12)) (q (w 0x16140f783b5130e 0x19f41958683032e 0x2f6431387c68517 0x46c02e8ef904aa) (w 0x12b432281891dde 0xa8c14387f3120a 0x1a24008828b054a 0x261c4bb814510b6)))) (q (q (q (w 0x7bc34181970b0a 0x300c1e242558cfa 0x19a45638c490c4e 0x9ec4148e311f02) (w 0xa1e6938977053e 0xe4415783751c61 0xf12143cd27050e 0x2ab4145cd2b19f6)) (q (w 0xa565f88977044a 0x3be414a87250521 0x65c3448011050e 0x7bc42d832b0d06) (w 0x95414081450cfa 0x290c7b54287876a 0x28540304291895a 0x65c1438291052b))) (q (q (w 0x19f40f789770d06 0x1a24008825517e2 0x2dd4315845c850f 0xa943f989ed07b6) (w 0x1a240088255050e 0x51433e81ef10b6 0xa1e1a7863a84ab 0x27d2148c2250669)) (q (w 0xa1c4d382fd05f2 0xe1c482829d869e 0x19f442d8eef0236 0xade0f78ef9028a) (w 0x5e461a83870995 0x19f44bb86890022 0xf145348f4c857f 0x65c15f82b71802))))) (q (q (q (q (w 0x2fc412a89770d06 0x7bc42d86890022 0x24bc7f381450cfa 0x51433e81ef10b6) (w 0x35a400f8d48856f 0xedc52b42c59ace 0x27e42308481017a 0x25dc0a2885b08ba)) (q (w 0x441ed867d03de 0x7bc15f8eef0d12 0x300413542d5828a 0xf6c16282d51df2) (w 0x25dc3418197056e 0x445f8867d03de 0x3e5c294426b8d12 0x4413584ad1aa2))) (q (q (w 0xcac34181970d12 0x27244ed863084d7 0x13ac7df8b290b4a 0x14a42c280a31942) (w 0x18ca15bc4ad0a4a 0x3efc59489c913b6 0x25fc58842d58a4a 0x2a74230848514ae)) (q (w 0x2f406d82d51542 0xadc3cd83e109d6 0x12b429486f1020e 0x25dc42d86890022) (w 0x1a0c0cb85850cfa 0x2c2c4a08a0e856f 0x18944d98a5712fe 0x11dc55a8481090a)))) (q (q (q (w 0x216c344801108c2 0x46c530867d12ee 0x95413582b71dde 0x51433e81ef10b6) (w 0x25fa16ac6890022 0x11dc2428b111366 0xa2452b845d08c2 0xf6c5a280bd05aa)) (q (w 0x46c4bb86890022 0x95413582b71dde 0x51433e81ef10b6 0xb560618b108513) (w 0x19f42788817030e 0x124c52b86890022 0x118403287f30906 0x24bc42d811b12ee))) (q (q (w 0xadc777867d0512 0x7bc0a2825504d6 0xb7612a863485b3 0x3bbc4d382bf1fcd) (w 0x216c12a826b056e 0xafe0a2867d03de 0x1bb43c68bc511d5 0x169427580bd057e)) (q (w 0xa2449782d905ba 0x16142c086890022 0xadc33e8683032e 0x7bc0a2825504d6) (w 0x23ac2418bc48513 0x1d9c0328ac50fe6 0x25dc42d845110ea 0x19f42c289870b02))))))) (q (q (q (q (q (q (w 0x95413582b71dde 0x129c24e81ef028a 0x65c34480110512 0x270c49741458d06) (w 0x4414484a7028a 0x25dc34181970d12 0xa120a2c67d03de 0x3c4a0a2c14504aa)) (q (w 0x1a24008819309fa 0x13e462041ef9302 0x2572135c96904ab 0x1a1c0f7828989ea) (w 0xade4c086890022 0x155415fc99d0ee1 0x25744c1857305b3 0x20bc15b84f50fae))) (q (q (w 0x1a1c4b4832b04d6 0x4429881451302 0x9ae34181970d12 0xaa41da8fdf11f9) (w 0xa040a286870536 0x9ac4ac80608537 0x1a1c4b48683032e 0x9ae0a286890022)) (q (w 0x2e7415bc96918a1 0x260434480110d0e 0x2f6432642dd828a 0x18cc14d876d0cca) (w 0xb745ac843f0b92 0xefc19e898312d2 0x25ec13584770772 0x1a1c15b8b9f0b0e)))) (q (q (q (w 0x65c34480111302 0x2a4a14dc1450d06 0xade6a38655014a 0x191c16ec3891fe5) (w 0x1a1c189c95d05fb 0xe242c78852862f 0x260c4ae8c6f11fa 0x1a0c0cb84ef067a)) (q (w 0x1a2400884f904d6 0xa040a286871302 0xcb43a08fe0865b 0x18cc316869d0d2e) (w 0xc5c15b85870bfa 0xa6c1958683032e 0x13d44b48c5109fa 0x260413586890022))) (q (q (w 0x90a18bc687028a 0x17f42f4838f007e 0x102c08d897b10a6 0xcac68f8b4d0812) (w 0x25a4628829b124e 0x12b47f08537093a 0x13bc19e8983062e 0x257427c8683032e)) (q (w 0x9ac344801109ea 0xbf434381451302 0x4427a895d09fa 0x1a1c0a289810d12) (w 0x1fac711882e807f 0xe2447e81a10332 0x1faa17ec1790d0e 0x62c191882f1e46))))) (q (q (q (q (w 0x214c3238f870302 0x4427a895d05fa 0x1a1c0a289810d12 0x13f400842fd807e) (w 0xcb60a289810d12 0x25741a783071831 0x260c344801109ea 0x2604135803f117e)) (q (w 0xbf43438683032e 0xdd60a2832d1e26 0xdd41d0c38911f9 0x4427a895d0a6e) (w 0xfc45f89830d12 0x1a0c0cb898104d6 0xc5a1bac1450d0e 0x65c3448011095a))) (q (q (w 0xdd47f043178d06 0xd421bac145062e 0x35b4595897b0812 0x14dc1ba88530186) (w 0xcb478983171fc2 0xfc45f898305fa 0x1a2400884f512ba 0x9ac4c08683032e)) (q (w 0x1a1c0a2829b124e 0x120c6178884807f 0x444c0829b09de 0x1a1c4b4803f0d12) (w 0xd3c3c5429b828a 0x1dec39d83a105fb 0x3c4c16e89830aee 0x214c27c84fd067a)))) (q (q (q (w 0x2574230826b0536 0x13bc343803f09ea 0x1a0c0cb81451302 0x15c201fc6890022) (w 0x3da4298855105b2 0x31443eb84171306 0x1a1c493846712d2 0xadc2c3803f12fa)) (q (w 0x65c1958981095a 0x257434480110d06 0xafc6c741458d0e 0x3104417855503de) (w 0x1f5c20889831ed2 0xcac0a284f918a2 0x1a2400889691302 0x1a1c4ae8683032e))) (q (q (w 0x2604344801109ea 0x7be1c48852828b 0x3c4c17e88fd1206 0x15c43bd873b09fa) (w 0x119c0a28fe10a6e 0x2574493803f12fa 0x1a24008898109ea 0x13d4189426b8d0e)) (q (w 0x444c084fd0d0e 0x574802429b8d12 0x161c2d986d90c9e 0x19842f786011936) (w 0x9ac7fd8b8f0a92 0x13d4628895d0536 0x1a24008892700c2 0x25f41958683032e)))))) (q (q (q (q (q (w 0x1a1c4b48981007e 0x12c464a426b828a 0xade33086d90c9e 0x18045c7844304a1) (w 0x9ac19582b70b0e 0x446288683032e 0x260434389690d12 0x15245f48d6a84d7)) (q (w 0x4427c84ef04d6 0x51434389690d12 0x260434181970cc2 0x1a2400882890ade) (w 0x269a135c6871302 0x23f40f782898186 0x1dec39d86f305fa 0x13f414d85731e26))) (q (q (w 0x4427a895d0a6e 0x5147f089810d12 0x516343826b1306 0x2e8c1158e37072d) (w 0x7be3b78a871b86 0xc1c19881110fed 0x1b441cc82f514ce 0x15cc538877b0e76)) (q (w 0x9ae01f8a811c22 0x1dbc7428a870cb1 0x247a14dc5730aae 0x3b6464d828d1aba) (w 0xed42d9829b13ae 0x38bc1c785ef02ba 0x9ac3308b8f0a92 0x13d401f832b00c2)))) (q (q (q (w 0x440b6809b09fa 0x16142c083890d12 0xa6e0a28683032e 0x75215fc5951e85) (w 0x2c9c06f80dd026e 0x24e2ca84ad0126 0xb661678c951f15 0xd1c3ed80670c91)) (q (w 0x5a41da846b132e 0x199405d838f0dce 0xfc4fe86510cae 0x13941c484fd09ea) (w 0x754029812505b2 0xa6c03080dd01be 0xafc2ca8c510126 0x5140b6809b09de))) (q (q (w 0x1a240088683032e 0x7bc2bb40bb8656 0x35620b4c03f08d6 0x18844c241ef834a) (w 0x17bc5438a7f1bd6 0x15dc5c7876f0eea 0x7bc235899702d2 0x13d401f838f076a)) (q (w 0xa6c2c285810712 0x1654628809300c2 0x5b404d84ef057e 0x65c3448011028a) (w 0x1a7a16cc0bb0d06 0x39042e281fd043e 0x18414d88bf127a 0xafc2ca8c510126))))) (q (q (q (q (w 0x19140b6809b09de 0xb640ea83e109d6 0x1a2400880bb028a 0x263a10fc683032e) (w 0xfc3668a6d05fa 0x1dd453f877b0e76 0x9b475a42dd8aee 0x16bc180889b0426)) (q (w 0x3e2416e85b30d3e 0x1dec3b7873b1426 0x41c22784610aee 0x69402b81770c1e) (w 0xe3c1da824902d2 0x13ac24e8645043e 0xfc19581d507c2 0xe2427e84f909ea))) (q (q (w 0x2ec030829b0b02 0x13bc15f82d9085a 0x165462880930b0a 0x65c0a2816d0136) (w 0x87e34480110d06 0x13d40b481a502ed 0xa6c09185850b02 0xafc2ca8c510126)) (q (w 0x5140b6809b09de 0x1a2400880bb043e 0x36da0b4c683032e 0x1dd439d8a7f0732) (w 0x11ac4cb85770ef6 0x27c1808163034a 0x36642f7844d068e 0x5a45c7854913fa)))) (q (q (q (w 0x1841c484f5007e 0x3144049829b0246 0x26c27782bf0b2a 0x12c427585a502da) (w 0x1a2400880bb043e 0x3e4c0a28683032e 0x263c14c87f48177 0x1f3a0b4cc5d073a)) (q (w 0x204c40c881119b2 0x5a601f8169060e 0x195210fc2b70a91 0x926258812314de) (w 0x193c03f80b1059d 0x16a42d886971136 0x15c1248d4709c6 0x13e4195863718a2))) (q (q (w 0x18413581a509fa 0x51401f8683032e 0x5b404d84fd09ea 0x2ec1c486890022) (w 0x37457c40b1871e 0x12b46a8813514ea 0x221c0f18c468493 0x195469586650d2e)) (q (w 0x2c478083d11662 0x142588d690db2 0x9241c7816d0136 0x65c19581450176) (w 0x9ae34480110d06 0x138c2d486970799 0x35bc7a1426d9a8e 0x9ac13680b08537)))))))) (q (q (q (q (q (q (q (w 0x13bc14d8061043e 0x2ec0a282490d0e 0x65c195816d0136 0x2c634480110d06) (w 0x2cc40f18697188d 0x242588d2b0486 0x90e780826d18a2 0x5a448387a311fd)) (q (w 0x1dd439d8a7f0486 0x2c423585770ef6 0x92414d8061043e 0xe2405d838f076a) (w 0xcac34181970d0e 0x13f427a8145007e 0x440b6809b09de 0x35c46af40b18d12))) (q (q (w 0x17cc05dc7930e76 0x2484030821f12ce 0x13bc34383b50536 0x13f4405803f12c2) (w 0x514124894712be 0x2c434181970656 0x440b6809b09ea 0x17720b4c38f0d12)) (q (w 0xe3c1da822b0176 0x160415f80931cba 0x1a0c0cb895f02d2 0xfc4b084ef028a) (w 0x256c62884fd1016 0x1a2400884f50162 0x90a058c16d0136 0x440588585071e)))) (q (q (q (w 0xcac34181970d12 0x2c60b6809b028a 0x2ee1b983770019 0x19442d280a509d5) (w 0x2bea0b4c6970c9a 0x182435c4243965a 0x11d422b424986de 0x9b627a8de284d7)) (q (w 0xe0a15bc5f10ad1 0x19f43ff42d995fa 0x74a16ec4f5102e 0x17bc3b586330e76) (w 0x14ec5c581110a3a 0x1a0c0cb41d3869e 0x16146038d2c85eb 0xc4e1528a7285fb))) (q (q (w 0xc3a18bcda5032d 0x14d4523430f8a6e 0xbbc373432d8a66 0x1b9c26a82ee86a3) (w 0x1a243ff42ef824a 0x1e240cb4375900e 0x943418c510743 0x18417a442d901a)) (q (w 0x1a242168806889b 0x2a0a216cf0f0ffe 0x1845c783010bde 0x65c6cc86af051a) (w 0x1a0c40385c51026 0x1a247898025007e 0xe3c3fe87ff1e1e 0xd1c22885151e1e))))) (q (q (q (q (w 0x10b41bf837d1aca 0xe4c53d838d0fde 0xa2a216c80b1e1e 0x204411289c10b0a) (w 0x65c14686130e4a 0x9401f86831026 0xd3c34488071e26 0xe341c787ef0ffa)) (q (w 0x1ffc406842d1032 0xa2e4058f0f0726 0x2b8c659841518a1 0x3c4c012880713f2) (w 0x10563ff880d0d12 0x11e412580571a45 0x274453183c4885b 0xa2c20a880488af))) (q (q (w 0x5da145c80b1e1e 0x254c17a44159966 0x204c2038da285eb 0xa04146804f00fe) (w 0x204400188191fbe 0x154c1e18350809f 0x105402682f5009e 0x1ff41ba838d0fde)) (q (w 0xa2c4048129071e 0x1f9c7878a7b0ffe 0x13e40581790726 0x4c40708e590c21) (w 0x1ffc40680030012 0x642f242f58712 0x11ec1f08c5109d6 0x203412a852518be)))) (q (q (q (w 0x19f440b8611095a 0x65a00ccf130ffe 0xbd400c43759a9a 0xe243fc880f12fe) (w 0x660bc804f1006 0x259203ac075032d 0xbd642d87f30316 0x21521e1cccd1869)) (q (w 0x30c16e44078712 0x11e62a3852888c7 0x16f47e581270b05 0x130e32a819688f7) (w 0x90a28ac3891b3d 0x6fe0df8cb9091e 0x1d2a247c6691de1 0x309c0cb451d86f6))) (q (q (w 0xe142c28e248a5f 0x151e4fe81968a6b 0x15560bc8c0d12fd 0x171a2abc061171d) (w 0x1a04008446388c6 0x2cca2c5c4f50ab3 0x293c08e458f8616 0x13c401459b9552)) (q (w 0x21ac0d0800e809f 0x1f4c0c287ce801f 0x66c0c487f88b8f 0xbec19a45c78b8e) (w 0x1726153856485f7 0xada2eaca5b032d 0x20144948931033a 0x36642f587e11242)))))) (q (q (q (q (q (w 0xab427a84fd1b4e 0x8741088219055e 0xb94328419d8502 0x6d402b837302d6) (w 0x247c4138531095a 0xabe4508d8f0ae6 0x20140c383891091 0xb962c2896e856f)) (q (w 0x24c43d28a07055d 0xadc172848f0c46 0x314415c892b1242 0x13f474b85b304da) (w 0x395c18d8665024e 0x28d43448011033a 0x9bc49288bd1ff2 0x1ad20cec5c90502))) (q (q (w 0x39cc42a42af8712 0x24c59442b99d42 0x353c42f85810572 0xb942b782af095a) (w 0xe2442e42af8a62 0xe2451e42af855e 0x281c2b882af0573 0x188c3ce87a5150e)) (q (w 0xb942d9807108ce 0x49c20181e50b9a 0xabc1c48856855f 0xabe0ce80710502) (w 0x17ae15985bd1109 0x173415782e5091d 0x19c09384030bd6 0x102157c1e5033a)))) (q (q (q (w 0x67403882af0136 0x17e61c48a50855f 0x7941368389109d 0x49c2f582b9024e) (w 0x1c403382af0bf2 0xab428a426d833a 0x674038826d0aca 0x39840cb419d8b92)) (q (w 0x12b40cb419d833a 0xabe164819684db 0x65a15cc2cb032d 0x193c0cb42c98cca) (w 0x12b632681968597 0x65a28ac651032d 0x16140cb45658ca6 0x17264f281968b0b))) (q (q (w 0x12e22c1c6390b05 0x19840cb44b98c72 0x17e633381968bd7 0x65a253c4a7032d) (w 0x12ac0cb44a98952 0x12ee31c84ba8957 0x65a259c4b3032d 0x18e416944b18962)) (q (w 0x183e331819685a7 0x294a166c2cd032d 0x2b7c0cb46118c72 0x162631c85888c47) (w 0x65a312cb17032d 0x2e3c0cb46279732 0x18be5d481968c57 0x65a318c69b032d))))) (q (q (q (q (w 0x30040cb463597f6 0x18ee4d881968c6f 0x65a322ca1b032d 0x32240cb44cd899a) (w 0x19264e081968c8f 0x65a326cbff032d 0x30c40cb464f8fae 0x12de31c84b68ca3)) (q (w 0x65a329c8b5032d 0x322c0cb46558faa 0x198631c86708cb3 0x65a331ccc3032d) (w 0x34240cb466599f6 0x19a662f81968ccf 0x65a335cd51032d 0xf340cb46719a9e))) (q (q (w 0x1a3e5e68196879b 0x65a348cd2f032d 0x18e46ce469b98ea 0x1a9e52c81968d3b) (w 0x65a357ce05032d 0x391c0cb46c1970a 0x1b5e6e281968d9b 0x394a37acc05032d)) (q (w 0x36640cb46f98c72 0x1c4642f81968dfb 0x65a38acd47032d 0x398c0cb47199756) (w 0x1cf672c81968e43 0x65a3a0cc2d032d 0x1c7c0cb45498a92 0x1d2671381968e3f)))) (q (q (q (w 0x65a296c52d032d 0x334c0cb474b97a6 0x1e2674581968ef3 0x1df23c5ce9b032d) (w 0x2cc40cb477d8c72 0x1e8e57381968f2f 0x65a2e5c5cb032d 0x18e437147a99f02)) (q (w 0x1ebe7cb81968dc7 0x65a13cc63904f1 0x3efc0cb406180c2 0x1f1e7b481968f6b) (w 0x65a3e7cef5032d 0x1b640cb4425884a 0x10be21781968db3 0x65a19ec33d032d))) (q (q (w 0x369c0cb427384e6 0x49e09381968fab 0x65a194c329032d 0x18e433744998932) (w 0x1e663cc81968cdf 0x327a1b6c63906d9 0x142c0cb47d78c72 0x1bfe37f81968a17)) (q (w 0x65a3edcc87032d 0x2ac0cb47e5917e 0x119623281968157 0x65a3f3ca91032d) (w 0x22bc0cb47f1927a 0x1ff645181968fef 0x250a290c521032d 0x1c0cb46398c72))))))) (q (q (q (q (q (q (w 0x201e4b88196800f 0x65a14ac295032d 0x87c0cb43d787ae 0x10e621c8196843f) (w 0x65a406cdef032d 0xa3c0cb48279546 0xf461e88196851f 0x65a068c0d1032d)) (q (w 0x24c0cb41a98352 0x128625081968127 0x65a1e0c3c1032d 0xf2c0cb416982d2) (w 0xbf617e81968797 0x65a247c48f032d 0x155c0cb45358a6a 0x65e17281968aaf))) (q (q (w 0x176a172c5070379 0x9b46de45078f1e 0xd5c3a883328bb7 0x29ea3c7c1110a76) (w 0x1cac352482985ba 0x20ae4de85748e57 0x1aa2417c49d10e9 0x20ac19946a98f86)) (q (w 0x20ae088834d0a72 0x51e04e814702cd 0x164e31085930c3d 0x2972145c19f0515) (w 0x3df445e462188ce 0x34d242fc8cb119a 0x17a2430c37b11b6 0x31c432188cb0522)))) (q (q (q (w 0x153c46081111d6e 0xa4621e84490a62 0x232c31e8c3f0bd1 0x234c1ab87e3182a) (w 0x233445e84670522 0x1f3451186d11426 0x15cc76f877b0ede 0x112421e88c30326)) (q (w 0x13f462884f50ffe 0x2bbc29888b704f2 0x22e2148c821118e 0xed43ca889d870a) (w 0x2272451c2310f2b 0x233445188cb1f86 0x2bbc4698edf0f9a 0x1cec4638c510892))) (q (q (w 0x15cc3b887c30ef6 0x208427e87ff0326 0x228e27a88c30a62 0xe3c65582711c6d) (w 0x347c42083ed0c7e 0x217c2058b3b002e 0x1d4c45d88631196 0x15cc3b78a871426)) (q (w 0x233445e84670cfe 0x8140e3889c802f 0x17a41da877d044a 0x22f400b82310c0a) (w 0x19fc3e68a23119a 0x153c6ed88c11dbe 0x1dec39d87131146 0x10f446181930ae6))))) (q (q (q (q (w 0x314427a87ff0892 0x231c577853109fa 0x3b7a0e3c23d1042 0x8161af8541174e) (w 0x1a5c27185a91dbd 0x160c35c86b713b6 0x8c64638c511842 0x1aec45e8a231dbd)) (q (w 0x111421f86ad119a 0xda476f423d8c0e 0x33cc11e86b30d2e 0xe1445c823106de) (w 0xed45618faf10ca 0x314463184f51186 0x14044664231918e 0x28b47358281047b))) (q (q (w 0x1cec1a383671172 0x5a138c5730ef6 0x181c222843f1446 0x3b7c13886b90c02) (w 0x71c11888c10a72 0x231c628838b076a 0x1ffc27a88c30326 0x22e200bc82109fa)) (q (w 0x8142808b73033a 0x31441c583b5119a 0x5c4698edf118e 0x1ffc27a88c30326) (w 0x1cec3ca882109fa 0x5c4698d8f0ef6 0x13d43ff88c30326 0x9e41c5882109fa)))) (q (q (q (w 0x181c54f8ede802f 0x71e46982790b06 0x281c51582451179 0x350439c88c1020e) (w 0x23341468e6b19da 0x20841a68199038e 0x5c34c88d3116e 0x13d413c41c7876a)) (q (w 0x71c138c8c30463 0xee427a8660838f 0x4447564367877e 0x233412288c1140e) (w 0xa844fb88bd082e 0x97c34b89fb0bd2 0x2b1c35c86b30702 0x66413c86010726))) (q (q (w 0x97e45b8821069a 0x3b7c140828d0479 0x9e412f8531172a 0xed40e383671186) (w 0x22dc410834d118e 0xa420e3c8d3002e 0x245c420423d802e 0x102420b838f1182)) (q (w 0x2b1c35c838118b6 0xe4c00b88b7047a 0x231c1b388c30c02 0x2bf4761423d9042) (w 0x33c212fc6070d72 0x1a5c5ba88bd00fe 0x1acc679826304ce 0x21046fa8ac70d72)))))) (q (q (q (q (q (w 0x2b42d44267871e 0x276c51184e3117a 0x99c2f78445087e 0x70c017825f119a) (w 0x3b7c1c7840f1bea 0xe4c29885391182 0x15bc11e85830772 0x9e427e88210332)) (q (w 0x3a477e40ad802e 0x1ba41cc8cff0212 0x15cc3bd873b0de6 0x9e427e87ff015a) (w 0x22dc410834d0332 0x234c0e38271002e 0x231c6288278815b 0x2b64087870481d3))) (q (q (w 0xcbc198828d0526 0x18f446686d10f86 0x8143bd87710cb6 0x9e46c78c150416) (w 0x6642a089a51992 0x22dc410834d118a 0x9c407480ad002e 0x3a61dc8f34815b)) (q (w 0x2a1c5eb8acf1bd5 0x41c79c86b8838f 0x19041978335068e 0x1dec3b786d1038e) (w 0xa6c34c88bd048a 0x231c5218387076a 0x232c33f8edf116e 0xd5c7258d8e838f)))) (q (q (q (w 0x5c45b81c711a6 0x230c0c980ad1172 0x231c62888210462 0x232c13c84f909de) (w 0x14041518fca838f 0x3d0c45e42058752 0x23340e388c11eda 0x22dc4658583040a)) (q (w 0x8c44618193002e 0x13bc4638c511042 0x3b7c05688b904f2 0xcd45c88264838f) (w 0x1dec3b786d11426 0x2ddc29c86430ae6 0x18e446042058222 0x22dc3008387040a))) (q (q (w 0x64c05688b9002e 0x314441082311186 0x71e0e388c704f2 0x1b4431e88931a31) (w 0x363c2a0877b182a 0x64c0e388d306ae 0x22e400b88b71042 0x5e11888c3015a)) (q (w 0x9e2056c1811a31 0x5e00b87ff09fa 0x1f620c9cb0d096d 0x5c2ac41c7846e) (w 0x81602083aa802f 0x1f62118c58b04f1 0x34841da423d8d86 0x22e4191820484bf))))) (q (q (q (q (w 0x9960c3818d0ffe 0x34420afc15f00fd 0x3442133c187033e 0x9c6410819102f6) (w 0x1ffc13388c30aba 0x71e0e388c28523 0xd9e4638199032a 0x231c0c0817d038d)) (q (w 0x71e1b388b91a32 0x344c46143678522 0xda61b388210aba 0x34320a9c153093d) (w 0xfb60bb8081009a 0xb45778153198e 0x23220a9c8c717d2 0x16c453449f8cf2))) (q (q (w 0xdec10283191a6a 0xb40a985671172 0x2fa42ae83690fb2 0x231c14883671042) (w 0x3f4453415382f2 0xc644308d3500b6 0x159c45c837b040a 0x231c11b815302f2)) (q (w 0xd9e07981768523 0x231c1b3815707f5 0x33cc10c810482af 0x1b9c1be837f1a1a) (w 0x55e03f815702d6 0x34340bb815b07f5 0x55e4638157009a 0x41435b821900b1)))) (q (q (q (w 0x1340aa815b1a1a 0xe24043808107da 0x3b04679405982ae 0x9c0158cc71d66) (w 0x54c0bc829100b2 0x1640e3882080b3 0x16413887fe80b3 0x18c43cb849e82af)) (q (w 0x280c11888d10992 0x2ed4351883103e6 0xe2445c819f1186 0x1ffc0a98179118e) (w 0x22e20a9c15700b2 0x61c0c288c30a3a 0x1ffc0ab81531082 0x1660bc88c700b2))) (q (q (w 0x81459c81011b75 0x62c1bd87ff1186 0x231c42080330306 0xce02c87d902f2) (w 0xe3c66741538712 0x230c3ff8a2502af 0x54c45c81a10336 0x1f6435081790066)) (q (w 0x654688403380b2 0x1f64019882102fa 0x2b4461403380b2 0x293c3ff40599042) (w 0xe24420817b015b 0x2b202cc0591042 0x22e40cc88c30322 0x101202cc82100b2))))))))) (q (q (q (q (q (q (q (q (w 0x22e2056c3bf09b2 0x41468685670082 0x159c45c415382f2 0x2dc0aa805b07da) (w 0x15c0268b3902a6 0x5e44638081010e 0x19ec468415380b2 0x231c4d98c570022)) (q (w 0xdcc02d4155888e 0x159c3738d0c82fb 0x2bbc03c817d1172 0x1640bc88c7020a) (w 0x98c1c6838282fb 0x231c5778166830b 0x3e9a0cac05902f2 0x1e7c1e288cb088a))) (q (q (w 0x384c1c7853707fa 0x65409281291182 0x6141c688b7069e 0x16c46688b90ace) (w 0x2e405b89d10906 0xa0475288c302fa 0x54c230815500fe 0xcc4698179118e)) (q (w 0x1c240b5415380b2 0xc6418f805b1a4a 0x40402c8179118e 0x2042418b5a82ab) (w 0x159c1c7817d80fe 0x15c0aa88b9151e 0x13dc27884fd1366 0x54c02c8179118e)))) (q (q (q (w 0x6560548514830b 0x5ac10c82e919e5 0x372c2ad8a8f0112 0x1640bc88c70d46) (w 0x98c03c4199877e 0x1fc040817d15de 0xefc0cc8567071e 0x40402c8179118e)) (q (w 0x231c01488b902a6 0x1644638037030a 0x1540aa4029830a 0x54c02c80291a6a) (w 0x231c75280588053 0x98c2218084806f 0xbc43078cf3078a 0x3254463851501a2))) (q (q (w 0x1346208da90d02 0x343406980110dce 0x331c0bb80f101b2 0x34944ef88b90ace) (w 0xb402c8179118e 0xdc014802b004e 0x3c47448d0c81a3 0x1640bc8cc702ee)) (q (w 0x34e0688029004e 0x159c45c80f70409 0x3440bc803701a6 0x99413c40f18052) (w 0xdc46180d31082 0x27ba07bc17901a2 0x191428a81cd0152 0x21422183c509ae))))) (q (q (q (q (w 0x5e44638d35054e 0x2b4286415380b2 0x584463813b02a6 0x1efa056c17900b2) (w 0x18427883c513a2 0x99401380f7015a 0x3440bc88c31082 0xdc06985671172)) (q (w 0xb446380591882 0x1012056c0f10052 0x2b402b80551a6a 0x22e402c8179118e) (w 0x3c401b80d30ace 0x3f402d83aa815b 0x3c602c8179016e 0x15403b8d350755))) (q (q (w 0x22e407880ad02d6 0xdc06880d30ace 0xa602c81790052 0x293c4614037874a) (w 0x1f6401b88b90342 0xaf428a40298052 0x1a8c4e689e0806f 0x16602c80ad918e)) (q (w 0x60c420819b1a1d 0x16401487ff0fb2 0x16413388c280b3 0x3172014c0290ffe) (w 0x16601488b90616 0x34671f81b919ed 0x231c4f08fb91301 0x34c0568cfc81a7)))) (q (q (q (w 0x3c411e884081e3 0x3c606988bd015a 0x22e418583470731 0x4ee663817681ef) (w 0x34020a9ccff1131 0x22f405687d900ce 0x278413c806082ab 0x13fc0ab84dc82fb)) (q (w 0x69c07880ad0fb2 0x104c68d859881e3 0xf1434b8b7f11f6 0x16141e6860f0286) (w 0x23020abcadb032e 0x616083811b1452 0x1cc42a483470735 0x5cc02e86eb11a6))) (q (q (w 0x372445c8299030a 0x13d457d8cc1018e 0x210401488c70a12 0x2b43ec823101e2) (w 0x33ac0ab88cb119a 0x8c445b88c715b6 0x66627a8ea882af 0x6620cdccc11b91)) (q (w 0xdec2a4415782ae 0x21040ab8cfc8343 0x232a0abc0ad01e2 0x614469805d04c2) (w 0x2bec27f857d067a 0x120445c82bb0a0a 0x1f640ab81550336 0x210401488c7015a)))))) (q (q (q (q (q (w 0x34c45b823101e2 0x2b411d80d382aa 0x2602056c0f11082 0x2bd44f040f18332) (w 0xcdc167415595f6 0x3c120abca4d0d6e 0xa541244185807e 0x1a0c0f58981030a)) (q (w 0x23920dcc6890022 0x1f9436b829506de 0x1a0c30481eb0372 0x1a24008803f0d0e) (w 0x1b5c1318bf68373 0x71e30481eb0fca 0x92452183fd1471 0x6e40e38981030a))) (q (q (w 0x11b20dcc1eb0d06 0xc7c00541cd8d12 0x1a0c019423b8632 0x8f60018b528067) (w 0x350a124c3f71ac1 0x1a0c014426381ba 0x99e0cf882c84cb 0x13c1338e1f11f1)) (q (w 0x9c678b884e84cf 0x2602148c4790cbd 0x231c2a782bb87a2 0x1ebc052873c85d3) (w 0x2642178c66b06ea 0xcf61368b27118e 0x15144ed833f164d 0x9b427a8af50c4e)))) (q (q (q (w 0x1b3219fc66506ea 0x231c17883750652 0x231c1368a968653 0x20c02d81c286cf) (w 0x2bdc00e8cfd0102 0xa40b980bd09d6 0x1dbc09c86eb1082 0x110c22584fd0ae6)) (q (w 0x4cc09e856d0d36 0xa43138367020e 0x231c178867104da 0x7632285310ade) (w 0x153c3bd85231c99 0xcfc461801d0ae6 0x9b401481391082 0x7629888c705e2))) (q (q (w 0x2bac01085ad0679 0x9b4463873d0e42 0xe2c11e833c8387 0x9b459381c310ca) (w 0x231c1788375059a 0x41c00e41c38c8a 0x283a00ec3290386 0x234c466854108ce)) (q (w 0x15bc289862b0f9a 0x22e20e1c8410052 0x8f601483850b1e 0x234c5df80f70d71) (w 0x5cc3758731047a 0x70c46184f50052 0xf8427580bd01b6 0x105c21d88bd0b0e))))) (q (q (q (q (w 0xee41df89db0822 0x14a408387c7003a 0x2ac44208de11042 0x118458840f784da) (w 0x161459481c39512 0x22f211ec529020e 0x161c20e838b19c2 0x7401480bd047a)) (q (w 0x9b455888410f8e 0x231c07b8af51186 0x97e1c5825e81ef 0x9b455880f715ee) (w 0x119c2e788cc81ef 0x230c6288a5d08c2 0x161c3d184170bbe 0xf1c1ec83e1117a))) (q (q (w 0x231c01484eb15ee 0x1f1c204801d04da 0x231c18b89928653 0xca40108aeb0f8e) (w 0x914466433d84da 0x276c07488bd0f9a 0xcf42c3823d1512 0x230c3b78b1108c2)) (q (w 0xb7c0b980ad0dd6 0x2f406d80df1082 0xa400280f70652 0x9b42948107003a) (w 0x136c34686fa81ef 0x175c30d8694847b 0x1d4c54387b908aa 0xc2c3e287310e6a)))) (q (q (q (w 0x234431088c309ee 0x18b445c88cd047a 0x1bc44c8001070e 0x16742d28d2100d6) (w 0x105c45e83e51196 0x27241e289db0822 0xf1c1fb865709a6 0x210427588210a2a)) (q (w 0x28c33480a9116e 0x21940458789026a 0x14a4204804501ee 0xa445d88630f8e) (w 0x742c0826d118e 0xcc432b80368003 0xa445b8357182a 0x4e412f403791a6))) (q (q (w 0x20843f38107006e 0x9b46208a431152 0x9143bd86d10a62 0x231c0008c0f1186) (w 0x393a022c029117a 0x22e09e81d515d6 0xe3c45c835b1131 0x2f9407083850e8e)) (q (w 0x188c2ed84090006 0x161c380859d0116 0x23140a4856d05d2 0x134400e84db10c6) (w 0x1d4c3bd873b08ce 0x303c46182450ede 0x100c1f48029117a 0x393427c88d109f6))))))) (q (q (q (q (q (q (w 0x9b400080450772 0xaec465408b918e 0x234c3118409166a 0x22c41085530266) (w 0x1dbc543801d0b02 0x22f460788c3048a 0x231c00083b90052 0x232a045c04509f2)) (q (w 0x234c59a89810b0a 0x341a051c8cd0b02 0x3d7c2ee88410456 0x154c17488211196) (w 0x1bcc00e85810146 0x9143b78a870ef6 0xa445e8c0f1186 0x2f427d87ff09f2))) (q (q (w 0x402283b91c9a 0x22c45b88c704da 0x5d4420401d919a 0x10243f38107141e) (w 0xee472680bd003a 0xa44668467008a 0x303c461853104da 0x7645e88c70002)) (q (w 0x2084142896d1171 0x230c29881290712 0x1164638001181e 0x15442a780371041) (w 0x21040b980bd1c9a 0x1bcc1368107008a 0x230c2b9877b0da2 0x14c401488c7181e)))) (q (q (q (w 0x234a01bc8b70002 0x1f642a98bf900b2 0xa45a080651042 0x22e4140811e808b) (w 0x1144208389050a 0x2c9c05e8c511366 0x22dc01b87210e7a 0x1bcc39d8aef04da)) (q (w 0x303c46185730ef6 0x42988029118e 0x761ca801d117a 0x7400088c712b1) (w 0x17ec61587188003 0x1a847e58278803b 0x4201bc583119a 0x231c340827918a2))) (q (q (w 0x16665d86e2808b 0x95c10782db06c1 0x2de44ea8e6b14da 0x29fc3bd873b08ce) (w 0x2274045c2450eea 0x1141df829a8147 0x3de76f867f0ab2 0x22e208fcd751a41)) (q (w 0xd1c1bd824512e6 0x10fc3e686b9119a 0x4e62b080290876 0x3b7c07b88bd023e) (w 0x11411888c3002e 0x47e13c88d31132 0x3b7c2ce829b1a61 0x3b7a107c3bf1132))))) (q (q (q (q (w 0x119c46686070f9a 0x118402282311186 0x19fc14d8ede847b 0x11412fc3bf04af) (w 0x156413c823d117a 0x4e43e4423d91a6 0x158444c860118d2 0x182c1a387d08273)) (q (w 0x102c71b86410c7e 0xbbc09c88cb0d32 0x22f40388c93034a 0x1b445098a8704be) (w 0x15dc3bd876f1dbe 0x83c3ec8057047a 0x47c460827909fa 0x8c44618029116e))) (q (q (w 0x5c46985611132 0x28a08fc559008a 0xcac0148863118a 0x28c12b88bc8147) (w 0xee41df872d119a 0x8c44618899118e 0x47c1b885590292 0x28e02288d3002e)) (q (w 0x22f43e6848b1b7d 0x233401b8b730bfa 0x9e40518899008a 0xde34080111dbe) (w 0x7c413a82250541 0xa0464c85b30b5e 0x1dec38984671132 0x29b208fc029048a)))) (q (q (q (w 0x1fc45c889b190a 0xa469081a50712 0x81209cc46708a2 0x29b445c8d25036a) (w 0xa42d98de50b8a 0x47c09c41f18c32 0x47e22388990772 0xf8469081a50275)) (q (w 0x5c24b811f1e92 0x13f476f8899008a 0x186413c86810022 0xdc11888c308a2) (w 0x20444d85ae823f 0x69469041399a46 0xee402b81f10272 0x47c6df846708a2))) (q (q (w 0x11411888c3002e 0x1a0400884fd1132 0x47e76f803704f2 0x16cc45c86f9188d) (w 0x160c53f881f0cda 0x91408f87751196 0xdc07b88bd08ce 0x8c446180291dbe)) (q (w 0x9e405186a11132 0x28e1528500806f 0x1f6207bc38b006d 0x119c23488cd0146) (w 0x2b3c198411f917a 0x147c3108643042a 0x1dbc509877b0da2 0x4e6122877514fe)))))) (q (q (q (q (q (w 0x1ae42f483471ec9 0x102420588cb0c02 0x14dc19688d30272 0x22dc45d88c50a62) (w 0xa4122877b0da2 0xcd412782328273 0x3f6463886430662 0x1af436387070272)) (q (w 0x1dbc05f86d11426 0x119c1228b110ef6 0x1bc03580a3119a 0x218c7a188bd19fa) (w 0xefc46380291176 0x13f43ff8edf0236 0x210407b88b70ab2 0x8c4461804504de))) (q (q (w 0x16e408f4139806e 0x318445c411f88c2 0x140446982810546 0x5c2a8802900b2) (w 0x340a02cc037008a 0xda09dc02918c2 0x310c35241f1870e 0x29fc40f85f10b66)) (q (w 0x83e3b887c30eea 0x105c31e8ab9089d 0x83c46288cb0072 0xa6418087d900ae) (w 0x33bc1a78c5d052e 0x234c09d81f11172 0x154427e87ff04de 0x1dc43e186d1002e)))) (q (q (q (w 0x16446685b9117a 0x47c2bb877b0e76 0xa402280370ab2 0x230476f82311186) (w 0xe607b88b70272 0xa0414c86b10fb1 0x15dc3bd873b0736 0x18343be413b8052)) (q (w 0x4ec1a386b905da 0x160c2078df50f0a 0x5c2a884fd118e 0x1dec39d8059119a) (w 0xa4022811f0aee 0x3dc45b82311186 0x156401c83871172 0xdc76f81391182))) (q (q (w 0x381c0ad844e80b3 0x16458984170c02 0x11400b85510072 0x33ca01cc1391182) (w 0x1874271837f07e6 0x1664638ac71582 0x219414082250d55 0x4c4630834f0666)) (q (w 0x1c8c68a88b9020e 0x1b4439d88c7070e 0x234c01485770ef6 0xe4222843b00b2) (w 0x8c44618edf023e 0x3dc45b80370772 0x230402280170aa2 0xe3c13c85590272))))) (q (q (q (q (w 0x3e744354017806e 0x208c5748906806f 0x11634188c68073 0x16541c58c471fad) (w 0x7ac0f681e70b2e 0x1d646d74059918e 0xcac02281ed0dfe 0x11402c88e2808b)) (q (w 0x1662988dd2808b 0x1d9207bc72f10f9 0xf1208fc9a70236 0x92c2c18b2f0952) (w 0x1142d88abb1542 0x4ee33d89048273 0xe601c882311a9 0x8400f81391d51))) (q (q (w 0x3aa20adc0a701ca 0x117c21581e7862e 0x7c00184b5077e 0x394010815b0976) (w 0x58a0adc4e5014e 0x1a0c46941638362 0x210c0c3880083d7 0x21340c3880883db)) (q (w 0x8560a284c083e3 0x240446a87e3120d 0x8c641288f911fe 0x8ce2bb876109c1) (w 0x4211ec6891185 0x1a4c468424f8d12 0x3aa409c8d1c84af 0x29c0718021003e)))) (q (q (q (w 0x79a09cc4e51aee 0x8409c841d0976 0x29c27280e3003e 0x107c34488648043) (w 0x36406b80111762 0x860ad80a70042 0x1140ad817507e9 0x272a010cbb10042)) (q (w 0x29e02284e709e2 0x230445b83b711a5 0x35e42080291186 0xc07080a701c9) (w 0xab4604803c81c7 0x3c8c040807f0886 0x114097813100a6 0x1144d981b11f66))) (q (q (w 0x3ecc156807c825f 0x1bdc1b983770016 0x26cc029812f02c2 0x39407980fb01f2) (w 0x38c00180e10362 0x12e4030400b808a 0x1f602289cc80a7 0x16fa071c0451365)) (q (w 0x3942072cc4d008a 0x1141e240f38552 0x3ee0228a2681f3 0x50a097c0451485) (w 0x11457a4139808a 0x56e022848c8287 0x2bea0bac0451395 0x11431a41e7808a)))))))) (q (q (q (q (q (q (w 0xa160228bbc84bf 0x2eba006c0450019 0x1146464299808a 0xa860228c508537) (w 0x30d2151c04517a9 0x11432742a9808a 0xb6e0228aee8577 0x310216fc0450ca5)) (q (w 0x11465a42e9808a 0xcd60228cb88653 0x198a19ec04518ad 0x1146b1433f808a) (w 0xd6e0228d5286af 0x35221b0c04517d1 0x1144fc4367808a 0xdc602283f486d3))) (q (q (w 0x2b021cac0450f75 0x11469c43a5808a 0xf660228dca878b 0x2ad21f2c0451441) (w 0x1146d843ed808a 0xfd602283fa87e7 0x1cf21fbc0450e31 0x11438f43fb808a)) (q (w 0x6f602281bc8807 0x35fa202c0451d49 0x1147a1442b808a 0x112e0228c78888f) (w 0x3e92227c0451105 0x1147db445f808a 0x11e60228e0a88d3 0x38fa246c04515c9)))) (q (q (q (w 0x1146754497808a 0x120e0228482893f 0x1f3a25bc0450e11 0x1143a244b9808a) (w 0x134e02288308977 0x942212c0450849 0x1141394251808a 0x8de022823684e7)) (q (w 0x56226bc04513a1 0x1141604159808a 0x13660228c8e8583 0x390a26ec0451da5) (w 0x1146be44e1808a 0x139e022850a89cb 0x1d32285c0450f59 0x114232450d808a))) (q (q (w 0x144e02287f688cb 0x252a28ec0450e59 0x11440a4523808a 0x154602286a28a8b) (w 0x9822adc0451351 0x1143014261808a 0x1e02280068acf 0xa522bec0451161)) (q (w 0x1144134295808a 0x163e0228a2e8b17 0xb121e8c04507a1 0x1140d542c5808a) (w 0x16560228f908357 0x128205dc0450175 0x11454d44a1808a 0xf0602283c08b2f))))) (q (q (q (q (w 0xd2121c0450485 0x1141e14035808a 0x6fe02281be8787 0x952172c04505c9) (w 0x11422b4255808a 0x94e022825288af 0x34217ec04505f9 0x1140cd40d1808a)) (q (w 0x55602281548337 0xbc211dc0450475 0x11460742f1808a 0x76022801c8b4b) (w 0x1852022c477079d 0x12742a345a98886 0xa8411e89348b5b 0x16be2a486d70892))) (q (q (w 0x10d407683f101dd 0x211448e839a87e3 0x375c23d8a48886b 0xfc46b447b9f96) (w 0xe3442345b18716 0xed401f88d700e2 0xa822d8c9090b62 0x246448585bf96e6)) (q (w 0x16c62d8867d0d12 0x173e174812d02c9 0xf422efc6891215 0x1462301c585189a) (w 0x3e228cc3b1075e 0x1a1c48846058c1e 0x243a2d8c5b10c13 0x6240c687df0aa2)))) (q (q (q (w 0x182e47888470b36 0xd642c9460d871a 0x1e741cd839d044e 0x1e4c543873b05ee) (w 0xecc1d78b350be2 0x16c448a828d10da 0xa822c9c67d0d0e 0x164c48d86158742)) (q (w 0x19f448c88f10c1a 0x1bf230dc6891216 0x151c2e284e30b22 0xdbc1b5833708ca) (w 0x246c30685928b23 0x2464485861b0b22 0x1a1c33e86891222 0xc5a2c9c68311e2))) (q (q (w 0x10ac1f0860d83fa 0x34ac120823903a2 0x192432387fd01f2 0x1a2448c890b0d22) (w 0x182448985850cfa 0x8e644f85930d06 0x11843ef81ad0669 0x11544238067121e)) (q (w 0xebc1d680711332 0x17bc15d8556835b 0x6b43aa878d0bae 0x6b648483b3075e) (w 0x10745e78ea70bc5 0x8e61c28238866b 0x227c0388389108d 0x3f7c0d6891a8767)))))) (q (q (w 0x227c146823911ae 0x34aa0d6c5b1122a 0x191c39280f9044a 0x1d2c32485851236) (w 0x23c414681ad1226 0x1a0c33e89190766 0x227c2d88915042a 0x177c228823911ae)) (w 0x35b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120410952581174),(3,76472675576862014193336434),(5,7121154867514808877195),(6,98967590600851),(7,58033826439365945212018721),(8,1753174),(11,942134),(12,8265127751547974066200),(14,9335174030111171895410),(16,14161666199),(17,1085481322133446801),(18,16644300855),(20,442401),(24,14362820694),(25,16979484705),(26,1121528813467697312),(27,58034195383254618657792033),(28,1135012671697158205),(29,8117526762517664342156),(30,4462669911486872350414054800654482),(31,16173719607),(32,12953460790),(34,9298244509318241706189),(36,15705227370),(37,9887873682463994781706),(39,1008911879848075288),(40,936862535705043083),(41,66801195282514881545879698),(44,12987503185538090393632),(45,869293696008462390),(46,309517350985362219609727647761),(47,13023964301730452537376),(48,995415378846400626),(52,14942159963120948469778),(57,623994323613861535828511416337),(58,1032479775902164654429017956383),(60,66498631664601462463430801),(62,123709487816849),(69,168798831366707084426010253082066686312476),(70,29233222134314315883381309761762851770956257607690),(72,56162195229558589182323228187994308633),(73,69823841890960828628459634),(75,52174511276858908223245567086349860904),(76,74961665925842512251117703),(77,16643448862),(78,8117414157133615882380),(80,58034269075629479643529248),(81,9187564043224904753297),(83,118211392774295),(85,1139547605325471858),(86,15100780598),(87,64987511238522682488291475),(88,87415134281760),(89,15436316700),(93,869298643206906003),(98,117657944973335),(99,117658348617751),(104,1013428127551463581),(105,123707541659702),(107,623989487689348250317785317398),(113,14430077081),(114,1085496717980836020),(116,136354475909272),(117,864778000343892001),(120,1884385),(121,1085481873164476589),(122,1932112966128984096),(123,67706930159792552986853409),(124,14228750536),(125,139103322218696),(133,58034269075629479643316253),(142,864778000343957537),(143,27506087995559712257204246),(144,129203219914782),(147,1121523863517569138),(149,75264524642103368145567896),(151,139103053766856),(156,123709286916303),(157,136352327458880),(160,5111711971772808855189187672096916),(161,15101255884),(162,15435522103),(163,4462669911486872350414054800588938),(168,37782510941182860168790047),(169,3624255518),(170,1843404),(171,1139544860908740754),(172,1040451924674601105),(173,132506252378321),(174,136904768463029),(175,57128238951367436309504136),(177,66498041229166870657138828),(180,75264229494198740293148786),(186,14228775110),(190,136354274689230),(191,11806208973589243486237),(194,136355616604215),(201,990912328907702387),(202,1098993768202395762),(203,1121525515335147634),(204,16711991521),(205,1121520016166494365),(206,113262651121711),(208,9335174018563480723570),(212,4685796232327918636607165634232434),(213,9187564043223227007144),(214,95662813765687),(217,72846082531392026856136735),(220,139104395567159),(221,869298093518168209),(222,123709823328401),(223,1139547610023469201),(225,571990865042068510722886942742),(227,9335174030110097776754),(229,282280554095039643588122443794),(230,14361747489),(231,91819019944070),(232,94018043199622),(233,4888575735318684794046332956573725),(234,124804368777350),(235,111234457600773039487164461),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,16711950540),(245,16912449651),(246,6862900447730471485473),(247,716158662482206859),(248,8043492068447883051041),(249,1085491220019667089),(250,1040449725517127703),(251,1121528813870309552),(252,10847144912192706764806),(256,95668787273862),(257,126455112851590),(258,869298094524858422),(260,1621361843598065703),(262,1044962122311016622),(263,7160307139843803676287237167374396),(266,15436562487),(271,76473745587108479151587442),(280,41875550224953371713215537228148113440),(281,29319661228462737555980310),(282,12550004767),(283,139103321661585),(284,102816014688311),(285,869296444452053131),(286,15033172055),(289,1121520017038909585),(290,1585329197751590944),(291,1058470171138973835),(292,15503794342),(293,13893214406),(295,1753143),(296,14832763087),(297,9187564039927443488925),(298,1121517817948725405),(299,614052415218981403631745884192),(300,1121528813870391469),(301,1013430876330533009),(303,76171477279255118197964914),(304,1121528814138679501),(305,8265109706363072757856),(306,942113),(307,1008911880117485601),(309,1058469621383405766),(310,120410953375858),(312,8264852999535111446558),(313,70730462473201303516487794),(316,2031731),(322,76171514199766513923891408),(323,86745039536134485736423450),(324,86441553675610017862246425),(325,8264825945497660825633),(327,1058472916428152946),(328,76472638710391065552306209),(330,1040453024588947570),(332,1139544861982859464),(333,76171514199766512648708300),(334,309512515282083773737479692314),(336,16711868620),(337,76473745650166570851860680),(340,1085491220020125856),(343,102816485367922),(347,7600927836665811681313),(348,99517816004722),(349,1139547609620996210),(351,1040456322922479823),(352,1058470171944542347),(353,86447346399161059162128475),(354,1040455773166624942),(355,11289920815357093109778),(356,136905640812658),(357,134155586650226),(358,102816350888050),(359,102266662445202),(360,4612122900030191558685),(361,102266595065971),(362,29319402852422124786892825),(364,623997044324473749823011897524),(365,1810641),(366,123709487775768),(367,76473745654661923538010226),(370,123709756219537),(372,121510733349021),(374,9335174029561348718773),(375,66496823753066854281781387),(376,1017933926738903154),(378,9150593953747551846433),(379,130868618297737561342558240),(381,11584821020907001929754),(382,72846451641947976074117234),(388,1116998273186873401),(389,136352327991353),(391,309514329630111447007919161370),(393,1085495067438080145),(394,9150296712868308394014),(395,1058472919313989746),(402,1008927826928795800),(404,139104597410001),(406,117269494288334069109948482),(410,9298240006267967594703),(413,72542633523834856305410182),(414,16711778457),(415,74962256311735308865028210),(417,8855419042361449373723),(418,76171514199739022441808041),(420,7707909931336695836263705259753531),(421,126457662914607),(424,4462655047742924050855373231497355),(425,199567870754848),(426,20771479611373918284407259527203119136),(427,986406529988247702),(429,118211392823431),(432,139103053611165),(433,1121528812594897041),(435,118211392749703),(436,127008023109782),(438,9335038907277064642675),(440,120410416431258),(442,1017933926738837618),(444,309519165923766780676683456544),(458,98968060395688),(459,896344759624742151614636867626),(464,1139547608681250930),(466,1139531116342493384),(468,139104932995265),(474,1425454),(475,309514329630138465305336471574),(478,14430052505),(480,76473745582603779945537650),(481,1139543211977138336),(482,76473081472792229632860314),(484,16617114724944771795730637837180223498),(485,121510330515570),(486,1121530463406276722),(487,9298244509318241714383),(488,129208120082546),(491,76473450461718548955234418),(492,123709286916241),(497,8892398125847945208020),(498,1013431426891784399),(501,1040455772226838663),(502,132505379938511),(504,25577393817149227866545685442497480800465225596934),(505,1085495068646342832),(506,16980254908),(507,9335174027361318928498),(509,986406526230118514),(511,1117024664621293736),(512,5111746643766496111482519551737903),(513,9335174000970690699378),(514,123705595469969),(515,128655813328926),(518,1008911880251703329),(519,1040455773166362759),(522,7932820615056996778008),(530,616562451916671906465533198450),(533,98967590625448),(534,7637875372410832879761),(535,1139547610023698546),(536,1630361895557537869),(537,117570471193471488694116358),(538,792354167776081625900378226718),(539,1139539913509404845),(540,1139527816330846322),(547,127008023150799),(549,986399382491603098),(550,995415378846400567),(551,76473708761179823500034248),(555,968390482010407057),(559,1121520016971915467),(561,1013393482733314071),(562,9335173996571838972018),(564,1013430327111704779),(565,1080987069696835665),(566,14362001441),(572,8892375602350840471697),(573,623997044324496290913711562926),(574,279807093454649707523289243680),(575,932356187030601873),(577,132505379938449),(582,123709890977992),(583,9335133493863415980146),(584,1085494517279613073),(586,1008923428546789520),(587,123709890945181),(588,5111783787106199814656589785342066),(589,8855446083207043825808),(591,123709890822301),(592,581898015011997952938223919218),(593,12470512451469814947858),(595,118211795902578),(596,120410819158130),(597,117112149532786),(598,134155586912370),(600,118211661160562),(601,120410684416114),(603,8154253602084701175944),(604,8043744285425212391538),(605,42041886290876859221802490538449584326),(607,11142342363015744405542),(608,15436562490),(609,124258908258418),(610,37783211921946417352228890),(611,986406529787338887),(613,9150593972440189042721),(614,124259109585010),(617,1013430876665798801),(619,116562259992721),(620,139104396075212),(622,9335110971468507898056),(624,98967590600871),(626,1139547610023583904),(627,76473745654661923537625202),(640,1121528813870227632),(643,1562808451506716714),(645,130306356666570),(646,869296444452053127),(648,74961702814824861019668632),(649,76473745587108476802629746),(650,134154512908402),(652,1558295503346032671),(654,9335137985368885264541),(656,623995533130323776481479319666),(657,132506722214088),(662,8338910223695174844530),(663,71335294367430789385797746),(666,71335294367415393269940338),(673,8670983144970466771151),(674,1121528814138876129),(675,1139547609016713330),(676,1139547609687883890),(680,136904298438801),(682,596754805902741702082668199969),(683,76473745632143375913828466),(684,1753203),(685,123708950913169),(687,11843296142911737389103),(690,1099002567986659442),(691,1085496717511106767),(692,4169450602747650113553),(693,2973983),(700,8634058098081557733406),(701,9298240005718076661856),(702,76473450479738995181469876),(705,15705333875),(706,129208120270962),(707,15705358563),(708,15436898419),(709,76473745564587181741637746),(710,26296350451642499535708185),(711,1121528813870358728),(712,76473745609623726764548210),(714,132505379922118),(715,129207314800844),(716,1058470170803470504),(717,105563720744993),(722,123709890978007),(724,9298244509318241820877),(726,1139547606868705363),(727,9335174020762168082528),(728,16173785143),(732,8523382168583667310797),(733,13282196222757367775272),(735,1121528813870309583),(739,711652313672458273),(740,842271545871089778),(741,5132066192176010650078611258933362),(742,1080992019110232232),(743,66196068168295132548989075),(744,1117024664621220021),(746,1062978720179241074),(749,70730241089747271422132338),(754,923349534779777160),(755,8670987641972487217325),(757,139104933027954),(758,8080538682834816122944),(761,896306371543924372040243961903),(762,123315045737123898500644930),(763,9335174030110903509197),(764,139104664330354),(769,1085496718316396658),(770,1121531011081502834),(773,1121501870935269409),(774,8671010155020405497970),(775,136905641074802),(776,136352327688256),(777,571966081251154743316013768764),(778,1139547609352339570),(779,1135039063399170220),(784,4169401053257889529888),(786,1017933926604423282),(789,1139547610761887858),(791,1139540463198052466),(792,9335133493865563725938),(795,1139534964968824946),(797,1058473471284658290),(803,1121520566459342962),(804,9187537021627811831922),(805,1121528812326477993),(806,1062978720179503218),(808,777500097263769101223275757627),(810,9003029041347177382002),(812,986399381619105906),(814,1040455772629491847),(818,15168348274),(819,129208120156274),(820,990912325082046578),(822,111225787599529898595065903),(823,138555110105203),(825,1531950),(826,138555110105268),(837,14352107383980324208694),(839,76171182131349938308202610),(840,1121520564580032626),(844,1053944571010342955),(845,68312389324379838768627766),(846,121510196109427),(851,1139547610090455154),(852,1878069771338743868),(855,9298276030114096889970),(858,9298167939323516395550),(862,14351864145614343323654),(863,1035945575932575878),(864,71032952232058840738758770),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,1099002568590942322),(871,3514655),(872,3547451),(873,1445708812069117983),(874,3318029),(875,1139547610761625714),(876,1139547610090717298),(877,3449113),(878,3514649),(879,3547417),(880,1121528813870252205),(882,3416349),(883,8117283551094550700171),(885,3383583),(888,1053963273782313099),(889,3547423),(890,1139534962686836850),(892,9298280536463375671411),(894,1139547610493157490),(896,8634062628076712550547),(901,15053083658781287170102),(902,19647258394225192691089440),(904,1121511768487010418),(905,3547439),(906,1017928976990093426),(909,3383607),(910,1008905284121591904),(917,1418702609883955260),(925,3547457),(927,1585329197751541792),(928,1139534963089514610),(929,15052993570294320398402),(932,71335294367411545180586098),(933,1139547610694869106),(935,1932106369059119136),(936,7708172341677700124820318760296474),(937,3383631),(939,3481935),(940,116010960453811),(942,1121524965713928361),(945,12802603372845937917984),(948,76473450479738995382894798),(950,1035926881885814886),(955,3023201),(956,1058472919582457970),(959,1080944184179867760),(960,702641815480746012),(961,9335151504415446753448),(964,990912327095312498),(965,9187537021625127215218),(966,3416427),(967,940939013525403961419945697309),(971,1099007517198532722),(972,1032495794575179479080858001434),(973,1116972981198831736),(976,13614206068893428342816),(979,8523332624585558409270),(980,1139528917520367730),(981,129206509478033),(984,950357939344203914),(985,8302021236950171861131),(986,8634067138824910782578),(987,11585118278274758623261),(988,3449209),(990,226505905635360),(993,3416445),(995,990912328974811250),(998,1121528814205984976),(1002,1058473471284396146),(1003,119860928594035),(1005,1121520566325100658),(1010,1139547609687761010),(1012,9150296712871999447073),(1014,8855419053355559501905),(1015,8265006138415116664865),(1016,1139531664151781490),(1021,7932964730244871307328),(1022,1017931725836279922),(1027,9187537018878160076914),(1030,129208120057970),(1031,8264852999535111446559),(1038,136349911769116),(1044,7932964728595670114328),(1045,240187873635531824351873859613),(1047,104579868404599722252656671),(1050,1139543211641249949),(1052,29319845736432572427624479),(1054,8707921672962785812686),(1055,9335137998015013953709),(1061,981868287690530839),(1064,123709890478110),(1068,1040418382992457758),(1071,827016490425814922734827257910),(1074,80273610948662),(1076,837749804301860922),(1077,864771402066083904),(1080,927821796849270862),(1081,343044507118220237439298888728319677956126),(1082,104576031409769848825667615),(1084,981864992377716826),(1085,2398346975798534291481),(1086,1008886590141939808),(1087,7822338331537795268742),(1090,15436218384),(1091,6862999541770848927915),(1092,12952657951),(1093,34156139261156903793066016),(1094,1085497266461343889),(1095,118211661660367),(1098,8634085138375918829601),(1099,1135006073687965820),(1104,1585335794821455904),(1107,6494033124652764766344),(1109,13392845157603515949088),(1110,10551785325185745502233),(1113,136353266655263),(1127,96718677547955176427749399),(1146,37781330205429360616488985),(1149,71032730763038616022532234),(1174,64986551913254707258335368),(1177,9298140911124588765262),(1179,4543735157975533664551676160458777),(1181,27808651491859996669722653),(1186,16175046705),(1190,8855365002463449587776),(1201,8855274878243026100282),(1213,15705358442),(1214,16108011632),(1215,1008893188151312417),(1216,2031846),(1221,64475265903537215234865257122017591328),(1228,12322934001327489499206),(1229,827018908498896205596313862214),(1231,13893189833),(1232,309512515282083774287235506198),(1233,9334903784441547784225),(1234,563003284097794077),(1235,10551947470165694996502),(1237,53199119357155449502834823),(1238,37782916774041237999403034),(1239,8264979067335235330075),(1242,3383599),(1243,1585320400517603359),(1244,2892063),(1247,8855148803293056737310),(1251,118211393175687),(1255,34156139382775536758947882),(1257,1932158052883767328),(1258,11806425149669892284448),(1260,1585329197751148561),(1261,130306826453197),(1262,2031703),(1264,2031830),(1265,1008911880251637793),(1267,123708951281809),(1268,2170465435547780508135207559380998),(1269,6490925728341436600939762757861424),(1272,1080977166776803382),(1273,139104596893867),(1275,1139543212648366288),(1277,1139539912234213546),(1279,3121505),(1280,12952387614),(1282,6973580914923319853086),(1283,3514721),(1284,2892097),(1285,1445708812874547232),(1287,29319845686869884500394006),(1288,3121473),(1289,3383643),(1292,3416379),(1294,309519165923766794971609792538),(1295,1134987379708313724),(1297,1040449725382910154),(1302,3579082717203525926944),(1304,136349642842136),(1305,19647221536763092773609498),(1306,16644685902),(1307,936859234150260876),(1309,14362869824),(1310,14362591262),(1311,792356585627693820366824071199),(1312,16913186940),(1314,136354475982944),(1317,136353804435486),(1318,139102986346675),(1319,1843353),(1320,16644292638),(1322,16644571200),(1323,16644833376),(1326,3579028681705518579744),(1327,3416411),(1328,127008023118031),(1332,1139543210634641553),(1333,1085494517078286505),(1339,132505111175335),(1340,981886976972283931),(1342,1080987069764386960),(1343,3481969),(1344,1135030266030686301),(1346,7121294485151041167390),(1347,3383659),(1348,127007553347719),(1349,5111761502066994175337067939487770),(1350,267427390867211971266286649376),(1354,1008919576833032288),(1356,29319845736439718850330655),(1359,9187564045975429071022),(1360,114363102060679),(1362,8265127720761850642528),(1363,1085496717980688557),(1364,1008911880251736097),(1365,626472924513724994056789401772),(1366,9150639005139001606187),(1367,837705268711596057),(1373,129207314800838),(1378,3481963),(1379,139104060407989),(1380,11585073225236054728730),(1381,1135020365459718175),(1382,132505044328646),(1385,14020088509750865256508),(1386,1117015865776390177),(1387,436899193714614294),(1389,127008694198473),(1392,13577366650333239574576),(1393,127008023109834),(1406,1121528813870096557),(1408,114363102093451),(1409,1695945),(1410,851278747542053002),(1411,136905573728361),(1412,123709823721632),(1413,16980476117),(1415,117661570228358),(1416,3579028655864109285398),(1418,9298244509318241714380),(1420,1013430326775750810),(1421,118211594494102),(1422,79168461463583),(1423,95667175735327),(1425,1135030266232520905),(1427,120410617782426),(1428,8634067138824709456076),(1429,27808651491856696322809878),(1430,1013430876196315281),(1434,13356005721448725102666),(1435,1121528813870252208),(1438,1121524407836917814),(1439,13577312604388730871887),(1440,10551803340134145040406),(1441,711654513233231905),(1442,1040449725517127830),(1443,12765709902292852490266),(1444,13960339531),(1446,3579082731498653351962),(1447,1139539913509396685),(1448,37783101309060161311834191),(1450,55616491349509745386070151),(1451,711652314142883979),(1452,9298244509318241714379),(1454,129207314809039),(1455,132506252337354),(1457,5050916748228279694518374927654944),(1459,13892198475),(1460,122407096840666035289055259),(1461,8707921672962785788108),(1462,9335151511563212128460),(1464,123709823778849),(1465,9187564043225576104141),(1468,111225344855148633803726895),(1469,1562802403186180128),(1471,129206576603275),(1472,1292601819042373664),(1475,8560329705974331457736),(1477,4612172457219889520669),(1478,15680295474736128606282),(1481,129206576603341),(1483,12765561280205473407007),(1487,132506923425997),(1490,1058466323049701515),(1491,5050916748228279694518374927663136),(1498,123708816728209),(1504,1878069771875614780),(1505,1950094376806318112),(1507,1292568831210225696),(1508,1139544860908806301),(1509,9298240006267967611082),(1515,1022604971449958754996294475818),(1519,1139543212648267957),(1520,544757697290793403921059741836),(1525,1135039612953878729),(1534,968361891486449817),(1551,127008761258150),(1554,1135043461982617789),(1561,1008911879848984609),(1565,15436333086),(1566,1441253589946695712),(1571,1044962122310992040),(1572,1139544862318362829),(1574,1085496717980852429),(1577,1121523315976560841),(1578,1044962122311319758),(1582,11806479192865622130720),(1584,11806479192865622065184),(1589,7084346957107501006992),(1590,8670987639222433071242),(1591,37782510941170765541015584),(1592,12765628834750780792858),(1597,1040445877025063113),(1600,75264635291046463315312792),(1601,127008023109713),(1608,1121528812259319953),(1610,103916332540050),(1611,132505849684173),(1613,4169450606599229530144),(1614,1044962121035858055),(1616,1040449725315375251),(1617,1117024664487215302),(1622,720663362091008147),(1627,9187347845151808798750),(1634,16644694215),(1636,563003284097728541),(1637,136349642924089),(1640,309514329630138468605683433504),(1643,70730204169238078947467402),(1644,309519165923712737481087778833),(1645,113253321924639),(1647,4464548965583463874585),(1649,123615100291544634567647238),(1650,114859759342597481028821024),(1652,122407096840658888262115334),(1654,3579078213603831447581),(1657,98967590600758),(1660,136353804320784),(1662,113259361779743),(1666,5111523776171343925250159546908719),(1669,119861130453138),(1674,120960977551507),(1676,12952453150),(1678,8634058125027915120778),(1679,3579082731498653696032),(1680,113260301303855),(1682,869298643206905910),(1684,235851754471456),(1685,129207784546474),(1694,4665429634943577759864229121458310),(1695,5050916749743348250800121921994896),(1696,19647258443765338347929626),(1698,98416425255046),(1706,8043748777478558138458),(1707,1040455772025503878),(1708,720663362091008139),(1714,810742502202212376),(1716,8523413693780991524998),(1717,76473561110659443088392348),(1718,264946977058585753522872246294),(1720,96718234826095207838384153),(1721,113260301574191),(1722,1139531115805270173),(1724,1121528813870399654),(1725,127007486189734),(1728,123708951314577),(1729,9298280541963685331113),(1730,113260302041135),(1733,62871706577752443885592712),(1735,1585335794820972573),(1737,14631485530),(1739,927847086958313519),(1741,837768498281513018),(1749,1139539913509134509),(1756,8855491084563197567006),(1759,79170139242543),(1760,113259361779759),(1766,1058472916629209118),(1768,990912328102027403),(1769,12987016787981905813536),(1779,1271288134118283426971757827006145081196797986),(1780,1080950779504353327),(1782,9298140884736309698590),(1785,1053962173465305226),(1786,1121523315976298665),(1788,614090803705735664516096958635),(1789,65894353330339971014918343),(1790,9298167906338033598497),(1791,29319808824921777947009053),(1792,123159665287320),(1795,1139539913106628796),(1804,15385147569556775731260),(1805,309519165923789313519502458912),(1806,13356005721448725102634),(1808,74962256293718159831400582),(1810,8707921672960638042284),(1813,129207314800841),(1815,76473561092630749182853276),(1817,1058472370632253579),(1819,13355924648408021327914),(1820,9298244509318241714317),(1821,711653963477475462),(1822,37783211917454912755327005),(1824,124806650757288),(1828,1012654900665982928595003260938),(1838,8265123242997524987979),(1839,9187564043226314031272),(1842,279807093454708262015361998880),(1843,1008919572671488031),(1844,1008919576832639023),(1845,11806425149670160719904),(1846,11806208974138932191257),(1847,106115288629401),(1852,27808651491857247890653210),(1857,1058470171944280203),(1864,37783396411922745173442592),(1865,104576695564622343550132250),(1866,1085496717913841871),(1867,1121530463808970936),(1872,927843788423381039),(1876,1884374),(1879,16644276252),(1887,55617266144289887205113992),(1890,1085494517749383337),(1892,1121530463137374361),(1894,981883686357368922),(1901,9335174030110903369933),(1903,1884275),(1909,1116991675178483767),(1911,16644784218),(1913,1080977170870698031),(1916,16913465468),(1918,10551974491763392094230),(1919,15771877406),(1921,136351924568119),(1922,16644522042),(1928,16644964464),(1929,15436283928),(1931,711654513232846881),(1935,940910601039015841510602686524),(1937,869295894763380881),(1938,8043649714780571410522),(1940,76473450479738993235148974),(1941,127007485648977),(1942,9187559540726467059880),(1944,1085494518219399313),(1945,15436873824),(1947,9298212957725321977899),(1951,7121285486749087408273),(1952,1058470170803527819),(1954,66498041368780108440174737),(1955,9298244509318174482601),(1958,1116971880478793759),(1959,1117005966950203423),(1964,927843787483856927),(1965,9297870667660967288857),(1966,67706967192906584519057504),(1976,9298240006262598221958),(1986,1139531116342124698),(1988,856725237389638869256136818714),(1991,136353267851295),(1993,1302574),(1994,7084401006901038776476),(2005,13577312604388730609711),(2008,1581102),(2013,702645114417717281),(2021,76171514199766513923932334),(2024,3772884750793626197420324711481376),(2028,12765561280206010277919),(2029,15436611648),(2030,16644915306),(2031,37782879758955350617096239),(2032,15436824666),(2035,11677589535),(2043,1135044009724444696),(2044,15436726350),(2045,16913318012),(2048,15348200029416728420384),(2053,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92e1ed824b0541 0x19f434489191216 0x6b44848239042a 0x16143328446835b) (w 0x9ae13581428473 0x1d5c1b489991211 0x146408f8767017a 0xe3c46b88470c16)) (q (w 0xebc1d6838b070e 0x6b42d889150762 0x19f448c86871222 0x2c9a1d8c6891216) (w 0xa8427e84c71c76 0x188448443b3968a 0xe1c1c7860b0766 0x16c448a83af075a))) (q (q (w 0x24643438911035a 0xec4486826d0cfa 0x6b634186891216 0xeb62c2838b05e1) (w 0x242c0d684f5121d 0x6b633e86891232 0x1f6a1d7c54b0545 0x159c5ae43b18952)) (q (w 0xbf630182fc8767 0xa8222ac5371d21 0x5d2263c5eb1892 0x22ea28cc3db09da) (w 0x183c1ff41ad835a 0x17fc2138a890272 0xe542cc85d51a56 0x130c38a82e70682)))) (q (q (q (w 0xc31d8217095a 0xb9e18b8585000a 0x3be47778e3d1d5d 0x6dc32b8dcd14aa) (w 0x1d2415a82cb071a 0x18cc3d8825d074e 0x34ac24382a907c6 0x18440680f9067e)) (q (w 0x127433384b50a32 0x161431d821705ce 0xc5c0ff8003000a 0xaa634b83cc84bb) (w 0x97631d858504ba 0x10dc19f8bdf09c1 0x12d428c8061101a 0x9743a582e70cce))) (q (q (w 0x18ec10b8585000a 0x34ac1e8425d862e 0x355c18b827d05cf 0x1f6a12ec25d0b0a) (w 0x161417343418956 0xe9e30083d085cf 0x37ea1f1c1391079 0x2dac1dc83ff89c6)) (q (w 0x161412e83a70c5e 0xf5420980f8884f 0x373433e8f4e890f 0xe041c780d3036e) (w 0x130c19c83a3160a 0x18ac21b8ac70afe 0x121c29784270d72 0x18bc326804707c6))))) (q (q (q (q (w 0xb9c12e8585074e 0x13d434b86c081a7 0x16141ff84ad04be 0xee41d1c0d304ba) (w 0x9742c2848716d6 0xe9e2c286650c9a 0xb3c2c281e5188d 0xe8e33383a287c7)) (q (w 0xfcc1088277188d 0xee460f83f90d1e 0x1784069825d0b0a 0x34e33382e7074e) (w 0x199c069850b0745 0x34e17383a70bc2 0x8460d680bf1c91 0x5ca12ec061098d))) (q (q (w 0x105c07c4277978e 0xe8e257835685cf 0x4fe2958d15027d 0x200c3ee81831089) (w 0x183c28743a78b8e 0xfe64df887287e7 0xffe2e5875d0df9 0x31bc1ce8aaf1001)) (q (w 0x109e450877b0e76 0x1fd221bcb2d0285 0x61c0c1896700fa 0xf420c1c85d1eb6) (w 0x3be2243c585169e 0x295c7778d1f0a6e 0x17f407985348957 0x1794635863281e7)))) (q (q (q (w 0x102407984ab02f2 0xcfc2fe864d107a 0x3ce06985851a56 0x17ec35c83391e51) (w 0x14c154833f01e6 0x6c0fe849d04da 0x18ec18b84eb1a56 0x203433383d1088e)) (q (w 0x161400283e1081e 0x38940fd842a8037 0x14e2d389f71bf2 0xcbc4cd83090d29) (w 0x1dcc36887530f72 0x295a079c77b0ede 0x11ac1a380f30aee 0x34ac11280831c0e))) (q (q (w 0xee441f8df88107 0x4140bc808281e7 0x1704111821d0442 0x3cc712842b070e) (w 0x195c02987d50b66 0xaf415c809f078e 0x1ff426184eb0f2e 0x155c0e880e90962)) (q (w 0x104c220841b087a 0x180432684090876 0xf4406983b91a56 0x14e00d8585090e) (w 0x1614258866504bd 0xb3c2e883e28107 0x1abc0f28e20813f 0xee4695823f013e)))))) (q (q (q (q (q (w 0x20c7b8858507a2 0x3dc421f8f410036 0x20c1e885850bfa 0x744023864d0036) (w 0xf44695801b0106 0x138c38a40478b0a 0x2411f82411aae 0x16141e88d2b0036)) (q (w 0x8040f188868107 0x130c3ea82b904fa 0x74425887fd02d2 0x34ac00d80470106) (w 0x11e029858507a2 0x2332029c1a51959 0x5ca041c93f0d12 0x2cfa04fc1ad16d2))) (q (q (w 0x3a62f786ad160e 0xb2a079c76917bd 0x3cc2be41698cae 0x7460d683c881e7) (w 0x161431d84e90985 0x135c5bf41fb808e 0x8761f083168403 0x8861da838d1bd1)) (q (w 0x6e00d801f0439 0x328a00fcd1d15c5 0x5e40bb421d87b6 0x89627e809a8447) (w 0x1a2449f424182da 0x9f606e804684bf 0xaa629b8a0b18b9 0x23d2165c2db04a1)))) (q (q (q (w 0x2402184c8e90686 0x15241a3837b10f6 0x15cc4508531131e 0x2b5c37588330ede) (w 0xcbe0c380c302e6 0x1b1a19cc1ad13d1 0x6b4364433f835a 0xf260d687428687)) (q (w 0x33a21f1c1ad0d79 0x6b4671440f835a 0x10ae0d68de68837 0xd5221dc1ad0be9) (w 0x6b40344355835a 0x10ce0d6843280d3 0xcb2046c1ad0119 0x6b41f8432d835a))) (q (q (w 0x884125892a835b 0x20e1c5808312fa 0x1dbc076814b0ae5 0x22b437786eb0db6) (w 0x63418380c310f6 0x20e0418f1081db 0x203a011c38b0045 0x24005414b82da)) (q (w 0x52e0a582708017 0xd2110c56f0515 0x107c1b8425384a6 0x23bc1bc88e684e3) (w 0xc2145c8d511d2 0x6cc07543f18d02 0x34f435c41b393c6 0x4bc252850b158e))))) (q (q (q (q (w 0x4c41c5899f074a 0x107c5718043070e 0x156c08e443d8006 0x3b7a235caa901d6) (w 0x9fa243c41f15c6 0x7a410186170c52 0x17a41e582cf03ca 0x123422185870ada)) (q (w 0x10f424387c705e2 0x2400180430262 0x2b8c1c5845b133e 0x80e20f8371083e) (w 0x9fe25482db0de1 0x1f621c5c0110d02 0x3f4446643cb99b2 0x1a2451d80491482))) (q (q (w 0xf2c469443d8022 0x233446588b9116e 0xe2c26b843c8797 0x107c101845b08c2) (w 0x4f4098813708d6 0x163c0c9438b870e 0x267c1c583ed04fe 0xc10186bf08b6)) (q (w 0x64c16f438b883e 0x11141b683f68327 0xe9409781930546 0x107c22d899f0716) (w 0x80c00889dd0406 0x64c34087788327 0x10c20f86bf0022 0x107c1b882030006)))) (q (q (q (w 0x1f6403988b68327 0x162410a800080e7 0x9c409e82c11c66 0x1afc76f82f08407) (w 0x9c409e841f0006 0x3aa2101c2030b0e 0x161c160cedf05e2 0xdc6344802886db)) (q (w 0xfb409c83f700e5 0x1a2413f81590a16 0x4c40c983b513c2 0x116c4cf8137027a) (w 0x107c3bc8ae30022 0x1a0410182710086 0x107c1018ae30022 0x1ce13685288087))) (q (q (w 0x1f1c50f80270bc9 0x62c174812d0fea 0x38c27b89671bfa 0x5e413683fb1636) (w 0x4f60c1881910ba 0xa9c44b850d1d7d 0x9c02b807f055a 0x62c0c687f5120e)) (q (w 0x21740bc89671bfa 0x287c1de80f909ee 0x9e0c1881909e2 0x5ac0b18c250329) (w 0x110c1284163816a 0x241c02b816300c2 0x37f40c5818d0fea 0x3e427b84fd12ce))))))) (q (q (q (q (q (q (w 0x5e401384b11636 0x60c40c84f110ba 0x6b2013c1eb027a 0x15cc2bb80130232) (w 0x1b3c50380ef02e6 0x4e06181870dba 0xa446084271171 0x161438a40ef91a6)) (q (w 0x21740c689068233 0x1541bf816a827b 0x60e3b7824482c7 0x62e47b811b11a9) (w 0x64e0c3809b0051 0x65615c82c90a29 0x25fc78b842d0541 0xe240c9856f02f2))) (q (q (w 0x2a140ce83aa835b 0x5e478b8a01035a 0xe240c98187196e 0x16045eb87c0833b) (w 0x195c17882550d4a 0x184c115869f03e2 0x21546dc85c510ae 0x99477f8215007e)) (q (w 0xab41d58347140a 0xa41c98cb7033a 0xe140f681ad1092 0x15bc4bf8f171402) (w 0x61c0bc81930712 0xba41fe8084830f 0x6762778be100c2 0xddc02a82a70d06)))) (q (q (q (w 0x25fc78b818703d2 0x5e40c981ad0712 0xeaa0c3c56f0052 0xb120c9c2ad0642) (w 0x2d444e782b70b02 0x65c40885f10456 0x206440985cd0a6e 0x15542d984f90502)) (q (w 0x49c40083ab0806 0x7941c2831b06e6 0x3c5c132880902f2 0xed42b781870032) (w 0x201411c8810835b 0x15c426284670456 0x8542e2869f0cae 0x1dc44008321076a))) (q (q (w 0x7941a2881283cb 0x206408d853700ea 0xe141a3837b1002 0x359415683210326) (w 0xa40bc8387035a 0x9943fc897f1012 0x15bc0c380191e2e 0x67426b80848033)) (q (w 0x15415384ef033b 0x99400c81e906ee 0x3c5c2b7897f02f2 0x6451880288033) (w 0x202a00cc389030e 0x63c3f9418785ba 0x1540ce418f906e 0xe7c341871d09de))))) (q (q (q (q (w 0x3c8c7ae41ad8636 0x295c0d681e58756 0x6b6014801902f2 0xcca0f5c32114ad) (w 0x1a943e586d102de 0x3ccc2e2869f0cae 0xd1c4278d830af6 0x257c11581790756)) (q (w 0x237c1bd8a5712ce 0x5e40f58f3f0756 0xe1c1da83890032 0x17140fd416f835a) (w 0x7b40058d4483db 0x3ccc37c801b008e 0xdec00c838914ae 0x5bc0d681790756))) (q (q (w 0x1f400c81ad03d6 0x49c0cb8f2c82df 0x16041628e68835b 0x257c2bd822b139e) (w 0x100c27c85b30b9a 0x258418d8127035a 0x295c46f8373076a 0x1f438e83850d06)) (q (w 0xa0415982ad054e 0xe2400c802902de 0x1614623416f870e 0x5ee0bd8eae835b) (w 0x5ec0a188511659 0x640c383890296 0x5bc0a584f502de 0x3446c240198712)))) (q (q (q (w 0xed400c897f1686 0x13dc00cc389070e 0x36c00581dc8297 0x2c0af81048017) (w 0x6ec015831f125a 0x2e0bc8019055a 0x143402b83fd10fd 0x229c03f80870476)) (q (w 0xeac01e80b901fa 0x2d40b1800c8057 0xdec1d583190056 0xdcc1bb8896810f) (w 0x15404e802a8173 0xeac18c88970057 0x6400580870172 0xac766408782f2))) (q (q (w 0x41679283ab0632 0xc6438e83770055 0x21c082853703ca 0x2c0bc80190296) (w 0x1a0c178402b8a62 0x41601480879c82 0x77a0afc0190632 0x4c40af81639356)) (q (w 0xeac015800b025a 0x3d120afc01902f2 0x641d5815f0202 0x21a0afc53102f2) (w 0x57c043c37306ee 0xae00580290056 0x21e00580870051 0x5e40438e6f0755)))))) (q (q (q (q (q (w 0xff4044415f8032 0x59c0b082e901fa 0x57c02a81630262 0x5e404383ab0032) (w 0x2d427d85ce8113 0x5e400c80870112 0x51c08184b6810f 0x36004800d00aa)) (q (w 0x38c08182db1b15 0xc640068101007a 0x2c0bc80190756 0x5a4569400d810e) (w 0x284c36887c11592 0x46c7208fd90ed6 0x9942b2403d9b36 0xf424e84fd0cea))) (q (q (w 0x325405c8e410e3a 0xddc54280bb1e4a 0x341a3837b06e6 0x64014802b010e) (w 0x361c2800b0296 0x182015c0db16a9 0x2a4179866f04a2 0x173c04e81610ac2)) (q (w 0x1dc03d84fd01c6 0xb605b892d005a 0x1de16d8b0100c1 0x1dc169866f05e5) (w 0x13f427d813106c2 0x784026816102d6 0xc6405b802b005a 0x390427e86ae8057)))) (q (q (q (w 0x1194775402d872a 0xe140158265005a 0x2c0bc80290032 0x130a015c00d054e) (w 0x14dc132803d093a 0x390438e81051d9a 0x2a1405d8c950172 0xd1c1b2837b06e6)) (q (w 0x2c00682a70056 0xa2005c14b0052 0x295a006c019044a 0xae0a5801909fa) (w 0xac0c084fd1d5d 0x2e006800b0032 0xbd2006c0a706d1 0x2c01484fd0cfa))) (q (q (w 0xba2005c0190296 0xe24005401989f6 0xae3eb84ea8017 0x852016c2410051) (w 0x63a01ec029071a 0x20a427a84d30cee 0x5dc34e812904ce 0xb4264800b02f2)) (q (w 0x37c1f0802b09d6 0x13d4012402b800a 0x9d203dc02900ef 0x1dac38986d105f6) (w 0x258472e828d0a3e 0x21e115819f128e 0x26c1a38615120d 0x1b4456283330be6))))) (q (q (q (q (w 0x23dc7c4876b0ece 0x2c04388f31202 0x1fbc44a803f0456 0xa41da807b009e) (w 0x2c083838f06ce 0x11c24e802d02da 0xf84275826d071a 0x5e40bb802b01be)) (q (w 0xe9a015c03d01be 0x13e08e803d80fa 0x1ee27b802b0016 0x2c20684fd15a9) (w 0xae015807b010f 0x1ee257812d0a4d 0xac03d8dd101ed 0x103400c800b1552))) (q (q (w 0x9a03dc00b1552 0x354257812d0522 0x2c554840d0012 0x22609e8966804f) (w 0x154c098826500e5 0xac013808901ee 0x38a013c00b1552 0x226005840d0832)) (q (w 0x640b282e30281 0x3dc05a84af015e 0x103401581790112 0x66350800b1552) (w 0x64098812d01ed 0x2c554807b004e 0xf427b80198056 0x3aa013c0190016)))) (q (q (q (w 0x9c005811d05ca 0x4d41d140198032 0x3eec435402781ba 0x50c2d284d30f66) (w 0x2c64013802b09da 0xf6005835701b2 0x64403dc4f705b9 0x4dc09485ed0f02)) (q (w 0x9c015800b007a 0xf4132826c807b 0x21ac0cf8414807b 0x9c015800b10fa) (w 0x22600c803d02f2 0x28da04ec17917f9 0x1a0c03982e907fa 0x274619804d0052))) (q (q (w 0xf40bc800b0112 0x2ff413340898032 0xf40bc800b0112 0xdc55240898032) (w 0xf404481370252 0xac0058019004e 0x2c01682668033 0xde029887c804f)) (q (w 0xf601484ef0049 0x3646aa82210ff5 0xda410a40898016 0x14422b409d8052) (w 0x6404e808909ae 0x21410d802e80a3 0x4941a8402f8102 0x2c8c221802e8103)))))))) (q (q (q (q (q (q (q (w 0x20403080330ac6 0x5e406c8089009a 0x5e401740338056 0x9c02b83b90056) (w 0x1a0c23280248113 0xa40bc816b0706 0x48c111409d8016 0xb60168088814f)) (q (w 0xe3c07f833b00fd 0x77c0ee8221013a 0x29c43c886b03c2 0x64015800b02f2) (w 0xb4221848303de 0xf4028803300ae 0x882016c0270032 0x14c43c886b01c6))) (q (q (w 0x7bc00c802b0016 0x6401e80510066 0xda016c02d004e 0x9c016802b03de) (w 0x113421684568067 0xcc06c82630102 0x5e4014803d005a 0x21f2016c0270032)) (q (w 0x3646ac802b195a 0xce0bc800b1866 0x35640198cad001d 0x30cc06c802b02f2) (w 0x1dc013802d0016 0x1842bf400f8052 0x64440e402782f2 0x2c5b884970c22)))) (q (q (q (w 0x13dc16e802709ea 0x50c220802e804f 0x3604015817909e6 0x50a013c4f7004e) (w 0x6600c80270912 0xe9a013c28d1fbd 0x2c007801909ee 0x13f433e84ca8033)) (q (w 0x3c00c800b081a 0x8c1da400f8052 0x8e3f489048033 0x13a015c7ab08ad) (w 0x1ec005808701ce 0x2e007838d010e 0x21e42898cd1143d 0x7840ee828d08ce))) (q (q (w 0x1a0c3bf82f100c2 0x21940058025007e 0xed443881d510d2 0x3e1c4886b071e) (w 0x7540078d690289 0xe34432887d10d2 0x1804315400f871e 0x214245897c804b)) (q (w 0x940778281051a 0x3b7c27e82a100ae 0x234a016c8b91302 0x161c205821f061e) (w 0x18401686991196 0x3b7c7fc89811172 0xe340a28f331fc2 0xd9c1c783b50712))))) (q (q (q (q (w 0x37c0bb8129020e 0xf5c466402d834a 0x1dbc1998245068e 0x234c3b58a130da2) (w 0x2d3420585370a3e 0x127426486991196 0x230446188bd0036 0xf84058801709d6)) (q (w 0xed41c6800b005a 0x4a40838367071e 0x3c0d280df02ee 0x22c26388e8805b) (w 0x12745a6853711de 0x1a0c1f0806109d6 0x37c0058f050982 0x236445b88e110ce))) (q (q (w 0xb446a88df11ba 0xd9c0bb81070252 0x6940a4800f01be 0xe3c1da8389071a) (w 0xb630380f8801f 0x3e00780dd00a5 0xbba017ca37005d 0x69401781a505b6)) (q (w 0x7bc06c804d0006 0x133c040400f801e 0x335a017c1a50dce 0xe0018a8907be) (w 0xce024824b12f5 0xcc4948071080d 0x3f74019c387076a 0x1bcc36f808c806f)))) (q (q (q (w 0x2c443bd81170e76 0x17c450403d8aee 0x13e2c280f2809b 0x1460b681510141) (w 0xea029c4130c09 0x1541b18afd09a2 0x15e19f87028077 0xc4a02fc9af128d)) (q (w 0x37fc41040778b7a 0x1a246c988c3116e 0x37fc41b407b8062 0x19ec52288ed12aa) (w 0x1a2467e407f8062 0x29a427880f88103 0x1ffc3ec82a50922 0x14e41a68cdf00ca))) (q (q (w 0x29547578f0511a2 0x2342042c18514ae 0x295c52a88d31d22 0x5b45548a810072) (w 0x2144604087830a 0x5b4554807f010e 0x297203fcfe7030a 0x3b145358461078e)) (q (w 0x1fc441a8cf3053e 0x3f7452b817d0816 0x295a042c451009e 0x234477c834f08aa) (w 0x214782808794aa 0x1fe0c2827900fe 0x21646f8e9311cd 0x5b456a807f1fcd)))))) (q (q (q (q (q (w 0xa94534407f9dde 0xf0c27b81430382 0x74a044c9e1015a 0x102c3ec8eaf0926) (w 0x3be47ee805d015a 0x34c0b6808914aa 0x6147828fe70236 0x127a044c07f04f2)) (q (w 0x124c2bf855d17d6 0x2240bc81b30b36 0x1fc0b6827901a6 0x11c018407f9dde) (w 0x28d2044c0bd019e 0x9a4585407f80fe 0x11dc1f683f5000e 0xa545818a6b08ba))) (q (q (w 0x5b41c889e107b6 0x259a045c27900fe 0x2d1405e8b111342 0xfb407184a70616) (w 0x46c530846108ee 0x9e47828a550a32 0xc203fc07f0116 0x1fc4f0408b8d12)) (q (w 0x236641857680ff 0x11b203fc07f1ddd 0x1fc04ec00b06e2 0x29e00581cc80ff) (w 0x8a054c3db04d5 0x14640184023880a 0x2d603f8f10815f 0x3c1408d8b1114ad)))) (q (q (q (w 0x21d45098182816f 0x1ac1a1875f0946 0x261c205900b0a66 0x2dc04480cd0192) (w 0x119c4ee889111a2 0x2de7828a3514ae 0x13aa05cc11b1621 0x1dbc1e38a13105e)) (q (w 0x232c20582450c42 0x19f405c80bd008e 0x27847828467016e 0x9e47778a57146a) (w 0x5fc41b40b7816a 0x3be411b807d0616 0x278437582870e62 0x293c40b40bb91a2))) (q (q (w 0x23447a780bb0512 0x8dc77c40c98236 0x35b413b853b1996 0x242066c34d0236) (w 0x1d7c43a8b97097a 0x1cc411783431426 0x5fc51980bf0182 0x102c11b830b0ffe)) (q (w 0x2b441088630236 0x234c2f88b8a8123 0x1f6441080cd0122 0x194064867d015a) (w 0x28d44ee8f050816 0x2dc0698fdd1dde 0x2ba048c279016a 0x2407040af8cf6))))) (q (q (q (q (w 0xc1b4800d003e 0xc6628a7c8007 0x14644f08cc502da 0x27846628ca30b0a) (w 0x7e048827900fe 0x295203fc00314f9 0x8c67c401f803e 0x2c236867b148a)) (q (w 0x6240c6816d0b36 0x2c4f04023803e 0x11b4011813a8123 0x278200fc01f0016) (w 0x9e42c2801f05e2 0x12a414781188047 0x31ea05ac5850c4a 0x11fa05bc48d07ca))) (q (q (w 0x15c0fc40c987aa 0x38c23085b880af 0x3561ea8acc819b 0x2f0a06cc18511a1) (w 0x914588877b05f2 0x23b441b8109069a 0x13aa06dc46711a2 0x1e6c1dc83e10132)) (q (w 0x1ed43348b290de2 0xd3c70c409984da 0x154c6e989950ee2 0x278406d80990a62) (w 0x24bc4c3896511da 0x9e400f80d9131a 0x266011816d0996 0x3b458880cd102d)))) (q (q (q (w 0x1cec51f40cd8212 0xba42b984fb0ef6 0x118455040d98a62 0x9b40fa80cc81b7) (w 0x1e6a066c8d113c2 0x3e1433481070386 0x2d1405e80430aa6 0xa1c0b940df84da)) (q (w 0x364039810701c7 0x2f406f8995069e 0x23444f0826d168a 0x259404c80cd106e) (w 0x9e40b684cb11da 0x4bc5944099803e 0x278433e8000819b 0x61400089e081b3))) (q (q (w 0x20842fc851c81bf 0x39e1a3834d0d6e 0x328458880db03a9 0x26206dc0bd020e) (w 0x26600f827901b2 0xa942488a690199 0x26452a40cd8722 0x3ae1728d848133)) (q (w 0x2ec0b98a4f08c5 0x1cc08380650fe6 0x3c1406c80010b4a 0x9e404c8a3513c2) (w 0x1f1a05dca55003e 0x2784076c5a508d2 0x2ec04c801f04f2 0x14e449d401f8122))))))) (q (q (q (q (q (q (w 0x10cc4a486c48123 0x10445b640998236 0xf6458485108177 0x157411b807d036e) (w 0x16541e9844e81df 0x3ce2c3863707da 0x74a00fc01f1301 0x2d9c59540f79692)) (q (w 0xa8207ec537076e 0x1a0c00b40ff8bfa 0x29dc13d82b48203 0x1002081c6e1166e) (w 0x4165408039145a 0x1614072c0e507a1 0x148c0034117832e 0x3b6c08182190492))) (q (q (w 0x16f437e86e1166e 0xca41fe802c800f 0xb62f58007092a 0x1ccc54080390d51) (w 0xc0417589eb02d6 0x40e164815d0d3e 0x2f8432581050769 0x71408182d90356)) (q (w 0xa0471c82850dc2 0xefc3e685ef166e 0x16f40168117162a 0xb2418e869e8207) (w 0x6ac3258390820b 0x1b845658103020a 0x7c01685bd02da 0xa046308f588207)))) (q (q (q (w 0x3e43bd85010e76 0x2a545f58acb136e 0xb40818461092a 0x7c080811702da) (w 0x3a8401f8d208207 0x5b459b82a5076a 0x2c3a091c103003e 0x151c25d8157000a)) (q (w 0x1ec0ae8078824b 0x16f415582b10356 0x135426481250932 0x120c30784ef09a2) (w 0x40408b81030246 0xcb42b94079803e 0x48e14b839c8207 0x204a092c96311b1))) (q (q (w 0x4b612f84fd065e 0x13f41a3887b1009 0x119c04580610a92 0x1fb4092811b025a) (w 0x13f4045412d93e2 0x16bc1a3887b1016 0x1e42097c05f1186 0x16042eb83070026)) (q (w 0x13f410f85ef1002 0x219c47080610aae 0x237446c840b116e 0x4c645b88e70116) (w 0xb5c46286cb0e15 0x82c17c81c9049a 0xe6c1cc83330662 0x2c443bd873b0da2))))) (q (q (q (q (w 0x1842a48347136e 0x217a09ac68d09b6 0x1a243b784df0ea6 0x4d401889b71622) (w 0x39b2098c1310236 0x152440483470da6 0x23046c9806109fa 0x1d2c097812d0262)) (q (w 0x1d8c5a3412d8b3a 0xa1c4d3845305f2 0x4be08d8467131e 0xbe478f8a1118b9) (w 0x46c14389a70112 0x4bc4998931069e 0x4be4f887ed024a 0x262a091c3050245))) (q (q (w 0xf8c3c381db03ae 0x4c608a8ce5081e 0x4c40428089141d 0x1f0c035812300de) (w 0x1dc439d8a1314fe 0x15d43bd876f0eea 0x236447488b70a6e 0x1674470886711de)) (q (w 0xc402388ca810b 0xd3c0a88537143a 0x234c45e88cd017a 0x35e08d816d01ae) (w 0x46e15482f9076d 0x46c05c80c31fed 0x21406b811b1482 0x216096812f0d1a)))) (q (q (q (w 0x21e46a284b10985 0x191c07c8d2b047e 0x161432480470036 0x15d44ff83488173) (w 0xc0c037809881af 0x106c1e4409998ba 0x26208dc06f0e7e 0x38c08d877b0e76)) (q (w 0xa4c06b853f0a7a 0x253c2f8888b052e 0x7c03883b50172 0xd3c4a8894910ee) (w 0x13f4425409991ba 0x364c460801f0132 0x4bc042891f12ae 0x7c03c8101025a))) (q (q (w 0x259c14e88c2810b 0x21446f894700be 0x7c03c8101025a 0x21607f863280f3) (w 0x21204cc0250541 0x1e476f40b98906 0x2e615280b881af 0x13bc05c814519f9)) (q (w 0x5b41c884c11d52 0x400205cc01f00f2 0x3fec1a7853700ea 0x18404c8ff912fa) (w 0x2e47f084c11d52 0x2e603c801f01ae 0x3fec20585371071 0x87c260897b1ff2)))))) (q (q (q (q (q (w 0x3f84754858700c2 0x1e400f80b901ae 0x14aa05cc0791e66 0x1cac19840d79796) (w 0x14a415e8657020e 0x8ca071c4c3095a 0x1ac089817103a2 0x1f1c0518d3e81ff)) (q (w 0xa842d4839113b6 0x13e415d826d0b7a 0x2c42051c2f10b0a 0x44e59380c3020e) (w 0x49427e82a11002 0x21ea08dc00104da 0x204c091cb27020e 0x263c1a784fd0542))) (q (q (w 0x2062092c2bb04da 0x9b427e82a10226 0x233c58841138576 0x2c9c3bd81070e76) (w 0x119c08982a1048a 0x2012089c26d024a 0xd3c27e82a10246 0x28c08d81131262)) (q (w 0x5b413680010576 0x28e00f81010172 0xb4066849105bd 0x126200ec391003a) (w 0x16f415284910d82 0xe4400e8081019b 0x7c08080b902da 0x5fa00ec0a30062)))) (q (q (q (w 0x153c2c588210602 0x30f407440818aa6 0x2042a4862b068e 0x1dec3ba873b14fe) (w 0x2f043b84081848a 0x14c42908dd30cae 0x1c54147852881d3 0x3e420b88068227)) (q (w 0x44c2598f7107d6 0x233474180b501d2 0x37d445b88d3069e 0x16cc1f48b8681d3) (w 0x32c1a18c9b0876 0x38c24e80ff1622 0x386c298853d0a7e 0x231407480490be2))) (q (q (w 0x204469834f10c6 0x1ac03788b7119a 0x27c40188d21076a 0x83a035c16d117a) (w 0x1dec39d8c5d0602 0x1ac2c28049048a 0x233404088d3069e 0x7434488b7117a)) (q (w 0x40405c80a30062 0x4754401d803e 0x19421b87f28093 0x9e4030867d146a) (w 0x222445e406b93c2 0x3d32035c06b00df 0xbc42d2858504e6 0x9e406c8a3513c2))))) (q (q (q (q (w 0x13d4018406b80d6 0x1ae037806b0d12 0x2062bb88a10fd9 0x24844988b81134d) (w 0x1ae0358889123e 0x87c2a487e51555 0x13f440240a38bd6 0x1ac06188890197)) (q (w 0x2362035c0610146 0x3e3c045806b1112 0x38e1bd840280d7 0x1bc341806b00dd) (w 0x3a60fe84e080d7 0x33c06180cb0061 0x5cc2b583968197 0xcc083847b0456))) (q (q (w 0x16042c28b2713b6 0x9b417882bb0542 0x22c46c8387076a 0x3e3c34188890196) (w 0x812019c06f00d6 0x1ae1918d250362 0xcc05e836913c1 0x23428c8a5680df)) (q (w 0x23044d386eb0ede 0xcc03789e10002 0x2c7a037c8b70202 0xcc1c3808d82b2) (w 0x1bc0b680c70a06 0x234c071807a8197 0x230428488c302a2 0xc406383230196)))) (q (q (q (w 0x1bc45b810102da 0x2f601980bd06d2 0x118429886690f4d 0x32e02185770ae6) (w 0x41c254854d0a51 0x1dec3798173011a 0x17ac05d408d8196 0x14c44698b5d027e)) (q (w 0x1dbc59b85731b1e 0x3bf458886eb08c2 0x5b404688210212 0xe1c02180bd116e) (w 0xcc03781010082 0x123412d8b1c811b 0xed404688c315b6 0x682046c033070e))) (q (q (w 0x2a6403d88d30a62 0xc445b856f02a2 0xf04469407b9182 0x34c41088cb0f1e) (w 0x1f0c03d88c30336 0x269c3768a1914be 0x404019808d1182 0x1ee05e806f116e)) (q (w 0x1bac237876f0205 0x269c4668b110d16 0x230453c8b731186 0x136c00082a109ea) (w 0x1bc34680bd00f6 0xcc2ce88c5116e 0x1344223406f8202 0x2d1402180db00e6))))))))) (q (q (q (q (q (q (q (q (w 0xbc40768a5704da 0x1ee080803313c2 0xf6c0b6856f00fd 0x2ab203fc21d0b0a) (w 0x1e3420485dd070e 0xb0c23a86ed1446 0x295c06884f70286 0x16042c28fdd00fe)) (q (w 0x19f47778185043a 0x1ec4f0806f02da 0x1ba03dc0330202 0xcc03d824b0116) (w 0x846a284c28067 0x1ee130859680df 0x1fe2c183871f95 0x1232019c09d0065))) (q (q (w 0x3b7a045c2430a0a 0xcc1b6408d8066 0x154332819c8177 0x1ac18d805b19e6) (w 0x26040da8193040a 0x18c4d687d9068e 0x14dc2f880311516 0xcc2c388d302a2)) (q (w 0xed404680370456 0x2ec53c88c11186 0x12c41674055919a 0x260475486d90d4e) (w 0xcc2c38055091e 0x1560198215011a 0xcc02a800b1d51 0xcc10a4055870e)))) (q (q (q (w 0x18c01587d880b7 0xed44c084ef19b6 0x16c02a83870066 0xf9a015c0331d52) (w 0x38ac55d80f90942 0x161c1608a7880ab 0x2d1a035c05b0066 0x116c2f784090a0e)) (q (w 0xacc6908485111a 0xea446088d3163e 0x16c03589810582 0xdc1c383b50456) (w 0xac019816d0b0e 0xfb42418cfc80d7 0x260402084ef010a 0x1ac019802b00b6))) (q (q (w 0xcc79980331d52 0x3c2015c0330982 0x14a2015c02b0066 0x110c3e340338952) (w 0xc2020c5b90822 0x85404d86890496 0x444545405b8056 0x16c68c406b9042)) (q (w 0xe2477f408d8056 0xaec51e40bb8056 0x1e4205ec02b0136 0x160470e80cb8e9e) (w 0x2f442e8a3d05e2 0xac42b88430456 0x28f403080a2817b 0x28e01582150136))))) (q (q (q (q (w 0x21746f688ab0be5 0x215c05e884d0146 0x210c01b8849109e 0x210c05d803f0056) (w 0xac34183891402 0xde0158d19011a 0x1b62046c02b0135 0x2802051c6a70eb2)) (q (w 0x4fa05dc7d300ce 0x107405b841d0086 0x2f60ff83b4816f 0xed2067c26f0721) (w 0x9bc63640d18bce 0x38e1378d5681b7 0x3892076c26f1cbd 0x1e2c1da40ff84de))) (q (q (w 0x44e1378fca8207 0xed208dc4790769 0x9bc54f4123848e 0x4b613782c4824b) (w 0x23ea097c26f0351 0x9bc106413184de 0x4ee32e83b4826b 0xed209ec3ad0769)) (q (w 0x9bc0d6407780ee 0x33606683b4827f 0xda02acb9f00a9 0xac68c4037814e) (w 0x2dec6384037806e 0x22e04580ba8283 0x4861c4802b0241 0xe247d8805b1b09)))) (q (q (q (w 0x50e0468037037e 0x2e2c40d85510175 0x36e4045884d0af2 0xac421884910ba) (w 0xdc0a1812100b6 0x6aa02dc389011a 0x1fc2de8259024e 0x16c10a83a91e8e)) (q (w 0x346404680370242 0xd1c2a4402b8056 0x110c01240378a62 0xac067405b9726) (w 0x22e7c9884280ff 0x79c1d38bb50239 0x365a05dc509011b 0x3d4394411d8056))) (q (q (w 0x1567c9805481eb 0x1f72090cf9313c5 0x8c04d4127801e 0x4ba011c02b042a) (w 0x161400d804704fa 0x50e2e28c54825f 0x51e01583f9109d 0x93a0a4c53716c5)) (q (w 0x3f447b414b8472 0x201a0a8c8f9120e 0x3e2029c3cd00a6 0x11c1a0842501a2) (w 0x4ec0918f7100de 0x161462983350206 0x854341814a80df 0x235400e88de81a3)))))) (q (q (q (q (q (w 0x4f451d41238056 0x241c4a683b711ee 0x4f4127413b91f2 0x4ec03c82150d06) (w 0x224011874b0056 0x174c42c80d10246 0x399a03cc2150d06 0x34403c811d003a)) (q (w 0x1a0c2e9802b10b2 0x4bc1274079842a 0x2247c980788113 0x1e610a868300f2) (w 0x1e4044c4f5049d 0x4c407c40798046 0x3fa068c0090682 0x7a41df80ff8c2e))) (q (q (w 0x46429682cf096a 0xcd4629806f01a2 0x1e2068c5850e96 0x4dc06b4079814e) (w 0x78c07f40d78846 0x105c07c85c3027e 0x1d2c05a80d701b6 0x65c07240b58b0a)) (q (w 0x8c341858500f2 0xeec1d74023842a 0x28c17182ec80f3 0x1a0c01180d78d4e) (w 0x3c14125812281b7 0x39626086890022 0x22a07fc12900e5 0x4427a80e581ca)))) (q (q (q (w 0x18aa08cc6891e0a 0x1ce42f78a0700b2 0x399202cce6b08fa 0x152436b85310bde) (w 0x236402cc059068e 0x1a2400884ef057e 0x1a0c78180db0b0e 0x23a401588d50046)) (q (w 0x237208ec8df0232 0x10427e8131884e 0x48c34480110542 0x237c1468683042a) (w 0x47433e88ed11de 0xac46a88e90232 0x14dc07f88dc8247 0x11f473280390a62))) (q (q (w 0x1304008824b11b2 0x23b409188430d12 0x474477867d0be2 0x8c473868311be) (w 0x464474802b11aa 0x19f404488ec81ff 0x26a07fc0a701fe 0x142a04dc02b003e)) (q (w 0xb544014119887e 0x92c4a684fd023b 0x23e451d82bb0316 0x36c2c386830056) (w 0x72091c09b0046 0x92c05c41378056 0x48c34480110576 0x36c2c386830056))))) (q (q (q (q (w 0x10d2091c09b0046 0xd1c3e989d91412 0x13f41d080030ff2 0x3e4c42782a107b6) (w 0xc1c1a38a8c8277 0x15e43fc85490bde 0x212427e80610aae 0x215451e82bb0276)) (q (w 0x16040158123108a 0x8c06d85871f26 0x93a030c09b0d06 0x215c09b81238496) (w 0xac030890112c2 0x8c06d85871f26 0x33a030c0a70136 0x33e030802b02da))) (q (q (w 0x26c06d81230b0d 0x16442440db8046 0x48e422884f10ae 0xac06780db0162) (w 0x18404d868301fe 0x9c4b34061814e 0x200c0618150804f 0x33e15084fd0082)) (q (w 0x1cc27e81070239 0x502039c02b04aa 0x1cc47b818b0a6e 0x33c479894d0462) (w 0x8547c98a3b108a 0x23fc04d80ff0d06 0x23e403089070046 0x2c51d40738056)))) (q (q (q (w 0x1ce0158073019f 0xa2206dc50302b1 0x200c47b88a11372 0x365c15084fd0082) (w 0x1cc10a8a3b02da 0x18404d890711f2 0x476015868301fe 0x253403381270461)) (q (w 0x474422824b11e6 0x8c04d82151476 0x1cc01588f900c2 0x72039c02b019e) (w 0xac42e80cf8496 0x1cc01580ce823b 0x26c3448011042a 0x1040018146819f))) (q (q (w 0x1a0c01182a107b6 0x1a24008821500c2 0x2cd2001cf930136 0x1f1c2c084090196) (w 0x386c29886b505e2 0x33c42c80031092 0x184341811d069e 0x3e4c10a80730136)) (q (w 0xe344801101fe 0xa8440980410611 0x263c42b801d09fa 0x3e4c34480110006) (w 0x184341802b042a 0x24da001c0730136 0xa84405804100be 0x3fc341802b09fa))))))) (q (q (q (q (q (q (w 0x10603089670136 0x202c5938107126d 0x2e413684fd0542 0x3e4c0a2884f0082) (w 0xc4b3823d0022 0x18407f86830056 0x24c2001c0730136 0xbdc3bd824b048a)) (q (w 0x8c04d80611e6e 0xc039828d042a 0x24a2020c6890022 0x1ce4503824b048a) (w 0x440208c611fbe 0x26c07f828d0d12 0x854011800300e6 0x17e125809a8083))) (q (q (w 0x17c09b80b110ad 0x85402086890022 0x257a020c07301fe 0xc0208961004e) (w 0x1cc03080ff0046 0x3e4c5284003814e 0x26a013c02b003e 0xe00180418112)) (q (w 0x162a02fc3d501f1 0xb8c52683a10542 0x18635380a305c2 0x84c19e82a10255) (w 0x49407681350c0e 0x972039c5bd0b56 0x28e2df80898576 0x1cc2c186890022)))) (q (q (q (w 0xc01180e5042a 0x2c6001803f0136 0x2c410a85f703cd 0x2c6053809b0006) (w 0x32e1dc85231891 0xa6a067c1a704a5 0x3b631280e5992e 0x332072c3b101c9)) (q (w 0x2352066c12100ee 0x3fe001802b007e 0x237c2df801d0115 0xac344803f0022) (w 0x3fc001809b042a 0x22c00580cc8117 0x854058802b0d06 0x4c2045c09b0006))) (q (q (w 0x210c27e82a10126 0x16fc0fb801d0502 0xfc00888ef11be 0x160c07f802b0d12) (w 0x2c4001808b0226 0x29c011809b042a 0x2f464e40038082 0xfe2a08b628047)) (q (w 0x19a40ea81cf1af1 0x8c0218beb05d2 0x2d645af40238b7a 0xc42040418902) (w 0x262045c02b003e 0x161c75480938596 0x26e0138edf00c2 0x230403a87711141))))) (q (q (q (q (w 0x230c76f8ea90002 0x26c469834f1082 0xc01588b9116e 0x1d2c03740759f26) (w 0x1e61df807880df 0xf7c1e280ab10c9 0x1e6021807902ea 0xdf425c8ec91c01)) (q (w 0x15243f28b6d1042 0x230454c85310a72 0x22dc125803100f2 0x1bc2f580031186) (w 0x26e01380750202 0x19442048b8d0e4d 0xb4441082e90a4a 0xec428a8581057a))) (q (q (w 0x29e1dd860f0952 0xac3ec84710795 0x562058c003119a 0xc402888c1014e) (w 0x234c1a780b10496 0x22dc01588b90136 0x1bc46588c3119a 0xc01380750202)) (q (w 0xa2028c00302a6 0xa4028406f8006 0x66400f40518006 0xc0a980510056) (w 0x2dc2ac80d280eb 0x14403a80a9015a 0x70204dcf930006 0xa8c284843f1b02)))) (q (q (q (w 0x2b6c27280fb0c56 0x230422f8d80814f 0x234c02e810b0fb2 0x13d40188101014e) (w 0x1d4420801f0212 0x22e402880ad1042 0x26c46588b70056 0xc0148f930006)) (q (w 0x1d6001801680a3 0x230419e80c701f9 0x230c03a82a100aa 0x2e7c26c88d3116e) (w 0x1440158841003e 0x3dc46040558006 0x234c45b88b91d2a 0x2e7c240882109b2))) (q (q (w 0x15405680510056 0x14a02acf930006 0x5c2c2810318a6 0x54a029c0550006) (w 0xc0158053003e 0x41c0768a7880a7 0x3b7c03088d300ba 0x14400f80190fb2)) (q (w 0x232c45b802b1172 0x54c02980030b0e 0x31c01e40198006 0xcf423083010ffe) (w 0x17ac00386fd0196 0x231443188b71172 0x167430c8b3d00ea 0x210400f85bf00ee)))))) (q (q (q (q (q (w 0x64028802b0006 0x15040118820807b 0x234c0a48b631182 0x22dc45c8051007a) (w 0x7c03a801900a6 0x8e01580031082 0x230c2408007079d 0x7c59e80770046)) (q (w 0x14430c802b1082 0x642ce80530006 0xc0148f9300ea 0x2d1406e8156800f) (w 0x111c25385f90f52 0x3644608087052a 0x22dc468807513c2 0x22c4c080030056))) (q (q (w 0x6405789808033 0xc014800311a2 0x8e11c80d08033 0x1a01ecc9505d9) (w 0x27cc1c0405180fe 0xa844fd83a10ac2 0x642f5802b0132 0x15627a83f080a7)) (q (w 0x12fc2d085a3139d 0x34a43d2405d851a 0x25428d40778c3e 0x1a43758a13013e) (w 0x1a63de806d081e 0xd6403b85b703b6 0x13d432a406d86ba 0x1de2f586310b0e)))) (q (q (q (w 0x39204ac26109b1 0x16f4022409b8b0e 0xc01588b8808b 0x1084100849a814f) (w 0x219425881948153 0x13bc04c80530152 0x14400c835b0006 0x14c63788d280a7)) (q (w 0x3aa414680011182 0xc45b88c3119a 0x14e76f80a7000e 0x232c1aa80d711a5) (w 0x22dc46288c3119a 0x1c001802b1172 0x14c2c38edf0032 0x64080802280a7))) (q (q (w 0xf4167402380a6 0x151c03c8d0a807b 0xc00c824b007a 0x6946768820807b) (w 0x68c7008b6c8133 0x11c4415882106c2 0x230c0bb80990fb2 0x151a04cc5eb119a)) (q (w 0x262010c021014a 0x1e401088c11be6 0x92c01e80090156 0xa341aa88d3002e) (w 0x230c46686991196 0xac45c88b7118a 0x14c02880190006 0x62004c0070046))))) (q (q (q (q (w 0x1ec4604021812a 0xa82011c8d30292 0x840118ea9173e 0x22dc01588b90032) (w 0x17bc2af40218006 0xc0431580e70732 0x3542de8e970a46 0x17ac03085810b0e)) (q (w 0xac45c8019002e 0x1c00188cb116e 0xa0c07a80968047 0x23040268c6f0416) (w 0x23142df8edf0002 0xca01ec8d3069e 0x230414d88210252 0x52402285310a82))) (q (q (w 0xf4754801716c6 0x8434c802311a6 0xac45c88b71186 0x2402880070006) (w 0xfcc74b40098032 0x860788008802f 0x8e00c80550011 0x43c103801500ad)) (q (w 0x3504386842b021a 0xa341a686991196 0x2334056882101a2 0xac45c88b710c6) (w 0x13d42ce80070006 0x8c00c80090042 0x3e42fb83ce800f 0x12042de854509fe)))) (q (q (q (w 0x240108adb000e 0x1e00180290032 0x230c05c801d0091 0xc01588b91082) (w 0x3e4c004c101000e 0x334402c88d2802b 0x414688c11302 0x22e445b88bd13e2)) (q (w 0x1d400380030056 0x95a00ccea9002a 0x29c003800313e2 0x2d44604021802a) (w 0x234c1aa8cd11196 0x231445e89f100b2 0x240038003116e 0x29c146801900ea))) (q (q (w 0xc4668021002a 0x6f2004c0031186 0x19fc024401590a2 0x3c400440199192) (w 0x206c1a6842a8043 0x20ec00a807d062a 0x19dc14688591b0a 0x292c42b8843108a)) (q (w 0x24003800310b6 0xac00f80210b3a 0x4446a04015804e 0x4bc1a688c10d32) (w 0x278414688210002 0x22e445b80ad04f2 0x9c00a80030056 0xc46680090042)))))))) (q (q (q (q (q (w 0x166420b81e6802b 0x161408180d3032e 0x534025814e803f 0xcc436a81cb011e) (w 0xc343728a1903b6 0x8a411786ed0622 0x1ffc2c68b4104ee 0x41728031018a)) (q (w 0x22e41a688c510c6 0x2b441081090056 0x8e00187d9116e 0x47c71782e30b59) (w 0x55406280fb0742 0x234c2f582370a0a 0x102c27a80310216 0x7c46580231182))) (q (q (w 0x208403287d900ea 0x22dc05688bd1082 0x5400380030056 0x7e03f80210012) (w 0xac1a385490071 0x8e015803901f6 0x9e00380031b81 0xce00480550029)) (q (w 0x13fc282848d09a5 0xa2c03588c08073 0x134c011853101f6 0xe406984ff0a0a) (w 0xc01585511f26 0x7c00480150042 0x7c7c980270066 0x6405c400980de)))) (q (q (q (w 0x29c00380030056 0x2104754808b09ea 0x7446140158006 0x29c00380030056) (w 0x2b40e0401d802a 0x16f4001802b0236 0x1f3422480350a12 0x2427f815b03ce)) (q (w 0x5400e807f0116 0xc01480031082 0x36fa00ecf93002b 0x102c0488821001e) (w 0x13c7c988cb0d32 0x37c4f088c1010e 0x22e445b88bd1186 0x5400380030056))) (q (q (w 0x7e004898100ea 0x8603a80df0011 0x7cc011c0271f25 0x24003802102fa) (w 0xc014801f002a 0x417e8ea8803f 0x8600480750006 0x312421484e7005d)) (q (w 0x35d42a98f85005a 0x24003802b0bd6 0x540948075003e 0x1f642418b58805b) (w 0x14c403387b50a56 0x16f401688d316c6 0x4a47c980211d52 0x7c00480150002))))) (q (q (q (q (w 0x22dc01588b900ea 0x230c00388bd0052 0x3c682402d8006 0x1d400a80090112) (w 0x22dc01588b9003e 0x23044618007117a 0x3e00e8003005a 0x1d400481171d51)) (q (w 0xdc2b9402f803e 0x1e4439d8a070732 0x16041808e370f26 0x52446980730dfa) (w 0x232c34c8ea90b7a 0x230400e800f005e 0x7c03a8009005a 0xa445b802b1172))) (q (q (w 0xc4618007117a 0x15244a2842a801f 0x71c37e8f950602 0x22e4410834d10c6) (w 0x3e4c00188b70056 0x7c2de801500ea 0xfc469402d8012 0x232c1b68685005a)) (q (w 0x2400080210062 0xac45c8075003e 0x20844618029116e 0x212000c003001e) (w 0x31842ba828108c2 0xaf43cc87330ee2 0x22446980f50f6e 0x2400381171d52)))) (q (q (q (w 0x22e41a68075003e 0x230c29c80290056 0x22dc00088c10222 0x86001800f1042) (w 0x102c04886991f25 0x446080211196 0x54461800f1042 0x22f445b802b1172)) (q (w 0x8a000c003000e 0x7c00a80010072 0x1d40698198801f 0x86007801f0002) (w 0x1a640f985311cf1 0x232c205801d004e 0x3c46081110042 0x40678821069a))) (w 0xac45c88b7117a 0x5400480070006 0x1803e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(5,1761313),(6,127008023109785),(8,1753174),(9,8701401337294232373236341236031513),(11,5050916748231932676825507435839602),(12,15436832822),(13,1058472920454586482),(18,9335174026811630264434),(29,75264524642080826546430097),(32,9298244509318241853647),(33,14698537099),(35,1058472920454709362),(45,9335174026810757849202),(46,747749939867752461023859564586),(47,1040448076048335047),(52,1002760751666894440395230674975),(54,766332336937958522388793654962783696113414107851626119199),(57,9335174030110903517231),(59,626472924366164553917410263154),(64,106394327545140724812750880),(65,16107659376),(68,9335174030109829611634),(70,9187491964187235778593),(73,9335174026811294736498),(77,623997044324487281514628374642),(78,33),(79,1002817873374779577945752330262),(80,58034269075629479643529248),(81,9335174030110903427186),(86,15100780598),(89,15436316700),(93,1121520015159574561),(100,1040445326933696657),(101,1139544862318461133),(105,1058472921126355058),(109,9187519000631695319185),(113,1040455772025176111),(116,1040430481513177223),(117,8302021234747994480687),(119,9335169517713907490961),(121,626472622171603138406864511090),(128,115),(130,1121523862712033394),(137,76171514199766513923932207),(139,1121528814138876018),(140,130306356666573),(145,344407132413691494812243957335319178903582),(150,1040455773166624815),(156,123709286916303),(159,8671014676761907445807),(161,9187519004480456212649),(220,139104395567159),(234,124804368777350),(237,14905419600110310195234),(243,16711950540),(251,1121528813870309552),(260,1621361843598065703),(264,15089589791725851959306),(282,12550004767),(284,1058472920455176306),(293,136904701567183),(295,1753143),(310,120410953375858),(332,1139544861982859464),(336,16711868620),(337,76473745650166570851860680),(343,102816485367922),(349,1139547609620996210),(355,11289920815357093109778),(358,102816350888050),(365,1810641),(371,1058466323184050376),(374,9335174029561348718773),(382,8892389116448727548018),(389,136352327991353),(395,1058472919313989746),(402,1008927826928795800),(410,9298240006267967594703),(412,264949393471234821048244518918),(414,16711778457),(421,126457662914607),(425,199567870754848),(432,139103053611165),(433,1121528812594897041),(442,1017933926738837618),(444,309519165923766780676683456544),(458,98968060395688),(464,1139547608681250930),(467,864778000075456545),(472,1121520566727778418),(473,132506923524303),(484,1837523629186318408),(502,132505379938511),(506,16980254908),(509,986406526230118514),(511,5132066194593862289307869608345714),(518,1008911880251703329),(535,1139547610023698546),(536,1630361895557537869),(540,1139527816330846322),(549,986399382491603098),(562,9335173996571838972018),(582,123709890977992),(588,5111783787106199814656589785342066),(596,120410819158130),(604,8043744285425212391538),(614,124259109585010),(622,9335110971468507898056),(649,76473745587108476802629746),(652,127008694264015),(657,132506722214088),(662,8338910223695174844530),(673,8670983144970466771151),(675,1139547609016713330),(676,1139547609687883890),(692,4169450602747650113553),(706,129208120270962),(707,15705358563),(712,76473745609623726764548210),(717,105563720744993),(733,13282196222757367775272),(735,1121528813870309583),(740,842271545871089778),(749,70730241089747271422132338),(757,139104933027954),(769,1085496718316396658),(774,8671010155020405497970),(792,9335133493865563725938),(795,1139534964968824946),(797,1058473471284658290),(803,1121520566459342962),(812,986399381619105906),(820,990912325082046578),(822,111225787599529898595065903),(825,1531950),(840,1121520564580032626),(845,68312389324379838768627766),(851,1139547610090455154),(870,1099002568590942322),(875,1139547610761625714),(876,1139547610090717298),(885,3383583),(890,1139534962686836850),(896,8634062628076712550547),(904,1121511768487010418),(909,3383607),(928,1139534963089514610),(933,1139547610694869106),(936,7708172341677700124820318760296474),(950,1035926881885814886),(955,3023201),(961,9335151504415446753448),(964,990912327095312498),(966,3416427),(976,13614206068893428342816),(980,1139528917520367730),(981,129206509478033),(993,3416445),(995,990912328974811250),(1010,1139547609687761010),(1022,1017931725836279922),(1027,9187537018878160076914),(1074,80273610948662),(1077,864771402066083904),(1090,15436218384),(1093,34156139261156903793066016),(1095,118211661660367),(1104,1585335794821455904),(1113,136353266655263),(1177,9298140911124588765262),(1213,15705358442),(1216,2031846),(1233,9334903784441547784225),(1234,563003284097794077),(1242,3383599),(1243,1585320400517603359),(1251,118211393175687),(1257,1932158052883767328),(1258,11806425149669892284448),(1264,2031830),(1267,123708951281809),(1283,3514721),(1289,3383643),(1302,3579082717203525926944),(1306,16644685902),(1309,14362869824),(1310,14362591262),(1312,16913186940),(1320,16644292638),(1322,16644571200),(1323,16644833376),(1343,3481969),(1347,3383659),(1348,127007553347719),(1363,1085496717980688557),(1389,127008694198473),(1392,13577366650333239574576),(1409,1695945),(1422,79168461463583),(1434,13356005721448725102666),(1451,711652314142883979),(1452,9298244509318241714379),(1454,129207314809039),(1468,111225344855148633803726895),(1490,1058466323049701515),(1491,5050916748228279694518374927663136),(1508,1139544860908806301),(1525,1135039612953878729),(1551,127008761258150),(1565,15436333086),(1572,1139544862318362829),(1574,1085496717980852429),(1600,75264635291046463315312792),(1608,1121528812259319953),(1636,563003284097728541),(1657,98967590600758),(1669,119861130453138),(1680,113260301303855),(1717,76473561110659443088392348),(1720,96718234826095207838384153),(1721,113260301574191),(1725,127007486189734),(1737,14631485530),(1739,927847086958313519),(1749,1139539913509134509),(1756,8855491084563197567006),(1766,1058472916629209118),(1792,123159665287320),(1824,124806650757288),(1844,1008919576832639023),(1876,1884374),(1892,1121530463137374361),(1913,1080977170870698031),(1919,15771877406),(1929,15436283928),(1941,127007485648977),(1944,1085494518219399313),(1945,15436873824),(1952,1058470170803527819),(1976,9298240006262598221958),(2005,13577312604388730609711),(2029,15436611648),(2032,15436824666),(2044,15436726350),(2045,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2001cd0b0db1 0xabc00040078656 0x3e1b580008013 0x200ac5c90001) (w 0x1c163401d8266 0x863398000803f 0x2011c38d0001 0xcdc0004027870a)) (q (w 0xae16680008053 0x2016c36f0001 0x1a44000402f8cb2 0xce34d80008063) (w 0x201acba50001 0x1d0400040378e22 0xf63c480008073 0x201fcf410001))) (q (q (w 0x1c05040458e02 0x1266d58000800f 0x2025caa70001 0x268c000404d8f06) (w 0x1463fe8000809f 0x2029cbc90001 0x20c00040558b22 0x611a800080af)) (q (w 0x2084469835f0735 0x364a02cc8b9015a 0x1e0088a41000e 0x82030cd970041) (w 0xd7c44540659a42 0x3c1764067851a 0xfe210803e801f 0x1ae00e80c90895)))) (q (q (q (w 0x1be01080730225 0x1614023805101c1 0x10e407740478036 0x4042cd83a7009e) (w 0x1466b98010809f 0x1ce40283071179 0x40402380510041 0x201c2e182e6808f)) (q (w 0xd2a03ac143027e 0x3fe2023c021008e 0x13428940798002 0x1362f583ff1902) (w 0x247a03dc1010575 0x35c439c807b0026 0x201445e8a3500e6 0x4491886f1242))) (q (q (w 0x22ca009c02100ae 0x40401080130112 0x184206802100a2 0x176c0228b568027) (w 0x41c040804587f6 0x1ce43758a0702e6 0x8402b8d710e62 0x2484030840d0202)) (q (w 0x201406180471262 0x24cc2b9407b917a 0x1ce401b8a0704da 0xac4155839d1c82) (w 0x1ec0fb81130502 0x28d403980630fc2 0x11c01080011242 0x4c0808061081a))))) (q (q (q (q (w 0x4e03c802100a2 0x40401080890245 0x15c3d08b78806f 0x206a039c0211b72) (w 0x76022801d1992 0x281c00e88a11099 0x7dc140839d0e72 0x214c01b885d00e6)) (q (w 0x11c0808a510d0e 0xc1c4278849081a 0x4c3fc80611082 0x28d2009c013147a) (w 0x144009800109ea 0x13d451e40018042 0x8c009800114a2 0x10bc62481e68003))) (q (q (w 0x24a009c1010bd6 0x8e44c0401d8202 0x76000801d0202 0xf5460f80e901c5) (w 0x1bd4266804909ba 0xde08080210b0a 0x541ca83df0c19 0xdc01c803f0092)) (q (w 0x3aa201bc1010b0a 0x760008037003a 0xe8201bc0290f51 0xe608082a100aa) (w 0x275452b89d30e71 0xf6c010805714aa 0x11628c80010616 0x2ca01cc0010072)))) (q (q (q (w 0x11e298853900a6 0xd1c2a483611ad5 0x3ccc7f08047145a 0x1dc27c8fdb051a) (w 0x15c01085eb0d9a 0x7401c85870c6e 0xe601c89810202 0x4041f6803707e9)) (q (w 0xe400083db08ba 0xfb444786d8806f 0x161c07981010c6e 0x40808039006e) (w 0xc941514037803a 0xc9c1098d7b1c02 0x4040078001009a 0x79c08c82988073))) (q (q (w 0x17ac01c863115b6 0x400e8101006e 0xdc754803713c2 0x15240148546803b) (w 0x2c0c28785230992 0x40401b80130b7a 0xdc4f08001003a 0x13a009c0371d52)) (q (w 0x4e009840d0176 0xcd200ec24b0001 0x1ddc4db40298b0a 0x14c41a940378cda) (w 0x7542c08669166a 0xdc2308a890066 0x20843ec806b0812 0xa342f88cc90ad2)))))) (q (q (q (q (q (w 0x233446188cb11a6 0x4040148043049e 0x7451d8a3d0042 0x1f72019c0010026) (w 0x21ac1ef806313ce 0x3cac0334037908a 0x234c43288210be2 0x1a2446680ad1196)) (q (w 0x123401e80370042 0x10c014803315b6 0x7400880130042 0x7400381010002) (w 0x2d64035401d8026 0x26943ec8821090a 0x1a2452088c300c6 0x16fc00b83010022))) (q (q (w 0x843018beb0b7a 0x16f402040118202 0x28f200bc1010c06 0x16fc51d80170022) (w 0x1c000801d0026 0x4c000801d0b7e 0x3dc44e38ea88023 0x404009841d005e)) (q (w 0x5e00880010086 0x104422c82db0f8d 0xdd400a82a107ba 0x161c75480430202) (w 0x5e0088001002e 0x40400b83b30135 0x5e00880130002 0xa8200ec0111fb5)))) (q (q (q (w 0x18c3f5802f8f56 0x1f62019c0210d0e 0xcc0108063005e 0x3bfc017c0110002) (w 0xbfc0ec801e806f 0x1e1c1f782090b76 0x2b847d581150e2e 0x1c6c53f8173013e)) (q (w 0x220439887370dd6 0x30c34383071ae2 0x17c4010828d0202 0xd6428b8378803f) (w 0x167c2db81db166a 0x27c02e8fab044e 0x26d45438a7f02e6 0x17c439887370dd6))) (q (q (w 0x76c29b80688073 0xc44186835d1186 0xe41ce839b00b2 0x23144318021051a) (w 0x11cc29e87508073 0xf24031817106b2 0x84421883390eb6 0x8b42da859f0b6e)) (q (w 0x29fc02e8ae11f56 0x26d45098a870f86 0xe7439887330e6e 0x2fc06085f1051a) (w 0x17642cf8faa807b 0x1c3c4da878d0f3a 0xc44186833900ba 0xe406080bf007a))))) (q (q (q (q (w 0x7c43188c51192 0x3fec7898fe10be2 0x84000845112f6 0x3aa402b80371876) (w 0x443468013003a 0xd8c3b64013802e 0x191c1b18cf2802f 0x5a00ec1010062)) (q (w 0xcc2c380310c8e 0x1a1c03188851922 0x7200bc1010042 0x161c00ecb1d1922) (w 0x4c0108017005e 0x4461d80010022 0x17a008c0111d52 0x8400a80e3099a))) (q (q (w 0x85c1ca40138202 0x14b431d83170012 0x16009800507be 0x2600080110089) (w 0x4e33e8f310fe5 0x240098f310fb1 0x444f0802100c6 0x26040088a510002)) (q (w 0x2344f040018022 0x8c000800b081a 0x2627e8001804e 0x2417e802900e9) (w 0x1614010874b0762 0xd400a400b8202 0x161413683750036 0x2e00589e10202)))) (q (q (q (w 0x3aa2008cef30041 0x5600580138012 0x2e00a800b1301 0x1841468a2d1cd1) (w 0x1b5c1a380210022 0x16c01286010a62 0x460008101067a 0x44003c009000d)) (q (w 0x8e445940118016 0x4040108dcd13c2 0x4600889810022 0x440098101022d) (w 0x4c45980208027 0x313401f8004802b 0x16140258015025a 0x4400581010042))) (q (q (w 0x1677f80131302 0x14005c5090001 0x4e425485428023 0x3ac000401396ba) (w 0x1408080130042 0x4c06989808027 0x27400281010022 0x17ac065833c800b)) (q (w 0x462de80010202 0x1f62004c009049d 0x4010806301b6 0x4e0108071117a) (w 0x562a0835f174d 0x6bc01d82b11c81 0x16f4082806f0932 0x208458e80010202))))))) (q (q (q (q (w 0x4600888d3002a 0x2600480130031 0xb436b84490679 0x17ac76484650fca) (w 0x3e0808001001e 0x1a009c009000d 0x4a00ac005001e 0x12e2007c005001e)) (q (w 0x17ac05181b91d92 0x408085bd020a 0x3e004800f000e 0x1a9c01584fd0005) (w 0x1c001c0010202 0x14004800f0b0e 0x22e40088014800f 0xde2007c021000a))) (q (q (w 0x234c29b85f100da 0x218c4668003051a 0x232401088c1118a 0x3aa400e80648007) (w 0x232c00785870006 0x2400388b91186 0x28f2001c0050042 0xe001800109fa)) (q (w 0x2784038800d1469 0x260401080030002 0x2740018a510006 0xc27b80008007) (w 0x8c001800b13c2 0x4e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h91 h95 h97 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z964 u91 91),(R u98 Z1838 98),Z2787⟩,⟨⟨(R Z401 u71 71),Z4005,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1182,Z2045,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u108 Z607 108),Z4075,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1394,(R u108 Z2262 108),Z3498⟩,⟨⟨Z781,Z4156,Z781,Z781⟩,Z1547,Z2488,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3944 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),Z1894,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4022,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2083,Z3177⟩,⟨⟨Z639,Z4105,Z639,Z639⟩,Z1438,Z2307,Z3582⟩,⟨Z797,(R u95 Z1634 95),(R u59 Z2603 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3964 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,(R u98 Z1938 98),(R u59 Z2927 59)⟩,⟨⟨Z517,(R Z4040 u91 91),Z517,Z517⟩,Z1247,(R u34 Z2126 34),Z3319⟩,⟨⟨Z667,Z4121,Z667,Z667⟩,(R u95 Z1484 95),Z2345,Z3639⟩,⟨Z824,(R u98 Z1740 98),Z2680,Z3873⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3982,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u82 Z1109 82),Z2011,Z2992⟩,⟨⟨(R Z559 u91 91),Z4057,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u82 Z1316 82),(R (R Z2192 u44 44) u47 47),Z3445⟩,⟨⟨Z718,Z4137,Z718,Z718⟩,Z1525,Z2375,Z3716⟩,⟨(R u82 Z903 82),Z1792,Z2736,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1852,Z2794⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,Z1189,Z2052,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z621,Z4079,Z621,Z621⟩,Z1401,(R u108 Z2268 108),Z3525⟩,⟨⟨Z785,Z4161,Z785,Z785⟩,(R u127 (R u95 Z1589 95) 127),(R Z2538 u97 97),Z3800⟩⟩,⟨⟨⟨Z175,Z3950,Z175,Z175⟩,Z1032,(R Z1901 u97 97),Z2901⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,(R Z1442 u91 91),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z808,Z1643,(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3969,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1075,(R u98 Z1948 98),Z2948⟩,⟨⟨Z524,(R Z4044 u91 91),Z524,Z524⟩,Z1268,(R u108 (R u98 Z2145 98) 108),Z3327⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1501,Z2359,Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,Z2691,Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3986,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1120 82),Z2020,Z2998⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R u82 Z1325 82),Z2211,Z3458⟩,⟨⟨Z722,Z4142,Z722,Z722⟩,Z1532,Z2379,Z3739⟩,⟨(R u82 Z910 82),Z1799,(R (R Z2750 u119 119) u125 125),Z3911⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u82 Z997 82),Z1880,Z2801⟩,⟨⟨(R u1 Z415 1),Z4013,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1196,Z2056,(R u59 Z3075 59)⟩,⟨⟨Z628,Z4091,Z628,Z628⟩,Z1411,(R u108 Z2273 108),Z3540⟩,⟨⟨Z789,Z4165,Z789,Z789⟩,(R u95 (R Z1600 u91 91) 95),(R u34 (R u18 Z2560 18) 34),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1044,(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨⟨Z471,Z4031,Z471,Z471⟩,Z1227,Z2106,Z3223⟩,⟨⟨Z653,Z4113,Z653,Z653⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3614⟩,⟨Z815,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3852⟩⟩,⟨⟨⟨Z277,Z3974,Z277,Z277⟩,(R u18 Z1087 18),Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z536,(R Z4048 u91 91),Z536,Z536⟩,Z1286,(R u108 (R u98 Z2154 98) 108),Z3339⟩,⟨⟨Z695,Z4129,Z695,Z695⟩,Z1506,Z2364,Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,Z2699,Z3896⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3994,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u7 Z1132 7),Z2031,Z3015⟩,⟨⟨Z593,Z4065,Z593,Z593⟩,(R u82 Z1332 82),(R u108 Z2253 108),Z3465⟩,⟨⟨(R u7 Z735 7),Z4147,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1536,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3759⟩,⟨Z917,(R u34 Z1812 34),Z2755,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1007 82),Z1887,Z2859⟩,⟨⟨(R u1 Z424 1),(R Z4017 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1202,Z2062,Z3112⟩,⟨⟨Z633,Z4099,Z633,Z633⟩,Z1432,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3817⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,(R u34 Z1923 34),Z2912⟩,⟨⟨Z498,(R Z4035 u91 91),Z498,Z498⟩,Z1231,(R Z2115 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z660,Z4117,Z660,Z660⟩,(R u95 Z1475 95),Z2333,Z3618⟩,⟨Z819,(R u98 Z1735 98),Z2665,Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3978,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1095 18),(R (R Z2006 u71 71) u111 111),Z2966⟩,⟨⟨Z545,Z4053,Z545,Z545⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3432⟩,⟨⟨Z704,Z4133,Z704,Z704⟩,Z1513,Z2369,Z3688⟩,⟨(R u18 Z891 18),Z1781,(R (R Z2722 u55 55) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z395,Z3998,Z395,Z395⟩,(R u95 Z1157 95),Z2041,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u108 Z600 108),Z4070,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u59 Z1351 59),(R u108 Z2257 108),Z3491⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨Z941,(R u98 Z1828 98),Z2779,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z967 u91 91),(R u108 (R u98 Z1839 98) 108),Z2788⟩,⟨⟨(R Z402 u71 71),Z4006,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1184,Z2046,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u108 Z611 108),Z4076,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1395,(R u108 Z2265 108),Z3505⟩,⟨⟨Z782,Z4157,Z782,Z782⟩,Z1548,Z2512,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),Z1898,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4023,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2088,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,Z1439,Z2309,Z3589⟩,⟨Z804,(R u95 Z1635 95),(R u59 Z2609 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,(R u98 Z1942 98),(R u59 Z2928 59)⟩,⟨⟨Z518,(R Z4041 u91 91),Z518,Z518⟩,Z1248,(R u34 Z2134 34),Z3321⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,(R u95 Z1485 95),Z2356,Z3641⟩,⟨Z826,(R u98 Z1742 98),Z2681,Z3874⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z3983 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1113 82),Z2013,Z2994⟩,⟨⟨(R Z562 u91 91),Z4058,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u82 Z1319 82),(R u108 Z2198 108),Z3451⟩,⟨⟨Z719,Z4138,Z719,Z719⟩,Z1526,Z2376,Z3733⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z1866,Z2795⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,Z1190,Z2053,(R u59 Z3042 59)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,Z1404,(R u108 Z2269 108),Z3527⟩,⟨⟨Z786,Z4162,Z786,Z786⟩,(R u127 (R u95 Z1594 95) 127),(R Z2539 u97 97),Z3801⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z1038,(R Z1903 u97 97),Z2904⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,Z2100,Z3220⟩,⟨⟨Z650,Z4110,Z650,Z650⟩,Z1447,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z810,(R Z1658 u128 128),(R (R Z2642 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3970,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,(R u98 Z1949 98),Z2958⟩,⟨⟨Z525,(R Z4045 u91 91),Z525,Z525⟩,Z1271,(R u98 Z2148 98),Z3328⟩,⟨⟨Z690,Z4126,Z690,Z690⟩,Z1502,Z2361,Z3652⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,Z2693,Z3879⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3988,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1121 82),Z2021,Z3003⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨⟨Z723,Z4144,Z723,Z723⟩,Z1533,Z2380,Z3741⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),(R Z2751 u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z998 82),Z1881,Z2802⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,Z2057,(R u59 Z3080 59)⟩,⟨⟨Z630,Z4093,Z630,Z630⟩,Z1412,(R u108 Z2275 108),Z3543⟩,⟨⟨Z790,Z4166,Z790,Z790⟩,Z1606,(R u34 (R u18 Z2561 18) 34),Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3957,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1046,(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1228,Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3615⟩,⟨Z816,(R u34 (R u1 Z1669 1) 34),Z2647,Z3854⟩⟩,⟨⟨⟨Z282,Z3975,Z282,Z282⟩,(R u18 Z1088 18),(R u7 Z1962 7),(R Z2963 u125 125)⟩,⟨⟨Z539,(R Z4049 u91 91),Z539,Z539⟩,(R Z1287 u91 91),(R u108 (R u98 Z2157 98) 108),Z3341⟩,⟨⟨Z701,Z4130,Z701,Z701⟩,Z1507,Z2365,Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),Z1777,Z2700,Z3897⟩⟩,⟨⟨⟨Z353,Z3995,Z353,Z353⟩,(R u7 Z1135 7),Z2033,Z3016⟩,⟨⟨(R u108 Z595 108),Z4067,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1337,(R u108 Z2254 108),Z3467⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4148,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1538,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3760⟩,⟨Z922,(R Z1824 u44 44),Z2762,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),Z1888,Z2871⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2063,(R u108 Z3113 108)⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,Z1433,(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3961,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,(R u98 Z1932 98),(R u59 Z2914 59)⟩,⟨⟨(R Z509 u66 66),(R Z4036 u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1234,(R Z2116 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,(R u95 Z1476 95),Z2339,Z3619⟩,⟨Z820,(R u98 Z1736 98),Z2671,Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1100,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2972⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,(R u18 Z1299 18),Z2170,Z3434⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,Z1514,Z2370,Z3696⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R (R Z2724 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z398,Z3999,Z398,Z398⟩,(R u95 Z1160 95),Z2042,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u108 Z601 108),Z4072,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u59 Z1356 59),(R u108 Z2258 108),Z3493⟩,⟨⟨Z778,Z4153,Z778,Z778⟩,Z1542,(R u108 Z2472 108),Z3764⟩,⟨Z950,(R u98 Z1829 98),Z2781,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u108 (R u98 Z1840 98) 108),Z2789⟩,⟨⟨(R Z403 u71 71),Z4007,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1186,Z2047,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z612,Z4077,Z612,Z612⟩,Z1399,(R u108 Z2266 108),Z3521⟩,⟨⟨Z783,Z4158,Z783,Z783⟩,(R u127 (R u95 Z1583 95) 127),Z2525,Z3774⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3946,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1023,(R Z1899 u97 97),Z2897⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2091,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z646,Z4107,Z646,Z646⟩,Z1440,(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z805,(R u95 Z1637 95),Z2623,Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3966,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1072,(R u98 Z1943 98),Z2946⟩,⟨⟨Z519,(R Z4042 u91 91),Z519,Z519⟩,Z1259,(R u34 Z2135 34),Z3323⟩,⟨⟨Z669,Z4123,Z669,Z669⟩,(R Z1498 u125 125),Z2357,Z3644⟩,⟨Z828,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z3984 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1115 82),Z2017,Z2995⟩,⟨⟨(R Z564 u91 91),Z4059,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u82 Z1322 82),(R u108 Z2200 108),Z3452⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,Z1529,Z2377,Z3735⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z982 18),Z1874,Z2799⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2054,Z3071⟩,⟨⟨Z624,Z4083,Z624,Z624⟩,Z1406,(R u108 Z2270 108),Z3536⟩,⟨⟨Z787,Z4163,Z787,Z787⟩,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,Z1039,(R Z1904 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4029,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1225,Z2102,Z3221⟩,⟨⟨Z651,Z4111,Z651,Z651⟩,Z1455,(R Z2327 u125 125),Z3602⟩,⟨Z812,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3849⟩⟩,⟨⟨⟨Z275,Z3971,Z275,Z275⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z529,(R Z4046 u91 91),Z529,Z529⟩,Z1280,(R u98 Z2151 98),Z3335⟩,⟨⟨Z692,Z4127,Z692,Z692⟩,Z1503,Z2362,Z3661⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,Z2696,Z3881⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3989,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1126,Z2025,Z3004⟩,⟨⟨(R Z588 u44 44),Z4063,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1329 82),(R u108 Z2250 108),Z3462⟩,⟨⟨Z724,Z4145,Z724,Z724⟩,Z1534,Z2381,Z3756⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z999 82),Z1882,Z2804⟩,⟨⟨(R u1 Z421 1),Z4015,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,Z2059,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z631,Z4095,Z631,Z631⟩,Z1413,Z2276,Z3553⟩,⟨⟨Z791,Z4167,Z791,Z791⟩,Z1620,(R u98 (R u82 Z2577 82) 98),Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3958,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1053,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,Z1229,(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z657,Z4115,Z657,Z657⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3616⟩,⟨Z817,(R u34 Z1720 34),Z2653,Z3855⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,(R u18 Z1089 18),(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,Z1288,(R u108 (R u98 Z2158 98) 108),Z3378⟩,⟨⟨Z702,Z4131,Z702,Z702⟩,Z1509,Z2367,Z3682⟩,⟨(R u82 (R u65 Z866 65) 82),Z1778,Z2710,Z3899⟩⟩,⟨⟨⟨(R u7 Z362 7),Z3996,(R u7 Z362 7),(R u7 Z362 7)⟩,(R (R Z1151 u31 31) u55 55),Z2039,Z3017⟩,⟨⟨(R u108 Z598 108),Z4068,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u59 Z1345 59),(R u108 Z2255 108),Z3488⟩,⟨⟨(R u95 Z762 95),Z4149,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1539,(R (R Z2459 u47 47) u64 64),Z3761⟩,⟨Z934,(R u98 Z1826 98),Z2767,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),Z1892,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4019,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2064,(R u108 Z3117 108)⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,Z1436,(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2594,Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3962,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1064,(R u98 Z1936 98),(R u59 Z2916 59)⟩,⟨⟨Z512,(R Z4038 u91 91),Z512,Z512⟩,Z1235,(R u34 Z2122 34),Z3317⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,Z1478,Z2341,Z3620⟩,⟨Z821,(R u98 Z1737 98),Z2678,Z3866⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3980,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u82 Z1103 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2978⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,(R u18 Z1303 18),(R u59 Z2186 59),Z3437⟩,⟨⟨Z706,Z4135,Z706,Z706⟩,Z1515,Z2371,Z3703⟩,⟨(R u82 Z901 82),Z1790,(R (R Z2726 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨Z399,Z4000,Z399,Z399⟩,(R u95 Z1166 95),Z2043,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,(R u59 Z1357 59),(R u108 Z2259 108),Z3495⟩,⟨⟨Z779,Z4154,Z779,Z779⟩,Z1545,(R u108 Z2474 108),Z3765⟩,⟨Z953,(R u108 (R u98 Z1836 98) 108),Z2782,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2793⟩,⟨⟨(R Z404 u71 71),Z4008,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1187,Z2051,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1400,(R u108 Z2267 108),Z3524⟩,⟨⟨Z784,Z4160,Z784,Z784⟩,(R u127 (R u95 Z1588 95) 127),(R Z2537 u97 97),Z3799⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,Z1027,(R Z1900 u97 97),Z2898⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,Z2093,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,(R Z1441 u91 91),(R Z2324 u111 111),Z3594⟩,⟨Z807,(R u95 Z1640 95),Z2630,Z3832⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3967,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,(R u98 Z1944 98),Z2947⟩,⟨⟨Z522,(R Z4043 u91 91),Z522,Z522⟩,Z1260,(R u34 Z2137 34),Z3325⟩,⟨⟨Z670,Z4124,Z670,Z670⟩,Z1500,Z2358,Z3649⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2690,Z3877⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3985,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1119 82),Z2019,Z2997⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u82 Z1323 82),(R u108 Z2205 108),Z3456⟩,⟨⟨Z721,Z4140,Z721,Z721⟩,Z1530,Z2378,Z3738⟩,⟨(R u82 Z909 82),(R Z1796 u97 97),(R Z2749 u119 119),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3934,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),Z1877,Z2800⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,Z2055,(R u59 Z3073 59)⟩,⟨⟨Z626,Z4085,Z626,Z626⟩,Z1407,(R u108 Z2271 108),Z3538⟩,⟨⟨Z788,Z4164,Z788,Z788⟩,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2557 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,Z1226,Z2103,Z3222⟩,⟨⟨Z652,Z4112,Z652,Z652⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3850⟩⟩,⟨⟨⟨Z276,Z3972,Z276,Z276⟩,(R u18 Z1081 18),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,(R Z4047 u91 91),Z531,Z531⟩,(R Z1282 u91 91),(R u98 Z2152 98),Z3337⟩,⟨⟨Z694,Z4128,Z694,Z694⟩,Z1504,Z2363,Z3668⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,Z2697,Z3895⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3993,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1129,Z2028,Z3012⟩,⟨⟨(R Z590 u44 44),Z4064,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1331 82),(R u108 Z2252 108),Z3463⟩,⟨⟨(R u7 Z726 7),Z4146,(R u7 Z726 7),(R u7 Z726 7)⟩,Z1535,Z2435,Z3758⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2753,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1000 82),Z1886,Z2805⟩,⟨⟨(R u1 Z423 1),Z4016,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,Z2061,(R u108 Z3111 108)⟩,⟨⟨Z632,Z4097,Z632,Z632⟩,Z1418,Z2285,Z3560⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3959,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1057,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z497,(R Z4034 u91 91),Z497,Z497⟩,Z1230,(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z659,Z4116,Z659,Z659⟩,(R u95 Z1474 95),Z2332,Z3617⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2654,Z3857⟩⟩,⟨⟨⟨Z288,Z3977,Z288,Z288⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z543,Z4051,Z543,Z543⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3424⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,Z1510,Z2368,Z3684⟩,⟨(R u18 Z890 18),Z1780,(R (R Z2721 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z391,Z3997,Z391,Z391⟩,Z1156,Z2040,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,(R u59 Z1350 59),(R u108 Z2256 108),Z3489⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z4150,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1540,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3762⟩,⟨Z935,(R u108 (R u98 Z1827 98) 108),Z2778,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),Z1893,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4020,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,Z1437,(R (R Z2302 u47 47) u61 61),Z3579⟩,⟨Z796,(R u95 Z1633 95),(R u59 Z2596 59),Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3963,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1065,(R u98 Z1937 98),(R u59 Z2926 59)⟩,⟨⟨Z513,(R Z4039 u91 91),Z513,Z513⟩,Z1236,(R u34 Z2125 34),Z3318⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,Z1479,Z2343,Z3632⟩,⟨Z823,(R u98 Z1739 98),Z2679,Z3868⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3981,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u82 Z1107 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2989⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,(R u18 Z1305 18),(R u59 Z2190 59),Z3439⟩,⟨⟨Z714,Z4136,Z714,Z714⟩,Z1516,Z2374,Z3706⟩,⟨(R u82 Z902 82),Z1791,Z2732,Z3904⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4004,(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R Z1178 u71 71) u119 119),Z2044,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u108 Z606 108),Z4074,(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1362 u31 31),(R u108 Z2261 108),Z3496⟩,⟨⟨Z780,Z4155,Z780,Z780⟩,Z1546,(R (R Z2485 u111 111) u128 128),Z3767⟩,⟨Z962,(R u98 Z1837 98),Z2783,(R Z3923 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
